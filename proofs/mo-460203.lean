import OMAStatements.S_mo_460203

-- Problem: Intuitionistic proofs of propositional formulae versus natural transformations between finite sets
-- Upstream: formal-conjectures statements/mo-460203.lean:0 (declaration OMA.S_mo_460203.main)
-- Credit: @huddster2000 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_460203

open OMA.S_mo_460203

/-- Kreisel–Putnam: naturality along the empty sets forces two incompatible summands. -/
theorem kp (η : KPType) : ¬ KPNatural η := by
  rintro ⟨hA, hB, hC⟩
  -- the input at `a = 1` does not depend on `g`, so the summand of `η 0 1 1 g` does not either
  have hconst : ∀ g₁ g₂ : (Fin 0 → Fin 0) → Fin 1 ⊕ Fin 1,
      (η 0 1 1 g₁).isLeft = (η 0 1 1 g₂).isLeft := by
    intro g₁ g₂
    have e₁ := hA 0 1 1 1 Fin.elim0 g₁
    have e₂ := hA 0 1 1 1 Fin.elim0 g₂
    have hin : (fun h : Fin 1 → Fin 0 => g₁ (h ∘ Fin.elim0)) =
        (fun h : Fin 1 → Fin 0 => g₂ (h ∘ Fin.elim0)) := by
      funext h; exact (h 0).elim0
    rw [hin] at e₁
    have := congrArg Sum.isLeft (e₁.symm.trans e₂)
    simpa [Sum.isLeft_map] using this
  -- the constant `inl` input lands on the left
  have hl : (η 0 1 1 (fun _ => Sum.inl 0)).isLeft = true := by
    have e := hC 0 1 0 1 Fin.elim0 (fun _ => Sum.inl 0)
    have hin : (fun h : Fin 0 → Fin 0 => Sum.map id (Fin.elim0 : Fin 0 → Fin 1)
        ((Sum.inl 0 : Fin 1 ⊕ Fin 0))) = (fun _ => Sum.inl 0) := rfl
    rw [hin] at e
    rw [e, Sum.isLeft_map]
    rcases h : η 0 1 0 (fun _ => Sum.inl 0) with k | k
    · rfl
    · exact (k id).elim0
  -- the constant `inr` input lands on the right
  have hr : (η 0 1 1 (fun _ => Sum.inr 0)).isLeft = false := by
    have e := hB 0 0 1 1 Fin.elim0 (fun _ => Sum.inr 0)
    have hin : (fun h : Fin 0 → Fin 0 => Sum.map (Fin.elim0 : Fin 0 → Fin 1) id
        ((Sum.inr 0 : Fin 0 ⊕ Fin 1))) = (fun _ => Sum.inr 0) := rfl
    rw [hin] at e
    rw [e, Sum.isLeft_map]
    rcases h : η 0 0 1 (fun _ => Sum.inr 0) with k | k
    · exact (k id).elim0
    · rfl
  have := hconst (fun _ => Sum.inl 0) (fun _ => Sum.inr 0)
  rw [hl, hr] at this
  exact Bool.noConfusion this

/-- The Mints rule: the same argument, using the contravariant variable `B` at `b = 0`. -/
theorem mints (η : MintsType) : ¬ MintsNatural η := by
  rintro ⟨hA, hB, hC⟩
  -- at `b = 0` the input does not depend on `g`, so the summand of `η 1 1 1 g` does not either
  have hconst : ∀ g₁ g₂ : (Fin 1 → Fin 1) → Fin 1 ⊕ Fin 1,
      (η 1 1 1 g₁).isLeft = (η 1 1 1 g₂).isLeft := by
    intro g₁ g₂
    have e₁ := hB 1 0 1 1 Fin.elim0 g₁
    have e₂ := hB 1 0 1 1 Fin.elim0 g₂
    have hin : (fun h : Fin 1 → Fin 0 => g₁ (Fin.elim0 ∘ h)) =
        (fun h : Fin 1 → Fin 0 => g₂ (Fin.elim0 ∘ h)) := by
      funext h; exact (h 0).elim0
    rw [hin] at e₁
    have := congrArg Sum.isLeft (e₁.symm.trans e₂)
    simpa [Sum.isLeft_map] using this
  -- the constant `inr` input comes from `a = 0`, where only the right summand is inhabited
  have hr : (η 1 1 1 (fun _ => Sum.inr 0)).isLeft = false := by
    have e := hA 0 1 1 1 Fin.elim0 (fun _ => Sum.inr 0)
    have hin : (fun h : Fin 1 → Fin 1 => Sum.map (Fin.elim0 : Fin 0 → Fin 1) id
        ((fun _ => (Sum.inr 0 : Fin 0 ⊕ Fin 1)) (h ∘ Fin.elim0))) = (fun _ => Sum.inr 0) := rfl
    rw [hin] at e
    rw [e, Sum.isLeft_map]
    rcases h : η 0 1 1 (fun _ => Sum.inr 0) with k | k
    · exact (k Fin.elim0).elim0
    · rfl
  -- the constant `inl` input comes from `c = 0`, where only the left summand is inhabited
  have hl : (η 1 1 1 (fun _ => Sum.inl 0)).isLeft = true := by
    have e := hC 1 1 0 1 Fin.elim0 (fun _ => Sum.inl 0)
    have hin : (fun h : Fin 1 → Fin 1 => Sum.map id (Fin.elim0 : Fin 0 → Fin 1)
        ((Sum.inl 0 : Fin 1 ⊕ Fin 0))) = (fun _ => Sum.inl 0) := rfl
    rw [hin] at e
    rw [e, Sum.isLeft_map]
    rcases h : η 1 1 0 (fun _ => Sum.inl 0) with k | k
    · rfl
    · exact (k id).elim0
  have := hconst (fun _ => Sum.inl 0) (fun _ => Sum.inr 0)
  rw [hl, hr] at this
  exact Bool.noConfusion this

end OMA.P_mo_460203

theorem OMA.solution : type_of% @OMA.S_mo_460203.main := by
  exact ⟨OMA.P_mo_460203.kp, OMA.P_mo_460203.mints⟩
