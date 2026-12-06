import OMAStatements.S_mo_402233
import Mathlib.NumberTheory.Real.GoldenRatio

-- Problem: Is there a closed form of $ \displaystyle \sum_{k=0}^{\infty}{\frac{\phi^{xk}}{k!_F}}$
-- Upstream: formal-conjectures statements/mo-402233.lean:0 (declaration OMA.S_mo_402233.main)
-- Credit: @huddster2000 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_402233.main := by
  have hφ : OMA.S_mo_402233.φ = Real.goldenRatio := rfl
  refine ⟨fun h => ?_, fun k hk => ?_⟩
  · have h1 := h 1 le_rfl
    simp [OMA.S_mo_402233.F, hφ, Nat.fib_two] at h1
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    simp only [OMA.S_mo_402233.F, hφ, Nat.add_sub_cancel]
    rw [← Real.goldenRatio_mul_fib_succ_add_fib (n + 1)]
    ring
