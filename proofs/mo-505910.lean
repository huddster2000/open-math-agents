import OMAStatements.S_mo_505910

-- Problem: Jacobian ideal of an ideal
-- Upstream: formal-conjectures statements/mo-505910.lean:0 (declaration OMA.S_mo_505910.main)
-- Credit: @huddster2000 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MvPowerSeries OMA.S_mo_505910

theorem OMA.solution : type_of% @OMA.S_mo_505910.main := by
  have d0x : pderiv ℂ 0 x = 1 := pderiv_X_self
  have d1y : pderiv ℂ 1 y = 1 := pderiv_X_self
  have d1x : pderiv ℂ 1 x = 0 := pderiv_X_of_ne (by decide)
  have d0y : pderiv ℂ 0 y = 0 := pderiv_X_of_ne (by decide)
  have m12 : minor (x ^ 2) (y ^ 2) = 4 * x * y := by
    simp only [minor, Derivation.leibniz_pow, d0x, d1y, d1x, d0y]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast; ring
  have m13 : minor (x ^ 2) (x * y ^ 2) = 4 * x ^ 2 * y := by
    simp only [minor, Derivation.leibniz, Derivation.leibniz_pow, d0x, d1y, d1x, d0y]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast; ring
  have m23 : minor (y ^ 2) (x * y ^ 2) = -2 * y ^ 3 := by
    simp only [minor, Derivation.leibniz, Derivation.leibniz_pow, d0x, d1y, d1x, d0y]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast; ring
  have J2 : Jac ![x ^ 2, y ^ 2] = Ideal.span {4 * x * y} := by
    unfold Jac; congr 1
    ext p; constructor
    · rintro ⟨i, j, hij, rfl⟩
      fin_cases i <;> fin_cases j <;> simp_all
    · rintro rfl; exact ⟨0, 1, by decide, by simpa using m12.symm⟩
  have J3 : Jac ![x ^ 2, y ^ 2, x * y ^ 2] =
      Ideal.span {4 * x * y, 4 * x ^ 2 * y, -2 * y ^ 3} := by
    unfold Jac; congr 1
    ext p; constructor
    · rintro ⟨i, j, hij, rfl⟩
      fin_cases i <;> fin_cases j <;> simp_all
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, 1, by decide, by simpa using m12.symm⟩
      · exact ⟨0, 2, by decide, by simpa using m13.symm⟩
      · exact ⟨1, 2, by decide, by simpa using m23.symm⟩
  refine ⟨?_, J2, J3, ?_⟩
  · apply le_antisymm
    · exact Ideal.span_mono (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
    · rw [Ideal.span_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [J2, J3]
    refine lt_of_le_of_ne (Ideal.span_mono (by intro z hz; simp_all)) ?_
    intro h
    have hm : (-2 * y ^ 3 : R) ∈ Ideal.span {4 * x * y} := by
      rw [h]; exact Ideal.subset_span (by simp)
    rw [Ideal.mem_span_singleton] at hm
    have hX : (X 0 : R) ∣ -2 * y ^ 3 := by
      refine dvd_trans ⟨4 * y, by ring⟩ hm
    rw [X_dvd_iff] at hX
    have := hX (Finsupp.single 1 3) (by simp)
    simp only [y, X_pow_eq, neg_mul, map_neg, neg_eq_zero] at this
    rw [two_mul, map_add, coeff_monomial_same] at this
    norm_num at this
