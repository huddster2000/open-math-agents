import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R2

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R2
-- Credit: @huddster2000
-- H1 := ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),   (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →   12 * A.card ≤ S.card * S.card - S.card

open EuclideanGeometry

lemma oma_line_eq (p q x y : ℝ²) (_hpq : p ≠ q) (hx : x ∈ line[ℝ, p, q])
    (hy : y ∈ line[ℝ, p, q]) (hxy : x ≠ y) : line[ℝ, x, y] = line[ℝ, p, q] := by
  apply le_antisymm (affineSpan_pair_le_of_mem_of_mem hx hy)
  have hc : Collinear ℝ ({x, y, p, q} : Set ℝ²) :=
    collinear_insert_insert_of_mem_affineSpan_pair hx hy
  apply affineSpan_pair_le_of_mem_of_mem
  · exact hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxy
  · exact hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxy

theorem oma_main : ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * A.card ≤ S.card * S.card - S.card := by
  intro S A hA
  classical
  have hcard : ∀ L ∈ A, ((S.filter (· ∈ L)).offDiag).card = 12 := by
    intro L hL
    obtain ⟨-, hn⟩ := hA L hL
    have h4 : (S.filter (· ∈ L)).card = 4 := by
      rw [← Set.ncard_coe_finset, ← hn, Finset.coe_filter]
      congr 1
      ext z
      simp [and_comm]
    rw [Finset.offDiag_card, h4]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => (S.filter (· ∈ L)).offDiag) := by
    intro L1 h1 L2 h2 hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨x, y⟩ hm1 hm2
    simp only [Finset.mem_offDiag, Finset.mem_filter] at hm1 hm2
    apply hne
    obtain ⟨⟨p1, -, q1, -, hpq1, rfl⟩, -⟩ := hA L1 h1
    obtain ⟨⟨p2, -, q2, -, hpq2, rfl⟩, -⟩ := hA L2 h2
    rw [← oma_line_eq p1 q1 x y hpq1 hm1.1.2 hm1.2.1.2 hm1.2.2,
      oma_line_eq p2 q2 x y hpq2 hm2.1.2 hm2.2.1.2 hm2.2.2]
  have hsub : A.biUnion (fun L => (S.filter (· ∈ L)).offDiag) ⊆ S.offDiag := by
    intro z hz
    simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_filter] at hz ⊢
    obtain ⟨L, -, h⟩ := hz
    exact ⟨h.1.1, h.2.1.1, h.2.2⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
    Finset.offDiag_card] at this
  linarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R2.H1 := by
  exact oma_main
