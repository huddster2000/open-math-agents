import Mathlib

/-!
# A105875: Primes for which -3 is a primitive root

Source: https://oeis.org/A105875

Conjecture (Jianing Song, in the entry): "On Artin's conjecture, the number of terms
<= N is asymptotically equivalent to (6/5)*C*primepi(N), where C = A005596 is Artin's
constant."

This statement records that asymptotic formula: the ratio of the number of terms `≤ N`
to `(6/5) * C * primepi(N)` tends to `1`.

Conventions:
- `-3` is a primitive root modulo the prime `p` iff `orderOf (-3 : ZMod p) = p - 1`.
  This includes `p = 2`, where `-3 = 1` has order `1 = p - 1`, and excludes `p = 3`,
  where `-3 = 0`. It matches the data `2, 5, 11, 17, 23, ...`.
- Artin's constant is `C = ∏_{p prime} (1 - 1 / (p * (p - 1)))`.
-/

namespace OMA.S_oeis_a105875

noncomputable def artinConst : ℝ :=
  ∏' p : {p : ℕ // Nat.Prime p}, (1 - 1 / ((p.1 : ℝ) * ((p.1 : ℝ) - 1)))

noncomputable def primePi (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter Nat.Prime).card

/-- The number of terms of A105875 that are at most `N`. -/
noncomputable def countTerms (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter fun p =>
    Nat.Prime p ∧ orderOf (-3 : ZMod p) = p - 1).card

theorem main :
    Filter.Tendsto
      (fun N : ℕ => (countTerms N : ℝ) / ((6 / 5 : ℝ) * artinConst * (primePi N : ℝ)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a105875
