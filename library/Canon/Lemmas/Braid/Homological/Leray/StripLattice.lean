import Canon.Lemmas.Braid.Homological.Leray.Sheets
import Mathlib.RingTheory.Ideal.Span

/-!
# The lattice of pairs of strips

Let `Λ = ℤ[q^{±1}, t^{±1}]` be the group ring of `ℤ × ℤ`, and let the plane carry `n` real
punctures, so that there are `n + 1` vertical strips.  This file defines a submodule of the free
`Λ`-module on the pairs `k < l` of strips, cut out by one linear equation and one congruence
modulo `1 - t` for every strip.  It is the form in which the group `Braid.Leray.sheetKernel n` of
combinations of sheets of the Lawrence–Krammer cover is compared with Bigelow's lattice.

## Main definitions

* `Braid.Leray.monomial a m`: the monomial `q ^ a * t ^ m` of `Λ`.
* `Braid.Leray.StripPair n`: the pairs `k < l` of strips.
* `Braid.Leray.stripRelF k x`, `Braid.Leray.stripRelG k x`: the two linear forms of the strip `k`.
* `Braid.Leray.stripLattice n`: the submodule of the families `x` with `stripRelF k x = 0` and
  `stripRelG k x ∈ (1 - t) Λ` for every strip `k`.
-/

namespace Braid

namespace Leray

/-- The monomial `q ^ a * t ^ m` of the group ring `ℤ[q^{±1}, t^{±1}]` of `ℤ × ℤ`, where `q` is
the group element `(1, 0)` and `t` is the group element `(0, 1)`. -/
noncomputable def monomial (a m : ℤ) : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) :=
  MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (a, m))

/-- The pairs `k < l` of vertical strips of the plane with `n` real punctures. -/
abbrev StripPair (n : ℕ) : Type :=
  {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2}

/-- The extension by zero of a family indexed by the pairs `k < l` of strips to all pairs of
strips. -/
noncomputable def StripPair.extend {n : ℕ}
    (x : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (k l : Fin (n + 1)) :
    MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) :=
  if h : k < l then x ⟨(k, l), h⟩ else 0

/-- The linear form `F_k` of the strip `k` on the families `x` indexed by the pairs of strips:
`∑_{l > k} (1 + t q^{l - k}) x_{kl} - ∑_{j < k} (1 + t q^{k - j}) x_{jk}`. -/
noncomputable def stripRelF {n : ℕ} (k : Fin (n + 1))
    (x : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) :
    MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) :=
  ∑ l : Fin (n + 1), ((1 + monomial ((l : ℤ) - k) 1) * StripPair.extend x k l -
    (1 + monomial ((k : ℤ) - l) 1) * StripPair.extend x l k)

/-- The linear form `G_k` of the strip `k` on the families `x` indexed by the pairs of strips:
`∑_{l > k} q^{-k} x_{kl} - ∑_{j < k} q^{-j} x_{jk}`. -/
noncomputable def stripRelG {n : ℕ} (k : Fin (n + 1))
    (x : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) :
    MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) :=
  ∑ l : Fin (n + 1), (monomial (-(k : ℤ)) 0 * StripPair.extend x k l -
    monomial (-(l : ℤ)) 0 * StripPair.extend x l k)

/-- The extension by zero of the sum of two families is the sum of their extensions. -/
theorem StripPair.extend_add {n : ℕ}
    (x y : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (k l : Fin (n + 1)) :
    StripPair.extend (x + y) k l = StripPair.extend x k l + StripPair.extend y k l := by
  unfold StripPair.extend
  split_ifs
  · rfl
  · rw [add_zero]

/-- The extension by zero of the multiple `c • x` of a family is `c` times the extension of `x`. -/
theorem StripPair.extend_smul {n : ℕ} (c : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
    (x : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (k l : Fin (n + 1)) :
    StripPair.extend (c • x) k l = c * StripPair.extend x k l := by
  unfold StripPair.extend
  split_ifs
  · rfl
  · rw [mul_zero]

/-- The form `stripRelF k` is additive. -/
theorem stripRelF_add {n : ℕ} (k : Fin (n + 1))
    (x y : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) :
    stripRelF k (x + y) = stripRelF k x + stripRelF k y := by
  unfold stripRelF
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [StripPair.extend_add, StripPair.extend_add]
  ring

/-- The form `stripRelF k` is homogeneous: `stripRelF k (c • x) = c * stripRelF k x`. -/
theorem stripRelF_smul {n : ℕ} (k : Fin (n + 1)) (c : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
    (x : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) :
    stripRelF k (c • x) = c * stripRelF k x := by
  unfold stripRelF
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [StripPair.extend_smul, StripPair.extend_smul]
  ring

/-- The form `stripRelG k` is additive. -/
theorem stripRelG_add {n : ℕ} (k : Fin (n + 1))
    (x y : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) :
    stripRelG k (x + y) = stripRelG k x + stripRelG k y := by
  unfold stripRelG
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [StripPair.extend_add, StripPair.extend_add]
  ring

/-- The form `stripRelG k` is homogeneous: `stripRelG k (c • x) = c * stripRelG k x`. -/
theorem stripRelG_smul {n : ℕ} (k : Fin (n + 1)) (c : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
    (x : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) :
    stripRelG k (c • x) = c * stripRelG k x := by
  unfold stripRelG
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [StripPair.extend_smul, StripPair.extend_smul]
  ring

/-- The lattice of the pairs of strips: the `Λ`-submodule of the families `x` indexed by the
pairs `k < l` of strips such that, for every strip `k`, the form `F_k` vanishes at `x` and the
form `G_k` takes at `x` a value divisible by `1 - t`. -/
noncomputable def stripLattice (n : ℕ) :
    Submodule (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
      (StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) where
  carrier := {x | ∀ k : Fin (n + 1), stripRelF k x = 0 ∧
    stripRelG k x ∈ Ideal.span {1 - monomial 0 1}}
  zero_mem' k := by
    have h0 : ∀ k l : Fin (n + 1), StripPair.extend
        (0 : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) k l = 0 := fun k l => by
      unfold StripPair.extend
      split_ifs <;> rfl
    constructor
    · unfold stripRelF
      simp only [h0, mul_zero, sub_zero, Finset.sum_const_zero]
    · unfold stripRelG
      simp only [h0, mul_zero, sub_zero, Finset.sum_const_zero]
      exact Ideal.zero_mem _
  add_mem' {x y} hx hy k := by
    constructor
    · rw [stripRelF_add, (hx k).1, (hy k).1, add_zero]
    · rw [stripRelG_add]
      exact Ideal.add_mem _ (hx k).2 (hy k).2
  smul_mem' c x hx k := by
    constructor
    · rw [stripRelF_smul, (hx k).1, mul_zero]
    · rw [stripRelG_smul]
      exact Ideal.mul_mem_left _ c (hx k).2

/-- A family `x` lies in `stripLattice n` exactly when, for every strip `k`, `stripRelF k x`
vanishes and `stripRelG k x` lies in the ideal generated by `1 - t`. -/
theorem mem_stripLattice {n : ℕ} {x : StripPair n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))} :
    x ∈ stripLattice n ↔ ∀ k : Fin (n + 1), stripRelF k x = 0 ∧
      stripRelG k x ∈ Ideal.span {1 - monomial 0 1} :=
  Iff.rfl

end Leray

end Braid
