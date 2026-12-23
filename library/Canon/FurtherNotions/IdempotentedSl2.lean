/-
Lusztig's canonical basis of idempotented quantum `sl₂`.
-/
import Canon.QuantumGroup.CartanSlTwo
import Canon.QuantumGroup.IdempotentedBar
import Canon.QuantumGroup.IdempotentedForm
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.LaurentSeries

/-!
# Lusztig's canonical basis of `U̇(sl₂)`

Take the Cartan datum of `sl₂` with weights `ℤ`, simple root `2` and simple coroot the identity.
Its idempotented quantum group `U̇` is the direct sum of the weight spaces `1_m U̇ 1_n`. Lusztig's
canonical basis `Ḃ` of `U̇` consists of the elements of the integral form that are fixed by the
bar involution, have square length in `1 + q ℤ[[q]]`, and have a leading term `E^(a) F^(b) 1_n`.

## Main definitions

* `ComparisonTheorems.Sl2Dot.canonicalBasis`: Lusztig's canonical basis `Ḃ` of `U̇`.
-/

namespace ComparisonTheorems.Sl2Dot

open QuantumGroup
open scoped DirectSum

/-- The element `E^(a) F^(b) 1_n` of the idempotented quantum group `U̇` of `sl₂`. -/
noncomputable def divEF (a b : ℕ) (n : ℤ) :
    ⨁ p : ℤ × ℤ,
      Udot.Hom CartanDatum.slTwo (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) p.1 p.2 :=
  DirectSum.of _ (n, n + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [(1, 0, a), (-1, 0, b)])
    (AUdot.divWord _ _ _ [(1, 0, a), (-1, 0, b)] n _ rfl).1

open Classical RatFunc in
/-- Lusztig's canonical basis `Ḃ` of the idempotented quantum group `U̇` of `sl₂`, for the weight
lattice `ℤ`, the simple root `2` and the identity as simple coroot. It is the set of the elements
`β` of the weight spaces `1_m (AU̇) 1_n` of the integral form such that

* `β` is fixed by the bar involution;
* `(β, β) ∈ 1 + q ℤ[[q]]` for Lusztig's bilinear form of `U̇`, the value being expanded as a
  Laurent series in `q`;
* for some `a` and `b`, the difference `β - E^(a) F^(b) 1_n` is a `ℚ(q)`-linear combination of the
  elements `E^(a') F^(b') 1_n` with `a' < a` and `b' < b`.

The elements of the weight spaces are regarded as elements of their direct sum `U̇`.

See more: Lusztig (1993), Introduction to Quantum Groups, 25.2.1 and Theorem 26.3.1
Convention: Lusztig's characterisation is the definition: by 26.3.1 the first two properties determine `β` up to sign, and the leading term of 25.2.1 fixes the sign; `q` is his `v⁻¹`, so values of the form are expanded in powers of `q`. -/
def canonicalBasis : Set (⨁ p : ℤ × ℤ,
    Udot.Hom CartanDatum.slTwo (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) p.1 p.2) :=
  {x | ∃ (n m : ℤ)
      (β : AUdot.Hom CartanDatum.slTwo (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n m),
    x = DirectSum.of _ (n, m) β.1 ∧
    Udot.bar _ _ _ n m β.1 = β.1 ∧
    (∃ p : PowerSeries ℤ,
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (Udot.form _ _ _ n m β.1 β.1) =
        1 + HahnSeries.ofPowerSeries ℤ ℚ
          (PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) p)) ∧
    ∃ a b : ℕ, x - divEF a b n ∈
      Submodule.span (RatFunc ℚ) {z | ∃ a' b' : ℕ, a' < a ∧ b' < b ∧ z = divEF a' b' n}}

end ComparisonTheorems.Sl2Dot
