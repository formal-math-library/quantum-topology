import Canon.Hecke.MarkovTrace
import Mathlib.Data.Complex.Basic

/-!
# The star structure on the complex Hecke algebras

`HeckeAlgebraB.IsStarStructure q s` says that the map `s` is the star operation of the complex
Hecke algebra on `n` strands with parameter `q`: a conjugate-linear involutive anti-automorphism
that fixes every idempotent generator.
-/

namespace HeckeAlgebraB

/-- `IsStarStructure q s` says that the map `s` from the complex Hecke algebra on `n` strands
with parameter `q` to itself is the star operation that fixes the idempotent generators: it is
additive, sends `c • a` to `conj c • s a`, reverses products, is an involution, and fixes each
idempotent `e_i = (q - g_i) / (1 + q)`.

Convention: a star operation is a conjugate-linear involutive anti-automorphism; the notion is a predicate on the map, and `e_i` is `HeckeAlgebraB.idem q i`; for `q = -1`, outside the source's range, the idempotents are `0` and the last condition is empty.

See more: andersen-ueno-rt-from-cft p.8 -/
def IsStarStructure (q : ℂ) {n : ℕ}
    (s : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n) : Prop :=
  (∀ a b : HeckeAlgebraB ℂ (q - 1) q n, s (a + b) = s a + s b) ∧
    (∀ (c : ℂ) (a : HeckeAlgebraB ℂ (q - 1) q n), s (c • a) = (starRingEnd ℂ) c • s a) ∧
    (∀ a b : HeckeAlgebraB ℂ (q - 1) q n, s (a * b) = s b * s a) ∧ Function.Involutive s ∧
    ∀ i : Fin (n - 1), s (idem q i) = idem q i

end HeckeAlgebraB
