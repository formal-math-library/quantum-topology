/-
The reflection of a root as the adjoint action of a product of three exponentials.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.AdjointExponential

/-!
# Root reflections in the group of points

For an `sl₂`-triple `(e, h, f)` in the Lie algebra of `G = Spec H` with `e, f` locally nilpotent,
the point `exp e · exp (-f) · exp e` acts on a vector `x` with `⁅x, e⁆ = a e` and `⁅x, f⁆ = -a f`
as the reflection `x ↦ x - a h`.

## Main results

* `HopfAlgebra.adjoint_reflectionPoint`: the formula.
-/

noncomputable section

open Coalgebra WithConv

namespace HopfAlgebra

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {H : Type*} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- The point `exp e · exp (-f) · exp e`. -/
def reflectionPoint (e f : PointDerivation k H)
    (he : ∀ a, ∃ n, (invariantDerivation k H e)^[n] a = 0)
    (hf : ∀ a, ∃ n, (invariantDerivation k H f)^[n] a = 0) : H →ₐ[k] k :=
  (toConv (expPoint e he 1) * (toConv (expPoint f hf (-1)) * toConv (expPoint e he 1))).ofConv

variable {e f h : PointDerivation k H} (he : ∀ a, ∃ n, (invariantDerivation k H e)^[n] a = 0)
  (hf : ∀ a, ∃ n, (invariantDerivation k H f)^[n] a = 0)

/-- The adjoint action of an exponential on a vector whose second bracket with it vanishes. -/
theorem adjoint_expPoint_of_lie_lie_eq_zero {ξ x : PointDerivation k H}
    (hξ : ∀ a, ∃ n, (invariantDerivation k H ξ)^[n] a = 0) (s : k) (hx : ⁅ξ, ⁅ξ, x⁆⁆ = 0) :
    PointDerivation.adjoint (expPoint ξ hξ s) x = x + s • ⁅ξ, x⁆ := by
  rw [PointDerivation.adjoint_expPoint ξ x hξ s (N := 2) (by simpa using hx)]
  simp [Finset.sum_range_succ]

/-- The adjoint action of an exponential on a vector whose third bracket with it vanishes. -/
theorem adjoint_expPoint_of_lie_lie_lie_eq_zero {ξ x : PointDerivation k H}
    (hξ : ∀ a, ∃ n, (invariantDerivation k H ξ)^[n] a = 0) (s : k)
    (hx : ⁅ξ, ⁅ξ, ⁅ξ, x⁆⁆⁆ = 0) :
    PointDerivation.adjoint (expPoint ξ hξ s) x =
      x + s • ⁅ξ, x⁆ + ((2 : k)⁻¹ * s ^ 2) • ⁅ξ, ⁅ξ, x⁆⁆ := by
  rw [PointDerivation.adjoint_expPoint ξ x hξ s (N := 3) (by simpa using hx)]
  simp [Finset.sum_range_succ, Function.iterate_succ_apply']

/-- **The reflection of an `sl₂`-triple.** -/
theorem adjoint_reflectionPoint (hef : ⁅e, f⁆ = h) (hhe : ⁅h, e⁆ = (2 : k) • e)
    (hhf : ⁅h, f⁆ = -((2 : k) • f)) {x : PointDerivation k H} {a : k} (hxe : ⁅x, e⁆ = a • e)
    (hxf : ⁅x, f⁆ = -(a • f)) :
    PointDerivation.adjoint (reflectionPoint e f he hf) x = x - a • h := by
  have h1 : ⁅e, x⁆ = -(a • e) := by rw [← lie_skew, hxe]
  have h2 : ⁅f, x⁆ = a • f := by rw [← lie_skew, hxf, neg_neg]
  have h3 : ⁅f, e⁆ = -h := by rw [← lie_skew, hef]
  have h4 : ⁅f, h⁆ = (2 : k) • f := by rw [← lie_skew, hhf, neg_neg]
  have h5 : ⁅e, h⁆ = -((2 : k) • e) := by rw [← lie_skew, hhe]
  rw [reflectionPoint, ← PointDerivation.adjoint_adjoint, ← PointDerivation.adjoint_adjoint,
    adjoint_expPoint_of_lie_lie_eq_zero he 1 (x := x) (by simp [h1]), one_smul, h1, map_add,
    map_neg, map_smul,
    adjoint_expPoint_of_lie_lie_eq_zero hf (-1) (x := x) (by simp [h2]), h2,
    adjoint_expPoint_of_lie_lie_lie_eq_zero hf (-1) (x := e) (by simp [h3, h4]), h3, lie_neg, h4]
  simp only [map_add, map_neg, map_smul]
  rw [adjoint_expPoint_of_lie_lie_eq_zero he 1 (x := x) (by simp [h1]),
    adjoint_expPoint_of_lie_lie_eq_zero he 1 (x := e) (by simp),
    adjoint_expPoint_of_lie_lie_eq_zero he 1 (x := h) (by simp [h5]),
    adjoint_expPoint_of_lie_lie_lie_eq_zero he 1 (x := f) (by simp [hef, h5]), lie_self, h1, h5,
    hef, h5]
  module

end HopfAlgebra
