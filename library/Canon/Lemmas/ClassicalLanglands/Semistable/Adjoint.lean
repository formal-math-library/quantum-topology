/-
Principal bundles on curves whose adjoint bundle has no subbundle of positive degree.
-/
import Canon.AlgebraicGeometry.Modules.TensorTwist
import Canon.ClassicalLanglands.Bun
import Canon.ClassicalLanglands.Curve
import Canon.ClassicalLanglands.Picard.Degree
import Canon.ClassicalLanglands.TorsorBundle
import Canon.ClassicalLanglands.VectorBundle
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# Semistability of the adjoint bundle

The adjoint bundle of a principal bundle under a reductive group on a smooth projective curve has
degree zero. It is semistable when none of its subbundles has positive degree. A family of bundles
has semistable adjoint bundles when its members over algebraically closed fields do.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.HasSemistableAdjoint f P`.
* `ClassicalLanglands.Bun.HasSemistableAdjoint a`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Y : Over (Spec (CommRingCat.of k))}

/-- The group of the torsor `P` on the smooth projective curve `Y` over the field `K` is reductive,
and every locally free submodule `F` of rank `r` of the adjoint bundle of `P` has
`deg F = deg (det F) ≤ 0`. -/
def HasSemistableAdjoint [CharZero k] {K : Type u} [Field K]
    (f : Y.left ⟶ Spec (CommRingCat.of K)) [IsSmoothProjectiveCurve f]
    (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y) : Prop :=
  HopfAlgebra.IsReductive k H ∧
    ∀ (F : Y.left.Modules) (i : F ⟶ P.adjointBundle) (r : ℕ), Mono i →
      Scheme.Modules.IsLocallyFreeOfRank r F →
        ∀ d, (Scheme.Modules.det F r).HasLineDegree f d → d ≤ 0

end AlgebraicGeometry.SchemeTorsor

namespace ClassicalLanglands.Bun

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : Over (Spec (CommRingCat.of k))}

/-- The restriction of a family of bundles to the curve over each point of the base in an
algebraically closed field has a semistable adjoint bundle. -/
def HasSemistableAdjoint [CharZero k]
    (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
    (s : Over.mk b ⟶ a.base) [IsSmoothProjectiveCurve (snd C (Over.mk b)).left],
    (a.torsor.pullback (C ◁ s)).HasSemistableAdjoint (snd C (Over.mk b)).left

end ClassicalLanglands.Bun
