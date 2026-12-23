/-
Semistable principal bundles on curves.
-/
import Canon.ClassicalLanglands.Bun
import Canon.ClassicalLanglands.BunSemistable.ExtensionMap
import Canon.ClassicalLanglands.Curve
import Canon.ClassicalLanglands.Picard.Degree
import Canon.ClassicalLanglands.TorsorBundle
import Canon.ClassicalLanglands.VectorBundle
import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# Semistable principal bundles

A principal bundle `P` under a reductive group `G` on a smooth projective curve is semistable when
no reduction of `P` to a parabolic subgroup of `G` has an adjoint bundle of positive degree. A
family is semistable when its members over algebraically closed fields are.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.IsSemistable f P`.
* `ClassicalLanglands.Bun.IsSemistable a`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y : Over (Spec (CommRingCat.of k))}

/-- The torsor `P` on the smooth projective curve `Y` over the field `K` is **semistable**: its
group `G` is reductive, and every reduction of `P` to a parabolic subgroup `Q` of `G`, given by a
`Q`-torsor `R` on `Y` and an equivariant map `q : R ⟶ P` over `Y`, has an adjoint bundle of degree
`deg (ad R) = deg (det (ad R)) ≤ 0`.

Original citation: Ramanathan, Stable principal bundles on a compact Riemann surface.
See more: standard notion (Heinloth, Semistable reduction for G-bundles on curves, arXiv:math/0602506, Section
2, Definition 1 (after Ramanathan, 1975; Behrend, 1995); Atiyah–Bott, §10)
Convention: all parabolic subgroups are tested, not maximal ones alone; as `ad P` has degree zero, `-deg (ad R)` is the degree of the tangent bundle along the fibres of `P/Q`; no bundle of a group that is not reductive is semistable. -/
def IsSemistable [CharZero k] {K : Type u} [Field K] (f : Y.left ⟶ Spec (CommRingCat.of K))
    [IsSmoothProjectiveCurve f]
    (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y) : Prop :=
  HopfAlgebra.IsReductive k H ∧
    ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H'] (π : H →ₐc[k] H')
      (R : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y)
      (q : R.tot ⟶ P.tot), HopfAlgebra.IsParabolic π → q ≫ P.proj = R.proj →
        R.act ≫ q = lift (fst R.tot _ ≫ q)
          (snd R.tot _ ≫ algHomEquivSpec (π : H →ₐ[k] H')) ≫ P.act →
        ∀ d, (Scheme.Modules.det R.adjointBundle
          (Module.finrank k (HopfAlgebra.PointDerivation k H'))).HasLineDegree f d → d ≤ 0

end AlgebraicGeometry.SchemeTorsor

namespace ClassicalLanglands.Bun

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))}

/-- A family of bundles under a group `G` over a field `k` of characteristic zero is **semistable**
if its members over algebraically closed fields are: for each point `s` of the base in such a field
`K`, the bundle under `G_K` on the curve `C_K` that is the inverse image of the family.

Original citation: Ramanathan, Stable principal bundles on a compact Riemann surface.
See more: standard notion (Heinloth, Semistable reduction for G-bundles on curves, arXiv:math/0602506 (after
Ramanathan, 1975))
Convention: nothing is required over points where `C` does not become a smooth projective curve. -/
def IsSemistable [CharZero k]
    (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] [Algebra k K]
    (s : (Spec (.of K)).asOver (Spec (.of k)) ⟶ a.base)
    [IsSmoothProjectiveCurve ((Over.pullback (Spec (.of K) ↘ Spec (.of k))).obj C).hom]
    (P : SchemeTorsor ((Spec (CommRingCat.of (K ⊗[k] H))).asOver (Spec (CommRingCat.of K)))
      ((Over.pullback (Spec (.of K) ↘ Spec (.of k))).obj C)),
    P.IsInverseImage a.torsor (C ◁ s).left →
      P.IsSemistable ((Over.pullback (Spec (.of K) ↘ Spec (.of k))).obj C).hom

end ClassicalLanglands.Bun

end
