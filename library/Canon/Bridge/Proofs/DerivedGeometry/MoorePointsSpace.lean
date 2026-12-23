import Canon.Bridge.Proofs.DerivedGeometry.SiftedPointsTotal
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.DerivedGeometry.DG.Comparison
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MoorePoints.Points

/-!
# The points of the cycles of a family of sifted shape

A family of points of a diagram in the cycles of `R ⊗ Ω(Δ^•)` maps the pairs of a simplex and a
map from a polynomial algebra `a` to the algebra of its first vertex to the space of points of
`R` at `a`. For a sifted shape this is a weak equivalence as soon as the map out of the algebra of
the diagram is a Moore equivalence.

## Main results

* `DerivedGeometry.pointsTotalToSpace`
* `DerivedGeometry.isWeakEquivalence_pointsTotalToSpace`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {K : SSet.{u}} {p : K ⟶ nerve (PolynomialAlgebraCat k)}
  {R : CommDGAlgCat.{u} k} (c : PointsFamily p (cycleAlgebra R)) (a : PolynomialAlgebraCat k)

/-- The points of the algebra of a diagram and its simplicial points agree. -/
def diagramAlgebraPointsIso :
    diagramAlgebraPoints p a ≅ algHomSet (diagramAlgebra p) a :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun θ => by
    refine ConcreteCategory.hom_ext _ _ fun φ => ?_
    exact diagramAlgebraPoints_map p a θ φ

/-- The simplicial points of the cycles are the space of points. -/
def pointsSpaceIso : algHomSet (cycleAlgebra R) a ≅ pointsSpace R a :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- A simplex and a map to the algebra of its first vertex give a point through the family. -/
def pointsTotalToSpace : diagramPointsTotal p a ⟶ pointsSpace R a :=
  diagramPointsTotalMap p a ≫ (diagramAlgebraPointsIso a).hom ≫
    algHomSetMap (diagramAlgebra.desc p c) a ≫ (pointsSpaceIso a).hom

theorem pointsTotalToSpace_app {d : SimplexCategoryᵒᵖ} (σ : K.obj d)
    (u : a ⟶ diagramSource p σ) :
    (pointsTotalToSpace c a).app d (⟨σ, u⟩ : Σ σ : K.obj d, (a ⟶ diagramSource p σ)) =
      (c.point σ).comp u :=
  (AlgHom.comp_assoc _ _ _).symm.trans
    (congrArg (AlgHom.comp · u) (jointDesc_comp_jointIncl (fun τ : K.obj d => c.point τ) σ))

/-- For a sifted shape the points of `R` are weakly equivalent to the pairs of a simplex and a
point of its algebra, when the map out of the algebra of the diagram is a Moore equivalence. -/
theorem isWeakEquivalence_pointsTotalToSpace (hK : IsSifted K)
    (hc : IsMooreEquivalence (algebraGroupMap (diagramAlgebra.desc p c))) :
    Canon.IsWeakEquivalence (pointsTotalToSpace c a) :=
  (isWeakEquivalence_diagramPointsTotalMap p hK a).comp
    ((Canon.IsWeakEquivalence.of_isIso _).comp
      (((HigherCat.Bridge.isWeakEquivalence_iff _).2
        (isWeakEquivalence_algHomSetMap hc a)).comp (Canon.IsWeakEquivalence.of_isIso _)))

end DerivedGeometry
