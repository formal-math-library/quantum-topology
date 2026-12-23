import Canon.DerivedGeometry.HomotopyAlgebra
import Canon.DerivedGeometry.UnderlyingScheme
import Canon.DerivedGeometry.ZariskiOpen
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.DerivedGeometry.ToDeRham
import Canon.Lemmas.InfinityCat.HoEquivalence

/-!
# Edges between points over discrete algebras

The embedding of commutative algebras in animated algebras is full on homotopy categories, and the
points of a prestack form a left fibration.  So an edge of points whose two ends lie over discrete
algebras is, up to a homotopy, an edge of the points over discrete algebras.

## Main results

* `DerivedGeometry.exists_edge_ofAlgebraFunctor_homMk_eq`
* `DerivedGeometry.Prestack.exists_classicalEdge`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

open Truncated in
/-- Every edge between discrete animated algebras is homotopic to one of algebras. -/
theorem exists_edge_ofAlgebraFunctor_homMk_eq
    {A B : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌}
    (γ : SSet.Edge ((animatedAlgebras.ofAlgebraFunctor k).app _ A)
      ((animatedAlgebras.ofAlgebraFunctor k).app _ B)) :
    ∃ g : SSet.Edge A B, HomotopyCategory.homMk
      (g.map (animatedAlgebras.ofAlgebraFunctor k)).toTruncated =
        HomotopyCategory.homMk γ.toTruncated := by
  obtain ⟨adj⟩ := nonempty_adjunction_piZero k
  obtain ⟨Φ, ⟨e⟩, hΦ⟩ := exists_functor_ofAlgebraFunctor_piZero k
  have hnat : AreNaturallyEquivalent
      (animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.piZero k)
      (𝟙 (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) := by
    rw [hΦ]
    exact CoherentNerve.areNaturallyEquivalent_nerveMap e
  obtain ⟨η⟩ := hnat.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_id] at η
  have := adj.homotopyCategoryAdjunction.isIso_counit_of_iso η
  have hG := adj.homotopyCategoryAdjunction.fullyFaithfulROfIsIsoCounit
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
    (hG.preimage (X := HomotopyCategory.mk A) (Y := HomotopyCategory.mk B)
      (HomotopyCategory.homMk γ.toTruncated))
  exact ⟨g, (congrArg (HoCat.functor (ofAlgebraQCat k)).map hg).trans (hG.map_preimage _)⟩

/-- The map of algebras of the long edge of a triangle is the composite. -/
theorem pointMap_eq_comp_of_compStruct {B X : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
    (p : X ⟶ B) {x y z : X _⦋0⦌} {a : SSet.Edge x y} {b : SSet.Edge y z} {c : SSet.Edge x z}
    (s : SSet.Edge.CompStruct a b c) : pointMap π p c = pointMap π p a ≫ pointMap π p b :=
  (nerve.homEquiv_comp (s.map (p ≫ π))).symm

namespace Prestack

variable (Z : Prestack k)

/-- The point under a point over a discrete algebra. -/
abbrev classicalPointVertex (v : (classicalPoints Z.obj).left _⦋0⦌) : Z.points _⦋0⦌ :=
  (classicalPointsInclusion Z.obj).left.app _ v

/-- The points over discrete algebras form a quasicategory. -/
theorem quasicategory_classicalPoints : Quasicategory (classicalPoints Z.obj).left := by
  have h : leftFibrations (classicalPointsAlgebra Z.obj) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (isPullback_fibreProduct Z.proj (animatedAlgebras.ofAlgebraFunctor k)) Z.property
  have := h.innerFibration
  exact quasicategory_of_innerFibration (classicalPointsAlgebra Z.obj)

open Truncated in
/-- An edge of points between points over discrete algebras is homotopic, with the same map on
`π₀`, to an edge of points over discrete algebras. -/
theorem exists_classicalEdge {v w : (classicalPoints Z.obj).left _⦋0⦌}
    (c : SSet.Edge (Z.classicalPointVertex v) (Z.classicalPointVertex w)) :
    ∃ a : SSet.Edge v w, pointMap (animatedAlgebras.piZero k) Z.proj
      (a.map (classicalPointsInclusion Z.obj).left) =
        pointMap (animatedAlgebras.piZero k) Z.proj c := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨⟨x, A⟩, hv⟩ := v
  obtain ⟨⟨y, B⟩, hw⟩ := w
  have hx : Z.proj.app _ x = (animatedAlgebras.ofAlgebraFunctor k).app _ A := hv
  have hy : Z.proj.app _ y = (animatedAlgebras.ofAlgebraFunctor k).app _ B := hw
  obtain ⟨g, hg⟩ := exists_edge_ofAlgebraFunctor_homMk_eq
    (SSet.Edge.mk (Z.proj.app _ c.edge) ((c.map Z.proj).src_eq.trans hx)
      ((c.map Z.proj).tgt_eq.trans hy))
  obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff (g.map (animatedAlgebras.ofAlgebraFunctor k))
    (SSet.Edge.id _) _).2 ((congrArg₂ (· ≫ ·) hg (HomotopyCategory.homMk_id _)).trans
      (Category.comp_id _))
  obtain ⟨z, l, hz, hl⟩ := Z.property.exists_edge_lift x
    (SSet.Edge.mk ((g.map (animatedAlgebras.ofAlgebraFunctor k)).edge)
      ((g.map (animatedAlgebras.ofAlgebraFunctor k)).src_eq.trans hx.symm) rfl)
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := Z.property.exists_triangle l.edge c.edge τ.simplex
    (l.src_eq.trans c.src_eq.symm) (τ.d₂.trans hl.symm) τ.d₁
  have hl₂ : Z.obj.hom.app _ l.edge =
      (animatedAlgebras.ofAlgebraFunctor k).app _ g.edge := hl
  let W : SSet.{u + 1} := (classicalPoints Z.obj).left
  let v'' : W _⦋0⦌ := ⟨(z, B), by
    exact hz.trans ((g.map (animatedAlgebras.ofAlgebraFunctor k)).tgt_eq)⟩
  let a₁ : SSet.Edge (X := W) ⟨(x, A), hv⟩ v'' :=
    SSet.Edge.mk ⟨(l.edge, g.edge), hl₂⟩ (Subtype.ext (Prod.ext l.src_eq g.src_eq))
      (Subtype.ext (Prod.ext l.tgt_eq g.tgt_eq))
  have hσ₀ : Z.obj.hom.app _ (Z.points.δ 0 σ) =
      (animatedAlgebras.ofAlgebraFunctor k).app _ ((SSet.Edge.id B).edge) := by
    rw [δ_naturality_apply, hσ, τ.d₀, SSet.Edge.id_edge, SSet.Edge.id_edge, σ_naturality_apply]
  let a₂ : SSet.Edge (X := W) v'' ⟨(y, B), hw⟩ :=
    SSet.Edge.mk ⟨(Z.points.δ 0 σ, (SSet.Edge.id B).edge), hσ₀⟩
      (Subtype.ext (Prod.ext ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm.trans
        ((congrArg (Z.points.δ 0) hσ₂).trans l.tgt_eq)) (SSet.Edge.id B).src_eq))
      (Subtype.ext (Prod.ext ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).symm.trans
        ((congrArg (Z.points.δ 0) hσ₁).trans c.tgt_eq)) (SSet.Edge.id B).tgt_eq))
  have hW : SSet.Quasicategory W := quasicategory_classicalPoints Z
  have := SSet.quasicategory₂_truncation (E := W)
  obtain ⟨⟨a, s⟩⟩ := Truncated.Quasicategory₂.fill21 a₁.toTruncated a₂.toTruncated
  refine ⟨SSet.Edge.ofTruncated a, ?_⟩
  exact (pointMap_eq_comp_of_compStruct _ _ ((SSet.Edge.CompStruct.ofTruncated s).map
      (classicalPointsInclusion Z.obj).left)).trans
    (pointMap_eq_comp_of_compStruct _ _ (SSet.Edge.CompStruct.mk σ hσ₂ rfl hσ₁ :
      SSet.Edge.CompStruct (X := Z.points) (a₁.map (classicalPointsInclusion Z.obj).left)
        (a₂.map (classicalPointsInclusion Z.obj).left) c)).symm

end Prestack

end DerivedGeometry

end
