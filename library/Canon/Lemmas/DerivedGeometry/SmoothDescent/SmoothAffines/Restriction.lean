import Canon.DerivedGeometry.ArtinStack
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasPointsFibration
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasTuples
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CopowerDescent
import Canon.Lemmas.DerivedGeometry.SmoothDescent.EquivalentPointsDescent
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothAffines.Local

/-!
# Restriction to the affines smooth over a stack

For a family of smooth points of a prestack, if sections descend to the dg points that lift to
the family, and do so in the slice under every smooth dg point, then restriction of sheaves to
the affines smooth over the prestack is an equivalence.

## Main results

* `DerivedGeometry.Prestack.descends_smoothPointSet`
* `DerivedGeometry.Prestack.isEquivalence_diagramRestriction_smoothAffines`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends baseAt)
open InfinityCat.MappingFamily (family toBase)

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  {Y : Prestack k} {ι : Type (u + 1)} {v : ι → Y.points _⦋0⦌} (hv : ∀ i, IsSmoothPoint Y (v i))
  (hW : Descends (moduleFamilyProj k)
    (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
    (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
      (imageVertices (toBase (sliceUnion.proj v) (dgPoints.point Y)))).ι)
  (hlocal : ∀ z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
    IsSmoothPoint Y ((dgPoints.point Y).app _ z) →
    Descends (moduleFamilyProj k)
      (altSlice.forget (SSet.const z : Δ[0] ⟶ (dgPoints Y : SSet.{u + 1})) ≫
        baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
      (InfinityCat.fullSubcomplex _ (imageVertices
        (toBase (toBase (sliceUnion.proj v) (dgPoints.point Y))
          (altSlice.forget (SSet.const z : Δ[0] ⟶ (dgPoints Y : SSet.{u + 1})))))).ι)

include hT hv hW hlocal

/-- **Sections descend to the smooth dg points.** -/
theorem descends_smoothPointSet :
    Descends (moduleFamilyProj k)
      (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
      (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
        {z | IsSmoothPoint Y ((dgPoints.point Y).app _ z)}).ι := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := quasicategory_dgPoints Y
  have := animatedAlgebras.quasicategory k
  have := (Y.2 : SSet.leftFibrations Y.proj).innerFibration
  have : Quasicategory Y.points := SSet.quasicategory_of_innerFibration Y.proj
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  choose x hx hxP using fun j => (exists_atlasTuple_dgPoints hT hv smallSimplices.{u + 1} j).2
  let η₀ : (Functor.const (AsSmall.{u + 1} SimplexCategory)).obj (AsSmall.up.obj ⦋0⦌) ⟶
      smallSimplices.{u + 1} ⋙ shiftSimplex ⋙ AsSmall.up :=
    { app := fun i => AsSmall.up.map (shiftSimplexZero.app (smallSimplices.obj i))
      naturality := fun i j α =>
        (Category.id_comp _).trans ((congrArg AsSmall.up.map
          ((shiftSimplexZero.naturality (smallSimplices.map α)).symm.trans
            (Category.id_comp _))).symm.trans (AsSmall.up.map_comp _ _)) }
  exact descends_fullSubcomplex_of_forall_slice (e := smallSimplices.{u + 1})
    (D := smallSimplices ⋙ shiftSimplex ⋙ AsSmall.up)
    (η := Functor.whiskerRight (Functor.whiskerLeft smallSimplices shiftSimplexSucc) AsSmall.up)
    (η₀ := η₀) (τ := 𝟙 _) (c := familyLabel (atlasLabel v) (sliceUnion.proj v) (dgPoints.point Y))
    (fun _ _ => rfl) hq _ (leftFibrations_toBase (leftFibrations_atlasPoints v) _) rfl
    (fun i => Category.comp_id _) (fun i a => rfl) _ x hx hxP hW hlocal fun z hz j =>
      exists_atlasTuple_slice hT hv smallSimplices.{u + 1} hz j

/-- **Restriction to the affines smooth over a prestack with a smooth atlas is an equivalence**,
given descent to the points of the atlas. -/
theorem isEquivalence_diagramRestriction_smoothAffines :
    InfinityCat.IsEquivalence (diagramRestriction Y (smoothAffines Y).ι) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := animatedAlgebras.quasicategory k
  have := (Y.2 : SSet.leftFibrations Y.proj).innerFibration
  have : Quasicategory Y.points := SSet.quasicategory_of_innerFibration Y.proj
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  obtain ⟨G, hG₀, hG⟩ := exists_equivalentPoints_lift_fullSubcomplex
    {y : Y.points _⦋0⦌ | IsSmoothPoint Y y} fun e he h => h.of_isInvertibleEdge e he
  refine (isEquivalence_diagramRestriction_iff_of_lift Y _ G hG₀ hG).2
    ((descends_diagramPointsMap_iff Y _ hq.1 _).2 ?_)
  refine (MarkedPair.descends_toBase_ι_iff hq.1 _ (smoothAffines Y).unop _).2 ?_
  have hpre : (smoothAffines Y).unop.preimage (dgPoints.point Y) =
      InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
        {z | IsSmoothPoint Y ((dgPoints.point Y).app _ z)} :=
    Subfunctor.ext (funext fun n => Set.ext fun z => forall_congr' fun w => by
      rw [← NatTrans.naturality_apply]
      rfl)
  rw [hpre]
  exact descends_smoothPointSet hT hv hW hlocal

end DerivedGeometry.Prestack
