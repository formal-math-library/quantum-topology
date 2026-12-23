import Canon.Lemmas.DerivedGeometry.SmoothDescent.CechDescent
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothCover
import Canon.Lemmas.InfinityCat.DescendsSmallModel
import Canon.Lemmas.InfinityCat.DiscreteSpacesEquivalence

/-!
# Descent along the levels of an atlas in dg points

Let `z` be a point of a prestack whose dg point `G z` is a smooth atlas, for a quasi-inverse `G`
of the projection from dg points.  Sheaves descend to the dg points covered by the atlas; these
correspond under `G` to the points under `z`.  So they descend along every diagram along which
sections descend from the points under `z`, such as the levels of `z`, composed with `G`.

## Main results

* `DerivedGeometry.Prestack.mem_coveredPoints_iff`: the dg points covered by one point.
* `DerivedGeometry.Prestack.descends_levels_of_isSmoothAtlas`: descent along the levels.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends baseAt)
open InfinityCat.MappingFamily (toBase)
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (Y : Prestack k)

/-- The dg points covered by one point are those over the points it maps to. -/
theorem mem_coveredPoints_iff (y : Y.points _⦋0⦌) (x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    x ∈ imageVertices (toBase (sliceUnion.proj fun _ : PUnit.{u + 2} => y) (dgPoints.point Y)) ↔
      Nonempty (Edge y ((dgPoints.point Y).app (op ⦋0⦌) x)) := by
  refine Iff.trans ⟨fun ⟨a, ha⟩ => ?_, fun ⟨p, hp⟩ => ?_⟩ (mem_imageVertices_forget_iff y _)
  · exact ⟨a.1.1.2, (a.2 : _).trans (congrArg ((dgPoints.point Y).app (op ⦋0⦌)) ha)⟩
  · exact ⟨⟨(⟨PUnit.unit, p⟩, x), hp⟩, rfl⟩

variable [Algebra ℚ k]

/-- **Sheaves descend along the levels of an atlas.**  If the dg point of `z` is a smooth atlas
then sheaves descend along `G` on every diagram along which sections descend from the points
under `z`. -/
theorem descends_levels_of_isSmoothAtlas (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hflat : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      CommDGAlgCat.IsFaithfullyFlatMap φ →
      ∀ (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k),
        IsAugmentedCechConerve (algebraEdge φ) X →
        X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R →
          InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
            (X ▷ NFin.{u + 1}) (nerveMap levelInclusion)))
    [Quasicategory Y.points] {z : Y.points _⦋0⦌} {C : SSet.{u + 1}} (L : C ⟶ Y.points)
    (hL : ∀ {X S : SSet.{u + 1}} [Quasicategory S] {q : X ⟶ S}, IsCoCartesianFibration q →
      ∀ v : Y.points ⟶ S, Descends q v (InfinityCat.fullSubcomplex Y.points (imageVertices
        (altSlice.forget (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ Y.points)))).ι → Descends q v L)
    {G : Y.points ⟶ (dgPoints Y : SSet.{u + 1})}
    (hG₀ : AreNaturallyEquivalent (G ≫ dgPoints.point Y) (𝟙 _))
    (hG₁ : AreNaturallyEquivalent (dgPoints.point Y ≫ G) (𝟙 _))
    (hz : IsSmoothAtlas Y fun _ : PUnit.{u + 2} =>
      (dgPoints.point Y).app (op ⦋0⦌) (G.app _ z)) :
    Descends (moduleFamilyProj k)
      (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) (L ≫ G) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := quasicategory_dgPoints Y
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  let y := (dgPoints.point Y).app (op ⦋0⦌) (G.app _ z)
  let W := imageVertices (toBase (sliceUnion.proj fun _ : PUnit.{u + 2} => y) (dgPoints.point Y))
  let g := baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)
  have hW : Descends (moduleFamilyProj k) g
      (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1}) W).ι :=
    descends_coveredPoints hflat Y W fun x R hR => ⟨_, exists_smooth_cover hT Y _ hz x hR⟩
  obtain ⟨ε, ε₀, ε₁, hε⟩ := hG₀
  obtain ⟨η, η₀, η₁, hη⟩ := hG₁.symm
  -- the invertible edge from `z` to the point of its dg point
  obtain ⟨I⟩ := ((isInvertibleEdge_iff_edge (MapEdge.component ε ε₀ ε₁ z)).2
    ((isInvertibleEdge_iff_edge (Edge.mk' _)).1 (hε z))).nonempty_invStruct
  have hF : ∀ x ∈ W, (dgPoints.point Y).app _ x ∈ imageVertices
      (altSlice.forget (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ Y.points)) := fun x hx => by
    obtain ⟨e⟩ := (mem_coveredPoints_iff Y y x).1 hx
    obtain ⟨e', -⟩ := TwoCells.exists_homMk_eq
      (homMk (V := (truncation 2).obj Y.points) I.inv.toTruncated ≫ homMk e.toTruncated)
    exact (mem_imageVertices_forget_iff z _).2 ⟨e'⟩
  have hG : ∀ x ∈ imageVertices (altSlice.forget (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ Y.points)),
      G.app _ x ∈ W := fun x hx => by
    obtain ⟨e⟩ := (mem_imageVertices_forget_iff z x).1 hx
    exact (mem_coveredPoints_iff Y y _).2 ⟨(e.map G).map (dgPoints.point Y)⟩
  obtain ⟨G', hG', heG'⟩ := exists_isEquivalence_restrict_fullSubcomplex_right η ε η₀ η₁ ε₀ ε₁
    hF hG (fun x _ => hη x) fun x _ => hε x
  have hGd : Descends (moduleFamilyProj k) g G := MarkedPair.descends_of_isEquivalence hq g
    ⟨inferInstance, inferInstance, dgPoints.point Y, AreNaturallyEquivalent.symm ⟨ε, ε₀, ε₁, hε⟩,
      AreNaturallyEquivalent.symm ⟨η, η₀, η₁, hη⟩⟩
  have hP := hW.comp (MarkedPair.descends_of_isEquivalence hq _ heG')
  rw [hG'] at hP
  exact hGd.comp (hL hq (G ≫ g) (hGd.of_comp_left hP))

end DerivedGeometry.Prestack
