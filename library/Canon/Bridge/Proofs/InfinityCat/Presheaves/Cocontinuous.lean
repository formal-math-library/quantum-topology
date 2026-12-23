import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Universality
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Smallness

/-!
# Maps preserving small colimits are extended from a dense small part

Let `f : C ⟶ D` have small source, and let the simplices of `D` with prescribed vertices form
small sets.  Then the slices `C ×_D D_{/d}` are small, so where the tautological cocone at `d` is
a colimit cocone (`f` is dense at `d`), every map out of `D` that preserves small colimits is
pointwise left extended along `f` at `d`.

See more: Lurie, *Higher topos theory*, Lemma 5.1.5.5.

## Main results

* `InfinityCat.small_baseChange_slice`, `InfinityCat.small_collage_slice`
* `InfinityCat.hasColimitsAlong_of_hasColimitsOfShape`
* `InfinityCat.isExtendedAt_comp_of_preserves`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd)
open Canon.RelativeExtension (slice)
open SSet.mapCollage (IsSource inclBase proj)
open InfinityCat.KanExtensions (IsExtendedAt sliceCylinder HasColimitsAlong)

universe w u

noncomputable section

namespace InfinityCat

variable {C D E : SSet.{u}} (f : C ⟶ D)

/-- The slice of `C` over a vertex of `D` is small. -/
theorem small_baseChange_slice [∀ n, Small.{w} (C.obj n)] (hD : HasSmallSimplices.{w} D)
    (d : D _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    Small.{w} ((SSet.baseChange.complex f (SSet.overVertex.forget d) : SSet.{u}).obj n) := by
  let P : D _⦋0⦌ → Prop := fun v ↦ ∃ c, f.app _ c = v
  have : Small.{w} {v // P v} := small_of_surjective
    (f := fun c : C _⦋0⦌ ↦ (⟨_, c, rfl⟩ : {v // P v})) fun ⟨v, c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩
  have : Small.{w} ((slice P d : SSet.{u}).obj n) := hD.small_slice P d n
  refine small_of_injective (β := (slice P d : SSet.{u}).obj n × C.obj n)
    (f := fun z ↦ (⟨z.1.1, fun i ↦ ⟨C.map (SimplexCategory.const ⦋0⦌ n.unop i).op z.1.2, ?_⟩⟩,
      z.1.2)) fun z z' h ↦ ?_
  · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, z.2]
  · exact Subtype.ext (Prod.ext (congrArg (fun p ↦ p.1.1) h :) (congrArg (fun p ↦ p.2) h :))

/-- The slice of the collage over a vertex at time `1` on those at time `0` is small. -/
theorem small_collage_slice [∀ n, Small.{w} (C.obj n)] (hD : HasSmallSimplices.{w} D)
    (d : D _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    Small.{w} ((slice (IsSource f) ((inclBase f).app _ d) : SSet.{u}).obj n) := by
  have := small_baseChange_slice f hD d n
  exact small_map ((asIso (SSet.mapCollage.toSlice f d)).app n).toEquiv.symm

/-- A small simplicial set has few simplices with prescribed vertices. -/
theorem hasSmallSimplices_of_small {X : SSet.{u}} [∀ n, Small.{w} (X.obj n)] :
    HasSmallSimplices.{w} X := fun _ _ ↦ inferInstance

/-- Into a quasicategory with small colimits, all diagrams on a small source have colimits on the
slices. -/
theorem hasColimitsAlong_of_hasColimitsOfShape [∀ n, Small.{w} (C.obj n)]
    (hD : HasSmallSimplices.{w} D) [SSet.Quasicategory E]
    (hE : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → HasColimitsOfShape K E) (F : C ⟶ E) :
    HasColimitsAlong f F := fun d ↦ by
  obtain ⟨k, e, hk₀, hk⟩ := hE _ (small_baseChange_slice f hD d)
    ((SSet.baseChange.complex f (SSet.overVertex.forget d)).ι ≫ snd _ _ ≫ F)
  exact ⟨k, e, hk₀, isColimitCocone_iff_isColimitCylinder.1 hk⟩

/-- A map preserving small colimit cocones is extended along `f` wherever the identity is. -/
theorem isExtendedAt_comp_of_preserves [∀ n, Small.{w} (C.obj n)]
    (hD : HasSmallSimplices.{w} D) [SSet.Quasicategory D] [SSet.Quasicategory E] (G : D ⟶ E)
    (hG : ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) → ∀ (h : K ⊗ Δ[1] ⟶ D) (x : D _⦋0⦌),
      IsColimitCocone h x → IsColimitCocone (h ≫ G) (G.app _ x))
    {d : D _⦋0⦌} (hd : IsExtendedAt (IsSource f) (proj f) ((inclBase f).app _ d)) :
    IsExtendedAt (IsSource f) (proj f ≫ G) ((inclBase f).app _ d) := by
  have h := hG _ (small_collage_slice f hD d) _ _ (isColimitCocone_iff_isColimitCylinder.2 hd)
  rw [Category.assoc] at h
  exact isColimitCocone_iff_isColimitCylinder.1 h

end InfinityCat
