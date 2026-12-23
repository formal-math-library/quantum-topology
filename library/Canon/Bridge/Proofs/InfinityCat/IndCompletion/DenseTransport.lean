import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.UnitPrism
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Smallness
import Canon.Lemmas.InfinityCat.Filtered.LexElements
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.InfinityCat.Transport.UliftCocone

/-!
# Density in a full part and in a larger universe

A map `f : C ⟶ D` is dense at `d` when the tautological cone on `C ×_D D_{/d}` is a colimit.  A
full inclusion does not change the slices and reflects colimits, and lifting to a larger universe
lifts the slices and keeps colimits; so both keep density, the filteredness of the slices and the
smallness of the sets of simplices with prescribed vertices.  In particular the inclusion of an
infinity-category in its Ind-category is dense as soon as the Yoneda embedding is dense at the
members.

See more: Lurie, *Higher topos theory*, Remark 1.2.2.5 and Lemma 5.3.5.8.

## Main results

* `InfinityCat.isExtendedAt_proj_iff`: density at a vertex, on the slice.
* `InfinityCat.isExtendedAt_proj_of_fullInclusion`, `InfinityCat.isExtendedAt_proj_ulift`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat.KanExtensions (IsExtendedAt comma commaProj commaCone)
open SSet.mapCollage (IsSource inclBase proj toSlice)

universe w v u

noncomputable section

namespace SSet.overVertex

variable {X Y : SSet.{u}}

/-- A full inclusion gives isomorphisms of slices over the vertices it contains, on the simplices
whose projection it contains. -/
theorem exists_mapTo_eq {i : X ⟶ Y} (hi : IsFullInclusion i) {x : X _⦋0⦌} {m : SimplexCategoryᵒᵖ}
    (σ : (overVertex (i.app _ x)).obj m) {τ : X.obj m}
    (hτ : i.app m τ = (forget (i.app _ x)).app m σ) :
    ∃ ρ : (overVertex x).obj m, (overVertex.mapTo i x).app m ρ = σ ∧ (forget x).app m ρ = τ := by
  obtain ⟨g, hg⟩ := hi.exists_lift (SSet.yonedaEquiv.symm σ.1) fun t ↦ by
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    induction j using Fin.lastCases with
    | last => exact ⟨x, σ.2.symm⟩
    | cast j =>
      refine ⟨X.map (SimplexCategory.const ⦋0⦌ m.unop j).op τ, ?_⟩
      rw [NatTrans.naturality_apply, hτ]
      show Y.map _ (Y.map _ σ.1) = Y.map _ σ.1
      rw [← Functor.map_comp_apply]
      exact congrArg (fun k ↦ Y.map k σ.1) (Quiver.Hom.unop_inj (by ext; rfl))
  have hg' : i.app _ (SSet.yonedaEquiv g) = σ.1 := by
    rw [← yonedaEquiv_comp, hg, Equiv.apply_symm_apply]
  refine ⟨⟨SSet.yonedaEquiv g, hi.app_injective ?_⟩, Subtype.ext hg', hi.app_injective ?_⟩
  · rw [NatTrans.naturality_apply, hg']
    exact σ.2
  · show i.app _ (X.map _ _) = _
    rw [NatTrans.naturality_apply, hg', hτ]
    rfl

end SSet.overVertex

namespace InfinityCat

variable {C D D' : SSet.{u}}

/-- A map is dense at a vertex exactly when the cone on the slice is a colimit. -/
theorem isExtendedAt_proj_iff [SSet.Quasicategory D] (f : C ⟶ D) (d : D _⦋0⦌) :
    IsExtendedAt (IsSource f) (proj f) ((inclBase f).app _ d) ↔
      IsColimitCocone (commaCone f d) d := by
  rw [isColimitCocone_iff_isColimitCylinder]
  refine ⟨fun h ↦ Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso (toSlice f d) h,
    fun h ↦ ?_⟩
  have := Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso (inv (toSlice f d)) h
  rwa [← KanExtensions.collageCone_proj, KanExtensions.collageCone, Category.assoc,
    ← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp] at this

/-- The slices of a map, mapped along a map of its target. -/
def commaMapTarget (f : C ⟶ D) (F : D ⟶ D') (d : D _⦋0⦌) :
    comma f d ⟶ comma (f ≫ F) (F.app _ d) where
  app m := ↾fun (z : (comma f d).obj m) ↦ ⟨((SSet.overVertex.mapTo F d).app m z.1.1, z.1.2), by
    show (SSet.overVertex.forget (F.app _ d)).app m ((SSet.overVertex.mapTo F d).app m z.1.1) =
      F.app m (f.app m z.1.2)
    have hz : (SSet.overVertex.forget d).app m z.1.1 = f.app m z.1.2 := z.2
    rw [← hz]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (SSet.overVertex.mapTo_forget F d) m) z.1.1⟩
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun z ↦ by
    apply Subtype.ext
    apply Prod.ext
    · exact NatTrans.naturality_apply (SSet.overVertex.mapTo F d) g z.1.1
    · rfl

/-- The cones of the slices commute with maps of the target. -/
theorem commaMapTarget_commaCone (f : C ⟶ D) (F : D ⟶ D') (d : D _⦋0⦌) :
    commaMapTarget f F d ▷ Δ[1] ≫ commaCone (f ≫ F) (F.app _ d) = commaCone f d ≫ F :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, e⟩ ↦ by
    change D'.map (SSet.overVertex.collapseMap m.unop (SSet.stdSimplex.objEquiv e)).op
        (F.app _ z.1.1.1) =
      F.app m (D.map (SSet.overVertex.collapseMap m.unop (SSet.stdSimplex.objEquiv e)).op z.1.1.1)
    exact (NatTrans.naturality_apply F _ z.1.1.1).symm

/-- A full inclusion does not change slices. -/
theorem isIso_commaMapTarget (f : C ⟶ D) {F : D ⟶ D'} (hF : SSet.IsFullInclusion F)
    (d : D _⦋0⦌) : IsIso (commaMapTarget f F d) := by
  have : ∀ m, IsIso ((commaMapTarget f F d).app m) := fun m ↦ by
    rw [isIso_iff_bijective]
    refine ⟨fun z z' h ↦ Subtype.ext (Prod.ext ?_ ?_), fun w ↦ ?_⟩
    · refine Subtype.ext (hF.app_injective ?_)
      exact congrArg (fun w : (comma (f ≫ F) (F.app _ d)).obj m ↦ w.1.1.1) h
    · exact congrArg (fun w : (comma (f ≫ F) (F.app _ d)).obj m ↦ w.1.2) h
    · obtain ⟨ρ, hρ, hρ'⟩ := SSet.overVertex.exists_mapTo_eq hF w.1.1 (τ := f.app m w.1.2) w.2.symm
      exact ⟨⟨(ρ, w.1.2), hρ'⟩, Subtype.ext (Prod.ext hρ rfl)⟩
  exact NatIso.isIso_of_isIso_app _

/-- A colimit cocone in the whole on a diagram in a full part with vertex there is one in the
full part. -/
theorem IsColimitCocone.of_fullInclusion [SSet.Quasicategory D] [SSet.Quasicategory D']
    {F : D ⟶ D'} (hF : SSet.IsFullInclusion F) {K : SSet.{u}} {h : K ⊗ Δ[1] ⟶ D} {x : D _⦋0⦌}
    (hh : IsColimitCocone (h ≫ F) (F.app _ x)) : IsColimitCocone h x := by
  have hx : SSet.ι₁ ≫ h = SSet.const x := by
    have := hF.mono
    rw [← cancel_mono F, Category.assoc, hh.choose, SSet.const_comp]
  obtain ⟨c, hc, hcx⟩ := SSet.exists_coconeCylinder_eq (p := SSet.ι₀ ≫ h) h x rfl hx
  have := isColimitCocone_of_sset (hF.isColimitCocone_of_map (c := c) (IsColimitCocone.sset (by
    rw [SSet.coconeCylinder_coconeSpaceMap, SSet.coconeApex_coconeSpaceMap, hc, hcx]
    exact hh)))
  rwa [hc, hcx] at this

/-- A map into a full part is dense at a vertex when its composite with the inclusion is. -/
theorem isExtendedAt_proj_of_fullInclusion [SSet.Quasicategory D] [SSet.Quasicategory D']
    (f : C ⟶ D) {F : D ⟶ D'} (hF : SSet.IsFullInclusion F) {d : D _⦋0⦌}
    (h : IsExtendedAt (IsSource (f ≫ F)) (proj (f ≫ F)) ((inclBase (f ≫ F)).app _ (F.app _ d))) :
    IsExtendedAt (IsSource f) (proj f) ((inclBase f).app _ d) := by
  have := isIso_commaMapTarget f hF d
  rw [isExtendedAt_proj_iff, isColimitCocone_iff_isColimitCylinder] at h
  rw [isExtendedAt_proj_iff]
  refine IsColimitCocone.of_fullInclusion hF (isColimitCocone_iff_isColimitCylinder.2 ?_)
  rw [← commaMapTarget_commaCone]
  exact Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso _ h

/-- A full part has few simplices with prescribed vertices when the whole has. -/
theorem HasSmallSimplices.of_fullInclusion {F : D ⟶ D'} (hF : SSet.IsFullInclusion F)
    (h : HasSmallSimplices.{w} D') : HasSmallSimplices.{w} D := fun n v ↦ by
  have := h n fun i ↦ F.app _ (v i)
  refine small_of_injective (β := {σ : D'.obj n //
      ∀ i, D'.map (SimplexCategory.const ⦋0⦌ n.unop i).op σ = F.app _ (v i)})
    (f := fun σ ↦ ⟨F.app n σ.1, fun i ↦ (NatTrans.naturality_apply F _ σ.1).symm.trans
      (congrArg (F.app _) (σ.2 i))⟩) fun σ τ e ↦ Subtype.ext (hF.app_injective ?_)
  exact congrArg Subtype.val e

/-! ### Lifting to a larger universe -/

/-- The slices of a lifted map are the lifts of the slices. -/
def uliftCommaIso (f : C ⟶ D) (d : D _⦋0⦌) :
    SSet.uliftFunctor.{v}.obj (comma f d) ≅
      comma (SSet.uliftFunctor.{v}.map f) (ULift.up d) :=
  NatIso.ofComponents
    (fun _ ↦ Equiv.toIso
      { toFun := fun z ↦ ⟨(⟨⟨z.down.1.1.1⟩, congrArg ULift.up z.down.1.1.2⟩, ⟨z.down.1.2⟩),
          congrArg ULift.up z.down.2⟩
        invFun := fun z ↦ ⟨⟨(⟨z.1.1.1.down, congrArg ULift.down z.1.1.2⟩, z.1.2.down),
          congrArg ULift.down z.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })
    fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- The cone of a lifted slice is the lift of the cone. -/
theorem uliftCommaIso_commaCone (f : C ⟶ D) (d : D _⦋0⦌) :
    (uliftCommaIso.{v} f d).hom ▷ Δ[1] ≫ commaCone (SSet.uliftFunctor.{v}.map f) (ULift.up d) =
      uliftCylinder.{v} (commaCone f d) :=
  rfl

/-- The lift of a dense map is dense. -/
theorem isExtendedAt_proj_ulift [SSet.Quasicategory D] (f : C ⟶ D)
    [SSet.Quasicategory (SSet.uliftFunctor.{v}.obj D)] {d : D _⦋0⦌}
    (h : IsExtendedAt (IsSource f) (proj f) ((inclBase f).app _ d)) :
    IsExtendedAt (IsSource (SSet.uliftFunctor.{v}.map f)) (proj _)
      ((inclBase (SSet.uliftFunctor.{v}.map f)).app _ (ULift.up d)) := by
  rw [isExtendedAt_proj_iff] at h
  exact (isExtendedAt_proj_iff _ _).2 ((isColimitCocone_iff_of_uliftCylinder_eq
    (uliftCommaIso.{v} f d) (uliftCommaIso_commaCone f d).symm d).2 h)

/-- The lift of a simplicial set with few simplices with prescribed vertices has few. -/
theorem HasSmallSimplices.ulift (h : HasSmallSimplices.{w} D) :
    HasSmallSimplices.{w} (SSet.uliftFunctor.{v}.obj D) := fun n a ↦ by
  have := h n fun i ↦ (a i).down
  exact small_of_injective (β := {σ : D.obj n //
      ∀ i, D.map (SimplexCategory.const ⦋0⦌ n.unop i).op σ = (a i).down})
    (f := fun σ ↦ ⟨σ.1.down, fun i ↦ congrArg ULift.down (σ.2 i)⟩)
    fun σ τ e ↦ Subtype.ext (ULift.ext _ _ (congrArg Subtype.val e))

end InfinityCat
