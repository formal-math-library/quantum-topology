import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CoconeClasses
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Right
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension

/-!
# Colimits of left Kan extensions

If `G` is a left extended map on the collage of `f : C ⟶ D` and the diagram `G` on `C` has a
colimit, so does `G`; as `D` is right anodyne in the collage, so does `G` on `D`.  In particular
the left Kan extension of an object along a vertex of `D` has a colimit.

See more: Lurie, *Higher topos theory*, Lemma 4.3.2.13 and Proposition 4.3.3.7.

## Main results

* `InfinityCat.KanExtensions.rightAnodyne_inclBase`
* `InfinityCat.KanExtensions.exists_isColimitCylinder_inclBase`
* `InfinityCat.KanExtensions.exists_isColimitCylinder_inclBase_of_const`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)
open SSet (mapCollage)
open SSet.mapCollage (IsSource inclSource inclBase)
open HomologyTheories

universe u

noncomputable section

namespace InfinityCat.KanExtensions

variable {C D E : SSet.{u}} (f : C ⟶ D)

/-- The base is right anodyne in the collage. -/
theorem rightAnodyne_inclBase : SSet.rightAnodyne (inclBase f) := by
  have : IsSplitMono (inclBase f) := ⟨⟨⟨SSet.mapCollage.proj f, SSet.mapCollage.inclBase_proj f⟩⟩⟩
  have h := SSet.rightAnodyne_of_deformation (SSet.Subcomplex.range (inclBase f))
    (SSet.mapCollage.toBase f) (SSet.mapCollage.ι₀_toBase f) fun m ⟨z, t⟩ hz ↦ by
      obtain hz | hz := (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hz
      · obtain rfl := Canon.RelativeExtension.eq_of_mem_horn_last hz
        exact ⟨(SSet.mapCollage.proj f).app m z,
          (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.mapCollage.ι₁_toBase f) m) z).symm⟩
      · obtain ⟨b, rfl⟩ := hz
        exact ⟨b, (SSet.mapCollage.toBase_app_inclBase f b t).symm⟩
  rw [← SSet.Subcomplex.toRange_ι (inclBase f)]
  exact (SSet.rightAnodyne.cancel_left_of_respectsIso _ _).2 h

variable {f} [SSet.Quasicategory C] [SSet.Quasicategory D] [SSet.Quasicategory E]

/-- A left extended map whose restriction to the source has a colimit has a colimit. -/
theorem exists_isColimitCocone_of_leftExtended (hE : ∀ F : C ⟶ E, HasColimitsAlong f F)
    {G : mapCollage f ⟶ E} (hG : ∀ d, IsExtendedAt (IsSource f) G ((inclBase f).app _ d))
    (hC : ∃ (k : C ⊗ Δ[1] ⟶ E) (e : E _⦋0⦌), SSet.ι₀ ≫ k = inclSource f ≫ G ∧
      IsColimitCocone k e) :
    ∃ (k : mapCollage f ⊗ Δ[1] ⟶ E) (e : E _⦋0⦌), SSet.ι₀ ≫ k = G ∧ IsColimitCocone k e := by
  have hgext : ∀ Y : SSet.{u}, IsLeftExtended f
      (MonoidalClosed.uncurry (MonoidalClosed.curry (fst (mapCollage f) Y ≫ G))) := fun Y d y ↦ by
    rw [uncurry_curry, ← Category.assoc,
      show fibreIncl y ≫ fst (mapCollage f) Y = 𝟙 _ from CartesianMonoidalCategory.lift_fst _ _,
      Category.id_comp]
    exact hG d
  have hg : ∀ Y : SSet.{u}, MonoidalClosed.curry (fst (mapCollage f) Y ≫ G) ≫ sourceRestriction f E =
      MonoidalClosed.curry (fst C Y ≫ inclSource f ≫ G) := fun Y ↦ by
    rw [curry_pre_app, CartesianMonoidalCategory.whiskerRight_fst_assoc]
  have hh : ∀ (Y : SSet.{u}) (v : Y ⟶ E),
      MonoidalClosed.curry (snd (mapCollage f) Y ≫ v) ≫ sourceRestriction f E =
        MonoidalClosed.curry (snd C Y ≫ v) := fun Y v ↦ by
    rw [curry_pre_app, CartesianMonoidalCategory.whiskerRight_snd_assoc]
  have hres : ∀ (Y : SSet.{u}) (k : (mapCollage f ⊗ Y) ⊗ Δ[1] ⟶ E),
      curryTransformation k ≫ sourceRestriction f E =
        curryTransformation ((inclSource f ▷ Y) ▷ Δ[1] ≫ k) := fun Y k ↦ by
    rw [curryTransformation, curryTransformation, curry_pre_app,
      associator_inv_naturality_left_assoc]
  refine exists_isColimitCocone_of_restriction_bijective (inclSource f) G ?_ ?_ hC
  · intro Y _ v c c₀ c₁
    obtain ⟨a, a₀, a₁, ha⟩ := exists_cylinderHom_sourceRestriction_eq hE (hgext Y)
      (hg Y) (hh Y v) (curryTransformation c)
      (by rw [ι₀_curryTransformation, c₀]) (by rw [ι₁_curryTransformation, c₁])
    obtain ⟨k, rfl⟩ : ∃ k, curryTransformation k = a :=
      ⟨(α_ _ _ _).hom ≫ MonoidalClosed.uncurry a, by
        rw [curryTransformation, Iso.inv_hom_id_assoc, curry_uncurry]⟩
    have k₀ : SSet.ι₀ ≫ k = fst _ Y ≫ G :=
      curry_injective ((ι₀_curryTransformation k).symm.trans a₀)
    have k₁ : SSet.ι₁ ≫ k = snd _ Y ≫ v :=
      curry_injective ((ι₁_curryTransformation k).symm.trans a₁)
    refine ⟨k, k₀, k₁, ?_⟩
    simp only [hres] at ha
    exact ha
  · intro Y _ v k k' k₀ k₁ k₀' k₁' e
    refine cylinderHom_eq_of_sourceRestriction_eq hE (hgext Y) (hg Y) (hh Y v) ?_
    simp only [hres]
    exact e

/-- A left Kan extension of a diagram with a colimit has a colimit on the base. -/
theorem exists_isColimitCylinder_inclBase (hE : ∀ F : C ⟶ E, HasColimitsAlong f F)
    {G : mapCollage f ⟶ E} (hG : ∀ d, IsExtendedAt (IsSource f) G ((inclBase f).app _ d))
    (hC : ∃ (k : C ⊗ Δ[1] ⟶ E) (e : E _⦋0⦌), SSet.ι₀ ≫ k = inclSource f ≫ G ∧
      SSet.IsColimitCylinder k e) :
    ∃ (k : D ⊗ Δ[1] ⟶ E) (e : E _⦋0⦌),
      SSet.ι₀ ≫ k = inclBase f ≫ G ∧ SSet.IsColimitCylinder k e := by
  obtain ⟨k₁, e₁, h₁, hk₁⟩ := hC
  obtain ⟨k, e, hk₀, hk⟩ := exists_isColimitCocone_of_leftExtended hE hG
    ⟨k₁, e₁, h₁, isColimitCocone_iff_isColimitCylinder.2 hk₁⟩
  have : Mono (inclBase f) :=
    SSet.rightAnodyne_le_monomorphisms _ (rightAnodyne_inclBase f)
  exact ⟨inclBase f ▷ Δ[1] ≫ k, e, by rw [SSet.ι₀_comp_assoc, hk₀],
    (SSet.IsColimitCylinder.precomp_iff_rightAnodyne hk.choose _ (rightAnodyne_inclBase f)).2
      (isColimitCocone_iff_isColimitCylinder.1 hk)⟩

/-- The left Kan extension of an object along a vertex has a colimit. -/
theorem exists_isColimitCylinder_inclBase_of_const {d : D _⦋0⦌}
    (hE : ∀ F : (Δ[0] : SSet.{u}) ⟶ E, HasColimitsAlong (SSet.const d) F)
    {G : mapCollage (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) ⟶ E}
    (hG : ∀ d', IsExtendedAt (IsSource _) G ((inclBase _).app _ d')) :
    ∃ (k : D ⊗ Δ[1] ⟶ E) (e : E _⦋0⦌),
      SSet.ι₀ ≫ k = inclBase _ ≫ G ∧ SSet.IsColimitCylinder k e := by
  have := HomInitial.quasicategory_point.{u}
  let p : (Δ[0] : SSet.{u}) ⟶ E := inclSource (SSet.const d) ≫ G
  let z : E _⦋0⦌ := SSet.yonedaEquiv p
  have hz : p = SSet.const z :=
    (SSet.yonedaEquiv.symm_apply_apply p).symm.trans (SSet.yonedaEquiv_symm_zero z)
  refine exists_isColimitCylinder_inclBase hE hG ?_
  exact ⟨SSet.const z, z, (SSet.comp_const _ _).trans hz.symm,
    isColimitCocone_iff_isColimitCylinder.1
      ((isColimitCocone_iff_isStronglyInitial_coconeVertexOf (SSet.const z) z
        (SSet.comp_const _ _) (SSet.comp_const _ _)).2 (HomInitial.isStronglyInitial_identity z))⟩

end InfinityCat.KanExtensions
