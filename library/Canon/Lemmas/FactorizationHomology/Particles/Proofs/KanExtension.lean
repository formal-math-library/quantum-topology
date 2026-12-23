import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.DiscFinal
import Canon.HomologyTheories.Proofs.KanExtension.SectionColimit
import Canon.Lemmas.FactorizationHomology.Particles.Proofs.DiscCover
import Canon.Lemmas.FactorizationHomology.Particles.Spaces
import Canon.Lemmas.FactorizationHomology.Particles.SymmetricMonoidal
import Canon.Lemmas.Links2.Proofs.DiskComparison.Surfaces
import Canon.Lemmas.FurtherNotions.Proofs.MappingSimplexColimit

/-!
# Configurations of particles and disks

The configurations of particles in the open disks of a surface model all configurations on the
surface. The open disks are cofinal among the disks over the surface. So the configurations of
particles are determined by the disks.

## Main results

* `FactorizationHomology.ParticleKind.isLeftKanExtendedFromDisk2_toSpaces`: the functor from
  surfaces to spaces is a left Kan extension of its restriction to the disks.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory TopologicalSpace
open InfinityCat CoherentNerve
open InfinityCat.OperadicNerve (ofNerveUnderlying)
open Limits (Cocone)
open FurtherNotions.StrictColimit
open Published2.Links (DisksOver.quasicategory_underlying
  DisksOver.quasicategory_preimage_memberSubcomplex DiskComparison.topCocone
  DiskComparison.whiskerRight_slimCocone_of_topChain)

noncomputable section

namespace FactorizationHomology.ParticleKind

variable {s : Bool} (K : ParticleKind s) {M N : Surface.{0} s}

/-! ### Configurations in an embedded surface -/

/-- Embeddings act injectively on configurations. -/
theorem configHom_injective (f : M ⟶ N) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((K.configHom f).app d) := fun _ _ h =>
  Subtype.ext ((K.push_injective f).image_injective (congrArg Subtype.val h))

/-- A simplex of particles with bodies in an embedded surface comes from this surface. -/
theorem exists_push_eq (f : M ⟶ N) {d : SimplexCategoryᵒᵖ} (τ : K.Simplex N d)
    (h : ∀ p, K.body (TopCat.toSSetObjEquiv _ d τ p) ⊆
      Set.range (Surface.Hom.toContinuousMap f)) : ∃ σ : K.Simplex M d, K.push f σ = τ := by
  choose g hg using fun p => K.mem_range_act f (h p)
  refine ⟨(TopCat.toSSetObjEquiv _ d).symm ⟨g, (K.isEmbedding_act f).continuous_iff.2
    ((TopCat.toSSetObjEquiv _ d τ).continuous.congr fun p => (hg p).symm)⟩,
    (TopCat.toSSetObjEquiv _ d).injective (ContinuousMap.ext fun p => ?_)⟩
  rw [push_apply, Equiv.apply_symm_apply]
  exact hg p

/-- The configurations that come from an embedded surface are those with bodies in it. -/
theorem mem_configIn_iff (f : M ⟶ N) {d : SimplexCategoryᵒᵖ} (S : (K.config N).obj d) :
    S ∈ (K.configIn N (Set.range (Surface.Hom.toContinuousMap f))).obj d ↔
      ∃ T, (K.configHom f).app d T = S := by
  constructor
  · intro h
    have hS : K.push f '' (K.push f ⁻¹' S.1) = S.1 :=
      Set.image_preimage_eq_of_subset fun τ hτ => K.exists_push_eq f τ (h τ hτ)
    refine ⟨⟨K.push f ⁻¹' S.1, S.2.1.preimage (K.push_injective f).injOn,
      fun σ hσ τ hτ hne p => ?_⟩, Subtype.ext hS⟩
    have := S.2.2 hσ hτ (fun e => hne (K.push_injective f e)) p
    rw [push_apply, push_apply, K.body_act, K.body_act] at this
    exact this.of_image
  · rintro ⟨T, rfl⟩ _ ⟨σ, -, rfl⟩ p
    exact (K.body_act f _).trans_subset (Set.image_subset_range _ _)

/-! ### Configurations in the open disks -/

variable (M)

/-- The open disks in a surface: the disjoint unions of planes in it. -/
abbrev Discs : Type :=
  {V : Opens M // Surface.IsDiscOpen M V}

/-- The open disks in a surface, as members of the diagram of surfaces. -/
def ofDiscs : Discs M ⥤ WithTop (Mfld2Op.DiscOpens M) where
  obj V := ((ULift.up V : Mfld2Op.DiscOpens M) : WithTop (Mfld2Op.DiscOpens M))
  map h := homOfLE (WithTop.coe_le_coe.2 (ULift.up_le.2 (leOfHom h)))

/-- The open disks in a surface, with their parametrisations. -/
def discs : Cocone (ofDiscs M ⋙ Mfld2Op.discsFunctor M) where
  pt := M
  ι :=
    { app V := (Mfld2Op.discsFunctor M).map (homOfLE le_top : (ofDiscs M).obj V ⟶ ⊤)
      naturality _ _ h := ((Mfld2Op.discsFunctor M).map_comp ((ofDiscs M).map h)
        (homOfLE le_top)).symm.trans (Category.comp_id _).symm }

theorem discs_ι_app (V : Discs M) : (discs M).ι.app V = Mfld2Op.discHom (ULift.up V) :=
  Mfld2Op.discsFunctor_map_top M _

/-- The formula of Bousfield and Kan for the configurations in the open disks gives the
configurations on the surface. -/
theorem isWeakEquivalence_labelledValues_discs : HigherCat.IsWeakEquivalence
    (SatakeTheory.AnimatedEquivalence.labelledValues
      (coconeLabelling (K.configKan.mapCocone (discs M)))) := by
  refine (isWeakEquivalence_labelledValues_iff_mappingSimplex
    (K.configKan.mapCocone (discs M)) (F := fun t => K.configIn M ((t.obj 0).1 : Set M))
    (fun t d S => ?_) fun V d => K.configHom_injective _ d).2 (K.isWeakEquivalence_discs M)
  have h := K.mem_configIn_iff (Mfld2Op.discHom (ULift.up (t.obj 0))) S
  rw [Mfld2Op.range_discHom, ← discs_ι_app] at h
  exact h

/-! ### The Kan extension -/

/-- On surfaces the functor to spaces is the configurations. -/
theorem ofNerveUnderlying_comp_toSpaces :
    ofNerveUnderlying (U := Surface.forget.{0} s) (hC := Surface.continuous_comp.{0} s)
        (fun _ _ f => Surface.injective_forget_map f) ≫
      underlyingMap K.toSpaces K.isSymMonFunctor_toSpaces.1 =
    nerveMap K.configKan ≫ ofNerve Kan.{0} ≫ SpacesTimes.underlyingIso.hom := by
  refine (cancel_mono (underlying SpacesTimes.proj.{0}).ι).1 (Eq.trans ?_
    K.nerveMap_single_comp_toSpaces)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (underlyingMap_ι K.toSpaces
    K.isSymMonFunctor_toSpaces.1)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ K.toSpaces) (SSet.Subcomplex.lift_ι _ _))))

/-- The space of a surface is its configurations. -/
theorem underlyingMap_toSpaces_vertex :
    (underlyingMap K.toSpaces K.isSymMonFunctor_toSpaces.1).app _ (Mfld2Op.vertex M) =
      SpacesTimes.underlyingIso.hom.app _ (vertexOf (K.configKan.obj M)) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app K.ofNerveUnderlying_comp_toSpaces
    (op ⦋0⦌)) (ComposableArrows.mk₀ M)
  have h₁ : (ofNerveUnderlying (U := Surface.forget.{0} s)
      (hC := Surface.continuous_comp.{0} s) (fun _ _ f => Surface.injective_forget_map f)).app
      (op ⦋0⦌) (ComposableArrows.mk₀ M) = Mfld2Op.vertex M :=
    Subtype.ext (CoherentNerve.vertex_ext rfl)
  have h₂ : (ofNerve Kan.{0}).app (op ⦋0⦌) ((nerveMap K.configKan).app (op ⦋0⦌)
      (ComposableArrows.mk₀ M)) = vertexOf (K.configKan.obj M) := CoherentNerve.vertex_ext rfl
  exact (congrArg ((underlyingMap K.toSpaces K.isSymMonFunctor_toSpaces.1).app _) h₁).symm.trans
    (h.trans (congrArg (SpacesTimes.underlyingIso.hom.app _) h₂))

attribute [local instance] uliftCategory

/-- The open disks in a surface, with maps in a small universe. -/
def liftDiscs : CategoryTheory.Functor.{0, 1} (ULift.{1} (Discs M)) (Mfld2Op.DiscOpens M) where
  obj V := V
  map h := homOfLE (ULift.up_le.2 (leOfHom h))

/-- The chains of open disks in both universes. -/
def chainsIso : nerve (ULift.{1} (Discs M)) ≅ nerve.{1} (Mfld2Op.DiscOpens M) where
  hom := { app _ := ↾fun c => c ⋙ liftDiscs M, naturality _ _ _ := rfl }
  inv :=
    { app _ := ↾fun c => c ⋙
        { obj V := V
          map {V W} h := (homOfLE (ULift.down_le.2 (leOfHom h)) : V.down ⟶ W.down) }
      naturality _ _ _ := rfl }

/-- **Configurations of particles are determined by the disks**: as a functor from surfaces to
spaces they are a left Kan extension of their restriction to the disks. -/
theorem isLeftKanExtendedFromDisk2_toSpaces :
    IsLeftKanExtendedFromDisk2.{0, 0} s false SpacesTimes.proj K.toSpaces := by
  intro M _
  have := (SpacesTimes.isSymmetricMonoidal_proj.{0}).isCoCartesianFibration.1
  have : SSet.Quasicategory (underlying SpacesTimes.proj.{0} : SSet.{1}) := quasicategory_fibre _ _
  have : SSet.Quasicategory (underlying (Mfld2Op.{0} s).2 : SSet.{1}) :=
    DisksOver.quasicategory_underlying
  have : SSet.Quasicategory (Mfld2Op.disksPart.{0} s : SSet.{1}) :=
    DisksOver.quasicategory_preimage_memberSubcomplex (Surface.IsDiskUnion false)
  let U := underlyingMap K.toSpaces K.isSymMonFunctor_toSpaces.1
  refine (HomologyTheories.isLeftKanExtendedAt_iff_isColimitCylinder_slimCocone
    (Disk2Op.{0} s false) K.toSpaces K.isSymMonFunctor_toSpaces.1 (Mfld2Op.vertex M)).2 ?_
  refine ((Mfld2Op.isCofinal_discsMap M).isColimitCylinder_precomp_iff ?_).1 ?_
  · rw [SSet.ι₁_comp_assoc, reassoc_of% (altSliceOver.ι₁_slimCocone (Mfld2Op.vertex M)),
      SSet.const_comp, SSet.comp_const]
  refine (Canon.RelativeExtension.isColimitCylinder_precomp_isIso_iff (chainsIso M).hom).1 ?_
  have h₁ := DiskComparison.whiskerRight_slimCocone_of_topChain (liftDiscs M)
    (Mfld2Op.discsFunctor M) (ofNerveUnderlying (U := Surface.forget.{0} s)
      (hC := Surface.continuous_comp.{0} s) fun _ _ f => Surface.injective_forget_map f)
    (k := (chainsIso M).hom ≫ Mfld2Op.discsMap M ≫ SSet.Subcomplex.ι _) fun _ _ => rfl
  have e : (chainsIso M).hom ▷ Δ[1] ≫ Mfld2Op.discsMap M ▷ Δ[1] ≫
      (Mfld2Op.memberSlice M).ι ▷ Δ[1] ≫ altSliceOver.slimCocone (Mfld2Op.vertex M) ≫ U =
      (nerveCocone ((K.configKan.mapCocone (discs M)).whisker ULift.downFunctor) ≫
        ofNerve Kan.{0}) ≫ SpacesTimes.underlyingIso.hom := by
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc]
    refine ((reassoc_of% h₁) U).trans ((congrArg (nerveCocone _ ≫ ·)
      K.ofNerveUnderlying_comp_toSpaces).trans ?_)
    exact congrArg (· ≫ ofNerve Kan.{0} ≫ SpacesTimes.underlyingIso.hom)
      (nerveCocone_comp_nerveMap _ K.configKan)
  have := isIso_lowerNerve (J := ULift.{1} (Discs M)) ULift.downFunctor ULift.upFunctor rfl rfl
  refine (congrArg₂ SSet.IsColimitCylinder e (K.underlyingMap_toSpaces_vertex M)).mpr
    (isColimitCocone_iff_isColimitCylinder.1 ?_)
  exact (isColimitCocone_nerveCocone ULift.downFunctor (K.configKan.mapCocone (discs M))
    (K.isWeakEquivalence_labelledValues_discs M)).comp_iso SpacesTimes.underlyingIso

end FactorizationHomology.ParticleKind

end
