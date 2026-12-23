import Canon.ClassicalLanglands.DModule.RelativeTensor
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits

/-!
# The derived tensor product with a relative bimodule, on complexes

Over a commutative ring `k` mapping to a presheaf of rings `R`, a presheaf of `R`-modules `M` is a
quotient of `R ⊗_k M`. Iterating gives a functorial resolution of `M` by modules induced from `k`.
When `k` is a field, these are flat, and applying `T ⊗_{f⁻¹R} f⁻¹(-)` termwise and totalising
computes the derived tensor product with `T`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace ClassicalLanglands

variable {X Y : TopCat.{u}} {k : Type u} [CommRing k]

/-- The constant presheaf of rings with value `k` on the opens of `Y`. -/
abbrev constRing (Y : TopCat.{u}) (k : Type u) [CommRing k] : (Opens Y)ᵒᵖ ⥤ RingCat.{u} :=
  (Functor.const _).obj (RingCat.of k)

variable {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} (α : constRing Y k ⟶ R)

lemma map_scalar {U U' : Opens Y} (i : U' ⟶ U) (c : k) :
    (R.map i.op).hom ((α.app (op U)).hom c) = (α.app (op U')).hom c :=
  (DFunLike.congr_fun (congrArg RingCat.Hom.hom (α.naturality i.op)) c).symm

/-- `R` as an `(R, k)`-bimodule: `k` acts from the right through `α`. -/
def scalarBimodule : RelativeBimodule (𝟙 Y) R (constRing Y k) where
  carrier := PresheafOfModules.unit R
  act {U V} _ :=
    (RingEquiv.moduleEndSelf (R.obj (op U))).toRingHom.comp (RingHom.op (α.app (op U)).hom)
  act_map_left {U U' V} i _ c t := by
    change (R.map i.op).hom ((show R.obj (op U) from t) * (α.app (op U)).hom c) =
      (R.map i.op).hom t * (α.app (op U')).hom c
    rw [map_mul, map_scalar]
  act_map_right _ _ _ _ := rfl

/-- The functor `M ↦ R ⊗_k M` on presheaves of `R`-modules. -/
def induced : PresheafOfModules.{u} R ⥤ PresheafOfModules.{u} R :=
  PresheafOfModules.restrictScalars α ⋙ (scalarBimodule α).tensor

instance : (induced α).Additive := by unfold induced; infer_instance

/-- The restriction of sections of a presheaf of modules, as an additive map. -/
def sectionRestrict (M : PresheafOfModules.{u} R) {U V : Opens Y} (h : U ≤ V) :
    M.obj (op V) →+ M.obj (op U) :=
  AddMonoidHom.mk' (fun m => M.map (homOfLE h).op m) fun _ _ => map_add _ _ _

lemma sectionRestrict_smul (M : PresheafOfModules.{u} R) {U V : Opens Y} (h : U ≤ V)
    (r : R.obj (op V)) (m : M.obj (op V)) :
    sectionRestrict M h (r • m) = (R.map (homOfLE h).op).hom r • sectionRestrict M h m :=
  M.map_smul (homOfLE h).op r m

lemma sectionRestrict_comp (M : PresheafOfModules.{u} R) {U V W : Opens Y} (h : U ≤ V)
    (h' : V ≤ W) (m : M.obj (op W)) :
    sectionRestrict M h (sectionRestrict M h' m) = sectionRestrict M (h.trans h') m :=
  (M.map_comp_apply (homOfLE h').op (homOfLE h).op m).symm

/-- `(r, m) ↦ r • m|U`, biadditively. -/
def actionPairing (M : PresheafOfModules.{u} R) {U V : Opens Y} (h : U ≤ V) :
    R.obj (op U) →+ M.obj (op V) →+ M.obj (op U) :=
  AddMonoidHom.mk' (fun r => (DistribSMul.toAddMonoidHom (M.obj (op U)) r).comp
    (sectionRestrict M h)) fun r r' => by ext m; exact add_smul r r' _

lemma actionPairing_scalar (M : PresheafOfModules.{u} R) {U V : Opens Y} (h : U ≤ V)
    (r : R.obj (op U)) (c : k) (m : M.obj (op V)) :
    actionPairing M h (r * (α.app (op U)).hom c) m =
      actionPairing M h r ((α.app (op V)).hom c • m) := by
  change (r * (α.app (op U)).hom c) • sectionRestrict M h m =
    r • sectionRestrict M h ((α.app (op V)).hom c • m)
  rw [sectionRestrict_smul, map_scalar α (homOfLE h) c, mul_smul]

/-- `r ⊗ m ↦ r m` on one open. -/
def inducedActionApp (M : PresheafOfModules.{u} R) (U : Opens Y) :
    (scalarBimodule α).TensorObj ((PresheafOfModules.restrictScalars α).obj M) U →ₗ[R.obj (op U)]
      M.obj (op U) :=
  (scalarBimodule α).lift (RingHom.id _)
    (fun V => actionPairing M (U := U) (V := V.1) V.2)
    (fun V s t m =>
      mul_smul s (show R.obj (op U) from t) (sectionRestrict M (U := U) (V := V.1) V.2 m))
    (fun V c t m => actionPairing_scalar α M (U := U) (V := V.1) V.2 t c m)
    (fun V V' j t m => congrArg (HSMul.hSMul (show R.obj (op U) from t))
      (sectionRestrict_comp M (U := U) (V := V'.1) (W := V.1) V'.2 j.le m).symm)

/-- The class of `r ⊗ m` in `(R ⊗_k M)(U)`, for `m` a section over `V ⊇ U`. -/
def inducedTmul (M : PresheafOfModules.{u} R) {U V : Opens Y} (h : U ≤ V) (r : R.obj (op U))
    (m : M.obj (op V)) :
    (scalarBimodule α).TensorObj ((PresheafOfModules.restrictScalars α).obj M) U :=
  (scalarBimodule α).tmul ⟨V, h⟩ r m

lemma inducedActionApp_tmul (M : PresheafOfModules.{u} R) {U V : Opens Y} (h : U ≤ V)
    (r : R.obj (op U)) (m : M.obj (op V)) :
    inducedActionApp α M U (inducedTmul α M h r m) = r • sectionRestrict M h m := by
  unfold inducedActionApp inducedTmul
  exact RelativeBimodule.lift_tmul (scalarBimodule α) _ _ _ _ _ _ _ _

lemma inducedTmul_ext {M : PresheafOfModules.{u} R} {U : Opens Y} {N : Type*} [AddCommGroup N]
    {φ ψ : (scalarBimodule α).TensorObj ((PresheafOfModules.restrictScalars α).obj M) U →+ N}
    (h : ∀ (V : Opens Y) (hV : U ≤ V) (r : R.obj (op U)) (m : M.obj (op V)),
      φ (inducedTmul α M hV r m) = ψ (inducedTmul α M hV r m)) : φ = ψ :=
  (scalarBimodule α).tensor_ext fun V t m => h V.1 V.2 t m

lemma restrict_inducedTmul (M : PresheafOfModules.{u} R) {U U' V : Opens Y} (i : U' ⟶ U)
    (h : U ≤ V) (r : R.obj (op U)) (m : M.obj (op V)) :
    (scalarBimodule α).restrict i (inducedTmul α M h r m) =
      inducedTmul α M (i.le.trans h) ((R.map i.op).hom r) m :=
  (scalarBimodule α).restrict_tmul i _ _ _

lemma map_inducedTmul {M M' : PresheafOfModules.{u} R} (φ : M ⟶ M') {U V : Opens Y}
    (h : U ≤ V) (r : R.obj (op U)) (m : M.obj (op V)) :
    (scalarBimodule α).tensorMapApp ((PresheafOfModules.restrictScalars α).map φ) U
        (inducedTmul α M h r m) = inducedTmul α M' h r (φ.app (op V) m) :=
  (scalarBimodule α).tensorMapApp_tmul _ _ _ _

lemma inducedActionApp_restrict (M : PresheafOfModules.{u} R) {U U' : Opens Y} (i : U' ⟶ U)
    (x : (scalarBimodule α).TensorObj ((PresheafOfModules.restrictScalars α).obj M) U) :
    inducedActionApp α M U' ((scalarBimodule α).restrict i x) =
      sectionRestrict M i.le (inducedActionApp α M U x) :=
  DFunLike.congr_fun (inducedTmul_ext α
    (φ := (inducedActionApp α M U').toAddMonoidHom.comp
      ((scalarBimodule α).restrict i).toAddMonoidHom)
    (ψ := (sectionRestrict M i.le).comp (inducedActionApp α M U).toAddMonoidHom)
    fun V hV r m => by
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, restrict_inducedTmul,
        inducedActionApp_tmul, sectionRestrict_smul, sectionRestrict_comp]
      rfl) x

lemma inducedActionApp_map {M M' : PresheafOfModules.{u} R} (φ : M ⟶ M') (U : Opens Y)
    (x : (scalarBimodule α).TensorObj ((PresheafOfModules.restrictScalars α).obj M) U) :
    inducedActionApp α M' U
        ((scalarBimodule α).tensorMapApp ((PresheafOfModules.restrictScalars α).map φ) U x) =
      φ.app (op U) (inducedActionApp α M U x) :=
  DFunLike.congr_fun (inducedTmul_ext α
    (φ := (inducedActionApp α M' U).toAddMonoidHom.comp
      ((scalarBimodule α).tensorMapApp
        ((PresheafOfModules.restrictScalars α).map φ) U).toAddMonoidHom)
    (ψ := (φ.app (op U)).hom.toAddMonoidHom.comp (inducedActionApp α M U).toAddMonoidHom)
    fun V hV r m => by
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_inducedTmul,
        inducedActionApp_tmul, map_smul]
      exact congrArg (HSMul.hSMul r) (PresheafOfModules.naturality_apply φ (homOfLE hV).op m).symm) x

/-- The action `R ⊗_k M ⟶ M`. -/
def inducedAction : induced α ⟶ 𝟭 (PresheafOfModules.{u} R) where
  app M := PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (inducedActionApp α M U.unop).toAddMonoidHom
      naturality := fun _ _ i => AddCommGrpCat.hom_ext
        (AddMonoidHom.ext fun x => inducedActionApp_restrict α M i.unop x) }
    fun U s x => (inducedActionApp α M U.unop).map_smul s x
  naturality _ _ φ := (PresheafOfModules.toPresheaf R).map_injective <| NatTrans.ext <|
    funext fun U => AddCommGrpCat.hom_ext
      (AddMonoidHom.ext fun x => inducedActionApp_map α φ U.unop x)

lemma inducedActionApp_surjective (M : PresheafOfModules.{u} R) (U : Opens Y) :
    Function.Surjective (inducedActionApp α M U) := fun m =>
  ⟨inducedTmul α M (le_refl U) 1 m, by
    rw [inducedActionApp_tmul, one_smul]
    change M.presheaf.map (𝟙 (op U)) m = m
    rw [CategoryTheory.Functor.map_id]
    rfl⟩

instance (M : PresheafOfModules.{u} R) : Epi ((inducedAction α).app M) :=
  PresheafOfModules.epi_of_surjective fun U => inducedActionApp_surjective α M U.unop

/-- The functorial resolution by induced modules `R ⊗_k N`. -/
def inducedResolution : Abelian.LeftResolution (𝟭 (PresheafOfModules.{u} R)) where
  F := induced α
  π := inducedAction α

instance : (inducedResolution α).F.Additive := inferInstanceAs (induced α).Additive

instance : (inducedResolution α).chainComplexFunctor.PreservesZeroMorphisms where
  map_zero M N := (inducedResolution α).chainComplexMap_zero M N

variable {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : constRing Y k ⟶ R.obj)

namespace RelativeBimodule

variable (T : RelativeBimodule f S.obj R.obj)

/-- `M ↦ T ⊗_{f⁻¹R} f⁻¹M` from presheaves of `R`-modules to sheaves of `S`-modules. -/
def sheafTensor : PresheafOfModules.{u} R.obj ⥤ SheafOfModules.{u} S :=
  T.tensor ⋙ PresheafOfModules.sheafification (𝟙 S.obj)

instance : T.sheafTensor.Additive := by
  have := (PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).left_adjoint_additive
  unfold sheafTensor; infer_instance

instance : HasColimitsOfSize.{0, 0} (SheafOfModules.{u} S) := hasColimitsOfSizeShrink.{0, 0, u, u} _

instance (K : HomologicalComplex₂ (SheafOfModules.{u} S) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) :
    K.HasTotal (ComplexShape.up ℤ) := fun j => by infer_instance

/-- The bicomplex with `T` applied to the induced resolution of `K^p` in the column `p`, in
degrees `≤ 0`. -/
def tensorBicomplex : CochainComplex (SheafOfModules.{u} R) ℤ ⥤
    HomologicalComplex₂ (SheafOfModules.{u} S) (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (SheafOfModules.forget R ⋙ (inducedResolution α).chainComplexFunctor ⋙
    ComplexShape.embeddingDownNat.extendFunctor _ ⋙
      T.sheafTensor.mapHomologicalComplex _).mapHomologicalComplex _

/-- `K ↦ T ⊗^L_{f⁻¹R} f⁻¹K` on complexes of sheaves of modules: the total complex of the
bicomplex made from the resolutions of the terms of `K` by modules induced from `k`.
Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities, Definition 6.4; Stacks Project, Tag 06YF.
Convention: the flat resolutions are the functorial ones by `R ⊗_k N`; they are flat for a field `k` acting centrally. -/
def tensorComplex : CochainComplex (SheafOfModules.{u} R) ℤ ⥤
    CochainComplex (SheafOfModules.{u} S) ℤ :=
  tensorBicomplex α T ⋙ HomologicalComplex₂.totalFunctor _ _ _ (ComplexShape.up ℤ)

end RelativeBimodule

end ClassicalLanglands
