import Canon.Lemmas.Algebra.Homology.LeftResolutionSplit
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Augmentation
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Descent
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.TensorHomSheaf

/-!
# Induced modules are acyclic for the derived tensor product

The action `R ⊗_k M ⟶ M` is split for an induced module `M`, hence for coproducts and retracts of
induced modules. The augmented resolution of such a presheaf is contractible, so it stays exact
after tensoring with any relative bimodule. Over a field the terms of the tensored resolution see
only the associated sheaf, so the associated sheaf is acyclic as well.

## Main results

* `ClassicalLanglands.RelativeBimodule.quasiIso_tensorResolutionAugmentation_app_sheafification`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace ClassicalLanglands

namespace DerivedTensor

/-- A functor inverts a map if it takes it, in degree zero, to a quasi-isomorphism. -/
theorem isIso_map_of_quasiIso_single {A B : Type*} [Category A] [HasZeroMorphisms A]
    [HasZeroObject A] [Category B] [HasZeroMorphisms B] [CategoryWithHomology B] [HasZeroObject B]
    (F : A ⥤ B) [F.PreservesZeroMorphisms] {M N : A} (η : M ⟶ N)
    (h : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).map η))) : IsIso (F.map η) := by
  have h' : QuasiIso ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map (F.map η)) :=
    (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app M)
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app N)
      ((HomologicalComplex.singleMapHomologicalComplex F
        (ComplexShape.up ℤ) 0).hom.naturality η).symm)).1 h
  exact (NatIso.isIso_map_iff
    (HomologicalComplex.homologyFunctorSingleIso _ (ComplexShape.up ℤ) 0) (F.map η)).1
      (inferInstanceAs (IsIso (HomologicalComplex.homologyMap
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map (F.map η)) 0)))

/-- If two functors respect the weak equivalences of another, the second inverts, on the terms of
the resolutions, the maps inverted by that one. -/
theorem isIso_map_resolutionTerm {A B D : Type*} [Category A] [Category B] [Category D]
    [Abelian A] [Abelian B] [z : HasZeroMorphisms A] [HasZeroMorphisms D] [HasZeroObject D]
    [CategoryWithHomology D]
    (Λ : CategoryTheory.Abelian.LeftResolution (𝟭 A)) [Λ.F.PreservesZeroMorphisms]
    [Λ.chainComplexFunctor.PreservesZeroMorphisms]
    (a : A ⥤ B) [a.PreservesZeroMorphisms] [a.Additive] [a.PreservesHomology]
    (H : A ⥤ D) [H.PreservesZeroMorphisms]
    (hF : ∀ {K L : CochainComplex A ℤ} (φ : K ⟶ L), QuasiIso ((a.mapHomologicalComplex _).map φ) →
      QuasiIso (((Λ.F ⋙ a).mapHomologicalComplex _).map φ))
    (hH : ∀ {K L : CochainComplex A ℤ} (φ : K ⟶ L), QuasiIso ((a.mapHomologicalComplex _).map φ) →
      QuasiIso (((Λ.F ⋙ H).mapHomologicalComplex _).map φ))
    {M N : A} (η : M ⟶ N) (hη : IsIso (a.map η)) (n : ℕ) :
    IsIso (H.map ((Λ.chainComplexFunctor.map η).f n)) := by
  obtain rfl : z = Preadditive.preadditiveHasZeroMorphisms := Subsingleton.elim _ _
  have hs : QuasiIso ((a.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((HomologicalComplex.single _ _ 0).map η)) :=
    (quasiIso_map_iff_isIso_map _ _).2 fun i => by
      by_cases hi : i = 0
      · subst hi
        exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight
          (HomologicalComplex.homologyFunctorSingleIso _ (ComplexShape.up ℤ) 0) a) η).2 hη
      · have := (HomologicalComplex.exactAt_single_obj _ 0 M i hi).isZero_homology.isIso
          (HomologicalComplex.exactAt_single_obj _ 0 N i hi).isZero_homology
          (HomologicalComplex.homologyMap ((HomologicalComplex.single _ (.up ℤ) 0).map η) i)
        infer_instance
  exact isIso_map_of_quasiIso_single _ η
    (quasiIso_map_resolutionTerm' Λ a H hF hH _ hs n)

/-- If two functors respect the weak equivalences of another, the second inverts, on the
resolutions, the maps inverted by that one. -/
theorem isIso_extendedResolution_map {A B D : Type*} [Category A] [Category B] [Category D]
    [Abelian A] [Abelian B] [z : HasZeroMorphisms A] [Preadditive D] [HasZeroObject D]
    [CategoryWithHomology D]
    (Λ : CategoryTheory.Abelian.LeftResolution (𝟭 A)) [Λ.F.PreservesZeroMorphisms]
    [Λ.chainComplexFunctor.PreservesZeroMorphisms]
    (a : A ⥤ B) [a.PreservesZeroMorphisms] [a.Additive] [a.PreservesHomology]
    (H : A ⥤ D) [H.PreservesZeroMorphisms] [H.Additive]
    (hF : ∀ {K L : CochainComplex A ℤ} (φ : K ⟶ L), QuasiIso ((a.mapHomologicalComplex _).map φ) →
      QuasiIso (((Λ.F ⋙ a).mapHomologicalComplex _).map φ))
    (hH : ∀ {K L : CochainComplex A ℤ} (φ : K ⟶ L), QuasiIso ((a.mapHomologicalComplex _).map φ) →
      QuasiIso (((Λ.F ⋙ H).mapHomologicalComplex _).map φ))
    {M N : A} (η : M ⟶ N) (hη : IsIso (a.map η)) : IsIso ((Λ.extendedResolution H).map η) := by
  obtain rfl : z = Preadditive.preadditiveHasZeroMorphisms := Subsingleton.elim _ _
  have : ∀ q, IsIso (((Λ.extendedResolution H).map η).f q) := fun q => by
    rcases le_or_gt q 0 with hq | hq
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = -(n : ℤ) := ⟨(-q).toNat, by omega⟩
      exact (NatIso.isIso_map_iff (extendEvalIso Λ.chainComplexFunctor H n) η).2
        (isIso_map_resolutionTerm Λ a H hF hH η hη n)
    · have hz : ∀ K : ChainComplex A ℕ,
          IsZero (H.obj ((K.extend ComplexShape.embeddingDownNat).X q)) := fun K =>
        H.map_isZero (K.isZero_extend_X _ q fun n (hn : -(n : ℤ) = q) => by omega)
      exact (hz _).isIso (hz _) _
  exact HomologicalComplex.Hom.isIso_of_components _

/-- `H` of the augmented resolution at the target of a map inverted by `H` and by `H` of the
resolution is a quasi-isomorphism if it is one at the source; stated for any map equal to the
whiskered augmentation. -/
private theorem quasiIso_app_of_mapAugmentation {C A D : Type*} [Category C] [Category A]
    [Category D] [Abelian A] [Preadditive D] [HasZeroObject D] [CategoryWithHomology D] (K : C ⥤ A)
    (Λ : CategoryTheory.Abelian.LeftResolution (𝟭 A)) (H : A ⥤ D) [H.Additive]
    {P Q : C ⥤ CochainComplex D ℤ} (hP : P = K ⋙ Λ.extendedResolution H)
    (hQ : Q = (K ⋙ H) ⋙ HomologicalComplex.single D (ComplexShape.up ℤ) 0) (ν : P ⟶ Q)
    (hν : HEq ν (Functor.whiskerLeft K (Λ.mapAugmentation H))) {M : A} (X : C)
    (η : M ⟶ K.obj X) (hΦ : IsIso ((Λ.extendedResolution H).map η)) (hT : IsIso (H.map η))
    (hM : QuasiIso ((H.mapHomologicalComplex _).map (Λ.extendAugmentation.app M))) :
    QuasiIso (ν.app X) := by
  subst hP hQ
  obtain rfl := eq_of_heq hν
  let e := HomologicalComplex.singleMapHomologicalComplex H (ComplexShape.up ℤ) 0
  have : IsIso ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0 ⋙
      H.mapHomologicalComplex _).map η) :=
    (NatIso.isIso_map_iff e η).2 (Functor.map_isIso (HomologicalComplex.single D _ 0) (H.map η))
  change QuasiIso ((H.mapHomologicalComplex _).map (Λ.extendAugmentation.app (K.obj X)) ≫
    e.hom.app (K.obj X))
  have h : QuasiIso ((H.mapHomologicalComplex _).map (Λ.extendAugmentation.app (K.obj X))) := by
    refine (quasiIso_iff_comp_left ((Λ.extendedResolution H).map η) _).1 ?_
    rw [show (Λ.extendedResolution H).map η ≫
        (H.mapHomologicalComplex _).map (Λ.extendAugmentation.app (K.obj X)) = _ from
      (Functor.whiskerRight Λ.extendAugmentation (H.mapHomologicalComplex _)).naturality η]
    change QuasiIso ((H.mapHomologicalComplex _).map (Λ.extendAugmentation.app M) ≫ _)
    infer_instance
  infer_instance

end DerivedTensor

section

variable {Y : TopCat.{u}} {k : Type u} [CommRing k] {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}
  (α : constRing Y k ⟶ R)

open DerivedTensor in
/-- The `k`-linear map `m ↦ 1 ⊗ m`. -/
def inducedUnit (M : PresheafOfModules.{u} R) :
    (PresheafOfModules.restrictScalars α).obj M ⟶
      (PresheafOfModules.restrictScalars α).obj ((induced α).obj M) :=
  PresheafOfModules.homMk
    { app := fun V => AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun m : M.obj (op V.unop) => oneTmul α M (V := V.unop) le_rfl m)
          fun m n => oneTmul_add α M le_rfl m n)
      naturality := fun _ _ j => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun m =>
        ((restrict_oneTmul α M j.unop le_rfl m).trans
          (oneTmul_map α M le_rfl j.unop m).symm).symm }
    fun V c m => ((smul_oneTmul α M (V := V.unop) le_rfl _ m).trans
      (scalar_oneTmul α M le_rfl c m)).symm

open DerivedTensor in
lemma inducedActionApp_oneTmul (M : PresheafOfModules.{u} R) {U V : Opens Y} (hV : U ≤ V)
    (r : R.obj (op U)) (m : M.obj (op V)) :
    inducedActionApp α ((induced α).obj M) U
      (inducedTmul α ((induced α).obj M) hV r (oneTmul α M le_rfl m)) = inducedTmul α M hV r m :=
  (inducedActionApp_tmul α ((induced α).obj M) hV r (oneTmul α M le_rfl m)).trans
    ((congrArg (HSMul.hSMul r) (restrict_oneTmul α M (homOfLE hV) le_rfl m)).trans
      (smul_oneTmul α M hV r m))

/-- The section of the action on an induced module. -/
def inducedSection (M : PresheafOfModules.{u} R) :
    (induced α).obj M ⟶ (induced α).obj ((induced α).obj M) :=
  (scalarBimodule α).tensor.map (inducedUnit α M)

open DerivedTensor in
lemma inducedSection_app_tmul (M : PresheafOfModules.{u} R) {U V : Opens Y} (hV : U ≤ V)
    (r : R.obj (op U)) (m : M.obj (op V)) :
    (scalarBimodule α).tensorMapApp (inducedUnit α M) U (inducedTmul α M hV r m) =
      inducedTmul α ((induced α).obj M) hV r (oneTmul α M le_rfl m) :=
  (scalarBimodule α).tensorMapApp_tmul (inducedUnit α M) _ _ _

open DerivedTensor in
/-- The action on an induced module is a split epimorphism. -/
theorem isSplitEpi_inducedAction_app_induced (M : PresheafOfModules.{u} R) :
    IsSplitEpi ((inducedAction α).app ((induced α).obj M)) :=
  ⟨⟨⟨inducedSection α M, (PresheafOfModules.toPresheaf R).map_injective <| NatTrans.ext <| funext
    fun U => AddCommGrpCat.hom_ext <| inducedTmul_ext α
      (φ := (inducedActionApp α ((induced α).obj M) U.unop).toAddMonoidHom.comp
        ((scalarBimodule α).tensorMapApp (inducedUnit α M) U.unop).toAddMonoidHom)
      (ψ := AddMonoidHom.id _)
      fun _ hV r m => (congrArg (inducedActionApp α ((induced α).obj M) U.unop)
        (inducedSection_app_tmul α M hV r m)).trans (inducedActionApp_oneTmul α M hV r m)⟩⟩⟩

end

namespace RelativeBimodule

variable {X Y : TopCat.{u}} {k : Type u} [Field k] {f : X ⟶ Y}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : constRing Y k ⟶ R.obj)
  (T : RelativeBimodule f S.obj R.obj)

/-- The tensored resolution inverts the map to the associated sheaf. -/
theorem isIso_tensoredResolution_map {M N : PresheafOfModules.{u} R.obj} (η : M ⟶ N)
    (hη : IsIso ((PresheafOfModules.sheafification (𝟙 R.obj)).map η)) :
    IsIso (((inducedResolution α).extendedResolution T.sheafTensor).map η) :=
  DerivedTensor.isIso_extendedResolution_map (inducedResolution α)
    (PresheafOfModules.sheafification (𝟙 R.obj)) T.sheafTensor
    (fun ψ hψ => DerivedTensor.quasiIso_sheafification_tensor_map α (scalarBimodule α) ψ hψ)
    (fun ψ hψ => (DerivedTensor.quasiIso_map_iff_of_natIso (DerivedTensor.coverTensorIso α T) ψ).1
      (DerivedTensor.quasiIso_sheafification_tensor_map α (DerivedTensor.restrictAct α T) ψ hψ))
    η hη

/-- The map of a presheaf to the associated sheaf becomes invertible after sheafification. -/
lemma isIso_sheafification_map_unit (M : PresheafOfModules.{u} R.obj) :
    IsIso ((PresheafOfModules.sheafification (𝟙 R.obj)).map
      ((PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)).unit.app M)) :=
  IsIso.of_isIso_fac_right
    ((PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)).left_triangle_components M)

/-- The associated sheaf of a presheaf with split action is acyclic for `T`. -/
theorem quasiIso_tensorResolutionAugmentation_app_sheafification
    (M : PresheafOfModules.{u} R.obj) (hM : IsSplitEpi ((inducedAction α).app M)) :
    QuasiIso ((tensorResolutionAugmentation α T).app
      ((PresheafOfModules.sheafification (𝟙 R.obj)).obj M)) := by
  let η : M ⟶ (SheafOfModules.forget R).obj ((PresheafOfModules.sheafification (𝟙 R.obj)).obj M) :=
    (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)).unit.app M
  have hη : IsIso ((PresheafOfModules.sheafification (𝟙 R.obj)).map η) :=
    isIso_sheafification_map_unit M
  have hT : IsIso (T.sheafTensor.map η) :=
    (NatIso.isIso_map_iff T.tensorSheafifyIso η).1 (Functor.map_isIso
      (SheafOfModules.forget R ⋙ T.tensor ⋙ PresheafOfModules.sheafification (𝟙 S.obj))
      ((PresheafOfModules.sheafification (𝟙 R.obj)).map η))
  exact DerivedTensor.quasiIso_app_of_mapAugmentation (SheafOfModules.forget R)
    (inducedResolution α) T.sheafTensor (P := tensorResolution α T) rfl
    (Q := T.sheafTensorOnSheaves ⋙ HomologicalComplex.single _ (ComplexShape.up ℤ) 0) rfl
    (tensorResolutionAugmentation α T) HEq.rfl
    ((PresheafOfModules.sheafification (𝟙 R.obj)).obj M) η
    (isIso_tensoredResolution_map α T η hη) hT
    ((inducedResolution α).quasiIso_map_extendAugmentation_app
      (isSplitEpi_inducedAction_app_induced α) M hM T.sheafTensor)

end RelativeBimodule

end ClassicalLanglands
