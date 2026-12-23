/-
The tensor product with a bimodule represented by a functor.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.FreeValues

/-!
# The tensor product with a bimodule represented by a functor

If the values `K A B` of a bimodule from `C` to `D` are the morphisms `A ⟶ F B` for a linear
functor `F : D ⥤ C`, naturally in both variables, then the values of `K` are free on one
generator and the tensor product with `K` is restriction along `F`, also on derived categories.

## Main results

* `CategoryTheory.Linear.RightModule.tensorWithIsoRestrict`
* `CategoryTheory.Linear.RightModule.derivedTotalisationIsoRestrict`
-/

universe v

open CategoryTheory Limits TensorProduct DirectSum ComplexShape

noncomputable section

namespace CategoryTheory.Linear.RightModule

variable {k : Type v} [CommRing k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]
  {K : PreBimodule k C D} [IsLinearBimodule K] {F : D ⥤ C} [F.Additive] [F.Linear k]
  (e : ∀ A B, (A ⟶ F.obj B) ≃ₗ[k] (K.obj (Opposite.op A)).obj.obj B)

/-- The generator of the values at `B`. -/
abbrev repGen (B : D) : (K.obj (Opposite.op (F.obj B))).obj.obj B :=
  e (F.obj B) B (𝟙 _)

variable (he : ∀ {A' A : C} (h : A' ⟶ A) (B : D) (f : A ⟶ F.obj B),
  e A' B (h ≫ f) = (K.map h.op).hom.app B (e A B f))

include he in
omit [IsLinearBimodule K] [F.Additive] [F.Linear k] in
theorem map_repGen {A : C} {B : D} (f : A ⟶ F.obj B) :
    (K.map f.op).hom.app B (repGen e B) = e A B f :=
  (he f B (𝟙 _)).symm.trans (by rw [Category.comp_id])

include he in
omit [F.Additive] [F.Linear k] in
/-- The values of such a bimodule are free on one generator. -/
theorem hasFreeValues_of_representable : HasFreeValues K where
  exists_basis B := by
    refine ⟨PUnit, inferInstance, fun _ => F.obj B, fun _ => repGen e B, fun A => ?_⟩
    let φ : (⨁ _ : PUnit.{v + 1}, (A ⟶ F.obj B)) →ₗ[k] (K.obj (Opposite.op A)).obj.obj B :=
      (e A B).toLinearMap ∘ₗ DirectSum.toModule k PUnit _ fun _ => LinearMap.id
    have hφ : Function.Bijective φ :=
      ((e A B).bijective).comp (DirectSum.lid k (A ⟶ F.obj B) PUnit).bijective
    convert hφ using 1
    refine congrArg DFunLike.coe (DirectSum.linearMap_ext k fun i => LinearMap.ext fun f => ?_)
    simp only [φ, LinearMap.comp_apply]
    erw [DirectSum.toModule_lof, DirectSum.toModule_lof]
    exact map_repGen e he f

/-- The action of the representing morphisms on a module, at `B`. -/
def repDesc (M : RightModule k C) (B : D) :
    ((bimoduleSum K).obj M).obj.obj B →ₗ[k] M.obj.obj (F.obj B) := by
  classical
  exact DirectSum.toModule k C _ fun A =>
    actLin M A (F.obj B) ∘ₗ (e A B).symm.toLinearMap.lTensor (M.obj.obj A)

omit [IsLinearBimodule K] [F.Additive] [F.Linear k] in
theorem repDesc_incl (M : RightModule k C) (A : C) (B : D) (x : M.obj.obj A)
    (y : (K.obj (Opposite.op A)).obj.obj B) :
    repDesc e M B (incl (fun A => K.obj (Opposite.op A)) M A B (x ⊗ₜ y)) =
      M.obj.map ((e A B).symm y) x := by
  classical
  unfold repDesc incl
  erw [DirectSum.toModule_lof]
  rfl

variable (he' : ∀ (A : C) {B B' : D} (g : B ⟶ B') (f : A ⟶ F.obj B),
  e A B' (f ≫ F.map g) = (K.obj (Opposite.op A)).obj.map g (e A B f))

include he' in
omit [IsLinearBimodule K] [F.Additive] [F.Linear k] in
theorem repDesc_naturality (M : RightModule k C) {B B' : D} (g : B ⟶ B') :
    repDesc e M B' ∘ₗ (((bimoduleSum K).obj M).obj.map g).hom =
      (M.obj.map (F.map g)).hom ∘ₗ repDesc e M B := by
  classical
  refine DirectSum.linearMap_ext k fun A => TensorProduct.ext' fun x y => ?_
  show repDesc e M B' (((bimoduleSum K).obj M).obj.map g (incl _ M A B (x ⊗ₜ y))) =
    M.obj.map (F.map g) (repDesc e M B (incl _ M A B (x ⊗ₜ y)))
  erw [familySum_map_incl, repDesc_incl, repDesc_incl]
  have h : (e A B').symm ((K.obj (Opposite.op A)).obj.map g y) = (e A B).symm y ≫ F.map g := by
    rw [LinearEquiv.symm_apply_eq, he', LinearEquiv.apply_symm_apply]
  rw [h]
  exact ConcreteCategory.congr_hom (M.obj.map_comp _ _) x

/-- The action of the representing morphisms. -/
def repAct : bimoduleSum K ⟶ restrict (k := k) F where
  app M := ObjectProperty.homMk
    { app := fun B => ModuleCat.ofHom (repDesc e M B)
      naturality := fun B B' g => ModuleCat.hom_ext (repDesc_naturality e he' M g) }
  naturality {M N} φ := familySum_hom_ext fun A B x y => by
    show repDesc e N B (((bimoduleSum K).map φ).hom.app B (incl _ M A B (x ⊗ₜ y))) =
      φ.hom.app (F.obj B) (repDesc e M B (incl _ M A B (x ⊗ₜ y)))
    erw [familySum_map_app_incl, repDesc_incl, repDesc_incl]
    exact (ConcreteCategory.congr_hom (φ.hom.naturality ((e A B).symm y)) x).symm

include he in
theorem tensorRel_comp_repAct (M : RightModule k C) :
    tensorRel K M ≫ (repAct e he').app M = 0 := by
  rw [Preadditive.sub_comp, sub_eq_zero]
  refine freeCover_hom_ext K fun A' A B x f y => ?_
  show repDesc e M B (actAt K M B
      (incl _ _ A B (incl (corep k) M A' A (x ⊗ₜ f) ⊗ₜ y))) =
    repDesc e M B (((bimoduleSum K).map ((freeCounit k C).app M)).hom.app B
      (incl _ _ A B (incl (corep k) M A' A (x ⊗ₜ f) ⊗ₜ y)))
  refine (congrArg (repDesc e M B) (actAt_incl K M A' A B x f y)).trans ?_
  refine Eq.trans ?_ (congrArg (repDesc e M B) ((familySum_map_app_incl
    (fun A => K.obj (Opposite.op A)) ((freeCounit k C).app M) A B _ y).trans
      (congrArg (fun z => incl (fun A => K.obj (Opposite.op A)) M A B (z ⊗ₜ[k] y))
        (freeCounit_app_incl M A' A x f)))).symm
  rw [repDesc_incl, repDesc_incl]
  have h : (e A' B).symm ((K.map f.op).hom.app B y) = f ≫ (e A B).symm y := by
    rw [LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]
  rw [h]
  exact ConcreteCategory.congr_hom (M.obj.map_comp _ _) x

/-- The comparison of the tensor product with restriction. -/
def repTensorMap : tensorWith K ⟶ restrict (k := k) F where
  app M := cokernel.desc _ ((repAct e he').app M) (tensorRel_comp_repAct e he he' M)
  naturality {M N} φ := (cancel_epi ((tensorProj K).app M)).1 <| by
    erw [← Category.assoc, ← (tensorProj K).naturality, Category.assoc, cokernel.π_desc,
      ← Category.assoc, cokernel.π_desc, (repAct e he').naturality φ]

theorem tensorProj_repTensorMap (M : RightModule k C) :
    (tensorProj K).app M ≫ (repTensorMap e he he').app M = (repAct e he').app M :=
  cokernel.π_desc _ _ _

end CategoryTheory.Linear.RightModule

namespace CategoryTheory.Linear.RightModule

variable {k : Type v} [Field k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]
  {K : PreBimodule k C D} [IsLinearBimodule K] {F : D ⥤ C} [F.Additive] [F.Linear k]
  (e : ∀ A B, (A ⟶ F.obj B) ≃ₗ[k] (K.obj (Opposite.op A)).obj.obj B)
  (he : ∀ {A' A : C} (h : A' ⟶ A) (B : D) (f : A ⟶ F.obj B),
    e A' B (h ≫ f) = (K.map h.op).hom.app B (e A B f))
  (he' : ∀ (A : C) {B B' : D} (g : B ⟶ B') (f : A ⟶ F.obj B),
    e A B' (f ≫ F.map g) = (K.obj (Opposite.op A)).obj.map g (e A B f))

theorem bijective_repTensorMap (M : RightModule k C) (B : D) :
    Function.Bijective ((valueAt k B).map ((repTensorMap e he he').app M)) := by
  let T := (valueAt k B).map ((repTensorMap e he he').app M)
  let π := (valueAt k B).map ((tensorProj K).app M)
  let s : M.obj.obj (F.obj B) → (valueAt k B).obj ((bimoduleSum K).obj M) := fun x =>
    incl (fun A => K.obj (Opposite.op A)) M (F.obj B) B (x ⊗ₜ repGen e B)
  have hTπ (z : (valueAt k B).obj ((bimoduleSum K).obj M)) : T (π z) = repDesc e M B z :=
    ConcreteCategory.congr_hom
      (congrArg (valueAt k B).map (tensorProj_repTensorMap e he he' M)) z
  have hTs (x : M.obj.obj (F.obj B)) : T (π (s x)) = x := by
    rw [hTπ]
    show repDesc e M B (incl _ M _ B (x ⊗ₜ repGen e B)) = x
    rw [repDesc_incl, LinearEquiv.symm_apply_apply]
    exact ConcreteCategory.congr_hom (M.obj.map_id _) x
  have hL : π.hom ∘ₗ incl (fun A => K.obj (Opposite.op A)) M (F.obj B) B ∘ₗ
      (TensorProduct.mk k _ _).flip (repGen e B) ∘ₗ repDesc e M B = π.hom := by
    classical
    refine DirectSum.linearMap_ext k fun A => TensorProduct.ext' fun x y => ?_
    show π (s (repDesc e M B (incl _ M A B (x ⊗ₜ y)))) = π (incl _ M A B (x ⊗ₜ y))
    rw [repDesc_incl]
    let f := (e A B).symm y
    have hy : (K.map f.op).hom.app B (repGen e B) = y := by
      rw [map_repGen e he]; exact (e A B).apply_symm_apply y
    have h0 := ConcreteCategory.congr_hom
      (congrArg (valueAt k B).map (tensorRel_comp_tensorProj K M))
      (incl (fun A => K.obj (Opposite.op A)) ((freeCover k C).obj M) (F.obj B) B
        (incl (corep k) M A (F.obj B) (x ⊗ₜ f) ⊗ₜ repGen e B))
    change π ((actMap K M).hom.app B _ - ((bimoduleSum K).map
      (AugmentedResolution.aug (freeCounit k C) M)).hom.app B _) = 0 at h0
    erw [bimoduleAct_app_incl, familySum_map_app_incl, freeCounit_app_incl, hy, map_sub,
      sub_eq_zero] at h0
    exact h0.symm
  have hsT (z : (valueAt k B).obj ((bimoduleSum K).obj M)) : π (s (T (π z))) = π z := by
    rw [hTπ]
    exact LinearMap.congr_fun hL z
  refine ⟨fun a b hab => ?_, fun x => ⟨π (s x), hTs x⟩⟩
  have hsurj : Function.Surjective π :=
    (ModuleCat.epi_iff_surjective _).1 (inferInstanceAs (Epi ((valueAt k B).map _)))
  obtain ⟨a, rfl⟩ := hsurj a
  obtain ⟨b, rfl⟩ := hsurj b
  rw [← hsT a, ← hsT b]
  exact congrArg (fun x => π (s x)) hab

/-- **The tensor product with a bimodule represented by a functor is restriction along it.** -/
def tensorWithIsoRestrict : tensorWith K ≅ restrict (k := k) F :=
  have : ∀ M, IsIso ((repTensorMap e he he').app M) := fun M => by
    have : ∀ B, IsIso ((valueAt k B).map ((repTensorMap e he he').app M)) := fun B =>
      (ConcreteCategory.isIso_iff_bijective _).2 (bijective_repTensorMap e he he' M B)
    exact (jointlyReflectIsomorphisms_valueAt (k := k) (D := D)).isIso _
  have : IsIso (repTensorMap e he he') := NatIso.isIso_of_isIso_app _
  asIso (repTensorMap e he he')

/-- **The derived tensor product with a bimodule represented by a functor is restriction along
it.** -/
def derivedTotalisationIsoRestrict [HasDerivedCategory (RightModule k C)]
    [HasDerivedCategory (RightModule k D)] :
    HomologicalComplex₂.derivedTotalisation (bar K) (isInvertedBy_totalisation_bar K) ≅
      (restrict (k := k) F).mapDerivedCategory :=
  have := hasFreeValues_of_representable e he
  derivedTotalisationBarIso K ≪≫
    Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ (up ℤ))
      ((tensorWith K).mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q)
      ((restrict (k := k) F).mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q) _ _
      (Functor.isoWhiskerRight
        (NatIso.mapHomologicalComplex (tensorWithIsoRestrict e he he') (up ℤ)) DerivedCategory.Q)

end CategoryTheory.Linear.RightModule

end
