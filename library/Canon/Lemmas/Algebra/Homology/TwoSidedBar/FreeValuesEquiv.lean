/-
Values of the tensor product with a bimodule with free values.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.FreeValues

/-!
# Values of the tensor product with a bimodule with free values

If `A ↦ K A B` is free on elements `u i` at `a i`, the value at `B` of `M ⊗ K` is the sum of the
values `M (a i)`, by `x ↦ x ⊗ u i`.

## Main results

* `CategoryTheory.Linear.RightModule.bijective_basisMap`
-/

universe v

open CategoryTheory Limits TensorProduct DirectSum

noncomputable section

namespace CategoryTheory.Linear.RightModule

variable {k : Type v} [CommRing k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]
  (K : PreBimodule k C D) [IsLinearBimodule K]

/-- An element of a sum in the tensor product. -/
abbrev tensorMk (M : RightModule k C) (A : C) (B : D) :
    M.obj.obj A ⊗[k] (K.obj (Opposite.op A)).obj.obj B →ₗ[k] ((tensorWith K).obj M).obj.obj B :=
  (((tensorProj K).app M).hom.app B).hom ∘ₗ incl (fun A => K.obj (Opposite.op A)) M A B

theorem tensorMk_map {M N : RightModule k C} (φ : M ⟶ N) (A : C) (B : D) (x : M.obj.obj A)
    (y : (K.obj (Opposite.op A)).obj.obj B) :
    ((tensorWith K).map φ).hom.app B (tensorMk K M A B (x ⊗ₜ y)) =
      tensorMk K N A B (φ.hom.app A x ⊗ₜ y) := by
  refine (ConcreteCategory.congr_hom (congrArg (fun g => g.hom.app B) ((tensorProj K).naturality φ))
    (incl (fun A => K.obj (Opposite.op A)) M A B (x ⊗ₜ y))).symm.trans ?_
  exact congrArg (((tensorProj K).app N).hom.app B)
    (familySum_map_app_incl (fun A => K.obj (Opposite.op A)) φ A B x y)

/-- In the tensor product a morphism of `C` may be moved from one factor to the other. -/
theorem tensorMk_balanced (M : RightModule k C) {A A' : C} (f : A ⟶ A') (B : D)
    (x : M.obj.obj A) (y : (K.obj (Opposite.op A')).obj.obj B) :
    tensorMk K M A B (x ⊗ₜ (K.map f.op).hom.app B y) =
      tensorMk K M A' B (M.obj.map f x ⊗ₜ y) := by
  have h : ((tensorProj K).app M).hom.app B ((tensorRel K M).hom.app B
      (incl _ ((freeCover k C).obj M) A' B (incl (corep k) M A A' (x ⊗ₜ f) ⊗ₜ y))) = 0 :=
    ConcreteCategory.congr_hom
      (congrArg (fun g => g.hom.app B) (tensorRel_comp_tensorProj K M)) _
  change ((tensorProj K).app M).hom.app B (((actMap K M).hom.app B _) -
    ((bimoduleSum K).map (AugmentedResolution.aug (freeCounit k C) M)).hom.app B _) = 0 at h
  rw [map_sub, sub_eq_zero] at h
  erw [actAt_incl, familySum_map_app_incl, freeCounit_app_incl] at h
  exact h

variable {B : D} {ι : Type v} [DecidableEq ι] (a : ι → C)
  (u : ∀ i, (K.obj (Opposite.op (a i))).obj.obj B)

/-- `x ↦ x ⊗ u i` on the sum of the values at the `a i`. -/
def basisMap (M : RightModule k C) :
    (⨁ i, M.obj.obj (a i)) →ₗ[k] ((tensorWith K).obj M).obj.obj B :=
  DirectSum.toModule k ι _ fun i => tensorMk K M (a i) B ∘ₗ (TensorProduct.mk k _ _).flip (u i)

theorem basisMap_lof (M : RightModule k C) (i : ι) (x : M.obj.obj (a i)) :
    basisMap K a u M (DirectSum.lof k ι _ i x) = tensorMk K M (a i) B (x ⊗ₜ u i) := by
  unfold basisMap
  erw [DirectSum.toModule_lof]
  rfl

variable (hu : ∀ A : C, Function.Bijective (DirectSum.toModule k ι
  ((K.obj (Opposite.op A)).obj.obj B)
  fun i => (leftActLin K A (a i) B).comp ((TensorProduct.mk k _ _).flip (u i))))

include hu

/-- **The value of the tensor product is the sum of the values at the basis objects.** -/
theorem bijective_basisMap (M : RightModule k C) : Function.Bijective (basisMap K a u M) := by
  classical
  let e : ∀ A : C, (⨁ i, (A ⟶ a i)) ≃ₗ[k] (K.obj (Opposite.op A)).obj.obj B :=
    fun A => LinearEquiv.ofBijective _ (hu A)
  have he : ∀ (A : C) (i : ι) (f : A ⟶ a i),
      e A (DirectSum.lof k ι _ i f) = (K.map f.op).hom.app B (u i) := fun A i f => by
    show DirectSum.toModule k ι _ _ (DirectSum.lof k ι (fun i => A ⟶ a i) i f) = _
    rw [DirectSum.toModule_lof]
    rfl
  let ψ : ((bimoduleSum K).obj M).obj.obj B →ₗ[k] ⨁ i, M.obj.obj (a i) :=
    DirectSum.toModule k C _ fun A => (DirectSum.lmap fun i => actLin M A (a i)) ∘ₗ
      (TensorProduct.directSumRight k k (M.obj.obj A) fun i => (A ⟶ a i)).toLinearMap ∘ₗ
        (e A).symm.toLinearMap.lTensor (M.obj.obj A)
  have hψ (A : C) (i : ι) (f : A ⟶ a i) (x : M.obj.obj A) :
      ψ (incl _ M A B (x ⊗ₜ (K.map f.op).hom.app B (u i))) =
        DirectSum.lof k ι _ i (M.obj.map f x) := by
    show DirectSum.toModule k C _ _ (DirectSum.lof k C _ A _) = _
    rw [← he A i f, DirectSum.toModule_lof]
    show DirectSum.lmap (fun i => actLin M A (a i)) (TensorProduct.directSumRight k k (M.obj.obj A)
      (fun i => (A ⟶ a i)) (x ⊗ₜ (e A).symm (e A (DirectSum.lof k ι _ i f)))) = _
    erw [LinearEquiv.symm_apply_apply, TensorProduct.directSumRight_tmul_lof, DirectSum.lmap_lof]
    rfl
  refine ⟨?_, ?_⟩
  · have hrel : ψ ∘ₗ ((tensorRel K M).hom.app B).hom = 0 := by
      refine freeValues_hom_ext K _ he fun A i g z => ?_
      have key : (ψ ∘ₗ ((tensorRel K M).hom.app B).hom ∘ₗ
          incl _ ((freeCover k C).obj M) A B) ∘ₗ
          (TensorProduct.mk k _ _).flip ((K.map g.op).hom.app B (u i)) = 0 := by
        refine DirectSum.linearMap_ext k fun A' => TensorProduct.ext' fun x f => ?_
        change A' ⟶ A at f
        show ψ (((actMap K M).hom.app B _) -
          ((bimoduleSum K).map (AugmentedResolution.aug (freeCounit k C) M)).hom.app B
            (incl _ _ A B (incl (corep k) M A' A (x ⊗ₜ f) ⊗ₜ _))) = 0
        rw [map_sub, sub_eq_zero]
        refine (congrArg ψ ((actAt_incl K M A' A B x f _).trans
          (congrArg (fun y => incl _ M A' B (x ⊗ₜ y)) (ConcreteCategory.congr_hom
            (congrArg (fun φ => φ.hom.app B) (K.map_comp g.op f.op)) (u i)).symm))).trans ?_
        refine (hψ A' i (f ≫ g) x).trans ?_
        erw [familySum_map_app_incl, freeCounit_app_incl]
        refine Eq.trans ?_ (hψ A i g (M.obj.map f x)).symm
        exact congrArg _ (ConcreteCategory.congr_hom (M.obj.map_comp f g) x)
      exact LinearMap.congr_fun key z
    have hsec : ψ ∘ₗ (DirectSum.toModule k ι _ fun i =>
        incl (fun A => K.obj (Opposite.op A)) M (a i) B ∘ₗ
          (TensorProduct.mk k _ _).flip (u i)) = LinearMap.id := by
      refine DirectSum.linearMap_ext k fun i => LinearMap.ext fun x => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.toModule_lof]
      have h := hψ (a i) i (𝟙 (a i)) x
      rw [show M.obj.map (𝟙 (a i)) x = x from
        ConcreteCategory.congr_hom (M.obj.map_id (a i)) x,
        show (K.map (𝟙 (a i)).op).hom.app B (u i) = u i from ConcreteCategory.congr_hom
          (congrArg (fun φ => φ.hom.app B) (K.map_id (Opposite.op (a i)))) (u i)] at h
      exact h
    refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    obtain ⟨r, hr⟩ := (ShortComplex.moduleCat_exact_iff _).1 (exact_map_tensorRel K B M)
      (DirectSum.toModule k ι _ (fun i => incl (fun A => K.obj (Opposite.op A)) M (a i) B ∘ₗ
        (TensorProduct.mk k _ _).flip (u i)) c) (by
      refine Eq.trans ?_ hc
      refine LinearMap.congr_fun (f := (((tensorProj K).app M).hom.app B).hom ∘ₗ
        DirectSum.toModule k ι _ (fun i => incl (fun A => K.obj (Opposite.op A)) M (a i) B ∘ₗ
          (TensorProduct.mk k _ _).flip (u i))) ?_ c
      refine DirectSum.linearMap_ext k fun i => LinearMap.ext fun x => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.toModule_lof,
        basisMap_lof]
      rfl)
    exact (LinearMap.congr_fun hsec c).symm.trans
      ((congrArg ψ hr.symm).trans (LinearMap.congr_fun hrel r))
  · intro t
    have hsurj : Function.Surjective ((valueAt k B).map ((tensorProj K).app M)) :=
      (ModuleCat.epi_iff_surjective _).1 inferInstance
    obtain ⟨z, rfl⟩ := hsurj t
    have key : (((tensorProj K).app M).hom.app B).hom =
        basisMap K a u M ∘ₗ ψ := by
      refine freeValues_hom_ext K _ he fun A i f x => ?_
      refine (tensorMk_balanced K M f B x (u i)).trans ?_
      exact ((basisMap_lof K a u M i (M.obj.map f x)).symm.trans
        (congrArg (basisMap K a u M) (hψ A i f x).symm))
    exact ⟨ψ z, (LinearMap.congr_fun key z).symm⟩

omit hu in
/-- It is natural in the module. -/
theorem basisMap_naturality {M N : RightModule k C} (φ : M ⟶ N) (i : ι) (x : M.obj.obj (a i)) :
    ((tensorWith K).map φ).hom.app B (basisMap K a u M (DirectSum.lof k ι _ i x)) =
      basisMap K a u N (DirectSum.lof k ι _ i (φ.hom.app (a i) x)) := by
  rw [basisMap_lof, basisMap_lof]
  exact tensorMk_map K φ (a i) B x (u i)

end CategoryTheory.Linear.RightModule

end
