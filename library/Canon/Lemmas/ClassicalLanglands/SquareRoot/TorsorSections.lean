/-
A torsor over an affine open set as a comodule algebra.
-/
import Canon.Lemmas.ClassicalLanglands.SquareRoot.PullbackSections
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorAction
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorDescent

/-!
# A torsor over an affine open set

Let `π : P → Y` with action `α` be a torsor under `G = Spec H` and `U ⊆ Y` affine. The functions
`B` on `π⁻¹ U` are a faithfully flat algebra over the functions `A` on `U`, with the coaction
`ρ : B → B ⊗ H` given by `α`, coassociative, counital, and with bijective shear map. The
equivariant sections over `U` are the equivariant elements of `B ⊗ V`.

## Main results

* `ClassicalLanglands.IsTorsorAction.coactionMap` and its laws
* `ClassicalLanglands.IsTorsorAction.mem_equivariantSections_iff`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TensorProduct AlgebraicGeometry WithConv

namespace ClassicalLanglands

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)

/-- Functions on `U` pulled back to `π⁻¹ U`. -/
def baseMap (U : Y.Opens) : overSections f U →ₐ[k] totalSections f π U :=
  overMap π rfl le_rfl

theorem baseMap_apply (U : Y.Opens) (r : overSections f U) :
    baseMap f π U r = (π.app U).hom r := by
  rw [Scheme.Hom.app_eq_appLE]
  rfl

/-- The functions on `π⁻¹ U` as an algebra over the functions on `U`. -/
@[instance_reducible]
def totalAlgebra (U : Y.Opens) : Algebra (overSections f U) (totalSections f π U) :=
  (baseMap f π U).toRingHom.toAlgebra

attribute [local instance] totalAlgebra

instance (U : Y.Opens) : IsScalarTower k (overSections f U) (totalSections f π U) :=
  .of_algebraMap_eq fun r => ((baseMap f π U).commutes r).symm

/-- Functions on `G` pulled back to `P × G`, from the sections of the scheme `Spec H`. -/
def sndMap (U : Y.Opens) :
    overSections (Spec.map (CommRingCat.ofHom (algebraMap k H))) (⊤ : (Spec (.of H)).Opens) →ₐ[k]
      productSections (H := H) f π U :=
  overMap (pullback.snd _ _) pullback.condition.symm le_top

/-- The map `B ⊗ H → Γ(π⁻¹ U × G)`. -/
def productLift (U : Y.Opens) :
    totalSections f π U ⊗[k] H →ₐ[k] productSections (H := H) f π U :=
  Algebra.TensorProduct.lift (projMap f π U) (groupMap f π U) fun _ _ => Commute.all _ _

theorem bijective_toSpecSections : Function.Bijective (toSpecSections (k := k) H) :=
  ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of H)).inv

/-- The functions on `π⁻¹ U × G` are `B ⊗ H` for affine `π` and `U`. -/
theorem bijective_productLift [IsAffineHom π] {U : Y.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (productLift (H := H) f π U) := by
  let sH := Spec.map (CommRingCat.ofHom (algebraMap k H))
  let : Algebra k Γ(P, π ⁻¹ᵁ U) := (totalSections f π U).algebra
  let : Algebra k Γ(Spec (.of H), ⊤) := (overSections sH ⊤).algebra
  let : Algebra k Γ(pullback (π ≫ f) sH, pullback.fst (π ≫ f) sH ⁻¹ᵁ (π ⁻¹ᵁ U)) :=
    (productSections (H := H) f π U).algebra
  have h : Function.Bijective (Algebra.TensorProduct.lift (projMap (H := H) f π U)
      (sndMap f π U) fun _ _ => Commute.all _ _) :=
    bijective_lift_sections (IsPullback.of_hasPullback (π ≫ f) sH) (US := ⊤)
      (UT := ⊤) (UX := π ⁻¹ᵁ U)
      (UY := pullback.fst (π ≫ f) sH ⁻¹ᵁ (π ⁻¹ᵁ U))
      (isAffineOpen_top _) (isAffineOpen_top _) (hU.preimage π) le_top le_top (by simp)
      (Scheme.ΓSpecIso (.of k)).symm rfl rfl (projMap f π U) (sndMap f π U) rfl rfl
  have e : productLift (H := H) f π U = (Algebra.TensorProduct.lift (projMap f π U)
      (sndMap f π U) fun _ _ => Commute.all _ _).comp
        (Algebra.TensorProduct.map (AlgHom.id k _) (toSpecSections H)) :=
    Algebra.TensorProduct.ext' fun a b => by simp [productLift, groupMap, sndMap]
  rw [e]
  exact h.comp (TensorProduct.map_bijective Function.bijective_id bijective_toSpecSections)

variable (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π)

/-- The isomorphism `B ⊗ H ≅ Γ(π⁻¹ U × G)`. -/
def productEquiv [IsAffineHom π] {U : Y.Opens} (hU : IsAffineOpen U) :
    totalSections f π U ⊗[k] H ≃ₐ[k] productSections (H := H) f π U :=
  AlgEquiv.ofBijective (productLift f π U) (bijective_productLift f π hU)

/-- The coaction of `H` on the functions on `π⁻¹ U` given by the action. -/
def coactionMap [IsAffineHom π] {U : Y.Opens} (hU : IsAffineOpen U) :
    totalSections f π U →ₐ[overSections f U] totalSections f π U ⊗[k] H :=
  { ((productEquiv f π hU).symm.toAlgHom.comp (actMap f π α hα U)).toRingHom with
    commutes' := fun r => by
      change (productEquiv f π hU).symm (actMap f π α hα U (baseMap f π U r)) =
        (baseMap f π U r) ⊗ₜ[k] (1 : H)
      rw [AlgEquiv.symm_apply_eq]
      have e : productEquiv (H := H) f π hU (baseMap f π U r ⊗ₜ[k] (1 : H)) =
          projMap f π U (baseMap f π U r) := by simp [productEquiv, productLift]
      rw [e, baseMap_apply]
      exact actMap_app f π α hα U r }

theorem productLift_coactionMap [IsAffineHom π] {U : Y.Opens} (hU : IsAffineOpen U)
    (b : totalSections f π U) :
    productLift f π U (coactionMap f π α hα hU b) = actMap f π α hα U b :=
  (productEquiv f π hU).apply_symm_apply _

section Points

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The point of `π⁻¹ U` given by a map of algebras. -/
def totalPoint [IsAffineHom π] {U : Y.Opens} (hU : IsAffineOpen U)
    (x : totalSections f π U →ₐ[k] R) : Spec (.of R) ⟶ P :=
  Spec.map (CommRingCat.ofHom (show Γ(P, π ⁻¹ᵁ U) →+* R from x.toRingHom)) ≫
    (hU.preimage π).fromSpec

theorem totalPoint_over [IsAffineHom π] {U : Y.Opens} (hU : IsAffineOpen U)
    (x : totalSections f π U →ₐ[k] R) :
    totalPoint f π hU x ≫ π ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
  rw [totalPoint, Category.assoc,
    ← IsAffineOpen.SpecMap_appLE_fromSpec (π ≫ f) (isAffineOpen_top _) (hU.preimage π) le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext r
  exact x.commutes r

theorem totalPoint_injective [IsAffineHom π] {U : Y.Opens} (hU : IsAffineOpen U) :
    Function.Injective (totalPoint (R := R) f π hU) := fun x y h => by
  simp only [totalPoint, cancel_mono] at h
  exact AlgHom.ext fun a => congrArg (fun φ => φ.hom a) (Spec.map_injective h)

set_option backward.isDefEq.respectTransparency.types false in
/-- The action moves the point `(x, g)` to the point `(x ⊗ g) ∘ ρ`. -/
theorem productPoint_totalPoint_act [IsAffineHom π] {U : Y.Opens} (hU : IsAffineOpen U)
    (x : totalSections f π U →ₐ[k] R) (g : WithConv (H →ₐ[k] R)) :
    productPoint f π (totalPoint f π hU x) (totalPoint_over f π hU x) g ≫ α =
      totalPoint f π hU ((Algebra.TensorProduct.lift x g.ofConv fun _ _ => Commute.all _ _).comp
        ((coactionMap f π α hα hU).restrictScalars k)) := by
  let sH := Spec.map (CommRingCat.ofHom (algebraMap k H))
  have hW := hU.preimage π
  have : IsAffineHom (pullback.fst (π ≫ f) sH) :=
    MorphismProperty.pullback_fst (P := @IsAffineHom) (π ≫ f) sH inferInstance
  have hW' : IsAffineOpen (pullback.fst (π ≫ f) sH ⁻¹ᵁ (π ⁻¹ᵁ U)) :=
    hW.preimage (pullback.fst (π ≫ f) sH)
  let ψ : productSections (H := H) f π U →ₐ[k] R :=
    (Algebra.TensorProduct.lift x g.ofConv fun _ _ => Commute.all _ _).comp
      (productEquiv f π hU).symm.toAlgHom
  have hψ (z : totalSections f π U ⊗[k] H) : ψ (productLift f π U z) =
      Algebra.TensorProduct.lift x g.ofConv (fun _ _ => Commute.all _ _) z :=
    congrArg (Algebra.TensorProduct.lift x g.ofConv fun _ _ => Commute.all _ _)
      ((productEquiv f π hU).symm_apply_apply z)
  have hp : productPoint f π (totalPoint f π hU x) (totalPoint_over f π hU x) g =
      Spec.map (CommRingCat.ofHom (show Γ(pullback (π ≫ f) sH, _) →+* R from ψ.toRingHom)) ≫
        hW'.fromSpec := by
    apply pullback.hom_ext
    · rw [productPoint_fst, Category.assoc,
        ← IsAffineOpen.SpecMap_appLE_fromSpec (pullback.fst (π ≫ f) sH) hW hW' le_rfl,
        ← Spec.map_comp_assoc]
      refine congrArg (fun φ => Spec.map φ ≫ hW.fromSpec) ?_
      ext a
      have e : productLift (H := H) f π U (a ⊗ₜ 1) = projMap f π U a :=
        (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans
          ((congrArg₂ (· * ·) rfl (map_one _)).trans (mul_one _))
      refine Eq.trans ?_ ((congrArg ψ e).symm.trans (hψ (a ⊗ₜ 1))).symm
      exact ((Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans
          ((congrArg₂ (· * ·) rfl (map_one _)).trans (mul_one _))).symm
    · rw [productPoint_snd, Category.assoc,
        ← IsAffineOpen.SpecMap_appLE_fromSpec (pullback.snd (π ≫ f) sH) (isAffineOpen_top _) hW'
          le_top, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp,
        ← Spec.map_comp]
      congr 1
      ext b
      have e : productLift (H := H) f π U (1 ⊗ₜ b) = groupMap f π U b :=
        (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans
          ((congrArg₂ (· * ·) (map_one _) rfl).trans (one_mul _))
      refine Eq.trans ?_ ((congrArg ψ e).symm.trans (hψ (1 ⊗ₜ b))).symm
      exact ((Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans
          ((congrArg₂ (· * ·) (map_one _) rfl).trans (one_mul _))).symm
  rw [hp, Category.assoc,
    ← IsAffineOpen.SpecMap_appLE_fromSpec α hW hW' (fst_preimage_eq f π α hα U).le,
    ← Spec.map_comp_assoc]
  rfl

end Points

namespace IsTorsorAction

variable {f π α hα} (hT : IsTorsorAction f π α hα) [IsAffineHom π] {U : Y.Opens}
  (hU : IsAffineOpen U)

include hT

/-- The coaction of a torsor is counital. -/
theorem rid_counit_coactionMap (b : totalSections f π U) :
    TensorProduct.rid k (totalSections f π U)
      ((Coalgebra.counit (R := k) (A := H)).lTensor (totalSections f π U)
        (coactionMap f π α hα hU b)) = b := by
  have h := hT.act_one (R := totalSections f π U) (totalPoint f π hU (AlgHom.id k _))
    (totalPoint_over f π hU _)
  rw [productPoint_totalPoint_act f π α hα hU] at h
  refine Eq.trans ?_ (congrArg (fun φ => φ b) (totalPoint_injective f π hU h))
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply]
  generalize coactionMap f π α hα hU b = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a c => simp [Algebra.smul_def, mul_comm]
  | add a c ha hc => simp only [map_add, ha, hc]

/-- The coaction of a torsor is coassociative. -/
theorem assoc_rTensor_coactionMap (b : totalSections f π U) :
    TensorProduct.assoc k (totalSections f π U) H H
      (((coactionMap f π α hα hU).restrictScalars k).toLinearMap.rTensor H
        (coactionMap f π α hα hU b)) =
      (Coalgebra.comul (R := k) (A := H)).lTensor (totalSections f π U)
        (coactionMap f π α hα hU b) := by
  let x : totalSections f π U →ₐ[k] totalSections f π U ⊗[k] (H ⊗[k] H) :=
    Algebra.TensorProduct.includeLeft
  let ι : H ⊗[k] H →ₐ[k] totalSections f π U ⊗[k] (H ⊗[k] H) :=
    Algebra.TensorProduct.includeRight
  let g := toConv (ι.comp Algebra.TensorProduct.includeLeft)
  let g' := toConv (ι.comp (Algebra.TensorProduct.includeRight (R := k) (A := H) (B := H)))
  have h := hT.act_mul (totalPoint f π hU x) (totalPoint_over f π hU x) g g'
  simp only [productPoint_totalPoint_act f π α hα hU] at h
  have h' := congrArg (fun φ => φ b) (totalPoint_injective f π hU h)
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h'
  refine Eq.trans ?_ (h'.trans ?_)
  · generalize coactionMap f π α hα hU b = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a c ha hc => simp only [map_add, ha, hc]
    | tmul p l =>
      simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.restrictScalars_apply]
      generalize coactionMap f π α hα hU p = y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add a c ha hc => simp only [map_add, add_tmul, add_mul, ha, hc]
      | tmul q m => simp [x, ι, g, g', Algebra.TensorProduct.tmul_mul_tmul]
  · generalize coactionMap f π α hα hU b = z
    have hgg (l : H) : (g * g').ofConv l = ι (Coalgebra.comul (R := k) l) := by
      rw [AlgHom.convMul_apply]
      generalize Coalgebra.comul (R := k) l = d
      induction d using TensorProduct.induction_on with
      | zero => simp
      | add a c ha hc => simp only [map_add, ha, hc]
      | tmul a c => simp [ι, g, g', Algebra.TensorProduct.tmul_mul_tmul]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a c ha hc => simp only [map_add, ha, hc]
    | tmul p l => simp [x, ι, hgg, Algebra.TensorProduct.tmul_mul_tmul]

/-- The shear map of a torsor is bijective. -/
theorem bijective_shearMap :
    Function.Bijective (RightComodule.shearMap (coactionMap f π α hα hU)) := by
  let sH := Spec.map (CommRingCat.ofHom (algebraMap k H))
  let : Algebra Γ(Y, U) Γ(P, π ⁻¹ᵁ U) := totalAlgebra f π U
  let : Algebra (overSections f U) (productSections (H := H) f π U) :=
    ((projMap f π U).comp (baseMap f π U)).toRingHom.toAlgebra
  let : Algebra Γ(Y, U) Γ(pullback (π ≫ f) sH, pullback.fst (π ≫ f) sH ⁻¹ᵁ (π ⁻¹ᵁ U)) :=
    ((projMap (H := H) f π U).comp (baseMap f π U)).toRingHom.toAlgebra
  let φ : totalSections f π U →ₐ[overSections f U] productSections (H := H) f π U :=
    { (projMap f π U).toRingHom with commutes' := fun _ => rfl }
  let ψ : totalSections f π U →ₐ[overSections f U] productSections (H := H) f π U :=
    { (actMap f π α hα U).toRingHom with
      commutes' := fun r => by
        change actMap f π α hα U (baseMap f π U r) = projMap f π U (baseMap f π U r)
        rw [baseMap_apply]
        exact actMap_app f π α hα U r }
  have hle : π ⁻¹ᵁ U ≤ π ⁻¹ᵁ U := le_rfl
  have h : Function.Bijective (Algebra.TensorProduct.lift φ ψ fun _ _ => Commute.all _ _) :=
    bijective_lift_sections hT.isPullback.flip hU (hU.preimage π) (hU.preimage π) hle hle
      (UY := pullback.fst (π ≫ f) sH ⁻¹ᵁ (π ⁻¹ᵁ U))
      (by rw [← fst_preimage_eq f π α hα U, inf_idem]) (Iso.refl _)
      (Category.id_comp _).symm (Category.id_comp _).symm φ ψ rfl rfl
  have e : ∀ z, productLift f π U (RightComodule.shearMap (coactionMap f π α hα hU) z) =
      Algebra.TensorProduct.lift φ ψ (fun _ _ => Commute.all _ _) z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a c ha hc => simp only [map_add, ha, hc]
    | tmul a c =>
      simp only [RightComodule.shearMap, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
        Algebra.TensorProduct.algebraMap_apply, map_mul, productLift_coactionMap,
        Algebra.algebraMap_self, RingHom.id_apply]
      simp [productLift, φ, ψ]
  exact (Function.Bijective.of_comp_iff' (bijective_productLift f π hU) _).1
    (by rw [show (productLift f π U ∘ RightComodule.shearMap (coactionMap f π α hα hU)) = _ from
      funext e]; exact h)

include hU in
/-- The functions on the preimage of an affine open set are faithfully flat over those on it. -/
theorem faithfullyFlat_totalSections :
    Module.FaithfullyFlat (overSections f U) (totalSections f π U) := by
  let φ : Γ(Y, U) ⟶ Γ(P, π ⁻¹ᵁ U) := π.appLE U (π ⁻¹ᵁ U) le_rfl
  have := hT.flat
  have := hT.surjective
  have hW := hU.preimage π
  have e : Spec.map φ = hW.isoSpec.inv ≫ π ∣_ U ≫ hU.isoSpec.hom := by
    rw [← cancel_mono hU.fromSpec, Category.assoc, Category.assoc,
      IsAffineOpen.SpecMap_appLE_fromSpec π hU hW le_rfl]
    rw [IsAffineOpen.fromSpec, IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc, morphismRestrict_ι,
      Category.assoc]
  have : Flat (π ∣_ U) := MorphismProperty.of_isPullback (isPullback_morphismRestrict π U).flip hT.flat
  have : Surjective (π ∣_ U) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict π U).flip hT.surjective
  have hff : φ.hom.FaithfullyFlat := (flat_and_surjective_SpecMap_iff φ).mp
    (by rw [e]; exact ⟨inferInstance, inferInstance⟩)
  exact hff

end IsTorsorAction

/-- The coaction of a representation as a comodule structure. -/
def comodOfFDComod (V : FDComod.{u, u} k H) : RightComodule k H V where
  coact := V.coact
  coassoc := V.coassoc
  coact_counit := LinearMap.ext fun v => by simp [V.counit_apply v]

/-- The identification `B ⊗ (V ⊗ H) ≅ Γ(π⁻¹ U × G) ⊗ V`. -/
def productTensorEquiv [IsAffineHom π] {U : Y.Opens} (hU : IsAffineOpen U)
    (V : Type u) [AddCommGroup V] [Module k V] :
    totalSections f π U ⊗[k] (V ⊗[k] H) ≃ₗ[k] productSections (H := H) f π U ⊗[k] V :=
  TensorProduct.congr (LinearEquiv.refl k _) (TensorProduct.comm k V H) ≪≫ₗ
    (TensorProduct.assoc k _ H V).symm ≪≫ₗ
      TensorProduct.congr (productEquiv f π hU).toLinearEquiv (LinearEquiv.refl k V)

/-- The defect of equivariance over an affine open set is the torsor defect of the comodule
algebra. -/
theorem productTensorEquiv_torsorDefect [IsAffineHom π] {U : Y.Opens} (hU : IsAffineOpen U)
    (V : FDComod.{u, u} k H) (y : totalSections f π U ⊗[k] V) :
    productTensorEquiv f π hU V
        ((comodOfFDComod V).torsorDefect (coactionMap f π α hα hU) y) =
      actTwist f π α hα V U y - constTwist f π V U y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a c ha hc => simp only [map_add, ha, hc]; abel
  | tmul a v =>
    have key (z : totalSections f π U ⊗[k] H) (c : V.carrier ⊗[k] H) :
        productTensorEquiv f π hU V
          (AlgebraTensorModule.lTensor (overSections f U) (totalSections f π U)
            (RightComodule.diagonalProduct k H (totalSections f π U) V)
            (AlgebraTensorModule.assoc k k (overSections f U) (totalSections f π U) H
              (V.carrier ⊗[k] H) (z ⊗ₜ c))) =
          productLift f π U z • (TensorProduct.comm k V _).toLinearMap
            ((groupMap f π U).toLinearMap.lTensor V c) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [add_tmul, map_add, add_smul, hp, hq]
      | tmul p h =>
        induction c using TensorProduct.induction_on with
        | zero => simp
        | add c c' hc hc' => simp only [tmul_add, map_add, smul_add, hc, hc']
        | tmul u l =>
          simp [RightComodule.diagonalProduct, productTensorEquiv, productEquiv, productLift,
            TensorProduct.smul_tmul', mul_assoc]
    simp only [RightComodule.torsorDefect, LinearMap.sub_apply, map_sub, LinearMap.comp_apply,
      LinearEquiv.coe_coe, AlgebraTensorModule.map_tmul, key, AlgHom.toLinearMap_apply,
      productLift_coactionMap, actTwist_tmul]
    congr 1
    simp [productTensorEquiv, productEquiv, productLift, constTwist]

/-- Over an affine open set the equivariant sections are the equivariant elements. -/
theorem mem_equivariantSections_iff [IsAffineHom π] {U : Y.Opens} (hU : IsAffineOpen U)
    (V : FDComod.{u, u} k H) (y : totalSections f π U ⊗[k] V) :
    y ∈ equivariantSections f π α hα V U ↔
      y ∈ (comodOfFDComod V).equivariantElements (coactionMap f π α hα hU) := by
  rw [RightComodule.equivariantElements, LinearMap.mem_ker,
    ← (productTensorEquiv f π hU V).map_eq_zero_iff,
    productTensorEquiv_torsorDefect f π α hα hU V y, sub_eq_zero]
  exact eq_comm

end ClassicalLanglands
