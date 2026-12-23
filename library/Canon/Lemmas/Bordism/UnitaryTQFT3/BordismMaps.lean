/-
The linear maps of cobordisms in a theory given by the vectors of 3-manifolds.
-/
import Canon.Bordism.UnitaryTQFT3
import Canon.Lemmas.Bordism.StableInvariance.BendIn
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The linear map of a cobordism in a unitary theory

In the vector form of a unitary theory a cobordism `W` from `M` to `N` has a vector in
`H (N ⊔ M̄) = H N ⊗ H M̄`, and `H M̄` is the dual of `H M`.  So it has a linear map `H M → H N`.
These maps form a functor up to phases: they compose as the cobordisms do, the cylinder has the
identity, the mapping cylinder of a diffeomorphism its unitary map, and a cobordism out of the
empty surface carries `1` to its vector.

## Main definitions and results

* `BordismB.Hom.bendSource s`: the class of cobordisms out of the empty surface with the source
  bent to the target, and its gluing law `BordismB.Hom.bendSource_comp`.
* `BordismB.UnitaryTQFT3.bordismMap`: the linear map of a class of cobordisms.
* `BordismB.UnitaryTQFT3.bordismMap_comp`, `…_id`, `…_ofDiffeo`, `…_unit`: the four laws.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

open ClosedOrientedManifold

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- The class of cobordisms from `M` to `N` with the source bent to the target. -/
def Hom.bendSource (s : M ⟶ N) : 𝟙_ (ClosedOrientedManifold m) ⟶ N ⊗ M.reverse :=
  tensorRightHomEquiv _ M M.reverse N ((λ_ M).hom ≫ s)

/-- The class with the source bent is the class of the bent bordism. -/
theorem Hom.bendSource_mk (W : BordismB M N) :
    Hom.bendSource (Hom.mk W : M ⟶ N) = Hom.mk W.bendIn := by
  rw [Hom.bendSource, ← Equiv.eq_symm_apply]
  change _ = (Hom.mk W.bendIn : 𝟙_ (ClosedOrientedManifold m) ⟶ N ⊗ M.reverse) ▷ M ≫
    (α_ N M.reverse M).hom ≫
      N ◁ (Hom.mk (cylinder M).bendOut : M.reverse ⊗ M ⟶ 𝟙_ _) ≫ (ρ_ N).hom
  have h := mk_bendIn_whiskerRight_comp W
  rw [← Category.assoc (α_ N M.reverse M).hom, ← Category.assoc, h]
  simp

/-- Bending the source turns composition into gluing along the middle manifold. -/
theorem Hom.bendSource_comp (f : M ⟶ N) (g : N ⟶ P) :
    Hom.bendSource (f ≫ g) ≫ (β_ P M.reverse).hom =
      Hom.glueAlong (Hom.bendSource f ≫ (β_ N M.reverse).hom) (Hom.bendSource g) := by
  set a := Hom.bendSource f with ha
  set v := Hom.bendSource g with hv
  set c : N ⊗ (P ⊗ N.reverse) ⟶ P := (β_ N (P ⊗ N.reverse)).hom ≫
    (α_ P N.reverse N).hom ≫
      (P ◁ (Hom.mk (cylinder N).bendOut : N.reverse ⊗ N ⟶ 𝟙_ _)) ≫ (ρ_ P).hom with hc
  have hg : (ρ_ N).inv ≫ N ◁ v ≫ c = g := by
    have hv' : v ▷ N ≫ (α_ P N.reverse N).hom ≫
        (P ◁ (Hom.mk (cylinder N).bendOut : N.reverse ⊗ N ⟶ 𝟙_ _)) ≫ (ρ_ P).hom =
        (λ_ N).hom ≫ g :=
      (tensorRightHomEquiv _ N N.reverse P).symm_apply_apply ((λ_ N).hom ≫ g)
    rw [hc, BraidedCategory.braiding_naturality_right_assoc, hv']
    simp
  change Hom.bendSource (f ≫ g) ≫ (β_ P M.reverse).hom =
    (λ_ (𝟙_ (ClosedOrientedManifold m))).inv ≫ ((a ≫ (β_ N M.reverse).hom) ⊗ₘ v) ≫
      (α_ M.reverse N (P ⊗ N.reverse)).hom ≫ M.reverse ◁ c
  have hb : Hom.bendSource (f ≫ g) = a ≫ g ▷ M.reverse := by
    rw [ha, Hom.bendSource, Hom.bendSource, ← Category.assoc,
      tensorRightHomEquiv_naturality]
  rw [hb, tensorHom_def, unitors_inv_equal]
  simp only [Category.assoc]
  rw [← rightUnitor_inv_naturality_assoc]
  clear_value c v
  have h2 : (ρ_ (M.reverse ⊗ N)).inv ≫ (M.reverse ⊗ N) ◁ v ≫
      (α_ M.reverse N (P ⊗ N.reverse)).hom ≫ M.reverse ◁ c =
      M.reverse ◁ ((ρ_ N).inv ≫ N ◁ v ≫ c) := by
    simp only [MonoidalCategory.whiskerLeft_comp, tensor_whiskerLeft, Category.assoc,
      Iso.inv_hom_id_assoc, rightUnitor_tensor_inv]
  simp only [Category.assoc]
  rw [h2, hg, BraidedCategory.braiding_naturality_left]

namespace UnitaryTQFT3

open scoped Manifold ContDiff TensorProduct

variable (T : UnitaryTQFT3) {A B C : ClosedOrientedManifold 2}

/-- The linear map of a tensor in `H B ⊗ H Ā`, through the duality of `H A` and `H Ā`. -/
def tensorToLinearMap (A B : ClosedOrientedManifold 2) :
    T.H B ⊗[ℂ] T.H A.reverse →ₗ[ℂ] (T.H A →ₗ[ℂ] T.H B) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun n w => LinearMap.smulRight
      (((innerₛₗ ℂ).comp (T.conj A).toLinearEquiv.toLinearMap).flip w) n)
    (fun _ _ _ => LinearMap.ext fun _ => by
      simp only [LinearMap.smulRight_apply, LinearMap.add_apply, smul_add])
    (fun _ _ _ => LinearMap.ext fun _ => by
      simp only [LinearMap.smulRight_apply, LinearMap.smul_apply]
      exact smul_comm _ _ _)
    (fun _ _ _ => LinearMap.ext fun _ => by
      simp only [LinearMap.smulRight_apply, LinearMap.add_apply, map_add, add_smul])
    (fun _ _ _ => LinearMap.ext fun _ => by
      simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, map_smul, smul_assoc]))

/-- The map of a pure tensor. -/
theorem tensorToLinearMap_tmul (n : T.H B) (w : T.H A.reverse) (x : T.H A) :
    T.tensorToLinearMap A B (n ⊗ₜ[ℂ] w) x = inner ℂ (T.conj A x) w • n := by
  simp [tensorToLinearMap]

/-- The matrix elements of the map of a tensor. -/
theorem inner_tensorToLinearMap (a : T.H B ⊗[ℂ] T.H A.reverse) (x : T.H A) (y : T.H B) :
    inner ℂ y (T.tensorToLinearMap A B a x) =
      inner ℂ (T.tensor B A.reverse (y ⊗ₜ[ℂ] T.conj A x)) (T.tensor B A.reverse a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul n w => rw [tensorToLinearMap_tmul, inner_smul_right, T.inner_tensor, mul_comm]
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, inner_add_right, hu, hv]

/-- Contraction along the middle surface is composition of maps. -/
theorem tensorToLinearMap_contract (a : T.H B ⊗[ℂ] T.H A.reverse)
    (v : T.H C ⊗[ℂ] T.H B.reverse) (x : T.H A) :
    T.tensorToLinearMap A C (TensorProduct.comm ℂ _ _ (tensorContract
      ((innerₛₗ ℂ).comp (T.conj B).toLinearEquiv.toLinearMap)
      (TensorProduct.comm ℂ _ _ a ⊗ₜ[ℂ] v))) x =
    T.tensorToLinearMap B C v (T.tensorToLinearMap A B a x) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul n w =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp only [TensorProduct.comm_tmul, tensorContract, LinearMap.comp_apply,
        LinearEquiv.coe_coe, TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
        TensorProduct.lift.tmul, LinearMap.id_apply, TensorProduct.rid_tmul,
        map_smul, LinearMap.smul_apply, tensorToLinearMap_tmul]
      rw [smul_comm]
      rfl
    | add u u' hu hu' =>
      simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hu, hu']
  | add u u' hu hu' =>
    simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hu, hu']

/-- The **linear map of a class of cobordisms**. -/
def bordismMap (s : Hom A B) : T.H A →ₗ[ℂ] T.H B :=
  T.tensorToLinearMap A B ((T.tensor B A.reverse).symm (T.vec (Hom.bendSource s)))

/-- The matrix elements of the map of a cobordism are read off the vector of the bent one. -/
theorem inner_bordismMap (W : BordismB A B) (x : T.H A) (y : T.H B) :
    inner ℂ y (T.bordismMap (Hom.mk W) x) =
      inner ℂ (T.tensor B A.reverse (y ⊗ₜ[ℂ] T.conj A x)) (T.vec (Hom.mk W.bendIn)) := by
  rw [bordismMap, inner_tensorToLinearMap, LinearEquiv.apply_symm_apply, Hom.bendSource_mk]

/-- Relabelling the boundary acts by the unitary map, up to a phase. -/
theorem exists_vec_comp_ofDiffeo (f : SurfaceDiffeo A B)
    (hf : A.orientation.Preserves B.orientation f) (s : Hom (empty 2) A) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ T.vec (s.comp (Hom.ofDiffeo f hf)) = c • T.U f hf (T.vec s) := by
  obtain ⟨S, rfl⟩ := Hom.exists_rep s
  obtain ⟨c, hc, h⟩ := T.U_vec f hf S (S.relabelOut f hf)
    (Diffeomorph.refl (𝓡∂ (2 + 1)) S.carrier ∞) (fun x => Manifold.Orientation.preservesAt_id _ x) fun x => by
      change S.outCollar (_, x) = S.outCollar (_, f.symm (f x))
      rw [f.symm_apply_apply]
      rfl
  refine ⟨c⁻¹, by rw [norm_inv, hc, inv_one], ?_⟩
  have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hc
  rw [Hom.mk_comp_ofDiffeo, h, inv_smul_smul₀ hc0]

/-- Exchanging the parts exchanges the factors, on all tensors with one phase. -/
theorem exists_U_sumComm (A B : ClosedOrientedManifold 2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ a : T.H A ⊗[ℂ] T.H B,
      T.U (sumComm A B) (preserves_sumComm A B) (T.tensor A B a) =
        c • T.tensor B A (TensorProduct.comm ℂ _ _ a) := by
  obtain ⟨c, hc, h⟩ := T.U_sumComm A B
  refine ⟨c, hc, fun a => ?_⟩
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => exact congrFun h (x, y)
  | add u v hu hv => simp only [map_add, smul_add, hu, hv]

/-- A disjoint union of diffeomorphisms acts factor by factor, on all tensors with one phase. -/
theorem exists_U_sumCongr {A' B' : ClosedOrientedManifold 2} (f : SurfaceDiffeo A B)
    (hf : A.orientation.Preserves B.orientation f) (g : SurfaceDiffeo A' B')
    (hg : A'.orientation.Preserves B'.orientation g) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ a : T.H A ⊗[ℂ] T.H A',
      T.U (sumCongr f g) (preserves_sumCongr hf hg) (T.tensor A A' a) =
        c • T.tensor B B' (TensorProduct.map (T.U f hf).toLinearEquiv.toLinearMap
          (T.U g hg).toLinearEquiv.toLinearMap a) := by
  obtain ⟨c, hc, h⟩ := T.U_sumCongr f hf g hg
  refine ⟨c, hc, fun a => ?_⟩
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => exact congrFun h (x, y)
  | add u v hu hv => simp only [map_add, smul_add, hu, hv]

/-- **Composition.**  The map of a composite is the composite of the maps, up to one phase. -/
theorem bordismMap_comp (f : Hom A B) (g : Hom B C) :
    EqUpToPhase (fun x => T.bordismMap (f.comp g) x)
      (fun x => T.bordismMap g (T.bordismMap f x)) := by
  set a := (T.tensor B A.reverse).symm (T.vec (Hom.bendSource f)) with ha
  set v := (T.tensor C B.reverse).symm (T.vec (Hom.bendSource g)) with hv
  set w := (T.tensor C A.reverse).symm (T.vec (Hom.bendSource (f.comp g))) with hw
  obtain ⟨p, hp, hps⟩ := T.exists_vec_comp_ofDiffeo (sumComm B A.reverse)
    (preserves_sumComm B A.reverse) (Hom.bendSource f)
  obtain ⟨q, hq, hqs⟩ := T.exists_vec_comp_ofDiffeo (sumComm C A.reverse)
    (preserves_sumComm C A.reverse) (Hom.bendSource (f.comp g))
  obtain ⟨r, hr, hra⟩ := T.exists_U_sumComm B A.reverse
  obtain ⟨s, hs, hsw⟩ := T.exists_U_sumComm C A.reverse
  obtain ⟨k, hk, hglue⟩ := T.vec_glueAlong
    ((Hom.bendSource f : Hom (empty 2) (B.sum A.reverse)).comp
      (Hom.ofDiffeo (sumComm B A.reverse) (preserves_sumComm B A.reverse)))
    (Hom.bendSource g)
  have hfa : T.vec (Hom.bendSource f) = T.tensor B A.reverse a := by simp [ha]
  have hcw : T.vec (Hom.bendSource (f.comp g)) = T.tensor C A.reverse w := by simp [hw]
  have hsum : T.vec ((Hom.bendSource (f.comp g) : Hom (empty 2) (C.sum A.reverse)).comp
      (Hom.ofDiffeo (sumComm C A.reverse) (preserves_sumComm C A.reverse))) =
      T.vec (((Hom.bendSource f : Hom (empty 2) (B.sum A.reverse)).comp
        (Hom.ofDiffeo (sumComm B A.reverse) (preserves_sumComm B A.reverse))).glueAlong
          (Hom.bendSource g)) :=
    congrArg T.vec (Hom.bendSource_comp (f : A ⟶ B) (g : B ⟶ C))
  rw [hglue, hps, hqs, hfa, hcw, hra, hsw] at hsum
  simp only [map_smul, LinearEquiv.symm_apply_apply, smul_smul, ← hv] at hsum
  simp only [← map_smul (T.tensor A.reverse C), (T.tensor A.reverse C).injective.eq_iff] at hsum
  have hne : q * s ≠ 0 := by
    apply norm_ne_zero_iff.1
    rw [norm_mul, hq, hs]
    norm_num
  refine ⟨(q * s)⁻¹ * (k * (p * r)), by simp [hk, hp, hq, hr, hs], funext fun x => ?_⟩
  have hx := congrArg (fun t => T.tensorToLinearMap A C (TensorProduct.comm ℂ _ _ t) x) hsum
  simp only [map_smul, ← TensorProduct.smul_tmul', LinearMap.smul_apply, TensorProduct.comm_comm,
    tensorToLinearMap_contract, smul_smul] at hx
  change T.tensorToLinearMap A C w x =
    ((q * s)⁻¹ * (k * (p * r))) • T.tensorToLinearMap B C v (T.tensorToLinearMap A B a x)
  rw [mul_smul, ← hx, inv_smul_smul₀ hne]

/-- **The cylinder.**  The identity cobordism has the identity map, up to a phase. -/
theorem bordismMap_id (A : ClosedOrientedManifold 2) :
    EqUpToPhase (fun x => T.bordismMap (Hom.id A) x) (fun x => x) := by
  obtain ⟨c, hc, h⟩ := T.vec_cylinder A
  refine ⟨c, hc, funext fun x => ext_inner_left ℂ fun y => ?_⟩
  change inner ℂ y (T.bordismMap (Hom.mk (cylinder A)) x) = inner ℂ y (c • x)
  rw [inner_bordismMap, inner_smul_right]
  exact congrFun h (y, x)

/-- The map of an identity diffeomorphism is a phase. -/
theorem exists_U_refl (A : ClosedOrientedManifold 2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, T.U (Diffeomorph.refl (𝓡 2) A.carrier ∞) (preserves_refl A) x =
      c • x := by
  obtain ⟨c, hc, h⟩ := T.U_trans (Diffeomorph.refl (𝓡 2) A.carrier ∞) (preserves_refl A)
    (Diffeomorph.refl (𝓡 2) A.carrier ∞) (preserves_refl A)
  have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hc
  refine ⟨c⁻¹, by rw [norm_inv, hc, inv_one], fun x => ?_⟩
  have hx : T.U (Diffeomorph.refl (𝓡 2) A.carrier ∞) (preserves_refl A) x =
      c • T.U (Diffeomorph.refl (𝓡 2) A.carrier ∞) (preserves_refl A)
        (T.U (Diffeomorph.refl (𝓡 2) A.carrier ∞) (preserves_refl A) x) := by
    have hrr : (Diffeomorph.refl (𝓡 2) A.carrier ∞).trans (Diffeomorph.refl (𝓡 2) A.carrier ∞) =
        Diffeomorph.refl (𝓡 2) A.carrier ∞ := Diffeomorph.ext fun _ => rfl
    simp only [hrr] at h
    exact congrFun h x
  refine (T.U (Diffeomorph.refl (𝓡 2) A.carrier ∞) (preserves_refl A)).injective ?_
  rw [map_smul]
  conv_rhs => rw [hx]
  rw [inv_smul_smul₀ hc0]

/-- **Mapping cylinders.**  The cobordism of a diffeomorphism has its unitary map, up to a
phase. -/
theorem bordismMap_ofDiffeo (f : SurfaceDiffeo A B)
    (hf : A.orientation.Preserves B.orientation f) :
    EqUpToPhase (fun x => T.bordismMap (Hom.ofDiffeo f hf) x) (fun x => T.U f hf x) := by
  obtain ⟨c₀, hc₀, hid⟩ := T.bordismMap_id A
  set a := (T.tensor A A.reverse).symm (T.vec (Hom.bendSource (𝟙 A))) with ha
  obtain ⟨u, hu, hur⟩ := T.exists_U_refl A.reverse
  obtain ⟨r, hr, hra⟩ := T.exists_U_sumCongr f hf (Diffeomorph.refl (𝓡 2) A.reverse.carrier ∞)
    (preserves_refl A.reverse)
  obtain ⟨k, hk, hvec⟩ := T.U_vec (sumCongr f (Diffeomorph.refl (𝓡 2) A.reverse.carrier ∞))
    (preserves_sumCongr hf (preserves_refl A.reverse)) (cylinder A).bendIn
    (BordismB.ofDiffeo f hf).bendIn
    (Diffeomorph.refl (𝓡∂ (2 + 1)) (cylinder A).carrier ∞) (fun x => Manifold.Orientation.preservesAt_id _ x)
    (by
      rintro (x | x)
      · change (cylinder A).outCollar (_, x) = (cylinder A).outCollar (_, f.symm (f x))
        rw [f.symm_apply_apply]
        rfl
      · rfl)
  have hk0 : k ≠ 0 := fun h0 => by simp [h0] at hk
  have ha' : T.vec (Hom.mk (cylinder A).bendIn) = T.tensor A A.reverse a := by
    rw [ha, LinearEquiv.apply_symm_apply]
    exact congrArg T.vec (Hom.bendSource_mk (cylinder A)).symm
  rw [ha', hra] at hvec
  have hmap : ∀ (b : T.H A ⊗[ℂ] T.H A.reverse) x,
      T.tensorToLinearMap A B (TensorProduct.map (T.U f hf).toLinearEquiv.toLinearMap
        (T.U (Diffeomorph.refl (𝓡 2) A.reverse.carrier ∞)
          (preserves_refl A.reverse)).toLinearEquiv.toLinearMap b) x =
      u • T.U f hf (T.tensorToLinearMap A A b x) := by
    intro b x
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul n w =>
      simp only [TensorProduct.map_tmul, tensorToLinearMap_tmul, map_smul, smul_smul]
      erw [hur]
      rw [inner_smul_right]
      rfl
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, smul_add, hp, hq]
  refine ⟨k⁻¹ * (r * (u * c₀)), by simp [hk, hr, hu, hc₀], funext fun x => ?_⟩
  have h1 : T.bordismMap (Hom.ofDiffeo f hf) x = k⁻¹ • r • T.tensorToLinearMap A B
      (TensorProduct.map (T.U f hf).toLinearEquiv.toLinearMap
        (T.U (Diffeomorph.refl (𝓡 2) A.reverse.carrier ∞)
          (preserves_refl A.reverse)).toLinearEquiv.toLinearMap a) x := by
    have h3 : T.vec (Hom.bendSource (Hom.ofDiffeo f hf : A ⟶ B)) =
        k⁻¹ • r • T.tensor B A.reverse
          (TensorProduct.map (T.U f hf).toLinearEquiv.toLinearMap
            (T.U (Diffeomorph.refl (𝓡 2) A.reverse.carrier ∞)
              (preserves_refl A.reverse)).toLinearEquiv.toLinearMap a) := by
      rw [hvec, inv_smul_smul₀ hk0]
      exact congrArg T.vec (Hom.bendSource_mk (BordismB.ofDiffeo f hf))
    rw [bordismMap, h3]
    simp only [map_smul, LinearEquiv.symm_apply_apply, LinearMap.smul_apply]
  have h2 : T.tensorToLinearMap A A a x = c₀ • x := congrFun hid x
  rw [h1, hmap, h2]
  simp [smul_smul]

/-- **Vectors.**  A cobordism out of the empty surface carries `1` to its vector, up to a
phase. -/
theorem bordismMap_unit (s : Hom (empty 2) A) :
    EqUpToPhase (T.bordismMap s (T.unit.symm 1)) (T.vec s) := by
  obtain ⟨S, rfl⟩ := Hom.exists_rep s
  set u₀ := T.unit.symm 1 with hu₀
  set w := T.conj (empty 2) u₀ with hw
  have hw1 : ‖w‖ = 1 := by
    rw [hw, LinearIsometryEquiv.norm_map, hu₀, LinearIsometryEquiv.norm_map, norm_one]
  have hline : ∀ z : T.H (empty 2).reverse, ∃ a : ℂ, a • w = z := by
    intro z
    refine ⟨(starRingEnd ℂ) (T.unit ((T.conj (empty 2)).symm z)), ?_⟩
    rw [hw, hu₀, ← (T.conj (empty 2)).apply_symm_apply z, ← LinearIsometryEquiv.map_smulₛₗ]
    rw [← T.unit.symm_apply_apply ((T.conj (empty 2)).symm z), ← map_smul]
    simp
  let j : SurfaceDiffeo (empty 2).reverse (empty 2) :=
    Diffeomorph.refl (𝓡 2) (empty 2).carrier ∞
  have hj : (empty 2).reverse.orientation.Preserves (empty 2).orientation j :=
    fun x => isEmptyElim (α := (empty 2).carrier) x
  obtain ⟨d, hd, hde⟩ := T.U_sumEmpty A
  obtain ⟨e, he, hee⟩ := T.exists_U_refl A
  obtain ⟨r, hr, hra⟩ := T.exists_U_sumCongr (Diffeomorph.refl (𝓡 2) A.carrier ∞)
    (preserves_refl A) j hj
  obtain ⟨p, hp, htrans⟩ := T.U_trans
    (sumCongr (Diffeomorph.refl (𝓡 2) A.carrier ∞) j) (preserves_sumCongr (preserves_refl A) hj)
    (sumEmpty A) (preserves_sumEmpty A)
  obtain ⟨k, hk, hvec⟩ := T.U_vec
    ((sumCongr (Diffeomorph.refl (𝓡 2) A.carrier ∞) j).trans (sumEmpty A))
    (preserves_trans (preserves_sumCongr (preserves_refl A) hj) (preserves_sumEmpty A))
    S.bendIn S (Diffeomorph.refl (𝓡∂ (2 + 1)) S.carrier ∞) (fun x => Manifold.Orientation.preservesAt_id _ x)
    (by
      rintro (x | x)
      · rfl
      · exact isEmptyElim (α := (empty 2).carrier) x)
  set a := (T.tensor A (empty 2).reverse).symm (T.vec (Hom.bendSource (Hom.mk S : empty 2 ⟶ A)))
    with ha
  have ha' : T.vec (Hom.mk S.bendIn) = T.tensor A (empty 2).reverse a := by
    rw [ha, LinearEquiv.apply_symm_apply]
    exact congrArg T.vec (Hom.bendSource_mk S).symm
  set t := T.unit (T.U j hj w) with ht
  have ht1 : ‖t‖ = 1 := by
    rw [ht, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hw1]
  have key : ∀ b : T.H A ⊗[ℂ] T.H (empty 2).reverse,
      T.U ((sumCongr (Diffeomorph.refl (𝓡 2) A.carrier ∞) j).trans (sumEmpty A))
        (preserves_trans (preserves_sumCongr (preserves_refl A) hj) (preserves_sumEmpty A))
        (T.tensor A (empty 2).reverse b) =
      (p * (r * (d * (t * e)))) • T.tensorToLinearMap (empty 2) A b u₀ := by
    intro b
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul n z =>
      obtain ⟨a, rfl⟩ := hline z
      have h1 := congrFun htrans (T.tensor A (empty 2).reverse (n ⊗ₜ[ℂ] (a • w)))
      rw [h1, Pi.smul_apply]
      erw [hra]
      simp only [TensorProduct.map_tmul]
      have h2 := congrFun hde (T.U (Diffeomorph.refl (𝓡 2) A.carrier ∞) (preserves_refl A) n,
        T.U j hj (a • w))
      simp only [Pi.smul_apply] at h2
      rw [map_smul]
      erw [h2]
      rw [hee, tensorToLinearMap_tmul, map_smul, map_smul, ← ht, ← hw, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hw1]
      simp only [smul_smul, smul_eq_mul]
      congr 1
      push_cast
      ring
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, smul_add, hu, hv]
  rw [ha', key] at hvec
  have hne : (p * (r * (d * (t * e)))) ≠ 0 := by
    apply norm_ne_zero_iff.1
    simp [hp, hr, hd, ht1, he]
  refine ⟨(p * (r * (d * (t * e))))⁻¹ * k, by simp [hp, hr, hd, ht1, he, hk], ?_⟩
  rw [mul_smul, ← hvec, inv_smul_smul₀ hne]
  rfl

end UnitaryTQFT3

end BordismB
