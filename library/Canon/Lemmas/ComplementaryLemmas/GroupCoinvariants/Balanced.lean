import Canon.Lemmas.ComplementaryLemmas.GroupCoinvariants.ComoduleAction
import Canon.Lemmas.ComplementaryLemmas.GroupCoinvariants.FreeModules
import Canon.PrTensor.Bimodule
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The free modules over a Hopf algebra as a balanced functor

Let `H` be a Hopf algebra over a field `k`. The functor that takes two vector spaces `V` and `W` to
the free `H`-module `H ⊗ (V ⊗ W)` is balanced over the comodules: the coaction of a comodule `c`
moves `c` from one variable to the other,
`h ⊗ (v ⊗ (x ⊗ w)) ↦ ∑ h x₋₁ ⊗ ((v ⊗ x₀) ⊗ w)`.
-/

noncomputable section

open CategoryTheory MonoidalCategory PrTensor TensorProduct Coalgebra

universe u

namespace ComplementaryLemmas.FreeModules

variable {k : Type u} [Field k] {H : Type u} [Ring H] [Algebra k H]

section Slide

variable {X X' : Type u} [AddCommGroup X] [Module k X] [AddCommGroup X'] [Module k X']
  {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The inclusion `x ↦ v ⊗ (x ⊗ w)`. -/
def place (v : V) (w : W) : X →ₗ[k] V ⊗[k] (X ⊗[k] W) :=
  TensorProduct.mk k V (X ⊗[k] W) v ∘ₗ (TensorProduct.mk k X W).flip w

/-- The inclusion on a vector. -/
theorem place_apply (v : V) (w : W) (x : X) : place (k := k) v w x = v ⊗ₜ (x ⊗ₜ w) :=
  rfl

variable (V W) in
/-- A map `δ : X → H ⊗ X'` in the middle of a tensor product, with the factor `H` moved to the
front. -/
def slide (δ : X →ₗ[k] H ⊗[k] X') : V ⊗[k] (X ⊗[k] W) →ₗ[k] H ⊗[k] (V ⊗[k] (X' ⊗[k] W)) :=
  (TensorProduct.leftComm k V H (X' ⊗[k] W)).toLinearMap ∘ₗ
    ((TensorProduct.assoc k H X' W).toLinearMap ∘ₗ δ.rTensor W).lTensor V

/-- On simple tensors the map in the middle acts on the middle vector. -/
theorem slide_apply (δ : X →ₗ[k] H ⊗[k] X') (v : V) (x : X) (w : W) :
    slide V W δ (v ⊗ₜ (x ⊗ₜ w)) = (place v w).lTensor H (δ x) := by
  change TensorProduct.leftComm k V H (X' ⊗[k] W)
    (v ⊗ₜ TensorProduct.assoc k H X' W (δ x ⊗ₜ w)) = _
  induction δ x using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [add_tmul, map_add, tmul_add, map_add, hs, ht, map_add]
  | tmul h y => rfl

/-- Extended to the free modules, the map in the middle acts on the middle factor. -/
theorem descLinear_slide (δ : X →ₗ[k] H ⊗[k] X') (v : V) (w : W) (t : H ⊗[k] X) :
    descLinear (slide V W δ) ((place v w).lTensor H t) =
      (place v w).lTensor H (descLinear δ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]
  | tmul h x =>
    rw [LinearMap.lTensor_tmul, place_apply, descLinear_tmul, descLinear_tmul, slide_apply]
    induction δ x using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => rw [map_add, smul_add, hs, ht, smul_add, map_add]
    | tmul h y => rfl

/-- Linear maps out of `H ⊗ (V ⊗ (X ⊗ W))` agree as soon as they agree on simple tensors. -/
theorem linearMap_ext_threefold {M : Type u} [AddCommGroup M] [Module H M]
    {f g : H ⊗[k] (V ⊗[k] (X ⊗[k] W)) →ₗ[H] M}
    (h : ∀ (v : V) (x : X) (w : W), f ((1 : H) ⊗ₜ (v ⊗ₜ (x ⊗ₜ w))) =
      g ((1 : H) ⊗ₜ (v ⊗ₜ (x ⊗ₜ w)))) : f = g := by
  refine linearMap_ext fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => rw [tmul_zero, map_zero, map_zero]
  | add s t hs ht => rw [tmul_add, map_add, map_add, hs, ht]
  | tmul v t =>
    induction t using TensorProduct.induction_on with
    | zero => rw [tmul_zero, tmul_zero, map_zero, map_zero]
    | add s t hs ht => rw [tmul_add, tmul_add, map_add, map_add, hs, ht]
    | tmul x w => exact h v x w

/-- Linear maps out of `H ⊗ ((V ⊗ X) ⊗ W)` agree as soon as they agree on simple tensors. -/
theorem linearMap_ext_threefold' {M : Type u} [AddCommGroup M] [Module H M]
    {f g : H ⊗[k] ((V ⊗[k] X) ⊗[k] W) →ₗ[H] M}
    (h : ∀ (v : V) (x : X) (w : W), f ((1 : H) ⊗ₜ ((v ⊗ₜ x) ⊗ₜ w)) =
      g ((1 : H) ⊗ₜ ((v ⊗ₜ x) ⊗ₜ w))) : f = g := by
  refine linearMap_ext fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => rw [tmul_zero, map_zero, map_zero]
  | add s t hs ht => rw [tmul_add, map_add, map_add, hs, ht]
  | tmul t w =>
    induction t using TensorProduct.induction_on with
    | zero => rw [zero_tmul, tmul_zero, map_zero, map_zero]
    | add s t hs ht => rw [add_tmul, tmul_add, map_add, map_add, hs, ht]
    | tmul v x => exact h v x w

end Slide

section Coaction

variable {k H : Type u} [Field k] [Ring H] {X : Type u} [AddCommGroup X] [Module k X]

/-- Applying a coaction twice, with linear maps of `H` on the two factors, is the coaction with
their convolution product. -/
theorem descLinear_coact [Bialgebra k H] (c : LeftComodule k H X) (σ τ : H →ₗ[k] H) (x : X) :
    descLinear (τ.rTensor X ∘ₗ c.coact) (σ.rTensor X (c.coact x)) =
      (LinearMap.mul' k H ∘ₗ TensorProduct.map σ τ ∘ₗ comul).rTensor X (c.coact x) := by
  let R : H ⊗[k] (H ⊗[k] X) →ₗ[k] H ⊗[k] X :=
    (LinearMap.mul' k H ∘ₗ TensorProduct.map σ τ).rTensor X ∘ₗ
      (TensorProduct.assoc k H H X).symm.toLinearMap
  have h : ∀ t : H ⊗[k] X, descLinear (τ.rTensor X ∘ₗ c.coact) (σ.rTensor X t) =
      R (c.coact.lTensor H t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]
    | tmul h y =>
      change σ h • τ.rTensor X (c.coact y) = R (h ⊗ₜ c.coact y)
      induction c.coact y using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => rw [map_add, smul_add, hs, ht, tmul_add, map_add]
      | tmul g z => rfl
  have hc : TensorProduct.assoc k H H X ((comul (R := k) (A := H)).rTensor X (c.coact x)) =
      c.coact.lTensor H (c.coact x) := LinearMap.congr_fun c.coassoc x
  rw [h, ← hc]
  change (LinearMap.mul' k H ∘ₗ TensorProduct.map σ τ).rTensor X
    ((TensorProduct.assoc k H H X).symm (TensorProduct.assoc k H H X _)) = _
  rw [LinearEquiv.symm_apply_apply, ← LinearMap.rTensor_comp_apply]
  rfl

/-- The counit applied to the coaction gives back the vector. -/
theorem rTensor_counit_coact [Bialgebra k H] (c : LeftComodule k H X) (x : X) :
    (Algebra.linearMap k H ∘ₗ counit).rTensor X (c.coact x) = (1 : H) ⊗ₜ[k] x := by
  have h : ∀ t : k ⊗[k] X, (Algebra.linearMap k H).rTensor X t =
      (1 : H) ⊗ₜ[k] TensorProduct.lid k X t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => rw [map_add, hs, ht, map_add, tmul_add]
    | tmul a y =>
      rw [LinearMap.rTensor_tmul, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
        TensorProduct.lid_tmul, smul_tmul]
  rw [LinearMap.rTensor_comp_apply, h]
  exact congrArg ((1 : H) ⊗ₜ[k] ·) (LinearMap.congr_fun c.counit_coact x)

variable [HopfAlgebra k H] (c : LeftComodule k H X)

/-- The coaction of a comodule followed by the antipode. -/
def antipodeCoact : X →ₗ[k] H ⊗[k] X :=
  (HopfAlgebra.antipode k (A := H)).rTensor X ∘ₗ c.coact

/-- The coaction followed by the coaction with the antipode is trivial. -/
theorem descLinear_antipodeCoact (x : X) : descLinear (antipodeCoact c) (c.coact x) = 1 ⊗ₜ x := by
  have h := descLinear_coact c LinearMap.id (HopfAlgebra.antipode k (A := H)) x
  rw [LinearMap.rTensor_id_apply] at h
  refine h.trans (Eq.trans ?_ (rTensor_counit_coact c x))
  rw [← HopfAlgebra.mul_antipode_lTensor_comul]
  rfl

/-- The coaction with the antipode followed by the coaction is trivial. -/
theorem descLinear_coact_antipodeCoact (x : X) :
    descLinear c.coact (antipodeCoact c x) = 1 ⊗ₜ x := by
  have h := descLinear_coact c (HopfAlgebra.antipode k (A := H)) LinearMap.id x
  rw [LinearMap.rTensor_id, LinearMap.id_comp] at h
  refine h.trans (Eq.trans ?_ (rTensor_counit_coact c x))
  rw [← HopfAlgebra.mul_antipode_rTensor_comul]
  rfl

/-- The coaction followed by the antipode is natural for maps of comodules. -/
theorem antipodeCoact_map {Y : Type u} [AddCommGroup Y] [Module k Y] {d : LeftComodule k H Y}
    (g : c.hom d) (x : X) : antipodeCoact d (g.1 x) = g.1.lTensor H (antipodeCoact c x) := by
  have h : d.coact (g.1 x) = g.1.lTensor H (c.coact x) := LinearMap.congr_fun g.2 x
  change (HopfAlgebra.antipode k (A := H)).rTensor Y (d.coact (g.1 x)) = g.1.lTensor H
    ((HopfAlgebra.antipode k (A := H)).rTensor X (c.coact x))
  rw [h]
  exact LinearMap.congr_fun ((LinearMap.rTensor_comp_lTensor _ _ _).trans
    (LinearMap.lTensor_comp_rTensor _ _ _).symm) (c.coact x)

end Coaction

section Balancing

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

/-- The automorphism of the free module on `V ⊗ (c ⊗ W)` given by the coaction of `c`. -/
def coactIso (V : ModuleCat.{u} k) (c : ComodCat.{u} k H) (W : ModuleCat.{u} k) :
    (free H).obj (V ⊗ (c.carrier ⊗ W)) ≅ (free H).obj (V ⊗ (c.carrier ⊗ W)) where
  hom := ModuleCat.ofHom (descLinear (slide V W (antipodeCoact c.comodule)))
  inv := ModuleCat.ofHom (descLinear (slide V W c.comodule.coact))
  hom_inv_id := ModuleCat.hom_ext <| linearMap_ext_threefold fun v x w => by
    change descLinear (slide V W c.comodule.coact)
      ((1 : H) • slide V W (antipodeCoact c.comodule) (v ⊗ₜ (x ⊗ₜ w))) = _
    rw [one_smul, slide_apply, descLinear_slide, descLinear_coact_antipodeCoact]
    rfl
  inv_hom_id := ModuleCat.hom_ext <| linearMap_ext_threefold fun v x w => by
    change descLinear (slide V W (antipodeCoact c.comodule))
      ((1 : H) • slide V W c.comodule.coact (v ⊗ₜ (x ⊗ₜ w))) = _
    rw [one_smul, slide_apply, descLinear_slide, descLinear_antipodeCoact]
    rfl

variable (k H) in
/-- The functor that takes vector spaces `V` and `W` to the free module `H ⊗ (V ⊗ W)`. -/
def freeTensor : ModuleCat.{u} k ⥤ ModuleCat.{u} k ⥤ ModuleCat.{u} H :=
  curriedTensor (ModuleCat.{u} k) ⋙ (Functor.whiskeringRight _ _ _).obj (free H)

variable (k H) in
/-- It is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_freeTensor : IsCocontinuousBilinear k (freeTensor k H) := by
  refine ⟨fun V => ?_, fun W => ?_⟩
  · exact IsCocontinuousLinear.comp k (additive_linear_preservesColimits_curriedTensor_obj k V)
      isCocontinuousLinear_free
  · exact IsCocontinuousLinear.comp k (additive_linear_preservesColimits_curriedTensor_flip_obj k W)
      isCocontinuousLinear_free

/-- The isomorphism that moves a comodule from one variable to the other. -/
def balancing (V : ModuleCat.{u} k) (c : ComodCat.{u} k H) (W : ModuleCat.{u} k) :
    (free H).obj ((V ⊗ c.carrier) ⊗ W) ≅ (free H).obj (V ⊗ (c.carrier ⊗ W)) :=
  (free H).mapIso (α_ V c.carrier W) ≪≫ coactIso V c W

/-- The balancing on simple tensors. -/
theorem balancing_hom_tmul (V : ModuleCat.{u} k) (c : ComodCat.{u} k H) (W : ModuleCat.{u} k)
    (h : H) (v : V) (x : c.carrier) (w : W) :
    (balancing V c W).hom.hom (h ⊗ₜ ((v ⊗ₜ x) ⊗ₜ w) : H ⊗[k] ((V ⊗[k] c.carrier) ⊗[k] W)) =
      (h • (place v w).lTensor H (antipodeCoact c.comodule x) :
        H ⊗[k] (V ⊗[k] (c.carrier ⊗[k] W))) :=
  congrArg (h • ·) (slide_apply (antipodeCoact c.comodule) v x w)

attribute [local instance] ComoduleAction.leftAction ComoduleAction.rightAction

open scoped MonoidalLeftAction MonoidalRightAction

variable (k H) in
/-- The free modules over a Hopf algebra `H` as a functor of two vector spaces balanced over the
comodules of `H`. -/
def balanced : TensorCat.BalancedFunctor k (ComodCat.{u} k H) (ModuleCat.{u} k) (ModuleCat.{u} k)
    (ModuleCat.{u} H) where
  functor := freeTensor k H
  isRightExactBilinear := (isCocontinuousBilinear_freeTensor k H).isRightExactBilinear
  balancing V c W := balancing V c W
  balancing_naturality {V V' c c' W W'} f g h := by
    refine ModuleCat.hom_ext (linearMap_ext_threefold' fun v x w => ?_)
    have e₁ := balancing_hom_tmul V' c' W' 1 (f.hom v) (g.1 x) (h.hom w)
    have e₂ := balancing_hom_tmul V c W 1 v x w
    rw [one_smul] at e₁ e₂
    let F : H ⊗[k] (V ⊗[k] (c.carrier ⊗[k] W)) →ₗ[H] H ⊗[k] (V' ⊗[k] (c'.carrier ⊗[k] W')) :=
      (((freeTensor k H).map f).app (c ⊙ₗ W) ≫ ((freeTensor k H).obj V').map (g ⊙ₗₘ h)).hom
    have e₃ : ∀ t : H ⊗[k] c.carrier, (place (f.hom v) (h.hom w)).lTensor H (g.1.lTensor H t) =
        F ((place v w).lTensor H t) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero, map_zero]
      | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]
      | tmul a y => rfl
    exact e₁.trans ((congrArg _ (antipodeCoact_map c.comodule g x)).trans
      ((e₃ _).trans (congrArg F e₂).symm))
  pentagon V c c' W := by
    let F₁ : H ⊗[k] ((V ⊗[k] (c.carrier ⊗[k] c'.carrier)) ⊗[k] W) →ₗ[H]
        H ⊗[k] (((V ⊗[k] c.carrier) ⊗[k] c'.carrier) ⊗[k] W) :=
      ((TensorProduct.assoc k V c.carrier c'.carrier).symm.toLinearMap.rTensor W).baseChange H
    let F₂ : H ⊗[k] (((V ⊗[k] c.carrier) ⊗[k] c'.carrier) ⊗[k] W) →ₗ[H]
        H ⊗[k] ((V ⊗[k] c.carrier) ⊗[k] (c'.carrier ⊗[k] W)) := (balancing (V ⊙ᵣ c) c' W).hom.hom
    let F₃ : H ⊗[k] ((V ⊗[k] c.carrier) ⊗[k] (c'.carrier ⊗[k] W)) →ₗ[H]
        H ⊗[k] (V ⊗[k] (c.carrier ⊗[k] (c'.carrier ⊗[k] W))) :=
      (balancing V c (c' ⊙ₗ W)).hom.hom
    let F₄ : H ⊗[k] ((V ⊗[k] (c.carrier ⊗[k] c'.carrier)) ⊗[k] W) →ₗ[H]
        H ⊗[k] (V ⊗[k] ((c.carrier ⊗[k] c'.carrier) ⊗[k] W)) := (balancing V (c ⊗ c') W).hom.hom
    let F₅ : H ⊗[k] (V ⊗[k] ((c.carrier ⊗[k] c'.carrier) ⊗[k] W)) →ₗ[H]
        H ⊗[k] (V ⊗[k] (c.carrier ⊗[k] (c'.carrier ⊗[k] W))) :=
      ((TensorProduct.assoc k c.carrier c'.carrier W).toLinearMap.lTensor V).baseChange H
    refine ModuleCat.hom_ext ?_
    change F₃ ∘ₗ F₂ ∘ₗ F₁ = F₅ ∘ₗ F₄
    refine linearMap_ext_threefold' fun v z w => ?_
    induction z using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, zero_tmul, map_zero]
    | add s t hs ht => simp only [tmul_add, add_tmul, map_add, hs, ht]
    | tmul x y =>
      let S := (HopfAlgebra.antipode k (A := H))
      have e₂ : F₂ ((1 : H) ⊗ₜ (((v ⊗ₜ x) ⊗ₜ y) ⊗ₜ w)) =
          (place (v ⊗ₜ x) w).lTensor H (S.rTensor c'.carrier (c'.comodule.coact y)) :=
        (balancing_hom_tmul (V ⊗ c.carrier) c' W 1 (v ⊗ₜ x) y w).trans (one_smul _ _)
      have e₄ : F₄ ((1 : H) ⊗ₜ ((v ⊗ₜ (x ⊗ₜ y)) ⊗ₜ w)) =
          (place v w).lTensor H (S.rTensor (c.carrier ⊗[k] c'.carrier)
            (ComoduleBraiding.mulTensor (c.comodule.coact x ⊗ₜ c'.comodule.coact y))) :=
        (balancing_hom_tmul V (c ⊗ c') W 1 v (x ⊗ₜ y) w).trans (one_smul _ _)
      have e₃ : ∀ t : H ⊗[k] c'.carrier,
          F₃ ((place (v ⊗ₜ x) w).lTensor H (S.rTensor c'.carrier t)) =
            F₅ ((place v w).lTensor H (S.rTensor (c.carrier ⊗[k] c'.carrier)
              (ComoduleBraiding.mulTensor (c.comodule.coact x ⊗ₜ t)))) := fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero]
        | add s t hs ht => simp only [tmul_add, map_add, hs, ht]
        | tmul b y' =>
          refine (balancing_hom_tmul V c (c'.carrier ⊗ W) (S b) v x (y' ⊗ₜ w)).trans ?_
          change S b • (place v (y' ⊗ₜ[k] w)).lTensor H
            (S.rTensor c.carrier (c.comodule.coact x)) = _
          induction c.comodule.coact x using TensorProduct.induction_on with
          | zero => simp only [zero_tmul, map_zero, smul_zero]
          | add s t hs ht => simp only [add_tmul, map_add, smul_add, hs, ht]
          | tmul a x' =>
            change (S b * S a) ⊗ₜ[k] (v ⊗ₜ[k] (x' ⊗ₜ[k] (y' ⊗ₜ[k] w))) =
              S (a * b) ⊗ₜ[k] (v ⊗ₜ[k] (x' ⊗ₜ[k] (y' ⊗ₜ[k] w)))
            rw [HopfAlgebra.antipode_mul_antidistrib]
      exact (congrArg F₃ e₂).trans ((e₃ _).trans (congrArg F₅ e₄).symm)
  triangle V W := by
    refine ModuleCat.hom_ext (linearMap_ext_threefold' fun v a w => ?_)
    let F : H ⊗[k] (V ⊗[k] (k ⊗[k] W)) →ₗ[H] H ⊗[k] (V ⊗[k] W) :=
      ((TensorProduct.lid k W).toLinearMap.lTensor V).baseChange H
    have e₁ := (balancing_hom_tmul V (𝟙_ (ComodCat.{u} k H)) W 1 v a w).trans (one_smul _ _)
    have e₂ : antipodeCoact (𝟙_ (ComodCat.{u} k H)).comodule a = (1 : H) ⊗ₜ[k] a :=
      congrArg (· ⊗ₜ[k] a) HopfAlgebra.antipode_one
    refine (congrArg F (e₁.trans (congrArg _ e₂))).trans ?_
    change (1 : H) ⊗ₜ[k] (v ⊗ₜ[k] ((show k from a) • w)) =
      (1 : H) ⊗ₜ[k] (((show k from a) • v) ⊗ₜ[k] w)
    rw [smul_tmul]

end Balancing

end ComplementaryLemmas.FreeModules
