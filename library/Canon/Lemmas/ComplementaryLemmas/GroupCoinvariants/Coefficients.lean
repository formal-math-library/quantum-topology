import Canon.Lemmas.ComplementaryLemmas.GroupCoinvariants.Balanced
import Canon.Lemmas.ComplementaryLemmas.GroupCoinvariants.ModuleFunctors
import Canon.RingTheory.HopfAlgebra.Graded.Module

/-!
# The action of a Hopf algebra on a functor balanced over its comodules

Let `F` be a functor of two vector spaces balanced over the comodules of a Hopf algebra `H`. A
vector `x` and a linear map `f : c ⟶ Y` out of a comodule `c` give a map `F (k, k) ⟶ F (Y, k)`: put
`x` into the second variable, move `c` to the first one and apply `f`. For the comodule `H` and its
counit this is an action of `H` on `F (k, k)`, and it determines the balancing.
-/

noncomputable section

open CategoryTheory MonoidalCategory PrTensor TensorProduct Coalgebra

open ComplementaryLemmas.ModuleFunctors ComplementaryLemmas.ComoduleAction

open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace ComplementaryLemmas.BalancedAction

attribute [local instance] leftAction rightAction

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  (F : TensorCat.BalancedFunctor k (ComodCat.{u} k H) (ModuleCat.{u} k) (ModuleCat.{u} k) L)

/-! ### Naturality of the inverse of the balancing -/

/-- The inverse of the balancing is natural in the first vector space. -/
theorem map_app_balancing_inv {V V' : ModuleCat.{u} k} (f : V ⟶ V') (c : ComodCat.{u} k H)
    (W : ModuleCat.{u} k) : (F.functor.map f).app (c ⊙ₗ W) ≫ (F.balancing V' c W).inv =
      (F.balancing V c W).inv ≫ (F.functor.map (f ⊵ᵣ c)).app W := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  simpa using (F.balancing_naturality f (𝟙 c) (𝟙 W)).symm

/-- The inverse of the balancing is natural in the comodule. -/
theorem map_actionHomLeft_balancing_inv (V : ModuleCat.{u} k) {c c' : ComodCat.{u} k H}
    (g : c ⟶ c') (W : ModuleCat.{u} k) :
    (F.functor.obj V).map (g ⊵ₗ W) ≫ (F.balancing V c' W).inv =
      (F.balancing V c W).inv ≫ (F.functor.map (V ⊴ᵣ g)).app W := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  simpa using (F.balancing_naturality (𝟙 V) g (𝟙 W)).symm

/-- The inverse of the balancing is natural in the second vector space. -/
theorem map_actionHomRight_balancing_inv (V : ModuleCat.{u} k) (c : ComodCat.{u} k H)
    {W W' : ModuleCat.{u} k} (h : W ⟶ W') :
    (F.functor.obj V).map (c ⊴ₗ h) ≫ (F.balancing V c W').inv =
      (F.balancing V c W).inv ≫ (F.functor.obj (V ⊙ᵣ c)).map h := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  simpa using (F.balancing_naturality (𝟙 V) (𝟙 c) h).symm

/-! ### The maps given by a vector and a linear map -/

/-- The value of a functor of two vector spaces at the ground field. -/
abbrev value : L :=
  (F.functor.obj (ModuleCat.of k k)).obj (ModuleCat.of k k)

/-- The map `F (k, k) ⟶ F (Y, k)` that puts the vector `x` of the comodule `c` into the second
variable, moves `c` to the first variable and applies `f`. -/
def coefficient {c : ComodCat.{u} k H} (x : c.carrier) {Y : ModuleCat.{u} k} (f : c.carrier ⟶ Y) :
    value F ⟶ (F.functor.obj Y).obj (ModuleCat.of k k) :=
  (F.functor.obj (ModuleCat.of k k)).map (element x ≫ (ρ_ c.carrier).inv) ≫
    (F.balancing (ModuleCat.of k k) c (ModuleCat.of k k)).inv ≫
      (F.functor.map ((λ_ c.carrier).hom ≫ f)).app (ModuleCat.of k k)

/-- Maps after `f` go through. -/
theorem coefficient_comp {c : ComodCat.{u} k H} (x : c.carrier) {Y Y' : ModuleCat.{u} k}
    (f : c.carrier ⟶ Y) (g : Y ⟶ Y') :
    coefficient F x (f ≫ g) = coefficient F x f ≫ (F.functor.map g).app (ModuleCat.of k k) := by
  simp only [coefficient, Functor.map_comp, NatTrans.comp_app, Category.assoc]

/-- A map of comodules can be applied to the vector or put before the linear map. -/
theorem coefficient_map {c d : ComodCat.{u} k H} (g : c ⟶ d) (x : c.carrier)
    {Y : ModuleCat.{u} k} (f : d.carrier ⟶ Y) :
    coefficient F (g.1 x) f = coefficient F x (underlying g ≫ f) := by
  have h₁ : element (g.1 x) ≫ (ρ_ d.carrier).inv =
      (element x ≫ (ρ_ c.carrier).inv) ≫ (g ⊵ₗ ModuleCat.of k k) := by
    have : element (g.1 x) = element x ≫ underlying g := (element_comp x (underlying g)).symm
    rw [this, Category.assoc, Category.assoc]
    exact congrArg _ (rightUnitor_inv_naturality (underlying g))
  have h₂ : (ModuleCat.of k k ⊴ᵣ g) ≫ (λ_ d.carrier).hom ≫ f =
      (λ_ c.carrier).hom ≫ underlying g ≫ f := by
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ f) (leftUnitor_naturality (underlying g))
  rw [coefficient, h₁, Functor.map_comp, Category.assoc,
    reassoc_of% (map_actionHomLeft_balancing_inv F (ModuleCat.of k k) g (ModuleCat.of k k)),
    ← NatTrans.comp_app, ← Functor.map_comp, h₂]
  rfl

/-- The maps are linear in the vector. -/
def coefficientLinear (c : ComodCat.{u} k H) {Y : ModuleCat.{u} k} (f : c.carrier ⟶ Y) :
    c.carrier →ₗ[k] (value F ⟶ (F.functor.obj Y).obj (ModuleCat.of k k)) where
  toFun x := coefficient F x f
  map_add' x y := by
    have := (F.isRightExactBilinear.1 (ModuleCat.of k k)).1
    rw [coefficient, element_add, Preadditive.add_comp, Functor.map_add, Preadditive.add_comp]
    rfl
  map_smul' a x := by
    have := (F.isRightExactBilinear.1 (ModuleCat.of k k)).1
    have := (F.isRightExactBilinear.1 (ModuleCat.of k k)).2.1
    have h : element (M := c.carrier) (a • x) = a • element x := by
      ext
      simp [element]
    rw [coefficient, h, Linear.smul_comp, Functor.map_smul, Linear.smul_comp]
    rfl

/-! ### The action of the Hopf algebra -/

variable (k H) in
/-- The Hopf algebra as a comodule over itself. -/
def regular : ComodCat.{u} k H :=
  ⟨ModuleCat.of k H, LeftComodule.self k H⟩

/-- The counit, as a linear map out of the comodule `H`. -/
def counitHom : (regular k H).carrier ⟶ ModuleCat.of k k :=
  ModuleCat.ofHom counit

/-- The action of `h : H` on the value at the ground field. -/
def act (h : H) : value F ⟶ value F :=
  coefficient F (c := regular k H) h counitHom

/-- The balancing of a tensor product moves its factors one after the other. -/
theorem balancing_tensor_inv (c d : ComodCat.{u} k H) (V W : ModuleCat.{u} k) :
    (F.balancing V (c ⊗ d) W).inv =
      (F.functor.obj V).map (αₗ c d W).hom ≫ (F.balancing V c (d ⊙ₗ W)).inv ≫
        (F.balancing (V ⊙ᵣ c) d W).inv ≫ (F.functor.map (αᵣ V c d).inv).app W := by
  have h := F.pentagon V c d W
  rw [← cancel_epi (F.balancing V (c ⊗ d) W).hom, Iso.hom_inv_id, ← reassoc_of% h,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, ← NatTrans.comp_app, ← Functor.map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, NatTrans.id_app]

/-- The tensor product of two vectors, as a vector of the tensor product of the comodules. -/
def tmul {c d : ComodCat.{u} k H} (x : c.carrier) (y : d.carrier) : (c ⊗ d).carrier :=
  (x ⊗ₜ[k] y : c.carrier ⊗[k] d.carrier)

/-- The maps given by a tensor product of two vectors are composites. -/
theorem coefficient_tensor {c d : ComodCat.{u} k H} (x : c.carrier) (y : d.carrier)
    (f : c.carrier ⟶ ModuleCat.of k k) {Y : ModuleCat.{u} k} (g : d.carrier ⟶ Y)
    (q : (c ⊗ d).carrier ⟶ Y)
    (hq : ∀ (x : c.carrier) (y : d.carrier), q.hom (tmul x y) = (show k from f.hom x) • g.hom y) :
    coefficient F (tmul x y) q = coefficient F x f ≫ coefficient F y g := by
  let h : ModuleCat.of k k ⟶ d ⊙ₗ ModuleCat.of k k := element y ≫ (ρ_ d.carrier).inv
  let p : ModuleCat.of k k ⊙ᵣ c ⟶ ModuleCat.of k k := (λ_ c.carrier).hom ≫ f
  have e₁ : (element (tmul x y) ≫ (ρ_ (c ⊗ d).carrier).inv) ≫ (αₗ c d (ModuleCat.of k k)).hom =
      (element x ≫ (ρ_ c.carrier).inv) ≫ (c ⊴ₗ h) := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change TensorProduct.assoc k c.carrier d.carrier k (((1 : k) • (x ⊗ₜ[k] y)) ⊗ₜ[k] (1 : k)) =
      ((1 : k) • x) ⊗ₜ[k] (((1 : k) • y) ⊗ₜ[k] (1 : k))
    rw [one_smul, one_smul, one_smul, TensorProduct.assoc_tmul]
  have e₂ : (αᵣ (ModuleCat.of k k) c d).inv ≫ (λ_ (c ⊗ d).carrier).hom ≫ q =
      (p ⊵ᵣ d) ≫ (λ_ d.carrier).hom ≫ g := by
    refine ModuleCat.hom_ext (TensorProduct.ext_threefold fun (a : k) x y => ?_)
    change q.hom (a • tmul x y) = g.hom ((show k from f.hom (a • x)) • y)
    rw [map_smul, hq, map_smul, map_smul, smul_smul]
    rfl
  have h₁ := map_actionHomRight_balancing_inv F (ModuleCat.of k k) c h
  have h₂ := map_app_balancing_inv F p d (ModuleCat.of k k)
  have h₃ := (F.functor.map p).naturality h
  have e₃ : (F.functor.map (αᵣ (ModuleCat.of k k) c d).inv).app (ModuleCat.of k k) ≫
      (F.functor.map ((λ_ (c ⊗ d).carrier).hom ≫ q)).app (ModuleCat.of k k) =
        (F.functor.map (p ⊵ᵣ d)).app (ModuleCat.of k k) ≫
          (F.functor.map ((λ_ d.carrier).hom ≫ g)).app (ModuleCat.of k k) := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, e₂, Functor.map_comp, NatTrans.comp_app]
  have e₄ : (F.functor.obj (ModuleCat.of k k)).map
      (element (tmul x y) ≫ (ρ_ (c ⊗ d).carrier).inv) ≫
        (F.functor.obj (ModuleCat.of k k)).map (αₗ c d (ModuleCat.of k k)).hom =
      (F.functor.obj (ModuleCat.of k k)).map (element x ≫ (ρ_ c.carrier).inv) ≫
        (F.functor.obj (ModuleCat.of k k)).map (c ⊴ₗ h) := by
    rw [← Functor.map_comp, e₁, Functor.map_comp]
  rw [coefficient, balancing_tensor_inv, Category.assoc, Category.assoc, Category.assoc, e₃,
    reassoc_of% e₄, reassoc_of% h₁, ← reassoc_of% h₂, reassoc_of% h₃]
  simp only [coefficient, Category.assoc]
  rfl

variable (k H) in
/-- The unit of the Hopf algebra, as a map of comodules. -/
def unitHom : 𝟙_ (ComodCat.{u} k H) ⟶ regular k H :=
  ⟨Algebra.linearMap k H, by
    refine LinearMap.ext_ring ?_
    change comul (R := k) (algebraMap k H 1) = (Algebra.linearMap k H).lTensor H ((1 : H) ⊗ₜ[k] 1)
    rw [map_one, Bialgebra.comul_one, LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one]
    rfl⟩

variable (k H) in
/-- The multiplication of the Hopf algebra, as a map of comodules. -/
def mulHom : regular k H ⊗ regular k H ⟶ regular k H :=
  ⟨LinearMap.mul' k H, by
    have h : ∀ s t : H ⊗[k] H, s * t =
        (LinearMap.mul' k H).lTensor H (ComoduleBraiding.mulTensor (s ⊗ₜ t)) := fun s t => by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add s s' hs hs' => rw [add_mul, hs, hs', add_tmul, map_add, map_add]
      | tmul a b =>
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add t t' ht ht' => rw [mul_add, ht, ht', tmul_add, map_add, map_add]
        | tmul c d => simp
    refine TensorProduct.ext' fun (a : H) (b : H) => ?_
    exact (Bialgebra.comul_mul (R := k) a b).trans (h _ _)⟩

/-- The unit of the Hopf algebra acts as the identity. -/
theorem act_one : act F 1 = 𝟙 _ := by
  have e₁ : underlying (unitHom k H) ≫ counitHom = 𝟙 _ :=
    ModuleCat.hom_ext (LinearMap.ext_ring (by
      change counit (R := k) (algebraMap k H 1) = 1
      rw [map_one, Bialgebra.counit_one]))
  have e₂ : (unitHom k H).1 (1 : k) = (1 : H) := map_one (algebraMap k H)
  have e₃ := coefficient_map F (c := 𝟙_ (ComodCat.{u} k H)) (unitHom k H) (1 : k) counitHom
  rw [e₂, e₁] at e₃
  have e₄ : element (M := (𝟙_ (ComodCat.{u} k H)).carrier) (1 : k) ≫
      (ρ_ (𝟙_ (ComodCat.{u} k H)).carrier).inv = (λₗ[ComodCat.{u} k H] (ModuleCat.of k k)).inv :=
    ModuleCat.hom_ext (LinearMap.ext_ring (congrArg (· ⊗ₜ[k] (1 : k)) (one_smul k (1 : k))))
  have e₅ : (λ_ (𝟙_ (ComodCat.{u} k H)).carrier).hom ≫ 𝟙 _ =
      (ρᵣ[ComodCat.{u} k H] (ModuleCat.of k k)).hom :=
    ModuleCat.hom_ext (TensorProduct.ext' fun a b => mul_comm (show k from a) (show k from b))
  have e₆ : (F.functor.obj (ModuleCat.of k k)).map
      (λₗ[ComodCat.{u} k H] (ModuleCat.of k k)).inv ≫
        (F.balancing (ModuleCat.of k k) (𝟙_ (ComodCat.{u} k H)) (ModuleCat.of k k)).inv ≫
          (F.functor.map (ρᵣ[ComodCat.{u} k H] (ModuleCat.of k k)).hom).app (ModuleCat.of k k) =
      𝟙 _ := by
    rw [← F.triangle, Iso.inv_hom_id_assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
  exact e₃.trans ((congrArg₂ (fun p q => (F.functor.obj (ModuleCat.of k k)).map p ≫
    (F.balancing (ModuleCat.of k k) (𝟙_ (ComodCat.{u} k H)) (ModuleCat.of k k)).inv ≫
      (F.functor.map q).app (ModuleCat.of k k)) e₄ e₅).trans e₆)

/-- The action takes products to composites. -/
theorem act_mul (a b : H) : act F (a * b) = act F a ≫ act F b := by
  have e₁ := coefficient_tensor F (c := regular k H) (d := regular k H) a b counitHom counitHom
    (underlying (mulHom k H) ≫ counitHom) fun (x : H) (y : H) => (Bialgebra.counit_mul (R := k) x y)
  exact (coefficient_map F (mulHom k H) (tmul (c := regular k H) (d := regular k H) a b)
    counitHom).trans e₁

/-- The action of the Hopf algebra on the value at the ground field. -/
def action : H →ₐ[k] (End (value F))ᵐᵒᵖ where
  toFun h := MulOpposite.op (act F h)
  map_one' := congrArg MulOpposite.op (act_one F)
  map_mul' a b := congrArg MulOpposite.op (act_mul F a b)
  map_zero' := congrArg MulOpposite.op ((coefficientLinear F (regular k H) counitHom).map_zero)
  map_add' a b :=
    congrArg MulOpposite.op ((coefficientLinear F (regular k H) counitHom).map_add a b)
  commutes' a := congrArg MulOpposite.op (by
    rw [Algebra.algebraMap_eq_smul_one]
    exact ((coefficientLinear F (regular k H) counitHom).map_smul a (1 : H)).trans
      (congrArg (a • ·) (act_one F)))

/-! ### The balancing in terms of the action -/

variable (H) in
/-- The cofree comodule `H ⊗ Y` on a vector space `Y`. -/
def cofree (Y : ModuleCat.{u} k) : ComodCat.{u} k H :=
  ⟨ModuleCat.of k (H ⊗[k] Y), LeftComodule.coextended k H Y⟩

/-- The counit of the cofree comodule on `Y`. -/
def cofreeCounit (Y : ModuleCat.{u} k) : (cofree H Y).carrier ⟶ Y :=
  ModuleCat.ofHom ((TensorProduct.lid k Y).toLinearMap ∘ₗ counit.rTensor Y)

/-- The coaction of a comodule, as a map to the cofree comodule. -/
def coactHom (c : ComodCat.{u} k H) : c ⟶ cofree H c.carrier :=
  ⟨c.comodule.coact, by
    change (TensorProduct.assoc k H H c.carrier).toLinearMap ∘ₗ comul.rTensor c.carrier ∘ₗ
      c.comodule.coact = _
    exact c.comodule.coassoc⟩

/-- The maps at a vector of a comodule are given by the coaction and the cofree comodule. -/
theorem coefficient_id {c : ComodCat.{u} k H} (x : c.carrier) :
    coefficient F x (𝟙 c.carrier) =
      coefficient F (c := cofree H c.carrier) (c.comodule.coact x) (cofreeCounit c.carrier) := by
  refine Eq.trans (congrArg (coefficient F x) ?_)
    (coefficient_map F (coactHom c) x (cofreeCounit c.carrier)).symm
  exact ModuleCat.hom_ext c.comodule.counit_coact.symm

/-- The inclusion of the comodule `H` in a cofree comodule at a vector. -/
def cofreeInclusion {Y : ModuleCat.{u} k} (y : Y) : regular k H ⟶ cofree H Y :=
  ⟨(TensorProduct.mk k H Y).flip y, by
    refine LinearMap.ext fun (h : H) => ?_
    change TensorProduct.assoc k H H Y (comul (R := k) h ⊗ₜ y) =
      ((TensorProduct.mk k H Y).flip y).lTensor H (comul (R := k) h)
    induction comul (R := k) h using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => rw [add_tmul, map_add, hs, ht, map_add]
    | tmul a b => rfl⟩

/-- On the cofree comodule the maps are given by the action of `H`. -/
theorem coefficient_cofree {Y : ModuleCat.{u} k} (h : H) (y : Y) :
    coefficient F (c := cofree H Y) (h ⊗ₜ[k] y : H ⊗[k] Y) (cofreeCounit Y) =
      act F h ≫ (F.functor.map (element y)).app (ModuleCat.of k k) := by
  have e : underlying (cofreeInclusion y) ≫ cofreeCounit Y = counitHom (H := H) ≫ element y := rfl
  have e₁ := coefficient_map F (c := regular k H) (cofreeInclusion y) h (cofreeCounit Y)
  have e₂ := coefficient_comp F (c := regular k H) h counitHom (element y)
  exact e₁.trans ((congrArg (coefficient F (c := regular k H) h) e).trans e₂)

end ComplementaryLemmas.BalancedAction
