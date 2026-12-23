import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Exact
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Opposite.Mon
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

universe v₁ u₁

open TensorProduct

namespace Bialgebra

variable (R H A : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring A] [Algebra R A]

/-- An `H`-module algebra (an algebra in `Rep(H)`): an `H`-module structure `h ↦ (a ↦ h·a)` on the
algebra `A` with `h·(ab) = m(Δ(h)·(a ⊗ b))` and `h·1 = ε(h) 1`.
See more: egno-tensor-categories, Example 7.8.3(6).
Catalogue: qt-def-h-module-algebra. -/
structure ModuleAlgebra where
  /-- The action, an `H`-module structure on `A`. -/
  act : H →ₐ[R] Module.End R A
  act_mul (h : H) (a b : A) : act h (a * b) = LinearMap.mul' R A (_root_.TensorProduct.map
    (_root_.TensorProduct.lift act.toLinearMap) (_root_.TensorProduct.lift act.toLinearMap)
    (_root_.TensorProduct.tensorTensorTensorComm R H H A A
      (Coalgebra.comul (R := R) h ⊗ₜ (a ⊗ₜ b))))
  act_one (h : H) : act h 1 = Coalgebra.counit (R := R) h • (1 : A)

/-- An `H`-comodule algebra: a left coaction `ρ : A → H ⊗ A`, coassociative and counital, which is
an algebra map (equivalently, multiplication and unit of `A` are comodule maps).
Here `R` is any commutative semiring (EGNO: a field), and the finite-dimensional
convention of Remark 7.8.2 is not imposed: where `A` must lie in finite-dimensional
comodules, that hypothesis has to be assumed separately.
See more: egno-tensor-categories, Example 7.8.3(5).
Catalogue: qt-def-h-comodule-algebra. -/
structure ComoduleAlgebra where
  /-- The coaction `ρ : A → H ⊗ A`. -/
  coact : A →ₐ[R] H ⊗[R] A
  coassoc : _root_.TensorProduct.assoc R H H A ∘ₗ (Coalgebra.comul (R := R) (A := H)).rTensor A ∘ₗ
    coact.toLinearMap = coact.toLinearMap.lTensor H ∘ₗ coact.toLinearMap
  counit_coact : _root_.TensorProduct.lid R A ∘ₗ (Coalgebra.counit (R := R) (A := H)).rTensor A ∘ₗ
    coact.toLinearMap = LinearMap.id

variable {R H A}

/-- The smash product `A # H` of an `H`-module algebra: the space `A ⊗ H` with
`(a # h)(a' # h') = a (h₁·a') # h₂ h'`.
See more: egno-tensor-categories, Exercise 7.8.32.
Catalogue: qt-con-smash-product-2. -/
def SmashProduct (_M : ModuleAlgebra R H A) : Type _ := A ⊗[R] H

namespace SmashProduct

variable (M : ModuleAlgebra R H A)

/-- The additive structure of `A # H`, that of `A ⊗ H`.
See more: egno-tensor-categories, Exercise 7.8.32.
Catalogue: qt-con-smash-product-2. -/
instance : AddCommMonoid (SmashProduct M) := inferInstanceAs (AddCommMonoid (A ⊗[R] H))

/-- The `R`-module structure of `A # H`, that of `A ⊗ H`.
See more: egno-tensor-categories, Exercise 7.8.32.
Catalogue: qt-con-smash-product-2. -/
instance : Module R (SmashProduct M) := inferInstanceAs (Module R (A ⊗[R] H))

/-- The element `a # h = a ⊗ h` of `A # H`.
See more: egno-tensor-categories, Exercise 7.8.32.
Catalogue: qt-con-smash-product-2. -/
def mk (a : A) (h : H) : SmashProduct M := a ⊗ₜ[R] h

/-- The product of `A # H` as a bilinear map: `(a ⊗ h) ⊗ (a' ⊗ h') ↦ a (h₁·a') ⊗ h₂ h'`.
See more: egno-tensor-categories, Exercise 7.8.32.
Catalogue: qt-con-smash-product-2. -/
noncomputable def mulMap : (A ⊗[R] H) →ₗ[R] (A ⊗[R] H) →ₗ[R] (A ⊗[R] H) :=
  _root_.TensorProduct.curry <| (LinearMap.mul' R A).rTensor H ∘ₗ
    (_root_.TensorProduct.assoc R A A H).symm.toLinearMap ∘ₗ
    (_root_.TensorProduct.map (_root_.TensorProduct.lift M.act.toLinearMap) (LinearMap.mul' R H) ∘ₗ
      (_root_.TensorProduct.tensorTensorTensorComm R H H A H).toLinearMap ∘ₗ
        (Coalgebra.comul (R := R) (A := H)).rTensor (A ⊗[R] H)).lTensor A ∘ₗ
    (_root_.TensorProduct.assoc R A H (A ⊗[R] H)).toLinearMap

/-- The product of `A # H`.
See more: egno-tensor-categories, Exercise 7.8.32.
Catalogue: qt-con-smash-product-2. -/
noncomputable instance : Mul (SmashProduct M) := ⟨fun x y => mulMap M x y⟩

/-- The unit `1 # 1` of `A # H`.
See more: egno-tensor-categories, Exercise 7.8.32.
Catalogue: qt-con-smash-product-2. -/
instance : One (SmashProduct M) := ⟨mk M 1 1⟩

/-- The product of `A # H` is `mulMap`.
See more: egno-tensor-categories, Exercise 7.8.32.
Catalogue: qt-con-smash-product-2. -/
@[simp] lemma mul_def (x y : SmashProduct M) : x * y = mulMap M x y := rfl

/-- `h·(ab) = Σᵢ (lᵢ·a)(rᵢ·b)` for any expression `Δh = Σᵢ lᵢ ⊗ rᵢ`.
See more: egno-tensor-categories, Example 7.8.3(6).
Definition obligation of the `Semiring` instance on `SmashProduct` (its `mul_assoc`, through
`mulMap_assoc_tmul`). -/
private theorem _root_.Bialgebra.ModuleAlgebra.act_mul_of_comul (M : ModuleAlgebra R H A)
    {ι : Type*} (s : Finset ι) (l r : ι → H) {h : H}
    (hΔ : Coalgebra.comul (R := R) h = ∑ i ∈ s, l i ⊗ₜ r i) (a b : A) :
    M.act h (a * b) = ∑ i ∈ s, M.act (l i) a * M.act (r i) b := by
  rw [M.act_mul, hΔ]
  simp only [sum_tmul, map_sum, _root_.TensorProduct.tensorTensorTensorComm_tmul,
    _root_.TensorProduct.map_tmul, _root_.TensorProduct.lift.tmul, AlgHom.toLinearMap_apply,
    LinearMap.mul'_apply]

/-- `(a # h)(a' # h') = Σᵢ a (lᵢ·a') # rᵢ h'` for any expression `Δh = Σᵢ lᵢ ⊗ rᵢ`.
See more: egno-tensor-categories, Exercise 7.8.32.
Definition obligation of the `Semiring` instance on `SmashProduct` (its `mul_assoc`, `one_mul`
and `mul_one`). -/
private theorem mulMap_tmul_of_comul {ι : Type*} (s : Finset ι) (l r : ι → H) {h : H}
    (hΔ : Coalgebra.comul (R := R) h = ∑ i ∈ s, l i ⊗ₜ r i) (a a' : A) (h' : H) :
    mulMap M (a ⊗ₜ h) (a' ⊗ₜ h') = ∑ i ∈ s, (a * M.act (l i) a') ⊗ₜ[R] (r i * h') := by
  simp only [mulMap, _root_.TensorProduct.curry_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, _root_.TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul, hΔ, sum_tmul, map_sum,
    _root_.TensorProduct.tensorTensorTensorComm_tmul, _root_.TensorProduct.map_tmul,
    _root_.TensorProduct.lift.tmul, AlgHom.toLinearMap_apply, LinearMap.mul'_apply, tmul_sum,
    _root_.TensorProduct.assoc_symm_tmul]

/-- The product of `A # H` is associative on pure tensors, from coassociativity of `Δ`,
`Δ(hh') = Δh Δh'`, `act_mul` and multiplicativity of the action.
See more: egno-tensor-categories, Exercise 7.8.32.
Definition obligation of the `Semiring` instance on `SmashProduct` (its `mul_assoc`, through
`mulMap_assoc`). -/
private theorem mulMap_assoc_tmul (a a' a'' : A) (h h' h'' : H) :
    mulMap M (mulMap M (a ⊗ₜ h) (a' ⊗ₜ h')) (a'' ⊗ₜ h'') =
      mulMap M (a ⊗ₜ h) (mulMap M (a' ⊗ₜ h') (a'' ⊗ₜ h'')) := by
  classical
  set 𝓡 := Coalgebra.Repr.arbitrary R h
  set 𝓢 := Coalgebra.Repr.arbitrary R h'
  let 𝓡₁ := fun i => Coalgebra.Repr.arbitrary R (𝓡.left i)
  let 𝓡₂ := fun i => Coalgebra.Repr.arbitrary R (𝓡.right i)
  have hL : ∀ i, Coalgebra.comul (R := R) (𝓡.right i * h') =
      ∑ p ∈ (𝓡₂ i).index ×ˢ 𝓢.index,
        ((𝓡₂ i).left p.1 * 𝓢.left p.2) ⊗ₜ ((𝓡₂ i).right p.1 * 𝓢.right p.2) := by
    intro i
    rw [Bialgebra.comul_mul, ← (𝓡₂ i).eq, ← 𝓢.eq, Finset.sum_mul_sum, Finset.sum_product]
    simp only [Algebra.TensorProduct.tmul_mul_tmul]
  rw [mulMap_tmul_of_comul M 𝓡.index 𝓡.left 𝓡.right 𝓡.eq.symm,
    mulMap_tmul_of_comul M 𝓢.index 𝓢.left 𝓢.right 𝓢.eq.symm, map_sum, LinearMap.sum_apply,
    map_sum]
  simp only [mulMap_tmul_of_comul M _ _ _ (hL _),
    mulMap_tmul_of_comul M 𝓡.index 𝓡.left 𝓡.right 𝓡.eq.symm, Finset.sum_product]
  simp_rw [M.act_mul_of_comul _ _ _ (𝓡₁ _).eq.symm, Finset.mul_sum, sum_tmul, map_mul,
    Module.End.mul_apply]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have key := congrArg ((LinearMap.mul' R A).rTensor H ∘ₗ
    (_root_.TensorProduct.assoc R A A H).symm.toLinearMap ∘ₗ
    _root_.TensorProduct.map (LinearMap.mulLeft R a ∘ₗ LinearMap.applyₗ a' ∘ₗ M.act.toLinearMap)
      (_root_.TensorProduct.map (LinearMap.applyₗ (M.act (𝓢.left k) a'') ∘ₗ M.act.toLinearMap)
        (LinearMap.mulRight R (𝓢.right k * h''))))
    (Coalgebra.sum_tmul_tmul_eq 𝓡 𝓡₁ 𝓡₂)
  simp only [map_sum, LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
    LinearEquiv.coe_coe, _root_.TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
    LinearMap.mul'_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    LinearMap.applyₗ_apply_apply, AlgHom.toLinearMap_apply] at key
  simpa only [mul_assoc] using key.symm

/-- The product of `A # H` is associative.
See more: egno-tensor-categories, Exercise 7.8.32.
Definition obligation of the `Semiring` instance on `SmashProduct` (its `mul_assoc`). -/
private theorem mulMap_assoc (x y z : A ⊗[R] H) :
    mulMap M (mulMap M x y) z = mulMap M x (mulMap M y z) := by
  induction z using _root_.TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul a'' h'' =>
    induction y using _root_.TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | tmul a' h' =>
      induction x using _root_.TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
      | tmul a h => exact mulMap_assoc_tmul M a a' a'' h h' h''

/-- `1 # 1` is a left unit of `A # H`, from `Δ1 = 1 ⊗ 1` and `1·a = a`.
See more: egno-tensor-categories, Exercise 7.8.32.
Definition obligation of the `Semiring` instance on `SmashProduct` (its `one_mul`). -/
theorem mulMap_one_tmul (x : A ⊗[R] H) : mulMap M (1 ⊗ₜ 1) x = x := by
  induction x using _root_.TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x x' hx hx' => simp only [map_add, hx, hx']
  | tmul a h =>
    rw [mulMap_tmul_of_comul M {()} (fun _ => 1) (fun _ => 1)
      (by simp only [comul_one, Algebra.TensorProduct.one_def, Finset.sum_const,
        Finset.card_singleton, one_smul])]
    simp only [map_one, Module.End.one_apply, one_mul, Finset.sum_const, Finset.card_singleton,
      one_smul]

/-- `1 # 1` is a right unit of `A # H`, from `h·1 = ε(h) 1` and the counit law.
See more: egno-tensor-categories, Exercise 7.8.32.
Definition obligation of the `Semiring` instance on `SmashProduct` (its `mul_one`). -/
theorem mulMap_tmul_one (x : A ⊗[R] H) : mulMap M x (1 ⊗ₜ 1) = x := by
  induction x using _root_.TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a h =>
    set 𝓡 := Coalgebra.Repr.arbitrary R h
    rw [mulMap_tmul_of_comul M 𝓡.index 𝓡.left 𝓡.right 𝓡.eq.symm]
    simp only [M.act_one, mul_one, mul_smul_comm, smul_tmul, ← tmul_sum]
    rw [Coalgebra.sum_counit_smul 𝓡]

/-- `A # H` is a semiring: EGNO's product is associative with unit `1 # 1`.
See more: egno-tensor-categories, Exercise 7.8.32.
Catalogue: qt-con-smash-product-2. -/
noncomputable instance : Semiring (SmashProduct M) where
  left_distrib x y z := map_add (mulMap M x) y z
  right_distrib x y z := LinearMap.map_add₂ (mulMap M) x y z
  zero_mul x := LinearMap.map_zero₂ (mulMap M) x
  mul_zero x := map_zero (mulMap M x)
  mul_assoc := mulMap_assoc M
  one_mul := mulMap_one_tmul M
  mul_one := mulMap_tmul_one M

/-- `A # H` is an `R`-algebra (its product is `R`-bilinear).
See more: egno-tensor-categories, Exercise 7.8.32.
Catalogue: qt-con-smash-product-2. -/
noncomputable instance : Algebra R (SmashProduct M) :=
  Algebra.ofModule (fun r x y => LinearMap.map_smul₂ (mulMap M) r x y)
    (fun r x y => map_smul (mulMap M x) r y)

end SmashProduct

end Bialgebra

/-- A (left) coideal subalgebra of a bialgebra `H`: a subalgebra `K` with `Δ(K) ⊆ H ⊗ K`, the
image of `H ⊗ K → H ⊗ H` (injective over a field).
See more: egno-tensor-categories, Example 7.8.3(5).
Catalogue: qt-def-coideal-subalgebra. -/
def Subalgebra.IsCoidealSubalgebra {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
    (K : Subalgebra R H) : Prop :=
  ∀ x ∈ K, Coalgebra.comul (R := R) x ∈ LinearMap.range (K.val.toLinearMap.lTensor H)

/-- The twisted group algebra `(kH)_ψ` in `Vec_G^ω`: a subgroup `H ≤ G` and a 2-cochain `ψ` on `H`
with `ω|_H = d²ψ`, in the form of associativity of `δ_h ⊗ δ_{h'} ↦ ψ(h,h') δ_{hh'}` against the
associator `ω` of `Vec_G^ω`. For `ω = 1` it is the ordinary twisted group algebra `kH_ψ`.
See more: egno-tensor-categories, Example 7.8.3(4).
Catalogue: qt-def-twisted-group-algebra-in-a-pointed-category-with-a-3-cocycle. -/
structure TwistedGroupAlgebraObject (k : Type*) [Field k] {G : Type*} [Group G]
    (ω : G × G × G → kˣ) where
  /-- The subgroup `H ≤ G` supporting the algebra. -/
  H : Subgroup G
  /-- The 2-cochain `ψ` on `H`. -/
  ψ : H × H → kˣ
  mul_assoc' (a b c : H) : ψ (a, b) * ψ (a * b, c) = ω (a, b, c) * (ψ (b, c) * ψ (a, b * c))

namespace TwistedGroupAlgebraObject

variable {k : Type*} [Field k] {G : Type*} [Group G] {ω : G × G × G → kˣ}

/-- The multiplication of `(kH)_ψ` on `⊕_{h ∈ H} k δ_h = H →₀ k`: `δ_a δ_b = ψ(a,b) δ_{ab}`.
See more: egno-tensor-categories, Example 7.8.3(4).
Catalogue: qt-def-twisted-group-algebra-in-a-pointed-category-with-a-3-cocycle. -/
noncomputable def mul (T : TwistedGroupAlgebraObject k ω) :
    (T.H →₀ k) →ₗ[k] (T.H →₀ k) →ₗ[k] (T.H →₀ k) :=
  Finsupp.lsum k fun a => LinearMap.toSpanSingleton k _ <| Finsupp.lsum k fun b =>
    LinearMap.toSpanSingleton k _ (Finsupp.single (a * b) (T.ψ (a, b) : k))

/-- The unit `ψ(1,1)⁻¹ δ_1` of `(kH)_ψ`.
See more: egno-tensor-categories, Example 7.8.3(4).
Catalogue: qt-def-twisted-group-algebra-in-a-pointed-category-with-a-3-cocycle. -/
noncomputable def one (T : TwistedGroupAlgebraObject k ω) : T.H →₀ k :=
  Finsupp.single 1 ((T.ψ (1, 1))⁻¹ : kˣ)

end TwistedGroupAlgebraObject

namespace CategoryTheory

open MonoidalCategory MonoidalLeftAction MonoidalOpposite _root_.CategoryTheory.MonObj Limits

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

open scoped RightMod

namespace RightMod

variable {A : C} [MonObj A]

/-- The action `p : M ⊗ A → M` of a right module.
See more: egno-tensor-categories, Definition 7.8.5.
Catalogue: qt-def-tensor-product-over-an-algebra. -/
def act (M : RightMod C A) : M.X ⊗ A ⟶ M.X := ModObj.smul (M := mop A) (X := M.X)

/-- A module map from a map `f` of underlying objects commuting with the actions.
See more: egno-tensor-categories, Definition 7.8.20.
Catalogue: qt-def-exact-algebra. -/
def homMk {M N : RightMod C A} (f : M.X ⟶ N.X) (h : M.act ≫ f = f ▷ A ≫ N.act) : M ⟶ N :=
  Mod.Hom.mk' f h

/-- The unit law `p ∘ (M ◁ η) = ρ` of a right module.
See more: egno-tensor-categories, Definition 7.8.5.
Catalogue: qt-def-tensor-product-over-an-algebra. -/
@[simp] lemma one_act (M : RightMod C A) : M.X ◁ η ≫ M.act = (ρ_ M.X).hom :=
  ModObj.one_smul (M := mop A) M.X
/-- The associativity law `p ∘ (M ◁ μ) = p (p ⊗ 1) α⁻¹` of a right module.
See more: egno-tensor-categories, Definition 7.8.5.
Catalogue: qt-def-tensor-product-over-an-algebra. -/
@[simp] lemma mul_act (M : RightMod C A) :
    M.X ◁ μ ≫ M.act = (α_ M.X A A).inv ≫ M.act ▷ A ≫ M.act :=
  ModObj.mul_smul (M := mop A) M.X
/-- A module map commutes with the actions.
See more: egno-tensor-categories, Definition 7.8.20.
Catalogue: qt-def-exact-algebra. -/
@[simp] lemma act_hom {M N : RightMod C A} (f : M ⟶ N) : M.act ≫ f.hom = f.hom ▷ A ≫ N.act :=
  IsModHom.smul_hom
/-- The underlying map of `homMk f` is `f`.
See more: egno-tensor-categories, Definition 7.8.20.
Catalogue: qt-def-exact-algebra. -/
@[simp] lemma homMk_hom {M N : RightMod C A} (f : M.X ⟶ N.X) (h) : (homMk f h).hom = f := rfl

/-- The tensor product `M ⊗_A N` of a right `A`-module `(M, p)` and a left `A`-module `(N, q)`:
the coequalizer of `p ⊗ 1_N` and `(1_M ⊗ q) ∘ α` from `(M ⊗ A) ⊗ N` to `M ⊗ N`.
Here `C` is any monoidal category with coequalizers, e.g. a multitensor category; when `C` is
abelian, this coequalizer is the cokernel of the difference of the two maps.
See more: egno-tensor-categories, Definition 7.8.21.
Catalogue: qt-def-tensor-product-over-an-algebra. -/
noncomputable def relTensor [HasCoequalizers C] (M : RightMod C A) (N : Mod C A) : C :=
  coequalizer (M.act ▷ N.X) ((α_ M.X A N.X).hom ≫ M.X ◁ ModObj.smul (M := A) (X := N.X))

end RightMod

variable (A : C) [MonObj A]

/-- An exact algebra: `Mod_C(A)` is an exact module category, i.e. `P ⊙ₗ M` is projective in
`Mod_C(A)` for every projective `P ∈ C` and every right `A`-module `M` (the `C`-action is
`RightMod.leftAction`, `P ⊙ₗ (M, p) = (P ⊗ M, (P ◁ p) ∘ α)`).
See more: egno-tensor-categories, Definition 7.8.20.
Catalogue: qt-def-exact-algebra. -/
def MonObj.IsExact : Prop := ∀ (P : C) [Projective P] (M : RightMod C A), Projective (P ⊙ₗ M)

/-- Algebras `A`, `B` in `C` are Morita equivalent if `Mod_C(A)` and `Mod_C(B)` are equivalent
as `C`-module categories: some equivalence `Mod_C(A) ⥤ Mod_C(B)` carries a `C`-module functor
structure (`Functor.LeftLinear`).
See more: egno-tensor-categories, Definition 7.8.17.
Catalogue: qt-def-morita-equivalence. -/
def MonObj.IsMoritaEquivalent (B : C) [MonObj B] : Prop :=
  ∃ F : RightMod C A ⥤ RightMod C B, F.IsEquivalence ∧ Nonempty (F.LeftLinear C)

end CategoryTheory
