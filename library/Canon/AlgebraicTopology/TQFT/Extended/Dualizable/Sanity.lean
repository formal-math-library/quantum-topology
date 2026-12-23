import Canon.AlgebraicTopology.TQFT.Extended.Dualizable
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.LinearAlgebra.Contraction
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

open CategoryTheory.Bicategory CategoryTheory.Limits
open scoped TensorProduct

namespace CategoryTheory

universe w v u w' v' u' w₁ v₁ u₁

namespace Bicategory

namespace DualizableBool

/-- The locally discrete 2-category on the discrete category `{false, true}`. -/
abbrev Obj := LocallyDiscrete (Discrete Bool)

/-- The unique 1-cell `a ⟶ b` when `a = b`. -/
def cell {a b : Obj} (p : a.as.as = b.as.as) : a ⟶ b :=
  Discrete.mk (eqToHom (Discrete.ext p))

/-- 1-cells of `Obj` with the same endpoints are equal. -/
theorem cell_eq {a b : Obj} (f g : a ⟶ b) : f = g :=
  Discrete.ext (Subsingleton.elim _ _)

/-- Objects of `Obj` are determined by their underlying `Bool`. -/
theorem obj_ext {a b : Obj} (h : a.as.as = b.as.as) : a = b :=
  LocallyDiscrete.ext (Discrete.ext h)

/-- Functors into hom-categories of `Obj` with equal endpoints are `HEq`. -/
theorem heq_of_hom {x y x' y' x'' y'' : Obj} (hx : x' = x'') (hy : y' = y'')
    (F : (x ⟶ y) ⥤ (x' ⟶ y')) (G : (x ⟶ y) ⥤ (x'' ⟶ y'')) : HEq F G := by
  subst hx hy
  exact heq_of_eq (Functor.ext (fun _ => cell_eq _ _) (fun _ _ _ => Subsingleton.elim _ _))

/-- 2-cells of `Obj` with equal endpoints are `HEq`. -/
theorem heq_of_twoCell {x y x' y' : Obj} (hx : x = x') (hy : y = y') {f g : x ⟶ y}
    {f' g' : x' ⟶ y'} (φ : f ⟶ g) (ψ : f' ⟶ g') : HEq φ ψ := by
  subst hx hy
  obtain rfl := cell_eq f f'
  obtain rfl := cell_eq g g'
  exact heq_of_eq (Subsingleton.elim _ _)

/-- In `Obj` any two opposite 1-cells are adjoint. -/
def adjOf {a b : Obj} (f : a ⟶ b) (g : b ⟶ a) : f ⊣ g where
  unit := eqToHom (cell_eq _ _)
  counit := eqToHom (cell_eq _ _)
  left_triangle := Subsingleton.elim _ _
  right_triangle := Subsingleton.elim _ _

/-- `a ⊗ -` (or `- ⊗ a`) on 1-cells of `Obj`, for a map of objects `t`. -/
def tensor {x y : Obj} (t : Bool → Bool) :
    (x ⟶ y) ⥤ ((⟨⟨t x.as.as⟩⟩ : Obj) ⟶ (⟨⟨t y.as.as⟩⟩ : Obj)) where
  obj f := cell (congrArg t (Discrete.eq_of_hom f.as))
  map _ := 𝟙 _
  map_id _ := rfl
  map_comp _ _ := Subsingleton.elim _ _

/-- The locally discrete Gray monoid on `{false, true}` with a monoid law `t`, unit `u`. -/
def grayMonoid (t : Bool → Bool → Bool) (u : Bool) (assoc : ∀ a b c, t (t a b) c = t a (t b c))
    (hl : ∀ a, t u a = a) (hr : ∀ a, t a u = a) : GrayMonoid Obj where
  tensorObj a b := ⟨⟨t a.as.as b.as.as⟩⟩
  tensorUnit := ⟨⟨u⟩⟩
  tensorObj_assoc a b c := obj_ext (assoc _ _ _)
  tensorObj_unit_left _ := obj_ext (hl _)
  tensorObj_unit_right _ := obj_ext (hr _)
  leftTensor a _ _ := tensor (t a.as.as ·)
  rightTensor b _ _ := tensor (t · b.as.as)
  leftTensor_id _ _ := cell_eq _ _
  leftTensor_comp _ _ _ _ _ _ := cell_eq _ _
  rightTensor_id _ _ := cell_eq _ _
  rightTensor_comp _ _ _ _ _ _ := cell_eq _ _
  leftTensor_whiskerLeft := by intros; exact Subsingleton.elim _ _
  leftTensor_whiskerRight := by intros; exact Subsingleton.elim _ _
  rightTensor_whiskerLeft := by intros; exact Subsingleton.elim _ _
  rightTensor_whiskerRight := by intros; exact Subsingleton.elim _ _
  leftTensor_unit _ _ := heq_of_hom (obj_ext (hl _)) (obj_ext (hl _)) _ _
  rightTensor_unit _ _ := heq_of_hom (obj_ext (hr _)) (obj_ext (hr _)) _ _
  leftTensor_tensor _ _ _ _ := heq_of_hom (obj_ext (assoc _ _ _).symm)
    (obj_ext (assoc _ _ _).symm) _ _
  rightTensor_tensor _ _ _ _ := heq_of_hom (obj_ext (assoc _ _ _)) (obj_ext (assoc _ _ _)) _ _
  leftTensor_rightTensor _ _ _ _ := heq_of_hom (obj_ext (assoc _ _ _).symm)
    (obj_ext (assoc _ _ _).symm) _ _
  interchange _ _ := eqToIso (cell_eq _ _)
  interchange_naturality_left := by intros; exact Subsingleton.elim _ _
  interchange_naturality_right := by intros; exact Subsingleton.elim _ _
  interchange_comp_left := by intros; exact Subsingleton.elim _ _
  interchange_comp_right := by intros; exact Subsingleton.elim _ _
  leftTensor_interchange _ _ _ _ _ _ _ := heq_of_twoCell (obj_ext (assoc _ _ _).symm)
    (obj_ext (assoc _ _ _).symm) _ _
  rightTensor_interchange _ _ _ _ _ _ _ := heq_of_twoCell (obj_ext (assoc _ _ _))
    (obj_ext (assoc _ _ _)) _ _
  interchange_middle _ _ _ _ _ _ _ := heq_of_twoCell (obj_ext (assoc _ _ _))
    (obj_ext (assoc _ _ _)) _ _

/-- The Gray monoid `({false, true}, xor)`, a group: every object is invertible. -/
def xorGray : GrayMonoid Obj :=
  grayMonoid (· ^^ ·) false (by decide) (by decide) (by decide)

/-- The Gray monoid `({false, true}, ∨)`: `true` is not invertible. -/
def orGray : GrayMonoid Obj :=
  grayMonoid (· || ·) false (by decide) (by decide) (by decide)

/-- Every object of `xorGray` is its own dual. -/
def xorDual (x : Obj) : xorGray.DualityData x x where
  coev := cell (Bool.xor_self x.as.as).symm
  ev := cell (Bool.xor_self x.as.as)
  zigzagLeft := eqToIso (cell_eq _ _)
  zigzagRight := eqToIso (cell_eq _ _)

end DualizableBool

end Bicategory

namespace TwoVect

variable {k : Type w₁} [Field k] {C : CauchyCompleteLinCat.{w₁, v₁, u₁} k}

/-- Non-instance: a diagonal entry `c • (id ⊗ id)` of the idempotent `e` (with zero entries
elsewhere in its row) forces `c² • (id ⊗ id) = c • (id ⊗ id)`. -/
theorem UnitCounitData.smul_id_idem (W : UnitCounitData C) (i : Fin W.n) (c : k)
    (hi : W.e i i = c • (𝟙 (W.Y i) ⊗ₜ[k] 𝟙 (W.X i))) (hij : ∀ j, j ≠ i → W.e i j = 0) :
    (c * c) • (𝟙 (W.Y i) ⊗ₜ[k] 𝟙 (W.X i)) = c • (𝟙 (W.Y i) ⊗ₜ[k] 𝟙 (W.X i)) := by
  have h := W.e_idem i i
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hij j hj]) (by simp), hi] at h
  simpa [smul_smul] using h

/-- Degenerate case (bilinearity): `E_{A,B} = 0` when `A` or `B` is a zero object. -/
theorem UnitCounitData.isZero_E (W : UnitCounitData C) {A : C.carrier} {B : W.D.carrier}
    (h : IsZero A ∨ IsZero B) : IsZero ((W.E.obj A).obj B) := by
  rcases h with hA | hB
  · have h0 := W.E.map_isZero hA
    rw [IsZero.iff_id_eq_zero] at h0 ⊢
    simpa using congr_app h0 B
  · exact (W.E.obj A).map_isZero hB

/-- Non-instance (first zigzag): data with `N(k) = 0` (`n = 0`) exhibit no duality unless `C` is
zero: every object of `C` is a zero object. -/
theorem UnitCounitData.isZero_of_n_eq_zero (W : UnitCounitData C) (h : W.n = 0) (A : C.carrier) :
    IsZero A := by
  have : IsEmpty (Fin W.n) := by rw [h]; infer_instance
  rw [IsZero.iff_id_eq_zero]
  exact (W.zigzagC A A).symm.injective (Subsingleton.elim _ _)

/-- Non-instance (second zigzag): data with `N(k) = 0` (`n = 0`) force the dual `D` to be zero:
every object of `D` is a zero object. -/
theorem UnitCounitData.isZero_D_of_n_eq_zero (W : UnitCounitData C) (h : W.n = 0)
    (B : W.D.carrier) : IsZero B := by
  have : IsEmpty (Fin W.n) := by rw [h]; infer_instance
  rw [IsZero.iff_id_eq_zero]
  exact (W.zigzagD B B).symm.injective (Subsingleton.elim _ _)

/-- The first zigzag as a natural isomorphism `I ⋙ J ≅ linearYoneda` (for `v₁ = w₁`,
where `J` and `linearYoneda` land in the same universe). -/
noncomputable def UnitCounitData.functorIJIso {C : CauchyCompleteLinCat.{w₁, w₁, u₁} k}
    (W : UnitCounitData C) : W.functorI ⋙ W.functorJ ≅ linearYoneda k C.carrier :=
  NatIso.ofComponents
    (fun A => NatIso.ofComponents (fun Z => (W.zigzagC A Z.unop).toModuleIso)
      (fun g => by
        ext x
        exact W.zigzagC_comp A g.unop x))
    (fun f => by
      ext Z x
      exact W.zigzagC_map f Z.unop x)

/-- Characterisation (first zigzag, `J ∘ I ≅ id_C`): `I ⋙ J` is isomorphic to the `k`-linear
Yoneda embedding, i.e. `Hom_C(−, J(I(A))) ≅ Hom_C(−, A)` naturally in `A`. -/
theorem UnitCounitData.nonempty_functorI_comp_functorJ_iso
    {C : CauchyCompleteLinCat.{w₁, w₁, u₁} k} (W : UnitCounitData C) :
    Nonempty (W.functorI ⋙ W.functorJ ≅ linearYoneda k C.carrier) :=
  ⟨W.functorIJIso⟩

/-- Characterisation (first zigzag): `I` is faithful, `I(f) = 0` only for `f = 0`. -/
theorem UnitCounitData.eq_zero_of_functorI_map_eq_zero (W : UnitCounitData C) {A A' : C.carrier}
    (f : A ⟶ A') (h : (W.functorI.map f).hom = 0) : f = 0 := by
  have h' := W.zigzagC_map f A ((W.zigzagC A A).symm (𝟙 A))
  rw [LinearEquiv.apply_symm_apply, Category.id_comp] at h'
  rw [← h']
  have : retractHomNatTrans W.X W.Y W.e _ _ (Functor.whiskerRight (W.E.map f) (forget₂ _ _)) A
      = 0 := by
    ext x : 2
    refine funext fun i => ?_
    change TensorProduct.map _ _ (x.1 i) = 0
    have h0 : W.E.map f = 0 := h
    simp [h0]
  rw [this, LinearMap.zero_apply, map_zero]

variable (W : UnitCounitData C) (F : W.D.carrier ⥤ FGModuleCat.{w₁, w₁} k) [F.Additive]
  [F.Linear k] (Z : C.carrier)

/-- Characterisation (functoriality of `J` in `F`, additivity): `J` sends the zero natural
transformation `F ⟶ G` to the zero morphism of presheaves `Hom_C(−, J F) ⟶ Hom_C(−, J G)`. -/
theorem UnitCounitData.functorJ_map_eq_zero {F G : LinearDual k W.D.carrier} (α : F ⟶ G)
    (hα : α.hom = 0) : W.functorJ.map α = 0 := by
  refine NatTrans.ext (funext fun Z => ?_)
  ext x : 2
  refine Subtype.ext (funext fun i => ?_)
  change TensorProduct.map _ _ (x.1 i) = 0
  simp [hα]

/-- Degenerate case: for `N(k) = 0` (`e = 0`), `Hom_C(Z, J F) = 0`. -/
theorem UnitCounitData.homJ_eq_bot (h : ∀ i j, W.e i j = 0) : W.homJ F Z = ⊥ := by
  unfold UnitCounitData.homJ retractHom
  refine LinearMap.range_eq_bot.2 (LinearMap.ext fun v => funext fun j => ?_)
  simp [retractAction, h]

/-- Characterisation: for `e = id` (`N(k) = ⊕ᵢ Yᵢ ⊠ Xᵢ`), `Hom_C(Z, J F)` is all of
`⊕ᵢ F(Yᵢ) ⊗ C(Z, Xᵢ)`. -/
theorem UnitCounitData.homJ_eq_top (h₁ : ∀ i, W.e i i = 𝟙 (W.Y i) ⊗ₜ[k] 𝟙 (W.X i))
    (h₀ : ∀ i j, i ≠ j → W.e i j = 0) : W.homJ F Z = ⊤ := by
  unfold UnitCounitData.homJ retractHom retractAction
  refine LinearMap.range_eq_top.2 fun v => ⟨v, funext fun j => ?_⟩
  rw [LinearMap.pi_apply, Finset.sum_eq_single j (fun i _ hi => by simp [h₀ i j hi]) (by simp), h₁,
    LinearMap.comp_apply, LinearMap.proj_apply]
  generalize v j = t
  induction t using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul x y => simp
  | add x y hx hy => rw [map_add, hx, hy]

namespace VectSelfDual

variable (k : Type w₁) [Field k]

/-- `Vect_fd` as a Cauchy-complete `k`-linear category. -/
abbrev vect : CauchyCompleteLinCat.{w₁, w₁, w₁ + 1} k where
  carrier := FGModuleCat.{w₁} k
  isCauchyComplete :=
    { toHasFiniteBiproducts := Abelian.hasFiniteBiproducts
      toIsIdempotentComplete := inferInstance }

variable {k}

/-- `B ↦ A ⊗ B`. -/
noncomputable def tensorLeft (A : FGModuleCat.{w₁} k) :
    FGModuleCat.{w₁} k ⥤ FGModuleCat.{w₁} k where
  obj B := FGModuleCat.of k (A ⊗[k] B)
  map g := FGModuleCat.ofHom (TensorProduct.map LinearMap.id g.hom.hom)
  map_id _ := InducedCategory.hom_ext (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))
  map_comp _ _ := InducedCategory.hom_ext (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))

/-- `A ⊗ −` is additive. -/
instance (A : FGModuleCat.{w₁} k) : (tensorLeft A).Additive where
  map_add := InducedCategory.hom_ext (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ =>
    TensorProduct.tmul_add _ _ _))

/-- `A ⊗ −` is `k`-linear. -/
instance (A : FGModuleCat.{w₁} k) : (tensorLeft A).Linear k where
  map_smul _ _ := InducedCategory.hom_ext (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ =>
    TensorProduct.tmul_smul _ _ _))

/-- `(A, B) ↦ A ⊗ B`, curried. -/
noncomputable def tensor : FGModuleCat.{w₁} k ⥤ FGModuleCat.{w₁} k ⥤ FGModuleCat.{w₁} k where
  obj := tensorLeft
  map f :=
    { app _ := FGModuleCat.ofHom (TensorProduct.map f.hom.hom LinearMap.id)
      naturality _ _ _ :=
        InducedCategory.hom_ext (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)) }
  map_id _ := NatTrans.ext (funext fun _ =>
    InducedCategory.hom_ext (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)))
  map_comp _ _ := NatTrans.ext (funext fun _ =>
    InducedCategory.hom_ext (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)))

/-- `− ⊗ −` is additive in its first variable. -/
instance : (tensor (k := k)).Additive where
  map_add := NatTrans.ext (funext fun _ =>
    InducedCategory.hom_ext (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ =>
      TensorProduct.add_tmul _ _ _)))

/-- `− ⊗ −` is `k`-linear in its first variable. -/
instance : (tensor (k := k)).Linear k where
  map_smul _ _ := NatTrans.ext (funext fun _ =>
    InducedCategory.hom_ext (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ =>
      TensorProduct.smul_tmul' _ _ _ |>.symm)))

/-- Morphisms of `Vect_fd` are linear maps. -/
def homLinearEquiv (Z A : FGModuleCat.{w₁} k) : (Z ⟶ A) ≃ₗ[k] (Z →ₗ[k] A) where
  toFun f := f.hom.hom
  invFun g := ObjectProperty.homMk (ModuleCat.ofHom g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The unit object `k` of `Vect_fd`. -/
abbrev unit : FGModuleCat.{w₁} k := FGModuleCat.of k k

/-- The canonical isomorphism `A' ⊗ Hom(Z, k) ≃ Hom(Z, A)` (`A' ≃ A`). -/
noncomputable def tensorHomEquiv {A' : Type w₁} [AddCommGroup A'] [Module k A']
    (Z A : FGModuleCat.{w₁} k) (r : A' ≃ₗ[k] A) : A' ⊗[k] (Z ⟶ unit) ≃ₗ[k] (Z ⟶ A) :=
  TensorProduct.congr r (homLinearEquiv Z unit) ≪≫ₗ TensorProduct.comm k _ _ ≪≫ₗ
    dualTensorHomEquiv k Z A ≪≫ₗ (homLinearEquiv Z A).symm

/-- `tensorHomEquiv (a ⊗ φ) = φ(−) • a`. -/
theorem tensorHomEquiv_tmul {A' : Type w₁} [AddCommGroup A'] [Module k A']
    (Z A : FGModuleCat.{w₁} k) (r : A' ≃ₗ[k] A) (a : A') (φ : Z ⟶ unit) (z : Z) :
    (tensorHomEquiv Z A r (a ⊗ₜ φ)).hom.hom z = φ.hom.hom z • r a := by
  simp [tensorHomEquiv, homLinearEquiv]
  rfl

/-- `tensorHomEquiv` is natural in `Z`. -/
theorem tensorHomEquiv_comp {A' : Type w₁} [AddCommGroup A'] [Module k A']
    {Z Z' : FGModuleCat.{w₁} k} (A : FGModuleCat.{w₁} k) (r : A' ≃ₗ[k] A) (g : Z' ⟶ Z)
    (t : A' ⊗[k] (Z ⟶ unit)) :
    tensorHomEquiv Z' A r (TensorProduct.map LinearMap.id (Linear.leftComp k unit g) t) =
      g ≫ tensorHomEquiv Z A r t := by
  induction t using TensorProduct.induction_on with
  | zero => ext; simp
  | add s s' hs hs' => simp only [map_add, hs, hs', Preadditive.comp_add]
  | tmul a φ =>
    ext z
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, Linear.leftComp_apply]
    rw [tensorHomEquiv_tmul]
    change _ = (tensorHomEquiv Z A r (a ⊗ₜ φ)).hom.hom (g.hom.hom z)
    rw [tensorHomEquiv_tmul]
    rfl

/-- For `n = 1` and `e = 𝟙 ⊗ 𝟙`, the retract is everything. -/
theorem retractHom_eq_top {P : Type*} [Category P] [Preadditive P] [Linear k P]
    {Q : Type*} [Category Q] [Preadditive Q] [Linear k Q] (p : Fin 1 → P) (q : Fin 1 → Q)
    (e : ∀ i j, (q i ⟶ q j) ⊗[k] (p i ⟶ p j)) (he : e 0 0 = 𝟙 (q 0) ⊗ₜ 𝟙 (p 0))
    (F : Q ⥤ ModuleCat k) [F.Additive] [F.Linear k] (Z : P) : retractHom p q e F Z = ⊤ := by
  refine LinearMap.range_eq_top.2 fun v => ⟨v, funext fun j => ?_⟩
  obtain rfl := Subsingleton.elim j 0
  simp only [retractAction, LinearMap.pi_apply, Fin.sum_univ_one, LinearMap.comp_apply,
    LinearMap.proj_apply, he]
  generalize v 0 = t
  induction t using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul x y => simp
  | add x y hx hy => rw [map_add, hx, hy]
/-- `tensorHomEquiv` is natural in `A`. -/
theorem tensorHomEquiv_map {A₁ A₂ : Type w₁} [AddCommGroup A₁] [Module k A₁] [AddCommGroup A₂]
    [Module k A₂] {Z A A' : FGModuleCat.{w₁} k} (m : A₁ →ₗ[k] A₂) (r₁ : A₁ ≃ₗ[k] A)
    (r₂ : A₂ ≃ₗ[k] A') (f : A ⟶ A') (h : ∀ a, r₂ (m a) = f.hom.hom (r₁ a))
    (t : A₁ ⊗[k] (Z ⟶ unit)) :
    tensorHomEquiv Z A' r₂ (TensorProduct.map m LinearMap.id t) = tensorHomEquiv Z A r₁ t ≫ f := by
  induction t using TensorProduct.induction_on with
  | zero => ext; simp
  | add s s' hs hs' => simp only [map_add, hs, hs', Preadditive.add_comp]
  | tmul a φ =>
    ext z
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
    rw [tensorHomEquiv_tmul, h]
    change _ = f.hom.hom ((tensorHomEquiv Z A r₁ (a ⊗ₜ φ)).hom.hom z)
    rw [tensorHomEquiv_tmul, map_smul]

/-- `𝟙 ⊗ 𝟙` is fixed by the swap of tensor factors. -/
theorem comm_id_tmul_id :
    TensorProduct.comm k _ _ (𝟙 (unit (k := k)) ⊗ₜ[k] 𝟙 (unit (k := k))) = 𝟙 unit ⊗ₜ 𝟙 unit :=
  TensorProduct.comm_tmul _ _ _ _ _

/-- `E(A, −)` is additive. -/
instance (A : FGModuleCat.{w₁} k) : (tensor.obj A).Additive :=
  inferInstanceAs (tensorLeft A).Additive

/-- `E(A, −)` is `k`-linear. -/
instance (A : FGModuleCat.{w₁} k) : (tensor.obj A).Linear k :=
  inferInstanceAs ((tensorLeft A).Linear k)

/-- `A ⊗ k ≃ A` is natural in `A`. -/
theorem rid_map {A A' : FGModuleCat.{w₁} k} (f : A ⟶ A') (a : A ⊗[k] k) :
    TensorProduct.rid k A' (TensorProduct.map f.hom.hom LinearMap.id a) =
      f.hom.hom (TensorProduct.rid k A a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp only [map_add, hs, hs']
  | tmul a c => simp

/-- `k ⊗ B ≃ B` is natural in `B`. -/
theorem lid_map {B B' : FGModuleCat.{w₁} k} (f : B ⟶ B') (b : k ⊗[k] B) :
    TensorProduct.lid k B' (TensorProduct.map LinearMap.id f.hom.hom b) =
      f.hom.hom (TensorProduct.lid k B b) := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp only [map_add, hs, hs']
  | tmul c b => simp

/-- Test (BDSV §A.6): `Vect_fd` is self-dual in `2Vect_k`, with `n = 1`, `X = Y = k`,
`e = 𝟙 ⊗ 𝟙` and `E(A, B) = A ⊗ B`. -/
noncomputable def unitCounitData : UnitCounitData (vect k) where
  D := vect k
  n := 1
  X _ := unit
  Y _ := unit
  e _ _ := 𝟙 unit ⊗ₜ 𝟙 unit
  e_idem _ _ := by simp
  E := tensor
  zigzagC A Z := LinearEquiv.ofTop _ (retractHom_eq_top _ _ _ rfl _ Z) ≪≫ₗ
    LinearEquiv.funUnique (Fin 1) k _ ≪≫ₗ tensorHomEquiv Z A (TensorProduct.rid k A)
  zigzagC_comp A {Z Z'} g x := tensorHomEquiv_comp A _ g (x.1 0)
  zigzagC_map f _ x := tensorHomEquiv_map _ _ _ f (rid_map f) (x.1 0)
  zigzagD B Z := LinearEquiv.ofTop _ (retractHom_eq_top _ _ _ comm_id_tmul_id _ Z) ≪≫ₗ
    LinearEquiv.funUnique (Fin 1) k _ ≪≫ₗ tensorHomEquiv Z B (TensorProduct.lid k B)
  zigzagD_comp B {Z Z'} g x := tensorHomEquiv_comp B _ g (x.1 0)
  zigzagD_map f _ x := tensorHomEquiv_map _ _ _ f (lid_map f) (x.1 0)

/-- Test (satisfiability): `UnitCounitData` has an inhabitant with `C = Vect_fd`. -/
theorem nonempty_unitCounitData : Nonempty (UnitCounitData (vect k)) :=
  ⟨unitCounitData⟩

/-- Test (non-degenerate): the inhabitant has `n = 1`, and `E(k, k) = k ⊗ k` is not zero. -/
theorem unitCounitData_nondegenerate :
    (unitCounitData (k := k)).n = 1 ∧
      ¬ IsZero ((unitCounitData.E.obj (unit (k := k))).obj unit) := by
  refine ⟨rfl, fun h => ?_⟩
  have h1 := congrArg (fun f => TensorProduct.rid k k (f.hom.hom ((1 : k) ⊗ₜ[k] (1 : k))))
    ((IsZero.iff_id_eq_zero _).1 h)
  change TensorProduct.rid k k ((1 : k) ⊗ₜ[k] (1 : k)) = TensorProduct.rid k k 0 at h1
  simp at h1

end VectSelfDual

end TwoVect

end CategoryTheory

namespace CategoryTheory

namespace DualPrep

open MonoidalCategory

/-- The category `Vect_ℚ` of `ℚ`-vector spaces. -/
abbrev V : Type 1 := ModuleCat.{0} ℚ

/-- The biproduct functor `V × V ⥤ V`, `(A, B) ↦ A ⊕ B`. -/
noncomputable abbrev sum : V × V ⥤ V where
  obj X := X.1 ⊞ X.2
  map f := biprod.map f.1 f.2
  map_id _ := by apply biprod.hom_ext <;> simp
  map_comp _ _ := by apply biprod.hom_ext <;> simp

/-- `Δ ⊣ ⊕`, the biproduct is the product. -/
noncomputable def diagSumAdj : Functor.diag V ⊣ sum :=
  Adjunction.mkOfUnitCounit
    { unit := { app X := biprod.lift (𝟙 X) (𝟙 X)
                naturality _ _ _ := by apply biprod.hom_ext <;> (dsimp; simp) }
      counit := { app X := Prod.mkHom biprod.fst biprod.snd
                  naturality _ _ _ := by apply Prod.hom_ext <;> (dsimp; simp) }
      right_triangle := by
        refine NatTrans.ext (funext fun X => ?_)
        dsimp
        apply biprod.hom_ext <;> simp }

/-- `⊕ ⊣ Δ`, the biproduct is the coproduct. -/
noncomputable def sumDiagAdj : sum ⊣ Functor.diag V :=
  Adjunction.mkOfUnitCounit
    { unit := { app X := Prod.mkHom biprod.inl biprod.inr
                naturality _ _ _ := by apply Prod.hom_ext <;> (dsimp; simp) }
      counit := { app X := biprod.desc (𝟙 X) (𝟙 X)
                  naturality _ _ _ := by apply biprod.hom_ext' <;> (dsimp; simp) }
      left_triangle := by
        refine NatTrans.ext (funext fun X => ?_)
        dsimp
        apply biprod.hom_ext' <;> simp }

/-- The commutative monoid `(ℕ, ·)` as a monoidal category with one object (tensor =
product); its delooping is the homotopy 2-category of `B²Vect_fd`. -/
@[instance_reducible]
def natMonoidal : MonoidalCategory (SingleObj ℕ) where
  tensorObj _ _ := SingleObj.star ℕ
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom f g := Nat.mul f g
  tensorUnit := SingleObj.star ℕ
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def f g := Nat.mul_comm f g
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    (by intros; ring : ∀ a b c d : ℕ, (c * d) * (a * b) = (c * a) * (d * b)) f₁ f₂ g₁ g₂
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ :=
    (by intros; ring : ∀ a b c : ℕ, 1 * ((a * b) * c) = (a * (b * c)) * 1) f₁ f₂ f₃
  leftUnitor_naturality f := (by intros; ring : ∀ a : ℕ, 1 * a = a * 1) f
  rightUnitor_naturality f := (by intros; ring : ∀ a : ℕ, 1 * a = a * 1) f
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- The dimension of `V ⊗ W` is the product of the dimensions. -/
theorem finrank_tensorObj (V W : FGModuleCat.{0} ℚ) :
    Module.finrank ℚ (V ⊗ W : FGModuleCat.{0} ℚ) = Module.finrank ℚ W * Module.finrank ℚ V :=
  (Module.finrank_tensorProduct (R := ℚ) (S := ℚ) (M := V) (M' := W)).trans (mul_comm _ _)

/-- Finite-dimensional vector spaces are isomorphic iff they have the same dimension. -/
theorem finrank_eq_iff_nonempty_iso (V W : FGModuleCat.{0} ℚ) :
    Module.finrank ℚ V = Module.finrank ℚ W ↔ Nonempty (V ≅ W) :=
  ⟨fun h => ⟨(LinearEquiv.ofFinrankEq V W h).toFGModuleCatIso⟩,
    fun ⟨i⟩ => (FGModuleCat.isoToLinearEquiv i).finrank_eq⟩

/-- The diagonal `Δ : Vect_ℚ → Vect_ℚ × Vect_ℚ`, a 1-morphism of the 2-category `Cat`. -/
abbrev diag : Cat.of V ⟶ Cat.of (V × V) :=
  (Functor.diag V).toCatHom

end DualPrep

universe wk vk uk

open MonoidalCategory in
/-- Agreement (DSPS §1, 1-dualizable object): in a braided (e.g. symmetric) monoidal category,
`x` has a right dual iff there are `x̌`, `ev : x ⊗ x̌ ⟶ 𝟙` and `coev : 𝟙 ⟶ x̌ ⊗ x` (DSPS's
convention) satisfying both zigzag identities; in the homotopy category `hC` these are equalities,
i.e. the zigzags of `C` hold up to equivalence, with no coherence imposed.
Catalogue: qt-def-dualizable-object-2. -/
theorem nonempty_hasRightDual_iff_exists_ev_coev {C : Type uk} [Category.{vk} C] [MonoidalCategory C]
    [BraidedCategory C] (x : C) :
    Nonempty (HasRightDual x) ↔ ∃ (y : C) (ev : x ⊗ y ⟶ 𝟙_ C) (coev : 𝟙_ C ⟶ y ⊗ x),
      x ◁ coev ≫ (α_ x y x).inv ≫ ev ▷ x = (ρ_ x).hom ≫ (λ_ x).inv ∧
      coev ▷ y ≫ (α_ y x y).hom ≫ y ◁ ev = (λ_ y).hom ≫ (ρ_ y).inv := by
  constructor
  · rintro ⟨h⟩
    have := h.exact
    let p : ExactPairing h.rightDual x := BraidedCategory.exactPairing_swap x h.rightDual
    exact ⟨h.rightDual, p.evaluation', p.coevaluation', p.coevaluation_evaluation',
      p.evaluation_coevaluation'⟩
  · rintro ⟨y, ev, coev, h₁, h₂⟩
    let p : ExactPairing y x := ⟨coev, ev, h₁, h₂⟩
    let q : ExactPairing x y := BraidedCategory.exactPairing_swap y x
    exact (⟨{ rightDual := y }⟩ : Nonempty (HasRightDual x))

end CategoryTheory
