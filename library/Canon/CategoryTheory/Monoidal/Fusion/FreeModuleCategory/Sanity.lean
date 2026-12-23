import Canon.CategoryTheory.Monoidal.Fusion.FreeModuleCategory
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.Algebra.Field.Rat
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.GroupTheory.GroupAction.ConjAct

universe v₁ u₁

open CategoryTheory MonoidalCategory CategoryTheory.MonObj

namespace CategoryTheory.FreeModules

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {𝔸 : CentralCommAlgebra D}

/-- Base change along a monoid morphism `π : A ⟶ 𝟙` respects Kleisli composition. -/
theorem baseChange_comp_aux {A : D} [MonObj A] (π : A ⟶ 𝟙_ D) [IsMonHom π] {X Y Z : D}
    (f : X ⟶ A ⊗ Y) (g : Y ⟶ A ⊗ Z) :
    (f ≫ A ◁ g ≫ (α_ _ _ _).inv ≫ μ ▷ Z) ≫ π ▷ Z ≫ (λ_ Z).hom =
      (f ≫ π ▷ Y ≫ (λ_ Y).hom) ≫ g ≫ π ▷ Z ≫ (λ_ Z).hom := by
  simp only [Category.assoc, ← comp_whiskerRight_assoc, IsMonHom.mul_hom]
  rw [MonoidalCategory.tensorHom_def π π, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
  change _ ≫ _ ≫ _ ≫ _ ≫ _ ▷ Z ≫ (λ_ (𝟙_ D)).hom ▷ Z ≫ _ = _
  monoidal

/-- Base change along a monoid morphism `π : A ⟶ 𝟙` respects Kleisli identities. -/
theorem baseChange_id_aux {A : D} [MonObj A] (π : A ⟶ 𝟙_ D) [IsMonHom π] (X : D) :
    ((λ_ X).inv ≫ η[A] ▷ X) ≫ π ▷ X ≫ (λ_ X).hom = 𝟙 X := by
  simp only [Category.assoc, ← comp_whiskerRight_assoc, IsMonHom.one_hom]
  change (λ_ X).inv ≫ 𝟙 _ ▷ X ≫ _ = _
  simp only [id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- In a preadditive category, a retract `b ≫ a = 𝟙` with `a ≫ b = 0` has `𝟙 = 0`. -/
theorem id_eq_zero_of_retract {C : Type*} [Category C] [Preadditive C] {P Q : C} (a : P ⟶ Q)
    (b : Q ⟶ P) (h1 : b ≫ a = 𝟙 Q) (h0 : a ≫ b = 0) : 𝟙 Q = 0 := by
  calc 𝟙 Q = (b ≫ a) ≫ (b ≫ a) := by rw [h1, Category.comp_id]
    _ = b ≫ (a ≫ b) ≫ a := by simp only [Category.assoc]
    _ = 0 := by rw [h0, Limits.zero_comp, Limits.comp_zero]

/-- In a preadditive category, an object that is a retract of a zero object is zero. -/
theorem id_eq_zero_of_factor {C : Type*} [Category C] [Preadditive C] {P Q : C} (a : P ⟶ Q)
    (b : Q ⟶ P) (h1 : a ≫ b = 𝟙 P) (hQ : 𝟙 Q = 0) : 𝟙 P = 0 := by
  rw [← h1, ← Category.id_comp b, hQ, Limits.zero_comp, Limits.comp_zero]

/-- Two bundled commutative monoids on the same object with equal monoid structures agree. -/
theorem commMon_mk_eq {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {X : C}
    {m m' : MonObj X} (c : @IsCommMonObj _ _ _ _ X m) (c' : @IsCommMonObj _ _ _ _ X m')
    (h : m = m') : @CommMon.mk _ _ _ _ X m c = @CommMon.mk _ _ _ _ X m' c' := by
  subst h
  rfl

/-- The action of a product on a `G`-set. -/
theorem action_ρ_mul_apply {G : Type} [Monoid G] (U : Action (Type) G) (x y : G) (u : U.V) :
    U.ρ (x * y) u = U.ρ x (U.ρ y u) := by
  rw [map_mul]
  rfl

/-- The unit acts trivially on a `G`-set. -/
theorem action_ρ_one_apply {G : Type} [Monoid G] (U : Action (Type) G) (u : U.V) :
    U.ρ 1 u = u := by
  rw [map_one]
  rfl

/-- `(g a g⁻¹) g = g a` in `ConjAct G`. -/
theorem toConjAct_smul_mul {G : Type} [Group G] (g : ConjAct G) (a : G) :
    ConjAct.toConjAct (g • a) * g = g * ConjAct.toConjAct a := by
  rw [ConjAct.smul_def]
  simp only [ConjAct.toConjAct_mul, ConjAct.toConjAct_ofConjAct, ConjAct.toConjAct_inv,
    inv_mul_cancel_right]

/-- The identity of the unit object is the unit `η : 𝟙 → A` of `A` (under
`End(𝟙) ≅ Hom_D(𝟙, A ⊗ 𝟙) ≅ Hom_D(𝟙, A)`), not the zero map nor `𝟙`. -/
theorem unit_id_hom : Hom.hom (𝟙 (𝟙_ (FreeModules 𝔸))) = η[𝔸.obj.1] ≫ (ρ_ 𝔸.obj.1).inv := by
  simp only [id_hom, tensorUnit_obj]
  monoidal

/-- Composing after `pure f` is precomposition with `f` in `D` (the unit of `A` acts trivially). -/
theorem pure_map_comp_hom {X : D} {Y Z : FreeModules 𝔸} (f : X ⟶ Y.obj) (g : Y ⟶ Z) :
    ((pure 𝔸).map f ≫ g).hom = f ≫ g.hom := by
  simp only [comp_hom, Category.assoc]
  rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
  monoidal

/-- Composing before `pure f` is `A ◁ f` in `D` (right unit law of `A`). -/
theorem comp_pure_map_hom {X Y : FreeModules 𝔸} {Z : D} (g : X ⟶ Y) (f : Y.obj ⟶ Z) :
    (g ≫ (pure 𝔸).map f).hom = g.hom ≫ 𝔸.obj.1 ◁ f := by
  simp only [comp_hom, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, MonObj.mul_one]
  monoidal

/-- Left whiskering a pure morphism is pure: the half-braiding moves the unit `η` past `Z`
(the unit of `A` is central). -/
theorem whiskerLeft_pure_map (Z : FreeModules 𝔸) {X Y : D} (a : X ⟶ Y) :
    Z ◁ (pure 𝔸).map a = (pure 𝔸).map (Z.obj ◁ a) := by
  refine Hom.ext ?_
  have C1 : Z.obj ◁ η[𝔸.obj.1] ≫ (𝔸.obj.2.β Z.obj).inv =
      (ρ_ Z.obj).hom ≫ (λ_ Z.obj).inv ≫ η[𝔸.obj.1] ▷ Z.obj := by
    rw [Iso.comp_inv_eq]; simp only [Category.assoc]; rw [𝔸.one_central]
    simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  simp only [whiskerLeft_hom, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, C1]
  monoidal

/-- A commutative monoid `A` of Mathlib's braided `Center D` is a `CentralCommAlgebra D`: the
product and unit of `A` in `D` are the `f`-components of those in `Z(D)`. -/
noncomputable def ofCommMonObj (A : Center D) [MonObj A] [IsCommMonObj A] :
    CentralCommAlgebra D where
  obj := A
  monObj := (Center.forget D).monObjObj A
  mul_central U := by
    have h : μ[A].f ▷ U ≫ (A.2.β U).hom = ((α_ A.1 A.1 U).hom ≫ A.1 ◁ (A.2.β U).hom ≫
        (α_ A.1 U A.1).inv ≫ (A.2.β U).hom ▷ A.1 ≫ (α_ U A.1 A.1).hom) ≫ U ◁ μ[A].f :=
      (μ[A]).comm U
    simp only [Category.assoc] at h
    change (𝟙 _ ≫ μ[A].f) ▷ U ≫ _ = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ U ◁ (𝟙 _ ≫ μ[A].f)
    simp only [Category.id_comp]
    exact h
  one_central U := by
    have h : η[A].f ▷ U ≫ (A.2.β U).hom = ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ η[A].f :=
      (η[A]).comm U
    simp only [Category.assoc] at h
    change (𝟙 _ ≫ η[A].f) ▷ U ≫ _ = _ ≫ _ ≫ U ◁ (𝟙 _ ≫ η[A].f)
    simp only [Category.id_comp]
    exact h
  mul_comm := by
    have h : (A.2.β A.1).hom ≫ μ[A].f = μ[A].f :=
      congrArg Center.Hom.f (IsCommMonObj.mul_comm A)
    change _ ≫ 𝟙 _ ≫ μ[A].f = 𝟙 _ ≫ μ[A].f
    simp only [Category.id_comp]
    nth_rewrite 1 [← h]
    exact Iso.inv_hom_id_assoc _ _

variable (𝔸) in
/-- The monoid structure of `𝔸.obj` in Mathlib's `Center D`: `μ` and `η` are morphisms of `Z(D)`
by `mul_central` and `one_central`. -/
abbrev monObjCenter : MonObj 𝔸.obj where
  one := ⟨η[𝔸.obj.1], fun U => by
    change η[𝔸.obj.1] ▷ U ≫ (𝔸.obj.2.β U).hom = ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ η[𝔸.obj.1]
    rw [Category.assoc]
    exact 𝔸.one_central U⟩
  mul := ⟨μ[𝔸.obj.1], fun U => by
    change μ[𝔸.obj.1] ▷ U ≫ (𝔸.obj.2.β U).hom = ((α_ _ _ _).hom ≫ 𝔸.obj.1 ◁ (𝔸.obj.2.β U).hom ≫
        (α_ _ _ _).inv ≫ (𝔸.obj.2.β U).hom ▷ 𝔸.obj.1 ≫ (α_ _ _ _).hom) ≫ U ◁ μ[𝔸.obj.1]
    simp only [Category.assoc]
    exact 𝔸.mul_central U⟩
  one_mul := by ext; exact MonObj.one_mul _
  mul_one := by ext; exact MonObj.mul_one _
  mul_assoc := by ext; exact MonObj.mul_assoc _

variable (𝔸) in
/-- `𝔸.obj` is a commutative monoid of Mathlib's braided `Center D` (`mul_comm`). -/
theorem isCommMonObjCenter : letI := monObjCenter 𝔸; IsCommMonObj 𝔸.obj := by
  let _ := monObjCenter 𝔸
  refine ⟨?_⟩
  ext
  change (𝔸.obj.2.β 𝔸.obj.1).hom ≫ μ[𝔸.obj.1] = μ[𝔸.obj.1]
  conv_lhs => rw [← 𝔸.mul_comm]
  exact Iso.hom_inv_id_assoc _ _

/-- A `CentralCommAlgebra` is determined by its object of `Z(D)` and its monoid structure. -/
theorem ext_of_monObj {𝔸 𝔹 : CentralCommAlgebra D} (h : 𝔸.obj = 𝔹.obj)
    (hm : HEq 𝔸.monObj 𝔹.monObj) : 𝔸 = 𝔹 := by
  cases 𝔸; cases 𝔹; cases h; cases hm; rfl

/-- Round trip `CentralCommAlgebra → CommMon (Center D) → CentralCommAlgebra` is the identity. -/
theorem ofCommMonObj_obj (𝔸 : CentralCommAlgebra D) :
    letI := monObjCenter 𝔸; letI := isCommMonObjCenter 𝔸
    ofCommMonObj 𝔸.obj = 𝔸 := by
  refine ext_of_monObj rfl (heq_of_eq ?_)
  ext
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _

/-- Round trip `CommMon (Center D) → CentralCommAlgebra → CommMon (Center D)` is the identity
on the monoid structure. -/
theorem monObjCenter_ofCommMonObj (A : Center D) [h : MonObj A] [IsCommMonObj A] :
    monObjCenter (ofCommMonObj A) = h := by
  ext
  change 𝟙 _ ≫ μ[A].f = μ[A].f
  exact Category.id_comp _

variable (D) in
/-- `CentralCommAlgebra D` is Mathlib's `CommMon (Center D)`. -/
noncomputable def centralCommAlgebraEquivCommMon : CentralCommAlgebra D ≃ CommMon (Center D) where
  toFun 𝔸 := letI := monObjCenter 𝔸; letI := isCommMonObjCenter 𝔸; ⟨𝔸.obj⟩
  invFun M := ofCommMonObj M.X
  left_inv 𝔸 := ofCommMonObj_obj 𝔸
  right_inv M := commMon_mk_eq _ _ (monObjCenter_ofCommMonObj M.X)

variable (𝔸) in
/-- When the unit `η : 𝟙 → A` is invertible, `pure : D ⥤ FreeModules 𝔸` is an equivalence. -/
theorem pure_isEquivalence_of_isIso [IsIso η[𝔸.obj.1]] : (pure 𝔸).IsEquivalence := by
  have hfull : (pure 𝔸).Full := ⟨fun {X Y} f =>
    ⟨f.hom ≫ inv η[𝔸.obj.1] ▷ Y ≫ (λ_ Y).hom, Hom.ext (by
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight,
        IsIso.inv_hom_id, id_whiskerRight, Category.comp_id])⟩⟩
  have hfaith : (pure 𝔸).Faithful := ⟨fun {X Y} f g h =>
    (cancel_mono ((λ_ Y).inv ≫ η[𝔸.obj.1] ▷ Y)).1 (congrArg Hom.hom h)⟩
  have hess : (pure 𝔸).EssSurj := ⟨fun X => ⟨X.obj, ⟨Iso.refl _⟩⟩⟩
  exact { }

variable (D) in
/-- The trivial commutative algebra `A = 𝟙` of `Z(D)` (the case `G` trivial). -/
noncomputable abbrev trivialCentralCommAlgebra : CentralCommAlgebra D :=
  ofCommMonObj (𝟙_ (Center D))

variable (D) in
/-- For the trivial algebra `A = 𝟙` (`G` trivial), `pure : D ⥤ FreeModules 𝟙` is an equivalence:
the category of free modules is `D` itself. -/
theorem pure_isEquivalence_trivial : (pure (trivialCentralCommAlgebra D)).IsEquivalence := by
  have : IsIso η[(trivialCentralCommAlgebra D).obj.1] := by
    change IsIso (𝟙 _ ≫ 𝟙 _)
    infer_instance
  exact pure_isEquivalence_of_isIso _

noncomputable section

section Braided

variable [BraidedCategory D]

/-- A commutative algebra `M` of a braided category `D` is a commutative algebra of `Z(D)`: the
half-braiding is the braiding `β_ M U`, and `μ`, `η` commute with it by naturality. -/
def centralCommAlgebraOfBraided (M : D) [MonObj M] [IsCommMonObj M] : CentralCommAlgebra D where
  obj := Center.ofBraidedObj M
  monObj := inferInstanceAs (MonObj M)
  mul_central U := by
    show μ[M] ▷ U ≫ (β_ M U).hom = (α_ _ _ _).hom ≫ M ◁ (β_ M U).hom ≫ (α_ _ _ _).inv ≫
      (β_ M U).hom ▷ M ≫ (α_ _ _ _).hom ≫ U ◁ μ[M]
    rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
    simp only [Category.assoc]
  one_central U := by
    show η[M] ▷ U ≫ (β_ M U).hom = (λ_ U).hom ≫ (ρ_ U).inv ≫ U ◁ η[M]
    rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left, Category.assoc]
  mul_comm := by
    show (β_ M M).inv ≫ μ[M] = μ[M]
    rw [← IsCommMonObj.mul_comm M, Iso.inv_hom_id_assoc, IsCommMonObj.mul_comm M]

end Braided

/-- The algebra `ℚ × ℚ` as an object of `ModuleCat ℚ`. -/
abbrev QQ : ModuleCat.{0} ℚ := ModuleCat.of ℚ (ℚ × ℚ)

/-- `ℚ × ℚ` is a monoid object of `ModuleCat ℚ` (the algebra structure of `ℚ × ℚ`). -/
instance monObjQQ : MonObj QQ :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℚ (ℚ × ℚ))

/-- `ℚ × ℚ` is commutative. -/
instance isCommMonObjQQ : IsCommMonObj QQ where
  mul_comm := by
    ext : 1
    refine TensorProduct.ext' fun x y => ?_
    change (y * x : ℚ × ℚ) = x * y
    exact _root_.mul_comm y x

/-- The commutative algebra `A = ℚ × ℚ` of `Z(ModuleCat ℚ)`, with the symmetric half-braiding
(the fibre functor of `Rep ℤ/2`, `A = Fun(ℤ/2)`). -/
def centralCommAlgebraQQ : CentralCommAlgebra (ModuleCat.{0} ℚ) :=
  centralCommAlgebraOfBraided QQ

/-- The free module `A ⊗ ℚ²` over `A = ℚ × ℚ`. -/
def freeModuleQQ : FreeModules centralCommAlgebraQQ :=
  ⟨ModuleCat.of ℚ (ℚ × ℚ)⟩

/-- The idempotent `(1, 0) ∈ End(𝟙)` of free modules over `A = ℚ × ℚ`: the morphism
`𝟙 → A ⊗ 𝟙`, `r ↦ (r, 0) ⊗ 1`, which has no splitting in `FreeModules`. -/
def idempotentQQ : 𝟙_ (FreeModules centralCommAlgebraQQ) ⟶ 𝟙_ _ :=
  ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (ℚ × ℚ) (1, 0)) ≫ (ρ_ QQ).inv⟩

/-- The hom-set `Hom(𝟙, 𝟙)` of free modules over `ℚ × ℚ` is inhabited, by `idempotentQQ`. -/
theorem nonempty_hom_QQ : Nonempty (Hom (𝟙_ (FreeModules centralCommAlgebraQQ)) (𝟙_ _)) :=
  ⟨idempotentQQ⟩

/-- The underlying map of `idempotentQQ` sends `r` to `(r, 0) ⊗ 1`. -/
theorem idempotentQQ_hom_apply (r : ℚ) :
    idempotentQQ.hom.hom r = ((r, 0) : ℚ × ℚ) ⊗ₜ[ℚ] (1 : ℚ) := by
  change (ρ_ QQ).inv.hom (r • ((1, 0) : ℚ × ℚ)) = _
  rw [ModuleCat.MonoidalCategory.rightUnitor_inv_apply, Prod.smul_mk, smul_eq_mul, smul_eq_mul,
    _root_.mul_one, MulZeroClass.mul_zero]

/-- The underlying map of `idempotentQQ` sends `1` to `(1, 0) ⊗ 1`. -/
theorem idempotentQQ_hom_one :
    idempotentQQ.hom.hom (1 : ℚ) = ((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] (1 : ℚ) := by
  change (ρ_ QQ).inv.hom ((1 : ℚ) • ((1, 0) : ℚ × ℚ)) = _
  rw [one_smul]
  rfl

/-- The identity of `𝟙` in free modules over `ℚ × ℚ` sends `1` to `(1, 1) ⊗ 1`. -/
theorem id_unitQQ_hom_one :
    (𝟙 (𝟙_ (FreeModules centralCommAlgebraQQ)) : Hom _ _).hom.hom (1 : ℚ) =
      ((1, 1) : ℚ × ℚ) ⊗ₜ[ℚ] (1 : ℚ) := by
  change (algebraMap ℚ (ℚ × ℚ) 1) ⊗ₜ[ℚ] (1 : ℚ) = _
  rw [map_one]
  rfl

/-- `idempotentQQ` is not the identity of `𝟙`: `(1, 0) ≠ (1, 1)`. -/
theorem idempotentQQ_ne_id : idempotentQQ ≠ 𝟙 (𝟙_ (FreeModules centralCommAlgebraQQ)) := by
  intro h
  have h1 : idempotentQQ.hom.hom (1 : ℚ) =
      (𝟙 (𝟙_ (FreeModules centralCommAlgebraQQ)) : Hom _ _).hom.hom (1 : ℚ) := by rw [h]
  rw [idempotentQQ_hom_one, id_unitQQ_hom_one] at h1
  have h2 := congrArg (TensorProduct.rid ℚ (ℚ × ℚ)) h1
  simp only [TensorProduct.rid_tmul, one_smul, Prod.mk.injEq, true_and] at h2
  exact zero_ne_one h2

/-- `(1, 0) ∈ End(𝟙)` is an idempotent of free modules over `ℚ × ℚ`. -/
theorem idempotentQQ_comp_self : idempotentQQ ≫ idempotentQQ = idempotentQQ := by
  refine Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun (r : ℚ) => ?_))
  change (μ[QQ] ▷ 𝟙_ _).hom ((α_ QQ QQ (𝟙_ _)).inv.hom
    ((QQ ◁ idempotentQQ.hom).hom (idempotentQQ.hom.hom r))) = idempotentQQ.hom.hom r
  rw [idempotentQQ_hom_apply]
  change (μ[QQ] ▷ 𝟙_ _).hom ((α_ QQ QQ (𝟙_ _)).inv.hom
    (((r, 0) : ℚ × ℚ) ⊗ₜ[ℚ] idempotentQQ.hom.hom (1 : ℚ))) = _
  rw [idempotentQQ_hom_apply]
  change (((r, 0) : ℚ × ℚ) * (1, 0)) ⊗ₜ[ℚ] (1 : ℚ) = _
  rw [Prod.mk_mul_mk, _root_.mul_one, MulZeroClass.mul_zero]

variable (𝔸) in
/-- Base change `FreeModules 𝔸 ⥤ D` along a monoid morphism `π : A ⟶ 𝟙`: `X ↦ X`, and
`f : X ⟶ A ⊗ Y` to `X → A ⊗ Y → 𝟙 ⊗ Y ≅ Y`. -/
def baseChange (π : 𝔸.obj.1 ⟶ 𝟙_ D) [IsMonHom π] : FreeModules 𝔸 ⥤ D where
  obj X := X.obj
  map {_ Y} f := f.hom ≫ π ▷ Y.obj ≫ (λ_ Y.obj).hom
  map_id X := baseChange_id_aux π X.obj
  map_comp f g := baseChange_comp_aux π f.hom g.hom

/-- The first projection `ℚ × ℚ → ℚ`. -/
abbrev fstQQ : centralCommAlgebraQQ.obj.1 ⟶ 𝟙_ (ModuleCat.{0} ℚ) :=
  ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ)

/-- The second projection `ℚ × ℚ → ℚ`. -/
abbrev sndQQ : centralCommAlgebraQQ.obj.1 ⟶ 𝟙_ (ModuleCat.{0} ℚ) :=
  ModuleCat.ofHom (LinearMap.snd ℚ ℚ ℚ)

/-- The first projection is an algebra map. -/
instance isMonHom_fstQQ : IsMonHom fstQQ where
  one_hom := by
    ext
    rfl
  mul_hom := by
    ext : 1
    exact TensorProduct.ext' fun _ _ => rfl

/-- The second projection is an algebra map. -/
instance isMonHom_sndQQ : IsMonHom sndQQ where
  one_hom := by
    ext
    rfl
  mul_hom := by
    ext : 1
    exact TensorProduct.ext' fun _ _ => rfl

/-- Base change along the first projection sends `(1, 0)` to `1`. -/
theorem baseChange_fstQQ_map_idempotentQQ :
    (baseChange centralCommAlgebraQQ fstQQ).map idempotentQQ = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (r : ℚ) => ?_)
  change (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom.hom ((fstQQ ▷ _).hom (idempotentQQ.hom.hom r)) = r
  rw [idempotentQQ_hom_apply]
  change ((r, (0 : ℚ)) : ℚ × ℚ).1 • (1 : ℚ) = _
  simp only [smul_eq_mul, _root_.mul_one]

/-- Base change along the second projection sends `(1, 0)` to `0`. -/
theorem baseChange_sndQQ_map_idempotentQQ :
    (baseChange centralCommAlgebraQQ sndQQ).map idempotentQQ = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (r : ℚ) => ?_)
  change (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom.hom ((sndQQ ▷ _).hom (idempotentQQ.hom.hom r)) =
    (0 : ℚ)
  rw [idempotentQQ_hom_apply]
  change ((r, (0 : ℚ)) : ℚ × ℚ).2 • (1 : ℚ) = _
  simp only [smul_eq_mul, _root_.mul_one]

/-- Test (separating): the idempotent `(1, 0) ∈ End(𝟙)` has no splitting in free modules over
`ℚ × ℚ`; base change along the second projection kills any retract `Y`, and then base change
along the first forces `1 = 0`. -/
theorem idempotentQQ_not_split : ¬ ∃ (Y : FreeModules centralCommAlgebraQQ) (r : 𝟙_ _ ⟶ Y)
    (s : Y ⟶ 𝟙_ _), r ≫ s = idempotentQQ ∧ s ≫ r = 𝟙 Y := by
  rintro ⟨Y, r, s, hrs, hsr⟩
  have hY := id_eq_zero_of_retract ((baseChange centralCommAlgebraQQ sndQQ).map r)
    ((baseChange centralCommAlgebraQQ sndQQ).map s)
    (by rw [← Functor.map_comp, hsr, Functor.map_id])
    (by rw [← Functor.map_comp, hrs, baseChange_sndQQ_map_idempotentQQ])
  have h0 := id_eq_zero_of_factor ((baseChange centralCommAlgebraQQ fstQQ).map r)
    ((baseChange centralCommAlgebraQQ fstQQ).map s)
    (by rw [← Functor.map_comp, hrs, baseChange_fstQQ_map_idempotentQQ]) hY
  exact one_ne_zero (α := ℚ) (congrArg (fun f => f.hom (1 : ℚ)) h0)

/-- Test for `toMod`: the free module `A ⊗ ℚ²` over `A = ℚ × ℚ` is acted on by multiplication
in the first factor, `x • (y ⊗ v) = (x * y) ⊗ v`. -/
theorem toMod_obj_smul_QQ (x y : ℚ × ℚ) (v : ℚ × ℚ) :
    (ModObj.smul (M := centralCommAlgebraQQ.obj.1)
      (X := ((toMod centralCommAlgebraQQ).obj freeModuleQQ).X)).hom (x ⊗ₜ[ℚ] (y ⊗ₜ[ℚ] v)) =
      (x * y) ⊗ₜ[ℚ] v :=
  rfl

/-- The symmetric group `S₃`. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- `S₃`-sets, the acting group written as `ConjAct S₃`. -/
abbrev S3Set : Type 1 := Action (Type) (ConjAct S3)

/-- `S₃` acting on itself by conjugation. -/
noncomputable abbrev conjObj : S3Set where
  V := S3
  ρ := (Action.ofMulAction (ConjAct S3) S3).ρ

/-- The half-braiding of the crossed `S₃`-set `S₃` (grading the identity):
`a ⊗ u ↦ (a · u) ⊗ a`. -/
noncomputable def conjβ (U : S3Set) : conjObj ⊗ U ≅ U ⊗ conjObj :=
  Action.mkIso (Equiv.toIso
    { toFun := fun p : S3 × U.V => (U.ρ (ConjAct.toConjAct p.1) p.2, p.1)
      invFun := fun p : U.V × S3 => (p.2, U.ρ (ConjAct.toConjAct p.2⁻¹) p.1)
      left_inv := fun p => by
        simp only [Action.tensorObj_V, ConjAct.toConjAct_inv, Action.ρ_inv_self_apply,
          Prod.mk.eta]
      right_inv := fun p => by
        simp only [Action.tensorObj_V, ConjAct.toConjAct_inv, Action.ρ_self_inv_apply,
          Prod.mk.eta] }) (fun g => by
    ext ⟨a, u⟩
    change (U.ρ (ConjAct.toConjAct (g • a)) (U.ρ g u), g • a) =
      (U.ρ g (U.ρ (ConjAct.toConjAct a) u), g • a)
    rw [← action_ρ_mul_apply, ← action_ρ_mul_apply, toConjAct_smul_mul])

/-- The half-braiding making `S₃` an object of `Z(S₃-Set)`. -/
noncomputable def conjHalfBraiding : HalfBraiding conjObj where
  β := conjβ
  monoidal U U' := by
    ext ⟨a, u, u'⟩
    rfl
  naturality {U U'} f := by
    ext ⟨a, u⟩
    change (U'.ρ (ConjAct.toConjAct a) (f.hom u), a) = (f.hom (U.ρ (ConjAct.toConjAct a) u), a)
    have := congrArg (fun k => k u) (f.comm (ConjAct.toConjAct a))
    simp only [comp_apply] at this
    rw [this]

/-- The group algebra of `S₃` in `S₃-Set`: product and unit of `S₃`, which are equivariant for
conjugation. -/
noncomputable instance conjMonObj : MonObj conjObj where
  one := ⟨TypeCat.ofHom fun _ => (1 : S3), fun g => by
    ext x : 3
    change (1 : S3) = g • (1 : S3)
    rw [smul_one]⟩
  mul := ⟨TypeCat.ofHom fun p : S3 × S3 => p.1 * p.2, fun g => by
    ext : 2
    funext ⟨a, b⟩
    change g • a * g • b = g • (a * b)
    rw [smul_mul']⟩
  one_mul := by
    ext : 3
    funext ⟨_, a⟩
    exact _root_.one_mul (a : S3)
  mul_one := by
    ext : 3
    funext ⟨a, _⟩
    exact _root_.mul_one (a : S3)
  mul_assoc := by
    ext : 3
    funext ⟨⟨a, b⟩, c⟩
    exact _root_.mul_assoc (a : S3) b c

/-- `S₃`, conjugation-graded by the identity, as a commutative algebra of `Z(S₃-Set)` (a crossed
`S₃`-set with its group structure): `(b · a) b = a b` is commutativity for `(β_A)⁻¹`. Its
self-half-braiding `a ⊗ b ↦ (a b a⁻¹) ⊗ a` is not involutive. -/
noncomputable def conjAlgebra : CentralCommAlgebra S3Set where
  obj := ⟨conjObj, conjHalfBraiding⟩
  monObj := conjMonObj
  mul_central U := by
    ext : 3
    funext ⟨⟨a, b⟩, u⟩
    change (U.ρ (ConjAct.toConjAct (a * b)) u, a * b) = (U.ρ (ConjAct.toConjAct a)
      (U.ρ (ConjAct.toConjAct b) u), a * b)
    rw [← action_ρ_mul_apply, ConjAct.toConjAct_mul]
  one_central U := by
    ext : 3
    funext ⟨_, u⟩
    change (U.ρ (ConjAct.toConjAct 1) u, (1 : S3)) = (u, 1)
    rw [ConjAct.toConjAct_one, action_ρ_one_apply]
  mul_comm := by
    ext : 3
    funext ⟨a, b⟩
    change b * (ConjAct.toConjAct b⁻¹ • a) = a * b
    rw [ConjAct.smul_def]
    simp only [ConjAct.toConjAct_inv, ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct,
      inv_inv]
    rw [← _root_.mul_assoc, ← _root_.mul_assoc, mul_inv_cancel, _root_.one_mul]

/-- The self-half-braiding of `conjAlgebra` is not an involution: at `((0 1), (1 2))` its hom
gives first factor `(0 2)` and its inverse `(1 2)`. -/
theorem conjAlgebra_braiding_hom_ne_inv :
    (conjAlgebra.obj.2.β conjAlgebra.obj.1).hom ≠ (conjAlgebra.obj.2.β conjAlgebra.obj.1).inv := by
  intro h
  have := congrArg (fun f => (f.hom ((Equiv.swap 0 1 : S3), (Equiv.swap 1 2 : S3))).1) h
  change ConjAct.toConjAct (Equiv.swap (0 : Fin 3) 1) • (Equiv.swap (1 : Fin 3) 2) =
    Equiv.swap (1 : Fin 3) 2 at this
  revert this
  decide

/-- Some commutative algebra of a Drinfeld centre has a non-involutive self-half-braiding. The
witness is assembled here by the constructor of `CentralCommAlgebra` from the fields of
`conjAlgebra`. -/
theorem exists_centralCommAlgebra_braiding_hom_ne_inv : ∃ 𝔸 : CentralCommAlgebra S3Set,
    (𝔸.obj.2.β 𝔸.obj.1).hom ≠ (𝔸.obj.2.β 𝔸.obj.1).inv :=
  ⟨⟨conjAlgebra.obj, conjAlgebra.mul_central, conjAlgebra.one_central, conjAlgebra.mul_comm⟩,
    conjAlgebra_braiding_hom_ne_inv⟩

end

end CategoryTheory.FreeModules
