import Canon.AlgebraicTopology.TQFT.Frobenius
import Canon.CategoryTheory.Dagger.Monoidal
import Mathlib.Algebra.Ring.NegOnePow
import Canon.Models.SuperHilbert
import Canon.Models.SymLattice
import Canon.Models.GradedLine

namespace CategoryTheory.DaggerMonoidalSanity

open MonoidalCategory DaggerCategory

universe v u

/-- The parameters of a test category. -/
structure Params where
  /-- Whether object `n` acts on the values tensored to its right by `(-1)ⁿ`. -/
  tw : Bool
  /-- The value of the left unitor. -/
  c : ℤ
  /-- The sign of the dagger at each object. -/
  s : ℤ → ℤˣ
  /-- The braiding coefficient. -/
  k : ℤ
  /-- The linear coefficient of the twist. -/
  a : ℤ

/-- The objects of a test category, integers. -/
@[ext] structure TObj (p : Params) where
  /-- The integer. -/
  n : ℤ

/-- A morphism `X ⟶ Y` of a test category exists only for `X = Y` and is an integer. -/
structure THom {p : Params} (X Y : TObj p) where
  /-- Source and target agree. -/
  eq : X = Y
  /-- The value. -/
  v : ℤ

variable {p : Params}

/-- The category structure; composition adds values. -/
scoped instance category : Category (TObj p) where
  Hom := THom
  id _ := THom.mk rfl 0
  comp f g := THom.mk (f.eq.trans g.eq) (f.v + g.v)
  id_comp f := by cases f; simp only [zero_add]
  comp_id f := by cases f; simp only [add_zero]
  assoc f g h := by cases f; cases g; cases h; simp only [add_assoc]

/-- The value of a morphism. -/
abbrev val {X Y : TObj p} (f : X ⟶ Y) : ℤ := THom.v f

/-- The morphism `X ⟶ Y` (for `X = Y`) with value `m`. -/
def hmk {X Y : TObj p} (h : X = Y) (m : ℤ) : X ⟶ Y := THom.mk h m

@[ext] theorem hom_ext {X Y : TObj p} {f g : X ⟶ Y} (h : val f = val g) : f = g := by
  obtain ⟨_, _⟩ := f; obtain ⟨_, _⟩ := g; cases h; rfl

@[simp] theorem val_hmk {X Y : TObj p} (h : X = Y) (m : ℤ) : val (hmk h m) = m := rfl
@[simp] theorem val_id (X : TObj p) : val (𝟙 X) = 0 := rfl
@[simp] theorem val_comp {X Y Z : TObj p} (f : X ⟶ Y) (g : Y ⟶ Z) :
    val (f ≫ g) = val f + val g := rfl

theorem n_eq_of_hom {X Y : TObj p} (f : X ⟶ Y) : X.n = Y.n := by rw [THom.eq f]

/-- The isomorphism `X ≅ Y` (for `X = Y`) with value `m`. -/
def mkIso {X Y : TObj p} (h : X = Y) (m : ℤ) : X ≅ Y where
  hom := hmk h m
  inv := hmk h.symm (-m)
  hom_inv_id := hom_ext (add_neg_cancel m)
  inv_hom_id := hom_ext (neg_add_cancel m)

@[simp] theorem val_mkIso_hom {X Y : TObj p} (h : X = Y) (m : ℤ) : val (mkIso h m).hom = m := rfl
@[simp] theorem val_mkIso_inv {X Y : TObj p} (h : X = Y) (m : ℤ) :
    val (mkIso h m).inv = -m := rfl

/-- The action of object `n` on values tensored to its right. -/
def act (p : Params) (n m : ℤ) : ℤ := if p.tw then (n.negOnePow : ℤ) * m else m

@[simp] theorem act_add (n m m' : ℤ) : act p n (m + m') = act p n m + act p n m' := by
  unfold act; split <;> ring
@[simp] theorem act_zero (n : ℤ) : act p n 0 = 0 := by unfold act; split <;> simp
@[simp] theorem act_zero_left (m : ℤ) : act p 0 m = m := by unfold act; split <;> simp
theorem act_add_left (n n' m : ℤ) : act p (n + n') m = act p n (act p n' m) := by
  unfold act; split <;> simp only [Int.negOnePow_add, Units.val_mul, mul_assoc]
theorem act_units (n m : ℤ) (u : ℤˣ) : act p n ((u : ℤ) * m) = u * act p n m := by
  unfold act; split <;> ring
theorem act_of_tw (h : p.tw = false) (n m : ℤ) : act p n m = m := by simp only [act, h,
    Bool.false_eq_true, ↓reduceIte]

/-- Tensor adds objects; `X ◁ f` has value `act X f`, `f ▷ X` the value of `f`. -/
scoped instance tensorStruct : MonoidalCategoryStruct (TObj p) where
  tensorObj X Y := ⟨X.n + Y.n⟩
  whiskerLeft X _ _ f := THom.mk (by rw [THom.eq f]) (act p X.n (THom.v f))
  whiskerRight f _ := THom.mk (by rw [THom.eq f]) (THom.v f)
  tensorUnit := ⟨0⟩
  associator X Y Z := mkIso (TObj.ext (add_assoc X.n Y.n Z.n)) 0
  leftUnitor X := mkIso (TObj.ext (zero_add X.n)) p.c
  rightUnitor X := mkIso (TObj.ext (add_zero X.n)) (act p X.n p.c)

@[simp] theorem n_tensorObj (X Y : TObj p) : (X ⊗ Y).n = X.n + Y.n := rfl
@[simp] theorem n_tensorUnit : (𝟙_ (TObj p)).n = 0 := rfl
@[simp] theorem val_whiskerLeft (X : TObj p) {Y Z : TObj p} (f : Y ⟶ Z) :
    val (X ◁ f) = act p X.n (val f) := rfl
@[simp] theorem val_whiskerRight {X Y : TObj p} (f : X ⟶ Y) (Z : TObj p) :
    val (f ▷ Z) = val f := rfl
@[simp] theorem val_associator_hom (X Y Z : TObj p) : val (α_ X Y Z).hom = 0 := rfl
@[simp] theorem val_associator_inv (X Y Z : TObj p) : val (α_ X Y Z).inv = 0 := neg_zero
@[simp] theorem val_leftUnitor_hom (X : TObj p) : val (λ_ X).hom = p.c := rfl
@[simp] theorem val_leftUnitor_inv (X : TObj p) : val (λ_ X).inv = -p.c := rfl
@[simp] theorem val_rightUnitor_hom (X : TObj p) : val (ρ_ X).hom = act p X.n p.c := rfl
@[simp] theorem val_rightUnitor_inv (X : TObj p) : val (ρ_ X).inv = -act p X.n p.c := rfl

@[simp] theorem val_tensorHom {X₁ Y₁ X₂ Y₂ : TObj p} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    val (f ⊗ₘ g) = val f + act p Y₁.n (val g) := rfl

/-- The monoidal structure (a strict 2-group when `c = 0`). -/
scoped instance monoidal : MonoidalCategory (TObj p) where
  toMonoidalCategoryStruct := tensorStruct
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := hom_ext (by simp only [val_tensorHom, val_id, act_zero, add_zero])
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := hom_ext (by
    simp only [val_comp, val_tensorHom, n_eq_of_hom g₁, act_add]; ring)
  whiskerLeft_id _ _ := hom_ext (by simp only [val_whiskerLeft, val_id, act_zero])
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := hom_ext (by
    simp only [val_comp, val_tensorHom, val_associator_hom, n_tensorObj, act_add, act_add_left]
    ring)
  leftUnitor_naturality f := hom_ext (by simp only [val_comp, val_whiskerLeft, n_tensorUnit,
      act_zero_left, val_leftUnitor_hom]; ring)
  rightUnitor_naturality f := hom_ext (by simp only [val_comp, val_whiskerRight,
      val_rightUnitor_hom, n_eq_of_hom f]; ring)
  pentagon _ _ _ _ := hom_ext (by simp only [val_comp, val_whiskerRight, val_associator_hom,
      val_whiskerLeft, act_zero, add_zero])
  triangle _ _ := hom_ext (by simp only [val_comp, val_associator_hom, val_whiskerLeft,
      val_leftUnitor_hom, zero_add, val_whiskerRight, val_rightUnitor_hom])

/-- The dagger `f† = s(X) · f`. -/
scoped instance dagger : DaggerCategory (TObj p) where
  dagger {X _} f := THom.mk (THom.eq f).symm ((p.s X.n : ℤ) * THom.v f)
  dagger_id _ := hom_ext (mul_zero _)
  dagger_comp f g := hom_ext (by
    change (p.s _ : ℤ) * (val f + val g) = (p.s _ : ℤ) * val g + (p.s _ : ℤ) * val f
    rw [← n_eq_of_hom f]; ring)
  dagger_dagger f := hom_ext (by
    change (p.s _ : ℤ) * ((p.s _ : ℤ) * val f) = val f
    rw [← n_eq_of_hom f, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      one_mul])

@[simp] theorem val_dagger {X Y : TObj p} (f : X ⟶ Y) : val f† = (p.s X.n : ℤ) * val f := rfl

/-- For `tw = false`, the braiding `β_{X,Y}` with value `k · X · Y`. -/
abbrev braided (h : p.tw = false) : BraidedCategory (TObj p) where
  braiding X Y := mkIso (TObj.ext (add_comm X.n Y.n)) (p.k * X.n * Y.n)
  braiding_naturality_right X _ _ f := hom_ext (by simp only [val_comp, val_whiskerLeft,
      act_of_tw h, val_mkIso_hom, n_eq_of_hom f, val_whiskerRight]; ring)
  braiding_naturality_left f _ := hom_ext (by simp only [val_comp, val_whiskerRight,
      val_mkIso_hom, n_eq_of_hom f, val_whiskerLeft, act_of_tw h]; ring)
  hexagon_forward _ _ _ := hom_ext (by simp only [n_tensorObj, val_comp, val_associator_hom,
      val_mkIso_hom, add_zero, zero_add, val_whiskerRight, val_whiskerLeft, act_of_tw h]; ring)
  hexagon_reverse _ _ _ := hom_ext (by simp only [n_tensorObj, val_comp, val_associator_inv,
      val_mkIso_hom, add_zero, zero_add, val_whiskerLeft, act_of_tw h, val_whiskerRight]; ring)

@[simp] theorem val_braiding (h : p.tw = false) (X Y : TObj p) :
    val (@BraidedCategory.braiding _ _ _ (braided h) X Y).hom = p.k * X.n * Y.n := rfl

/-- For `tw = false`, the twist `θ_X` with value `a · X + k · X²`. -/
abbrev balanced (h : p.tw = false) : @BalancedCategory (TObj p) _ _ (braided h) :=
  letI := braided h
  { twist := fun X => mkIso rfl (p.a * X.n + p.k * X.n * X.n)
    twist_naturality := fun f => hom_ext (by
      simp only [val_comp, val_mkIso_hom, n_eq_of_hom f]; ring)
    twist_tensor := fun _ _ => hom_ext (by simp only [n_tensorObj, val_mkIso_hom, val_comp,
        val_braiding, val_tensorHom, act_of_tw h]; ring) }

@[simp] theorem val_twist (h : p.tw = false) (X : TObj p) :
    val (@BalancedCategory.twist _ _ _ (braided h) (balanced h) X).hom =
      p.a * X.n + p.k * X.n * X.n := rfl

/-- With a constant dagger sign `u` and unitors of value `0`, the test category is dagger
monoidal. -/
theorem isDaggerMonoidal_of (u : ℤˣ) (hs : ∀ n, p.s n = u) (hc : p.c = 0) :
    IsDaggerMonoidal (TObj p) :=
  { dagger_tensorHom f g := hom_ext (by
      simp only [val_dagger, val_tensorHom, n_tensorObj, hs, act_units, n_eq_of_hom f]; ring)
    isUnitary_associator _ _ _ := ⟨hom_ext (by simp only [val_comp, val_associator_hom, val_dagger,
        n_tensorObj, mul_zero, add_zero, val_id]), hom_ext (by simp only [val_comp, val_dagger,
        n_tensorObj, val_associator_hom, mul_zero, add_zero, val_id])⟩
    isUnitary_leftUnitor _ := ⟨hom_ext (by simp only [val_comp, val_leftUnitor_hom, hc, val_dagger,
        n_tensorObj, n_tensorUnit, zero_add, mul_zero, add_zero, val_id]),
        hom_ext (by simp only [val_comp, val_dagger, n_tensorObj, n_tensorUnit, zero_add,
        val_leftUnitor_hom, hc, mul_zero, add_zero, val_id])⟩
    isUnitary_rightUnitor _ := ⟨hom_ext (by simp only [val_comp, val_rightUnitor_hom, hc, act_zero,
        val_dagger, n_tensorObj, n_tensorUnit, add_zero, mul_zero, val_id]),
        hom_ext (by simp only [val_comp, val_dagger, n_tensorObj, n_tensorUnit, add_zero,
        val_rightUnitor_hom, hc, act_zero, mul_zero, val_id])⟩ }

/-- The twisted strict 2-group, with the identity dagger. -/
abbrev Twisted := TObj ⟨true, 0, fun _ => 1, 0, 0⟩
/-- Untwisted, left unitor of value `1`, identity dagger. -/
abbrev UnitorModel := TObj ⟨false, 1, fun _ => 1, 0, 0⟩
/-- Untwisted, dagger `f† = (-1)ˣ f` on `X`. -/
abbrev SignModel := TObj ⟨false, 0, fun n => n.negOnePow, 0, 0⟩
/-- Braiding `β_{m,n} = m n`, identity dagger. -/
abbrev BraidModel := TObj ⟨false, 0, fun _ => 1, 1, 0⟩
/-- Braiding `0`, twist `θ_m = m`, identity dagger. -/
abbrev TwistModel := TObj ⟨false, 0, fun _ => 1, 0, 1⟩
/-- Braiding `m n`, twist `m²`, dagger `f† = -f`. -/
abbrev NegModel := TObj ⟨false, 0, fun _ => -1, 1, 0⟩
/-- Braiding `0` (a symmetry), identity dagger. -/
abbrev SymModel := TObj ⟨false, 0, fun _ => 1, 0, 0⟩

scoped instance : BraidedCategory BraidModel := braided rfl
scoped instance : BraidedCategory TwistModel := braided rfl
scoped instance : BalancedCategory TwistModel := balanced rfl
scoped instance : BraidedCategory NegModel := braided rfl
scoped instance : BalancedCategory NegModel := balanced rfl
scoped instance : SymmetricCategory SymModel :=
  { braided rfl with symmetry := fun _ _ => hom_ext (by simp only [val_comp, val_braiding,
      zero_mul, add_zero, val_id]) }

/-- The strict 2-group with scalars `ℤ` on which object `n` acts by `(-1)ⁿ`, with the identity
dagger, is a dagger monoidal category. Catalogue: qt-def-dagger-monoidal-category. -/
theorem isDaggerMonoidal_twisted : IsDaggerMonoidal Twisted :=
  isDaggerMonoidal_of 1 (fun _ => rfl) rfl

/-- With left unitor of value `1` and the identity dagger, the left unitor is not unitary
(`λ ≫ λ†` has value `2`), so this is not dagger monoidal.
Catalogue: qt-def-dagger-monoidal-category. -/
theorem not_isDaggerMonoidal_unitorModel : ¬ IsDaggerMonoidal UnitorModel := fun h => by
  have e := congrArg val (h.isUnitary_leftUnitor (⟨0⟩ : UnitorModel)).hom_dagger_id
  simp only [val_comp, val_leftUnitor_hom, val_dagger, Units.val_one, mul_one, Int.reduceAdd,
      val_id, OfNat.ofNat_ne_zero] at e

/-- With the dagger `f† = (-1)ˣ f` on `X`,
`(𝟙_1 ⊗ g)† ≠ 𝟙_1† ⊗ g†` for `g : 0 ⟶ 0` of value `1`, so this is not dagger monoidal.
Catalogue: qt-def-dagger-monoidal-category. -/
theorem not_isDaggerMonoidal_signModel : ¬ IsDaggerMonoidal SignModel := fun h => by
  have e := congrArg val
    (h.dagger_tensorHom (𝟙 (⟨1⟩ : SignModel)) (hmk (rfl : (⟨0⟩ : SignModel) = ⟨0⟩) 1))
  simp only [id_tensorHom, val_dagger, n_tensorObj, add_zero, Int.negOnePow_one, Units.val_neg,
      Units.val_one, Int.reduceNeg, val_whiskerLeft, act, Bool.false_eq_true, ↓reduceIte, val_hmk,
      mul_one, dagger_id, Int.negOnePow_zero, reduceCtorEq] at e

/-- In a dagger monoidal category the adjoint of a left whiskering is the whiskering of the
adjoint: `(X ◁ f)† = X ◁ f†`. Catalogue: qt-def-dagger-monoidal-category. -/
theorem dagger_whiskerLeft {C : Type u} [Category.{v} C] [DaggerCategory C] [MonoidalCategory C]
    [IsDaggerMonoidal C] (X : C) {Y Z : C} (f : Y ⟶ Z) : (X ◁ f)† = X ◁ f† := by
  rw [← id_tensorHom, IsDaggerMonoidal.dagger_tensorHom, dagger_id, id_tensorHom]

/-- Helper, local: the dagger of `Hil` is the Hermitian adjoint `f ↦ f*`. -/
noncomputable local instance hilbertSpaceCatDagger :
    DaggerCategory Hil.{u} where
  dagger f := ContinuousLinearMap.adjoint f
  dagger_id _ := ContinuousLinearMap.adjoint_id
  dagger_comp f g := ContinuousLinearMap.adjoint_comp g f
  dagger_dagger f := ContinuousLinearMap.adjoint_adjoint f

/-- An isometric isomorphism of Hilbert spaces is unitary in `Hil`
(`LinearIsometryEquiv.adjoint_eq_symm`). -/
theorem isUnitary_isoOfLinearIsometryEquiv {X Y : Hil.{u}} (e : X ≃ₗᵢ[ℂ] Y) :
    IsUnitary (Hil.Aux.isoOfLinearIsometryEquiv e).hom := by
  have h : (Hil.Aux.isoOfLinearIsometryEquiv e).hom† =
      (Hil.Aux.isoOfLinearIsometryEquiv e).inv :=
    LinearIsometryEquiv.adjoint_eq_symm e
  exact ⟨by rw [h, Iso.hom_inv_id], by rw [h, Iso.inv_hom_id]⟩

open UniformSpace in
/-- The adjoint of the completed tensor product of bounded maps is the completed tensor
product of the adjoints, checked on elementary tensors
(`⟪(f ⊗ g)(x ⊗ y), z ⊗ w⟫ = ⟪f x, z⟫⟪g y, w⟫`) and extended by density. -/
theorem completion_mapL_adjoint {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    [CompleteSpace F₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    (f : E₁ →L[ℂ] F₁) (g : E₂ →L[ℂ] F₂) :
    (TensorProduct.mapL (ContinuousLinearMap.adjoint f) (ContinuousLinearMap.adjoint g)).completion
      = ContinuousLinearMap.adjoint (TensorProduct.mapL f g).completion := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro a b
  induction a using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih s =>
  induction b using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih t =>
  rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
    Completion.inner_coe, Completion.inner_coe]
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero, inner_zero_left]
  | add s s' hs hs' => simp only [map_add, inner_add_left, hs, hs']
  | tmul y₁ y₂ =>
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, inner_zero_right]
  | add t t' ht ht' => simp only [map_add, inner_add_right, ht, ht']
  | tmul x₁ x₂ =>
  simp only [TensorProduct.mapL_tmul, TensorProduct.inner_tmul,
    ContinuousLinearMap.adjoint_inner_left]

/-- `Hil`, complex Hilbert spaces with the completed Hilbert tensor product and the
Hermitian adjoint, is a dagger monoidal category.
See more: Selinger, A survey of graphical languages for monoidal categories, Example 7.4,
p. 51, where Hilbert spaces are given as an example of this structure.
Catalogue: qt-def-dagger-monoidal-category. -/
theorem isDaggerMonoidal_hilbertSpaceCat : IsDaggerMonoidal Hil.{u} :=
  { dagger_tensorHom f g := (completion_mapL_adjoint f g).symm
    isUnitary_associator _ _ _ := isUnitary_isoOfLinearIsometryEquiv _
    isUnitary_leftUnitor _ := isUnitary_isoOfLinearIsometryEquiv _
    isUnitary_rightUnitor _ := isUnitary_isoOfLinearIsometryEquiv _ }

/-- Degenerate case: every thin monoidal category, with any dagger, is dagger monoidal, since all
parallel morphisms agree. Catalogue: qt-def-dagger-monoidal-category. -/
theorem isDaggerMonoidal_of_thin {C : Type u} [Category.{v} C] [Quiver.IsThin C]
    [DaggerCategory C] [MonoidalCategory C] : IsDaggerMonoidal C :=
  { dagger_tensorHom _ _ := Subsingleton.elim _ _
    isUnitary_associator _ _ _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    isUnitary_leftUnitor _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    isUnitary_rightUnitor _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩ }

/-- Degenerate case: the terminal category `Discrete PUnit`, with any dagger, is dagger monoidal.
Catalogue: qt-def-dagger-monoidal-category. -/
theorem isDaggerMonoidal_discretePUnit [DaggerCategory (Discrete PUnit.{u + 1})] :
    IsDaggerMonoidal (Discrete PUnit.{u + 1}) :=
  isDaggerMonoidal_of_thin

/-- Dagger braided from constant dagger sign and unitary braiding. -/
theorem isDaggerBraided_of (h : p.tw = false) (u : ℤˣ) (hs : ∀ n, p.s n = u) (hc : p.c = 0)
    (hk : p.k + u * p.k = 0) : @IsDaggerBraided (TObj p) _ _ _ (braided h) :=
  @IsDaggerBraided.mk (TObj p) _ _ _ (braided h) (isDaggerMonoidal_of u hs hc) fun X Y =>
    ⟨hom_ext (by simp only [val_comp, val_braiding, val_dagger, n_tensorObj, hs,
        val_id]; linear_combination X.n * Y.n * hk),
      hom_ext (by simp only [val_comp, val_dagger, n_tensorObj, hs, val_braiding,
          val_id]; linear_combination X.n * Y.n * hk)⟩

/-- With braiding `β_{m,n} = m n` and dagger `f† = -f`, the category is dagger braided.
Catalogue: qt-def-dagger-braided-monoidal-category. -/
theorem isDaggerBraided_negModel : IsDaggerBraided NegModel :=
  isDaggerBraided_of rfl (-1) (fun _ => rfl) rfl (by norm_num)

/-- With braiding `β_{m,n} = m n` and the identity dagger, the category is dagger monoidal but the
braiding `β_{1,1}` is not unitary. Catalogue: qt-def-dagger-braided-monoidal-category. -/
theorem isDaggerMonoidal_and_not_isDaggerBraided_braidModel :
    IsDaggerMonoidal BraidModel ∧ ¬ IsDaggerBraided BraidModel :=
  ⟨isDaggerMonoidal_of 1 (fun _ => rfl) rfl, fun h => by
    have e := congrArg val (h.isUnitary_braiding (⟨1⟩ : BraidModel) ⟨1⟩).hom_dagger_id
    simp only [val_comp, val_braiding, mul_one, val_dagger, Units.val_one, Int.reduceAdd, val_id,
        OfNat.ofNat_ne_zero] at e⟩

/-- In a dagger braided category the adjoint of the braiding is its inverse.
Catalogue: qt-def-dagger-braided-monoidal-category. -/
theorem dagger_braiding {C : Type u} [Category.{v} C] [DaggerCategory C] [MonoidalCategory C]
    [BraidedCategory C] [IsDaggerBraided C] (X Y : C) : (β_ X Y).hom† = (β_ X Y).inv :=
  Iso.inv_ext' IsUnitary.hom_dagger_id

/-- With braiding `m n`, twist `m²` and dagger `f† = -f`, the category is dagger balanced.
Catalogue: qt-def-dagger-balanced-monoidal-category. -/
theorem isDaggerBalanced_negModel : IsDaggerBalanced NegModel :=
  { isDaggerBraided_negModel with
    isUnitary_twist := fun X => ⟨hom_ext (by simp only [val_comp, val_twist, zero_mul, one_mul,
        zero_add, val_dagger, Units.val_neg, Units.val_one, Int.reduceNeg, neg_mul,
        add_neg_cancel, val_id]), hom_ext (by simp only [val_comp, val_dagger, Units.val_neg,
        Units.val_one, Int.reduceNeg, val_twist, zero_mul, one_mul, zero_add, neg_mul,
        neg_add_cancel, val_id])⟩ }

/-- With braiding `0`, twist `θ_m = m` and the identity dagger, the category is dagger braided but
the twist `θ_1` is not unitary. Catalogue: qt-def-dagger-balanced-monoidal-category. -/
theorem isDaggerBraided_and_not_isDaggerBalanced_twistModel :
    IsDaggerBraided TwistModel ∧ ¬ IsDaggerBalanced TwistModel :=
  ⟨isDaggerBraided_of rfl 1 (fun _ => rfl) rfl (by norm_num), fun h => by
    have e := congrArg val (h.isUnitary_twist (⟨1⟩ : TwistModel)).hom_dagger_id
    simp only [val_comp, val_twist, mul_one, add_zero, val_dagger, Units.val_one, Int.reduceAdd,
        val_id, OfNat.ofNat_ne_zero] at e⟩

/-- The test category with the trivial symmetry and the identity dagger is dagger symmetric.
Catalogue: qt-def-dagger-symmetric-monoidal-category. -/
theorem isDaggerSymmetric_symModel : IsDaggerSymmetric SymModel :=
  haveI : IsDaggerBraided SymModel := isDaggerBraided_of rfl 1 (fun _ => rfl) rfl (by norm_num)
  ⟨⟩

/-- In a dagger symmetric category the adjoint of the symmetry `c_{X,Y}` is `c_{Y,X}`.
Catalogue: qt-def-dagger-symmetric-monoidal-category. -/
theorem dagger_braiding_eq_braiding_swap {C : Type u} [Category.{v} C] [DaggerCategory C]
    [MonoidalCategory C] [SymmetricCategory C] [IsDaggerSymmetric C] (X Y : C) :
    (β_ X Y).hom† = (β_ Y X).hom := by
  rw [dagger_braiding, SymmetricCategory.braiding_swap_eq_inv_braiding]

/-- The twisted strict 2-group is dagger monoidal but not spacial: for `A = 1` and the scalar
`h = 1`, `ρ (A ⊗ h) ρ⁻¹` has value `-1` and `λ (h ⊗ A) λ⁻¹` has value `1`.
Catalogue: qt-def-dagger-spacial-monoidal-category. -/
theorem isDaggerMonoidal_and_not_isDaggerSpacial_twisted :
    IsDaggerMonoidal Twisted ∧ ¬ IsDaggerSpacial Twisted :=
  ⟨isDaggerMonoidal_twisted, fun h => by
    have e := congrArg val (h.slide (⟨1⟩ : Twisted) (hmk rfl 1))
    simp only [val_comp, val_rightUnitor_inv, act, ↓reduceIte, Int.negOnePow_one, Units.val_neg,
        Units.val_one, Int.reduceNeg, mul_zero, neg_zero, val_whiskerLeft, val_hmk, mul_one,
        val_rightUnitor_hom, add_zero, zero_add, val_leftUnitor_inv, val_whiskerRight,
        val_leftUnitor_hom, reduceCtorEq] at e⟩

/-- Every dagger braided monoidal category is dagger spacial (the slide comes from the braiding
alone; source not quoted).
Catalogue: qt-def-dagger-spacial-monoidal-category. -/
theorem isDaggerSpacial_of_isDaggerBraided {C : Type u} [Category.{v} C] [DaggerCategory C]
    [MonoidalCategory C] [BraidedCategory C] [IsDaggerBraided C] : IsDaggerSpacial C :=
  { slide A h := by
      have hβ : (β_ A (𝟙_ C)).hom = (ρ_ A).hom ≫ (λ_ A).inv := by
        rw [← braiding_leftUnitor]
        simp only [braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← braiding_leftUnitor, BraidedCategory.braiding_naturality_right_assoc, hβ]
      simp only [Category.assoc, Iso.inv_hom_id_assoc] }

/-- The braiding of `Hil` is the isometric isomorphism extending `commIsometry`, so it is
unitary. Catalogue: qt-def-dagger-braided-monoidal-category. -/
theorem isUnitary_braiding_hilbertSpaceCat (X Y : Hil.{u}) :
    IsUnitary (β_ X Y).hom :=
  isUnitary_isoOfLinearIsometryEquiv (Hil.braidingEquiv X Y)

/-- `Hil`, complex Hilbert spaces with the completed tensor product, the Hermitian adjoint and
the library's braiding `Hil.braidingEquiv` (on pure tensors `x ⊗ y ↦ y ⊗ x`,
`braiding_tmul_hilbertSpaceCat`), is a dagger braided monoidal category.
See more: Selinger, A survey of graphical languages for monoidal categories, Example 7.4,
p. 51, where Hilbert spaces are given as an example of this structure.
Catalogue: qt-def-dagger-braided-monoidal-category. -/
theorem isDaggerBraided_hilbertSpaceCat : IsDaggerBraided Hil.{u} :=
  { isDaggerMonoidal_hilbertSpaceCat with
    isUnitary_braiding := isUnitary_braiding_hilbertSpaceCat }

/-- `Hil` is a dagger symmetric monoidal category: its braiding, the library's `SymmetricCategory`
instance on `Hil`, is a symmetry and is unitary.
See more: Selinger, A survey of graphical languages for monoidal categories, Example 7.4,
printed p. 51 (pdf p. 51), which presents Hilbert spaces as a dagger symmetric monoidal
category.
Catalogue: qt-def-dagger-symmetric-monoidal-category. -/
theorem isDaggerSymmetric_hilbertSpaceCat : IsDaggerSymmetric Hil.{u} :=
  haveI := isDaggerBraided_hilbertSpaceCat.{u}
  ⟨⟩

/-- A symmetric monoidal category is balanced with the trivial twist `θ_X = 𝟙 X`; the
balance equation `θ_{X ⊗ Y} = c_{Y,X} ∘ c_{X,Y} ∘ (θ_X ⊗ θ_Y)` is the symmetry. -/
abbrev trivialBalanced (D : Type u) [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D] :
    BalancedCategory D where
  twist X := Iso.refl X
  twist_naturality _ := by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  twist_tensor _ _ := by simp only [Iso.refl_hom, tensorHom_id, id_whiskerRight, Category.comp_id,
      SymmetricCategory.symmetry]

/-- Helper, local: `Hil` with the trivial twist. -/
noncomputable local instance hilbertSpaceCatBalanced : BalancedCategory Hil.{u} :=
  trivialBalanced _

/-- Degenerate case: `Hil` with the trivial twist `θ_X = 𝟙 X` is a dagger balanced monoidal
category: the twist is an identity, hence unitary (a dagger symmetric category is dagger
balanced with `θ = id`).
The category only (the source gives no twist and no spaciality): Selinger, A survey of
graphical languages for monoidal categories, Example 7.4, printed p. 51 (pdf p. 51).
The trivial twist: same source, Remark 3.11, printed p. 17 (pdf p. 17), on regarding a
symmetric monoidal category as balanced with the identity twist.
Catalogue: qt-def-dagger-balanced-monoidal-category. -/
theorem isDaggerBalanced_hilbertSpaceCat : IsDaggerBalanced Hil.{u} :=
  { isDaggerBraided_hilbertSpaceCat with
    isUnitary_twist := fun X =>
      show IsUnitary (𝟙 X) from
        ⟨by rw [dagger_id, Category.comp_id], by rw [dagger_id, Category.comp_id]⟩ }

/-- `Hil` is a dagger spacial monoidal category: it is dagger braided, and every dagger braided
monoidal category is dagger spacial.
The category only (the source gives no twist and no spaciality): Selinger, A survey of
graphical languages for monoidal categories, Example 7.4, printed p. 51 (pdf p. 51).
Catalogue: qt-def-dagger-spacial-monoidal-category. -/
theorem isDaggerSpacial_hilbertSpaceCat : IsDaggerSpacial Hil.{u} :=
  haveI := isDaggerBraided_hilbertSpaceCat.{u}
  isDaggerSpacial_of_isDaggerBraided

/-- In a dagger monoidal category the tensor product of two unitaries is unitary:
`(f ⊗ g)(f ⊗ g)† = (f f†) ⊗ (g g†) = 𝟙` by axiom (a). -/
theorem isUnitary_tensorHom {C : Type u} [Category.{v} C] [DaggerCategory C]
    [MonoidalCategory C] [IsDaggerMonoidal C] {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    [IsUnitary f] [IsUnitary g] : IsUnitary (f ⊗ₘ g) :=
  ⟨by rw [IsDaggerMonoidal.dagger_tensorHom, tensorHom_comp_tensorHom, IsUnitary.hom_dagger_id,
      IsUnitary.hom_dagger_id, id_tensorHom_id],
    by rw [IsDaggerMonoidal.dagger_tensorHom, tensorHom_comp_tensorHom, IsUnitary.dagger_hom_id,
      IsUnitary.dagger_hom_id, id_tensorHom_id]⟩

/-- In `Hil` the completed tensor product of two unitary operators is unitary, derived from
`isDaggerMonoidal_hilbertSpaceCat`. The statement is not taken from the source; the category is
that of Selinger, A survey of graphical languages for monoidal categories, Example 7.4,
printed p. 51 (pdf p. 51). -/
theorem isUnitary_tensorHom_hilbertSpaceCat {X₁ Y₁ X₂ Y₂ : Hil.{u}} (f : X₁ ⟶ Y₁)
    (g : X₂ ⟶ Y₂) [IsUnitary f] [IsUnitary g] : IsUnitary (f ⊗ₘ g) :=
  haveI := isDaggerMonoidal_hilbertSpaceCat.{u}
  isUnitary_tensorHom f g

/-- In `Hil` the adjoint of the braiding `β_ X Y` is the braiding `β_ Y X`, derived from
`isDaggerSymmetric_hilbertSpaceCat` (the symmetry is the library's `SymmetricCategory` instance
on `Hil`). The statement is not taken from the source; the category is that of
Selinger, A survey of graphical languages for monoidal categories, Example 7.4, printed
p. 51 (pdf p. 51). -/
theorem dagger_braiding_hilbertSpaceCat (X Y : Hil.{u}) :
    (β_ X Y).hom† = (β_ Y X).hom :=
  haveI := isDaggerSymmetric_hilbertSpaceCat.{u}
  dagger_braiding_eq_braiding_swap X Y

/-- The field `isUnitary_braiding` at `Hil` in the form `β† = β⁻¹`, from
`isDaggerBraided_hilbertSpaceCat`. The unitarity of the braiding is part of the definition of a
dagger braided monoidal category in Selinger, A survey of graphical languages for monoidal
categories, §7.2, unnumbered definition, printed p. 50 (pdf p. 50). -/
theorem dagger_braiding_eq_inv_hilbertSpaceCat (X Y : Hil.{u}) :
    (β_ X Y).hom† = (β_ X Y).inv :=
  haveI := isDaggerBraided_hilbertSpaceCat.{u}
  dagger_braiding X Y

/-- In `Hil` a scalar `h : ℂ → ℂ` slides across a wire: `ρ (A ⊗ h) ρ⁻¹ = λ (h ⊗ A) λ⁻¹`; this is
the field `slide` of `isDaggerSpacial_hilbertSpaceCat`, a projection. The sliding condition is
the one defining spacial categories in Selinger, A survey of graphical languages for monoidal
categories, §7.2, unnumbered definition, printed p. 50 (pdf p. 50). -/
theorem slide_hilbertSpaceCat (A : Hil.{u}) (h : 𝟙_ Hil.{u} ⟶ 𝟙_ _) :
    (ρ_ A).inv ≫ A ◁ h ≫ (ρ_ A).hom = (λ_ A).inv ≫ h ▷ A ≫ (λ_ A).hom :=
  (isDaggerSpacial_hilbertSpaceCat.{u}).slide A h

open scoped TensorProduct in
/-- In `Hil` the braiding sends the pure tensor `x ⊗ y` to `y ⊗ x`. -/
theorem braiding_tmul_hilbertSpaceCat (X Y : Hil.{u}) (x : X) (y : Y) :
    DFunLike.coe (F := _ →L[ℂ] _) (β_ X Y).hom (Hil.tmulL X Y x y) =
      Hil.tmulL Y X y x :=
  ContinuousLinearMap.completion_apply_coe
    (TensorProduct.commIsometry ℂ X Y).toLinearIsometry.toContinuousLinearMap (x ⊗ₜ y)

/-- In `Hil` the adjoint of the braiding sends `y ⊗ x` back to `x ⊗ y`: by the unitarity field of
`isDaggerBraided_hilbertSpaceCat` the adjoint is the inverse. -/
theorem dagger_braiding_tmul_hilbertSpaceCat (X Y : Hil.{u}) (x : X) (y : Y) :
    DFunLike.coe (F := _ →L[ℂ] _) (β_ X Y).hom† (Hil.tmulL Y X y x) =
      Hil.tmulL X Y x y := by
  rw [dagger_braiding_eq_inv_hilbertSpaceCat, ← braiding_tmul_hilbertSpaceCat]
  change DFunLike.coe (F := _ →L[ℂ] _) ((β_ X Y).hom ≫ (β_ X Y).inv) _ = _
  rw [Iso.hom_inv_id]
  rfl

open UniformSpace Hil.Aux in
attribute [local instance] innerProductSpaceComplexULift in
open scoped TensorProduct in
/-- In `Hil` the right unitor sends `x ⊗ c` to `c x`. -/
theorem rightUnitor_tmul_hilbertSpaceCat (X : Hil.{u}) (x : X)
    (c : (𝟙_ Hil.{u} : Hil.{u})) :
    DFunLike.coe (F := _ →L[ℂ] _) (ρ_ X).hom (Hil.tmulL X _ x c) =
      (ULift.down c : ℂ) • x := by
  change completionRid X ((x ⊗ₜ[ℂ] c : X ⊗[ℂ] ULift.{u} ℂ) : Completion _) = _
  rw [completionRid, LinearIsometryEquiv.trans_apply, completionCongrEquiv]
  refine (congrArg completionEquivSelf (ContinuousLinearMap.completion_apply_coe _ _)).trans ?_
  simp only [completionEquivSelf, LinearIsometryEquiv.symm_apply_eq,
    LinearIsometryEquiv.coe_ofSurjective, Completion.coe_toComplₗᵢ]
  rfl

open UniformSpace Hil.Aux in
attribute [local instance] innerProductSpaceComplexULift in
open scoped TensorProduct in
/-- In `Hil` the left unitor sends `c ⊗ x` to `c x`. -/
theorem leftUnitor_tmul_hilbertSpaceCat (X : Hil.{u}) (x : X)
    (c : (𝟙_ Hil.{u} : Hil.{u})) :
    DFunLike.coe (F := _ →L[ℂ] _) (λ_ X).hom (Hil.tmulL _ X c x) =
      (ULift.down c : ℂ) • x := by
  change completionLid X ((c ⊗ₜ[ℂ] x : ULift.{u} ℂ ⊗[ℂ] X) : Completion _) = _
  rw [completionLid, LinearIsometryEquiv.trans_apply, completionCongrEquiv]
  refine (congrArg completionEquivSelf (ContinuousLinearMap.completion_apply_coe _ _)).trans ?_
  simp only [completionEquivSelf, LinearIsometryEquiv.symm_apply_eq,
    LinearIsometryEquiv.coe_ofSurjective, Completion.coe_toComplₗᵢ]
  rfl

/-- In `Hil` the inverse right unitor sends `x` to `x ⊗ 1`. -/
theorem rightUnitor_inv_hilbertSpaceCat (X : Hil.{u}) (x : X) :
    DFunLike.coe (F := _ →L[ℂ] _) (ρ_ X).inv x =
      Hil.tmulL X _ x (ULift.up 1 : ULift.{u} ℂ) := by
  have h : DFunLike.coe (F := _ →L[ℂ] _) (ρ_ X).hom
      (Hil.tmulL X _ x (ULift.up 1 : ULift.{u} ℂ)) = x :=
    (rightUnitor_tmul_hilbertSpaceCat X x (ULift.up 1 : ULift.{u} ℂ)).trans (one_smul ℂ x)
  conv_lhs => rw [← h]
  change DFunLike.coe (F := _ →L[ℂ] _) ((ρ_ X).hom ≫ (ρ_ X).inv) _ = _
  rw [Iso.hom_inv_id]
  rfl

/-- In `Hil` the inverse left unitor sends `x` to `1 ⊗ x`. -/
theorem leftUnitor_inv_hilbertSpaceCat (X : Hil.{u}) (x : X) :
    DFunLike.coe (F := _ →L[ℂ] _) (λ_ X).inv x =
      Hil.tmulL _ X (ULift.up 1 : ULift.{u} ℂ) x := by
  have h : DFunLike.coe (F := _ →L[ℂ] _) (λ_ X).hom
      (Hil.tmulL _ X (ULift.up 1 : ULift.{u} ℂ) x) = x :=
    (leftUnitor_tmul_hilbertSpaceCat X x (ULift.up 1 : ULift.{u} ℂ)).trans (one_smul ℂ x)
  conv_lhs => rw [← h]
  change DFunLike.coe (F := _ →L[ℂ] _) ((λ_ X).hom ≫ (λ_ X).inv) _ = _
  rw [Iso.hom_inv_id]
  rfl

open scoped TensorProduct in
/-- In `Hil` the map `f ⊗ g` sends the pure tensor `x ⊗ y` to `f x ⊗ g y`. -/
theorem tensorHom_tmul_hilbertSpaceCat {X₁ Y₁ X₂ Y₂ : Hil.{u}} (f : X₁ ⟶ Y₁)
    (g : X₂ ⟶ Y₂) (x : X₁) (y : X₂) :
    DFunLike.coe (F := _ →L[ℂ] _) (f ⊗ₘ g) (Hil.tmulL X₁ X₂ x y) =
      Hil.tmulL Y₁ Y₂ (DFunLike.coe (F := _ →L[ℂ] _) f x)
        (DFunLike.coe (F := _ →L[ℂ] _) g y) :=
  (ContinuousLinearMap.completion_apply_coe (TensorProduct.mapL f g) (x ⊗ₜ y)).trans
    (congrArg _ (TensorProduct.mapL_tmul f g x y))

/-- The slide at `Hil` computed: for a scalar `h : ℂ → ℂ`, both `ρ (A ⊗ h) ρ⁻¹` and
`λ (h ⊗ A) λ⁻¹` are multiplication by the number `h(1)`. -/
theorem slide_eq_smul_hilbertSpaceCat (A : Hil.{u})
    (h : 𝟙_ Hil.{u} ⟶ 𝟙_ _) :
    ((ρ_ A).inv ≫ A ◁ h ≫ (ρ_ A).hom : A →L[ℂ] A) =
        (DFunLike.coe (F := _ →L[ℂ] _) h (ULift.up 1 : ULift.{u} ℂ)).down •
          ContinuousLinearMap.id ℂ A ∧
      ((λ_ A).inv ≫ h ▷ A ≫ (λ_ A).hom : A →L[ℂ] A) =
        (DFunLike.coe (F := _ →L[ℂ] _) h (ULift.up 1 : ULift.{u} ℂ)).down •
          ContinuousLinearMap.id ℂ A :=
  ⟨ContinuousLinearMap.ext fun a => by
    change DFunLike.coe (F := _ →L[ℂ] _) (ρ_ A).hom (DFunLike.coe (F := _ →L[ℂ] _) (A ◁ h)
      (DFunLike.coe (F := _ →L[ℂ] _) (ρ_ A).inv a)) = _
    rw [rightUnitor_inv_hilbertSpaceCat, ← id_tensorHom]
    exact (congrArg (DFunLike.coe (F := _ →L[ℂ] _) (ρ_ A).hom)
      (tensorHom_tmul_hilbertSpaceCat (𝟙 A) h a _)).trans (rightUnitor_tmul_hilbertSpaceCat A a _),
  ContinuousLinearMap.ext fun a => by
    change DFunLike.coe (F := _ →L[ℂ] _) (λ_ A).hom (DFunLike.coe (F := _ →L[ℂ] _) (h ▷ A)
      (DFunLike.coe (F := _ →L[ℂ] _) (λ_ A).inv a)) = _
    rw [leftUnitor_inv_hilbertSpaceCat, ← tensorHom_id]
    exact (congrArg (DFunLike.coe (F := _ →L[ℂ] _) (λ_ A).hom)
      (tensorHom_tmul_hilbertSpaceCat h (𝟙 A) _ a)).trans (leftUnitor_tmul_hilbertSpaceCat A a _)⟩

/-- The degenerate twist on record: on `Hil` (instance `hilbertSpaceCatBalanced`) the twist is
the identity at every object. -/
theorem twist_hilbertSpaceCat (X : Hil.{u}) :
    (BalancedCategory.twist X).hom = 𝟙 X := rfl

open SuperHilbert in
/-- `SHil`: ℤ/2-graded Hilbert spaces (Hilbert spaces with a unitary `ℤˣ`-action, i.e. a
self-adjoint unitary parity `P`), with the completed tensor product, unit `ℂ`, the swap braiding,
the Hermitian adjoint and the twist `θ_H = P_H`, form a dagger balanced monoidal category whose
twist is not an identity.

Definition realised: Selinger, A survey of graphical languages for monoidal categories, §7.2,
unnumbered definition, printed p. 50 (pdf p. 50), the definition of a dagger balanced monoidal
category. See also the same source, Remark 3.11, printed p. 17 (pdf p. 17), on the identity
twist of a symmetric category, and Example 7.4, printed p. 51 (pdf p. 51), on Hilbert spaces.
The model is not in the source. It is Hilb with a ℤ/2-grading and the ungraded swap (no Koszul
sign), that is, the unitary representations of ℤ/2, not super Hilbert spaces with the super
symmetry. None of the cited passages names a dagger balanced example with a non-identity twist.
Catalogue: qt-def-dagger-balanced-monoidal-category. -/
theorem isDaggerBalanced_superHilbert : IsDaggerBalanced SHil.{u} :=
  { dagger_tensorHom := SuperHilbert.dagger_tensorHom
    isUnitary_associator := SuperHilbert.isUnitary_associator
    isUnitary_leftUnitor := SuperHilbert.isUnitary_leftUnitor
    isUnitary_rightUnitor := SuperHilbert.isUnitary_rightUnitor
    isUnitary_braiding := SuperHilbert.isUnitary_braiding
    isUnitary_twist := SuperHilbert.isUnitary_twist }

open SuperHilbert in
/-- Identification: in `SHil` the twist of `H` is its parity `ρ_H(-1)`, and the dagger of `f` is
the Hermitian adjoint of the underlying bounded map. -/
theorem twist_dagger_superHilbert (X Y : SHil.{u}) (f : X ⟶ Y) :
    (BalancedCategory.twist X).hom.hom.app (SingleObj.star ℤˣ) =
        X.obj.map (X := SingleObj.star ℤˣ) (Y := SingleObj.star ℤˣ) (-1 : ℤˣ) ∧
      f†.hom.app (SingleObj.star ℤˣ) =
        ContinuousLinearMap.adjoint (f.hom.app (SingleObj.star ℤˣ)) :=
  ⟨rfl, rfl⟩

open SuperHilbert in
/-- Identification: in `SHil` the braiding of `X` and `Y` is the swap braiding of `Hil` on the
underlying Hilbert spaces. -/
theorem braiding_superHilbert (X Y : SHil.{u}) :
    (β_ X Y).hom.hom.app (SingleObj.star ℤˣ) =
      (β_ (X.obj.obj (SingleObj.star ℤˣ)) (Y.obj.obj (SingleObj.star ℤˣ))).hom :=
  rfl

/-- In a dagger balanced category the adjoint of the twist is its inverse: the field
`isUnitary_twist` rewritten. The source states no such equation; it appears only in its remark
on the graphical language for these categories, Selinger, A survey of graphical languages for
monoidal categories, §7.2, printed p. 51 (pdf p. 51). -/
theorem dagger_twist {C : Type u} [Category.{v} C] [DaggerCategory C] [MonoidalCategory C]
    [BraidedCategory C] [BalancedCategory C] [IsDaggerBalanced C] (X : C) :
    (BalancedCategory.twist X).hom† = (BalancedCategory.twist X).inv :=
  Iso.inv_ext' IsUnitary.hom_dagger_id

open SuperHilbert in
/-- The field `isUnitary_twist` at `SHil` in the form `θ† = θ⁻¹`, from
`isDaggerBalanced_superHilbert`; `hom` and `inv` of the parity twist are the same map, so also
`θ† = θ`; both hold at the trivial twist too. -/
theorem dagger_twist_superHilbert (X : SHil.{u}) :
    (BalancedCategory.twist X).hom† = (BalancedCategory.twist X).inv ∧
      (BalancedCategory.twist X).hom† = (BalancedCategory.twist X).hom :=
  haveI := isDaggerBalanced_superHilbert.{u}
  ⟨dagger_twist X, dagger_twist X⟩

open SuperHilbert in
/-- Separation from the degenerate term: the twist of `Hil` is the identity at every object
(`twist_hilbertSpaceCat`), but the twist of `SHil` at the odd line `ℂ⁻` (parity `-1`) is `-1`,
not the identity. -/
theorem exists_twist_ne_id_superHilbert :
    ∃ X : SHil.{u}, (BalancedCategory.twist X).hom ≠ 𝟙 X :=
  ⟨oddLine, twist_oddLine_ne_id⟩

open PhaseHilbert in
/-- `PHil`: the unitary representations of `ℤ/4` on Hilbert spaces, with the completed tensor
product, unit `ℂ`, the swap braiding, the Hermitian adjoint and the twist `θ_H = ρ_H(z)`, the
action of the generator, form a dagger balanced monoidal category. The twist is unitary because
the representation is, and on the line of weight `1` it is `i`, of order four.

This realises the definition of a dagger balanced monoidal category in Selinger, A survey of
graphical languages for monoidal categories, §7.2, unnumbered definition, printed p. 50
(pdf p. 50).
The model is not in the source. Its braiding is the ungraded swap, a symmetry, so the balance
equation reads `θ_{X ⊗ Y} = θ_X ⊗ θ_Y`.
Catalogue: qt-def-dagger-balanced-monoidal-category. -/
theorem isDaggerBalanced_phaseHilbert : IsDaggerBalanced PHil.{u} :=
  { dagger_tensorHom := PhaseHilbert.dagger_tensorHom
    isUnitary_associator := PhaseHilbert.isUnitary_associator
    isUnitary_leftUnitor := PhaseHilbert.isUnitary_leftUnitor
    isUnitary_rightUnitor := PhaseHilbert.isUnitary_rightUnitor
    isUnitary_braiding := PhaseHilbert.isUnitary_braiding
    isUnitary_twist := PhaseHilbert.isUnitary_twist }

open PhaseHilbert in
/-- Identification: in `PHil` the twist of `H` is the action `ρ_H(z)` of the generator, and the
dagger of `f` is the Hermitian adjoint of the underlying bounded map. -/
theorem twist_dagger_phaseHilbert (X Y : PHil.{u}) (f : X ⟶ Y) :
    (BalancedCategory.twist X).hom.hom.app (SingleObj.star Z4) =
        X.obj.map (X := SingleObj.star Z4) (Y := SingleObj.star Z4) gen ∧
      f†.hom.app (SingleObj.star Z4) =
        ContinuousLinearMap.adjoint (f.hom.app (SingleObj.star Z4)) :=
  ⟨rfl, rfl⟩

open PhaseHilbert in
/-- In `PHil` the adjoint of the twist is its inverse but not the twist itself: on the line of
weight `1`, `θ = i` and `θ† = -i = θ⁻¹`. Here unitary and self-adjoint part ways, which no
involutive twist (such as the parity of `SHil`) can show. -/
theorem dagger_twist_ne_twist_phaseHilbert :
    ∃ X : PHil.{u}, (BalancedCategory.twist X).hom† = (BalancedCategory.twist X).inv ∧
      (BalancedCategory.twist X).hom† ≠ (BalancedCategory.twist X).hom :=
  haveI := isDaggerBalanced_phaseHilbert.{u}
  ⟨line, dagger_twist line, dagger_twist_line_ne⟩

open GradedLine in
/-- Graded lines over the symmetric group `S₃` (objects `δ_g` for `g ∈ S₃`, morphisms
`δ_g ⟶ δ_g` the complex numbers, `δ_g ⊗ δ_h = δ_{gh}`, dagger the complex conjugate) form a
dagger spacial monoidal category that carries no braiding at all: `δ_g ⊗ δ_h` and `δ_h ⊗ δ_g`
are not isomorphic for two transpositions `g`, `h`. The scalars `δ_1 ⟶ δ_1` are all of `ℂ`, and
the slide holds because both sides are multiplication by the same number
(`GradedLine.val_slide`), not through a braiding.
The model is not in the source.
Catalogue: qt-def-dagger-spacial-monoidal-category. -/
theorem isDaggerSpacial_and_isEmpty_braided_gradedLine :
    IsDaggerSpacial (GLine (Equiv.Perm (Fin 3))) ∧
      IsEmpty (BraidedCategory (GLine (Equiv.Perm (Fin 3)))) :=
  ⟨{ dagger_tensorHom := GradedLine.dagger_tensorHom
     isUnitary_associator := GradedLine.isUnitary_associator
     isUnitary_leftUnitor := GradedLine.isUnitary_leftUnitor
     isUnitary_rightUnitor := GradedLine.isUnitary_rightUnitor
     slide := GradedLine.slide },
    isEmpty_braided _ _ swap_mul_swap_ne⟩

open SymLattice in
/-- Separation for `IsDaggerSymmetric`: the lattice category `ℤ²` (objects points of `ℤ²`,
endomorphisms only, valued in `ℤ`, tensor by addition, identity dagger) with the symmetry of
value `ω(X, Y) = X₁ Y₂ - X₂ Y₁` is symmetric monoidal and dagger monoidal, but not dagger
symmetric: `c_{(1,0),(0,1)} ≫ c_{(1,0),(0,1)}†` has value `2`, so the symmetry is not unitary.
Catalogue: qt-def-dagger-symmetric-monoidal-category. -/
theorem isDaggerMonoidal_and_not_isDaggerSymmetric_symLattice :
    IsDaggerMonoidal SymLattice.LObj ∧ ¬ IsDaggerSymmetric SymLattice.LObj :=
  ⟨{ dagger_tensorHom := SymLattice.dagger_tensorHom
     isUnitary_associator := SymLattice.isUnitary_associator
     isUnitary_leftUnitor := SymLattice.isUnitary_leftUnitor
     isUnitary_rightUnitor := SymLattice.isUnitary_rightUnitor },
    fun h => SymLattice.not_isUnitary_braiding (h.isUnitary_braiding _ _)⟩

/-- In a dagger monoidal category the adjoint of the left unitor is its inverse. -/
theorem dagger_leftUnitor_hom {C : Type u} [Category.{v} C] [DaggerCategory C] [MonoidalCategory C]
    [IsDaggerMonoidal C] (X : C) : (λ_ X).hom† = (λ_ X).inv := by
  rw [← cancel_epi (λ_ X).hom, IsUnitary.hom_dagger_id, Iso.hom_inv_id]

/-- In a dagger monoidal category the adjoint of the right unitor is its inverse. -/
theorem dagger_rightUnitor_hom {C : Type u} [Category.{v} C] [DaggerCategory C] [MonoidalCategory C]
    [IsDaggerMonoidal C] (X : C) : (ρ_ X).hom† = (ρ_ X).inv := by
  rw [← cancel_epi (ρ_ X).hom, IsUnitary.hom_dagger_id, Iso.hom_inv_id]

/-- In a dagger monoidal category the adjoint of the associator is its inverse. -/
theorem dagger_associator_hom {C : Type u} [Category.{v} C] [DaggerCategory C] [MonoidalCategory C]
    [IsDaggerMonoidal C] (X Y Z : C) : (α_ X Y Z).hom† = (α_ X Y Z).inv := by
  rw [← cancel_epi (α_ X Y Z).hom, IsUnitary.hom_dagger_id, Iso.hom_inv_id]

/-! ### The associator clause -/

/-- The objects of the associator model, integers. -/
@[ext] structure AObj where
  /-- The integer. -/
  n : ℤ

/-- A morphism `X ⟶ Y` of the associator model exists only for `X = Y` and is an
integer. -/
structure AHom (X Y : AObj) where
  /-- Source and target agree. -/
  eq : X = Y
  /-- The value. -/
  v : ℤ

/-- The category structure; composition adds values. -/
local instance aCategory : Category AObj where
  Hom := AHom
  id _ := AHom.mk rfl 0
  comp f g := AHom.mk (f.eq.trans g.eq) (f.v + g.v)
  id_comp f := by cases f; simp only [zero_add]
  comp_id f := by cases f; simp only [add_zero]
  assoc f g h := by cases f; cases g; cases h; simp only [add_assoc]

/-- The value of a morphism of the associator model. -/
abbrev aval {X Y : AObj} (f : X ⟶ Y) : ℤ := AHom.v f

theorem aHom_ext {X Y : AObj} {f g : X ⟶ Y} (h : aval f = aval g) : f = g := by
  obtain ⟨_, _⟩ := f; obtain ⟨_, _⟩ := g; cases h; rfl

theorem aObj_n_eq {X Y : AObj} (f : X ⟶ Y) : X.n = Y.n := by rw [AHom.eq f]

/-- The isomorphism `X ≅ Y` (for `X = Y`) of the associator model with value `m`. -/
def aIso {X Y : AObj} (h : X = Y) (m : ℤ) : X ≅ Y where
  hom := AHom.mk h m
  inv := AHom.mk h.symm (-m)
  hom_inv_id := aHom_ext (add_neg_cancel m)
  inv_hom_id := aHom_ext (neg_add_cancel m)

/-- Tensor adds objects and values; the associator `α_{x,y,z}` has value `x y z` and the
unitors have value `0`. -/
local instance aTensorStruct : MonoidalCategoryStruct AObj where
  tensorObj X Y := ⟨X.n + Y.n⟩
  whiskerLeft X _ _ f := AHom.mk (by rw [AHom.eq f]) (AHom.v f)
  whiskerRight f _ := AHom.mk (by rw [AHom.eq f]) (AHom.v f)
  tensorUnit := ⟨0⟩
  associator X Y Z := aIso (AObj.ext (add_assoc X.n Y.n Z.n)) (X.n * Y.n * Z.n)
  leftUnitor X := aIso (AObj.ext (zero_add X.n)) 0
  rightUnitor X := aIso (AObj.ext (add_zero X.n)) 0

/-- The monoidal structure of the associator model; the pentagon says that `x y z` is a
3-cocycle. -/
local instance aMonoidal : MonoidalCategory AObj where
  toMonoidalCategoryStruct := aTensorStruct
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := aHom_ext (add_zero 0)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := aHom_ext (by
    change (aval f₁ + aval f₂) + (aval g₁ + aval g₂) = (aval f₁ + aval g₁) + (aval f₂ + aval g₂)
    ring)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := aHom_ext (by
    change ((aval f₁ + aval f₂) + aval f₃) + Y₁.n * Y₂.n * Y₃.n =
      X₁.n * X₂.n * X₃.n + (aval f₁ + (aval f₂ + aval f₃))
    rw [aObj_n_eq f₁, aObj_n_eq f₂, aObj_n_eq f₃]
    ring)
  leftUnitor_naturality f := aHom_ext (by
    change aval f + 0 = 0 + aval f
    ring)
  rightUnitor_naturality f := aHom_ext (by
    change aval f + 0 = 0 + aval f
    ring)
  pentagon W X Y Z := aHom_ext (by
    change W.n * X.n * Y.n + (W.n * (X.n + Y.n) * Z.n + X.n * Y.n * Z.n) =
      (W.n + X.n) * Y.n * Z.n + W.n * X.n * (Y.n + Z.n)
    ring)
  triangle X Y := aHom_ext (by
    change X.n * 0 * Y.n + 0 = 0
    ring)

/-- The identity dagger of the associator model. -/
local instance aDagger : DaggerCategory AObj where
  dagger {_ _} f := AHom.mk (AHom.eq f).symm (AHom.v f)
  dagger_id _ := rfl
  dagger_comp f g := aHom_ext (add_comm (aval f) (aval g))
  dagger_dagger _ := rfl

/-- The associator clause is needed. Take the integers as objects, `ℤ` as scalars, the identity
dagger, unitors of value `0` and the associator `α_{x,y,z}` of value `x y z`, a 3-cocycle. The
dagger commutes with the tensor product and the unitors are unitary, but `α_{1,1,1}`, of value
`1`, is not unitary: `α ≫ α†` has value `2`. So this category is not dagger monoidal. -/
theorem not_isDaggerMonoidal_assocModel :
    (∀ {X₁ Y₁ X₂ Y₂ : AObj} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂), (f ⊗ₘ g)† = f† ⊗ₘ g†) ∧
      (∀ X : AObj, IsUnitary (λ_ X).hom) ∧ (∀ X : AObj, IsUnitary (ρ_ X).hom) ∧
      ¬ IsDaggerMonoidal AObj := by
  refine ⟨fun f g => rfl, fun X => ⟨aHom_ext (add_zero 0), aHom_ext (add_zero 0)⟩,
    fun X => ⟨aHom_ext (add_zero 0), aHom_ext (add_zero 0)⟩, fun h => ?_⟩
  have e := congrArg aval (h.isUnitary_associator (⟨1⟩ : AObj) ⟨1⟩ ⟨1⟩).hom_dagger_id
  have e' : (1 * 1 * 1 + 1 * 1 * 1 : ℤ) = 0 := e
  norm_num at e'

end CategoryTheory.DaggerMonoidalSanity
