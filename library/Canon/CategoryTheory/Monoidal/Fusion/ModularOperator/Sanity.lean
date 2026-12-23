import Canon.CategoryTheory.Monoidal.Fusion.ModularOperator
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace CategoryTheory.ModularOperatorSanity

open MonoidalCategory RibbonCategory TensorProduct

universe v u

/-- A line of degree `as`. -/
structure Ln (G : Type) where
  /-- The degree. -/
  as : G

variable {G : Type}

/-- The scalars allowed from `X` to `Y`, zero unless the degrees agree. -/
def homSub (X Y : Ln G) : Submodule ℂ ℂ where
  carrier := {z | X.as ≠ Y.as → z = 0}
  add_mem' {a b} ha hb := by
    change X.as ≠ Y.as → a = 0 at ha
    change X.as ≠ Y.as → b = 0 at hb
    change X.as ≠ Y.as → a + b = 0
    intro h; rw [ha h, hb h, add_zero]
  zero_mem' := by change X.as ≠ Y.as → (0 : ℂ) = 0; exact fun _ => rfl
  smul_mem' c z hz := by
    change X.as ≠ Y.as → z = 0 at hz
    change X.as ≠ Y.as → c • z = 0
    intro h; rw [hz h, smul_zero]

/-- Composition multiplies scalars. -/
def lcomp {X Y Z : Ln G} (f : homSub X Y) (g : homSub Y Z) : homSub X Z :=
  ⟨f.1 * g.1, show X.as ≠ Z.as → f.1 * g.1 = 0 from fun h => by
    by_cases hXY : X.as = Y.as
    · rw [(g.2 : Y.as ≠ Z.as → g.1 = 0) (fun e => h (hXY.trans e)), mul_zero]
    · rw [(f.2 : X.as ≠ Y.as → f.1 = 0) hXY, zero_mul]⟩

/-- Graded lines form a category. -/
instance category : Category (Ln G) where
  Hom X Y := homSub X Y
  id X := ⟨1, show X.as ≠ X.as → (1 : ℂ) = 0 from fun h => (h rfl).elim⟩
  comp := lcomp
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)

/-- The scalar of a morphism. -/
def v {X Y : Ln G} (f : X ⟶ Y) : ℂ := Subtype.val (f : homSub X Y)

theorem hom_ext {X Y : Ln G} {f g : X ⟶ Y} (h : v f = v g) : f = g := Subtype.ext h

theorem v_eq_zero {X Y : Ln G} (f : X ⟶ Y) (h : X.as ≠ Y.as) : v f = 0 :=
  ((f : homSub X Y).2 : X.as ≠ Y.as → v f = 0) h

/-- The morphism with scalar `z` between lines of equal degree. -/
def ofEq {X Y : Ln G} (h : X.as = Y.as) (z : ℂ) : X ⟶ Y :=
  ⟨z, show X.as ≠ Y.as → z = 0 from fun h' => (h' h).elim⟩

/-- The morphism with scalar `z`, given that `z = 0` across degrees. -/
def mk {X Y : Ln G} (z : ℂ) (hz : X.as ≠ Y.as → z = 0) : X ⟶ Y := ⟨z, hz⟩

@[simp] theorem v_ofEq {X Y : Ln G} (h : X.as = Y.as) (z : ℂ) : v (ofEq h z) = z := rfl
@[simp] theorem v_mk {X Y : Ln G} (z : ℂ) (hz : X.as ≠ Y.as → z = 0) : v (mk z hz) = z := rfl
@[simp] theorem v_id (X : Ln G) : v (𝟙 X) = 1 := rfl
@[simp] theorem v_comp {X Y Z : Ln G} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl

/-- A morphism is zero or between equal objects. -/
theorem deg_cases {X Y : Ln G} (f : X ⟶ Y) : X = Y ∨ v f = 0 := by
  by_cases h : X.as = Y.as
  · exact Or.inl (congrArg Ln.mk h)
  · exact Or.inr (v_eq_zero f h)

theorem as_eq_of_iso {X Y : Ln G} (e : X ≅ Y) : X.as = Y.as := by
  by_contra h
  have h1 : v e.hom * v e.inv = 1 := congrArg v e.hom_inv_id
  rw [v_eq_zero e.hom h, zero_mul] at h1
  exact zero_ne_one h1

/-- Graded lines are preadditive. -/
instance preadditive : Preadditive (Ln G) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSub X Y))
  add_comp _ _ _ f f' g := hom_ext (add_mul (v f) (v f') (v g))
  comp_add _ _ _ f g g' := hom_ext (mul_add (v f) (v g) (v g'))

/-- Graded lines are `ℂ`-linear. -/
instance linear : Linear ℂ (Ln G) where
  homModule X Y := inferInstanceAs (Module ℂ (homSub X Y))
  smul_comp _ _ _ c f g := hom_ext (mul_assoc c (v f) (v g))
  comp_smul _ _ _ f c g := hom_ext (mul_left_comm (v f) c (v g))

@[simp] theorem v_add {X Y : Ln G} (f g : X ⟶ Y) : v (f + g) = v f + v g := rfl
@[simp] theorem v_smul {X Y : Ln G} (c : ℂ) (f : X ⟶ Y) : v (c • f) = c * v f := rfl

/-- Hom spaces are free. -/
instance moduleFree (X Y : Ln G) : Module.Free ℂ (X ⟶ Y) :=
  inferInstanceAs (Module.Free ℂ (homSub X Y))

/-- Hom spaces are finite. -/
instance moduleFinite (X Y : Ln G) : Module.Finite ℂ (X ⟶ Y) :=
  inferInstanceAs (Module.Finite ℂ (homSub X Y))

theorem finrank_hom [DecidableEq G] (X Y : Ln G) :
    Module.finrank ℂ (X ⟶ Y) = if X.as = Y.as then 1 else 0 := by
  change Module.finrank ℂ (homSub X Y) = _
  split_ifs with h
  · rw [show homSub X Y = ⊤ from Submodule.eq_top_iff'.2 fun z =>
      (fun h' => (h' h).elim : X.as ≠ Y.as → z = 0), finrank_top, Module.finrank_self]
  · rw [show homSub X Y = ⊥ from (Submodule.eq_bot_iff _).2 fun z hz =>
      (hz : X.as ≠ Y.as → z = 0) h, finrank_bot]

/-- Every line is simple. -/
instance simple (X : Ln G) : Simple X where
  mono_isIso_iff_nonzero f _ := by
    constructor
    · intro _ h0
      have h1 : v f * v (inv f) = 1 := congrArg v (IsIso.hom_inv_id f)
      have h2 : v f = 0 := by rw [h0]; rfl
      rw [h2, zero_mul] at h1
      exact zero_ne_one h1
    · intro h0
      have hv : v f ≠ 0 := fun h => h0 (hom_ext h)
      have hd := not_not.1 (fun hd => hv (v_eq_zero f hd))
      exact ⟨⟨ofEq hd.symm (v f)⁻¹, hom_ext (mul_inv_cancel₀ hv), hom_ext (inv_mul_cancel₀ hv)⟩⟩

/-- Simple classes of graded lines are the degrees. -/
theorem out_as (g : G) :
    (_root_.Quotient.mk (isIsomorphicSetoid (Ln G)) (⟨g⟩ : Ln G)).out.as = g := by
  have h : Nonempty ((_root_.Quotient.mk (isIsomorphicSetoid (Ln G)) (⟨g⟩ : Ln G)).out ≅ ⟨g⟩) :=
    _root_.Quotient.mk_out (s := isIsomorphicSetoid (Ln G)) _
  exact as_eq_of_iso h.some

/-- Simple classes of graded lines are the degrees. -/
noncomputable def simpleClassEquiv : G ≃ SimpleClass (Ln G) where
  toFun g := ⟨_root_.Quotient.mk (isIsomorphicSetoid (Ln G)) ⟨g⟩, simple _⟩
  invFun i := i.1.out.as
  left_inv g := out_as g
  right_inv i := Subtype.ext (_root_.Quotient.out_eq (s := isIsomorphicSetoid (Ln G)) i.1)

variable [AddCommGroup G]

/-- The tensor product adds degrees and multiplies scalars. -/
instance monoidalStruct : MonoidalCategoryStruct (Ln G) where
  tensorObj X Y := ⟨X.as + Y.as⟩
  whiskerLeft X _ _ f := mk (v f) (fun h => v_eq_zero f (fun e => h (congrArg (X.as + ·) e)))
  whiskerRight f Y := mk (v f) (fun h => v_eq_zero f (fun e => h (congrArg (· + Y.as) e)))
  tensorHom f g := mk (v f * v g) (fun h => by
    rcases deg_cases f with rfl | hf
    · rw [v_eq_zero g (fun e => h (congrArg (_ + ·) e)), mul_zero]
    · rw [hf, zero_mul])
  tensorUnit := ⟨0⟩
  associator X Y Z := ⟨ofEq (add_assoc X.as Y.as Z.as) 1, ofEq (add_assoc X.as Y.as Z.as).symm 1,
    hom_ext (mul_one 1), hom_ext (mul_one 1)⟩
  leftUnitor X := ⟨ofEq (zero_add X.as) 1, ofEq (zero_add X.as).symm 1,
    hom_ext (mul_one 1), hom_ext (mul_one 1)⟩
  rightUnitor X := ⟨ofEq (add_zero X.as) 1, ofEq (add_zero X.as).symm 1,
    hom_ext (mul_one 1), hom_ext (mul_one 1)⟩

@[simp] theorem tensorObj_as (X Y : Ln G) : (X ⊗ Y).as = X.as + Y.as := rfl
@[simp] theorem v_whiskerLeft (X : Ln G) {Y Z : Ln G} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl
@[simp] theorem v_whiskerRight {X Y : Ln G} (f : X ⟶ Y) (Z : Ln G) : v (f ▷ Z) = v f := rfl
@[simp] theorem v_tensorHom {X₁ Y₁ X₂ Y₂ : Ln G} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl
@[simp] theorem v_associator_hom (X Y Z : Ln G) : v (α_ X Y Z).hom = 1 := rfl
@[simp] theorem v_associator_inv (X Y Z : Ln G) : v (α_ X Y Z).inv = 1 := rfl
@[simp] theorem v_leftUnitor_hom (X : Ln G) : v (λ_ X).hom = 1 := rfl
@[simp] theorem v_leftUnitor_inv (X : Ln G) : v (λ_ X).inv = 1 := rfl
@[simp] theorem v_rightUnitor_hom (X : Ln G) : v (ρ_ X).hom = 1 := rfl
@[simp] theorem v_rightUnitor_inv (X : Ln G) : v (ρ_ X).inv = 1 := rfl

/-- Graded lines form a monoidal category. -/
instance monoidal : MonoidalCategory (Ln G) where
  tensorHom_def _ _ := hom_ext (by simp)
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp [mul_left_comm, mul_assoc])
  whiskerLeft_id _ _ := hom_ext (by simp)
  id_whiskerRight _ _ := hom_ext (by simp)
  associator_naturality _ _ _ := hom_ext (by simp [mul_assoc])
  leftUnitor_naturality _ := hom_ext (by simp)
  rightUnitor_naturality _ := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

/-- Lines of opposite degrees are dual, unit and counit of scalar `1`. -/
@[instance_reducible] def pair (X Y : Ln G) (h : X.as + Y.as = 0) : ExactPairing X Y where
  coevaluation' := ofEq h.symm 1
  evaluation' := ofEq ((add_comm Y.as X.as).trans h) 1
  coevaluation_evaluation' := hom_ext (by simp)
  evaluation_coevaluation' := hom_ext (by simp)

/-- Right duals `⟨a⟩ᘁ = ⟨-a⟩`. -/
instance rightRigid : RightRigidCategory (Ln G) where
  rightDual X := { rightDual := ⟨-X.as⟩, exact := pair X ⟨-X.as⟩ (add_neg_cancel X.as) }

@[simp] theorem rightDual_as (X : Ln G) : (Xᘁ).as = -X.as := rfl
@[simp] theorem v_coev_right (X : Ln G) : v (η_ X Xᘁ) = 1 := rfl
@[simp] theorem v_ev_right (X : Ln G) : v (ε_ X Xᘁ) = 1 := rfl

/-- The unit is absolutely simple. -/
instance absolutelySimple : IsAbsolutelySimple ℂ (𝟙_ (Ln G)) where
  toSimple := simple _
  surjective_algebraMap f :=
    ⟨v f, hom_ext (by rw [Algebra.algebraMap_eq_smul_one]; exact mul_one (v f))⟩

theorem scalar_eq (f : 𝟙_ (Ln G) ⟶ 𝟙_ (Ln G)) : IsAbsolutelySimple.scalar ℂ f = v f := by
  have h := congrArg v (Classical.choose_spec
    (IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := 𝟙_ (Ln G)) f))
  rw [Algebra.algebraMap_eq_smul_one] at h
  exact (mul_one _).symm.trans h

/-- The braiding of scalar `b(a, c)` for a bicharacter `b`. -/
@[instance_reducible] noncomputable def braided (b : G → G → ℂ) (h0 : ∀ x y, b x y ≠ 0)
    (hl : ∀ x y z, b (x + y) z = b x z * b y z) (hr : ∀ x y z, b x (y + z) = b x y * b x z) :
    BraidedCategory (Ln G) where
  braiding X Y :=
    { hom := ofEq (add_comm X.as Y.as) (b X.as Y.as)
      inv := ofEq (add_comm Y.as X.as) (b X.as Y.as)⁻¹
      hom_inv_id := hom_ext (mul_inv_cancel₀ (h0 _ _))
      inv_hom_id := hom_ext (inv_mul_cancel₀ (h0 _ _)) }
  braiding_naturality_right X _ _ f := hom_ext (by
    rcases deg_cases f with h | h
    · subst h; simp [mul_comm]
    · simp [h])
  braiding_naturality_left f _ := hom_ext (by
    rcases deg_cases f with h | h
    · subst h; simp [mul_comm]
    · simp [h])
  hexagon_forward _ _ _ := hom_ext (by simp [hr])
  hexagon_reverse _ _ _ := hom_ext (by simp [hl, mul_comm])

theorem h2 : (2 : ℂ) ≠ 0 := two_ne_zero

/-- The braiding `2 ^ (a c)` on `ℤ`-graded lines (not symmetric). -/
noncomputable instance braidedZ : BraidedCategory (Ln ℤ) :=
  braided (fun x y => (2 : ℂ) ^ (x * y)) (fun _ _ => zpow_ne_zero _ h2)
    (fun x y z => by simp only [add_mul, zpow_add₀ h2])
    (fun x y z => by simp only [mul_add, zpow_add₀ h2])

@[simp] theorem v_braidingZ (X Y : Ln ℤ) : v (β_ X Y).hom = (2 : ℂ) ^ (X.as * Y.as) := rfl

/-- The trivial braiding on `Ln Unit`. -/
noncomputable instance braidedU : BraidedCategory (Ln Unit) :=
  braided (fun _ _ => 1) (fun _ _ => one_ne_zero) (fun _ _ _ => (mul_one 1).symm)
    (fun _ _ _ => (mul_one 1).symm)

@[simp] theorem v_braidingU (X Y : Ln Unit) : v (β_ X Y).hom = 1 := rfl

/-- `Vec = Ln Unit` with the trivial twist is a ribbon category. -/
noncomputable instance ribbonU : RibbonCategory (Ln Unit) where
  twist X := Iso.refl X
  twist_naturality f := by simp
  twist_tensor X Y := hom_ext (by simp)
  twist_rightDual X := by simp [rightAdjointMate_id]

@[simp] theorem v_twistU (X : Ln Unit) : v (BalancedCategory.twist X).hom = 1 := rfl

theorem eq_unit (X Y : Ln Unit) : X = Y := by cases X; cases Y; rfl

/-- `Vec` has one simple class. -/
noncomputable instance uniqueU : Unique (SimpleClass (Ln Unit)) :=
  (simpleClassEquiv (G := Unit)).symm.unique

/-- The class `[V] = 1 ⊗ [V]` in `K(Vec)`. -/
noncomputable abbrev clsU (V : Ln Unit) : FusionAlgebra (Ln Unit) :=
  (1 : ℂ) ⊗ₜ GrothendieckRing.cls V

theorem finsum_U {M : Type} [AddCommMonoid M] (f : SimpleClass (Ln Unit) → M) :
    ∑ᶠ i, f i = f default := by
  rw [finsum_eq_sum_of_fintype, Fintype.sum_unique]

theorem canonicalPivotal_U (X : Ln Unit) : v (canonicalPivotal X) = 1 := by
  simp only [canonicalPivotal, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_inv,
    v_leftUnitor_hom, v_associator_inv, v_coev_right, v_ev_right, v_braidingU, v_twistU, mul_one]

theorem qtrace_U {X : Ln Unit} (f : X ⟶ X) : qtrace f = v f := by
  rw [qtrace, scalar_eq]
  simp only [v_comp, v_whiskerRight, v_coev_right, v_ev_right, canonicalPivotal_U, one_mul,
    mul_one]

theorem sTilde_U (V W : Ln Unit) : qtrace ((β_ Vᘁ W).hom ≫ (β_ W Vᘁ).hom) = 1 := by
  rw [qtrace_U, v_comp, v_braidingU, v_braidingU, mul_one]

theorem twistScalar_U (X : Ln Unit) : twistScalar X = 1 := by
  have h := congrArg v (Classical.epsilon_spec
    (p := fun c : ℂ => (BalancedCategory.twist X).hom = c • 𝟙 X)
    ⟨1, hom_ext (by simp only [v_smul, v_id, v_twistU, mul_one])⟩)
  simp only [v_smul, v_id, v_twistU, mul_one] at h
  exact h.symm

open scoped Classical in
theorem sMatrix_U : sMatrix (Ln Unit) = 1 := by
  ext i j
  rw [Subsingleton.elim i j, Matrix.one_apply_eq, sMatrix, Matrix.of_apply, sTilde_U]

open scoped Classical in
theorem diagonal_twistScalar_U :
    (Matrix.diagonal fun i : SimpleClass (Ln Unit) => twistScalar i.1.out) = 1 := by
  ext i j
  rw [Subsingleton.elim i j, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, twistScalar_U]

theorem globalDim_U : globalDim (Ln Unit) = 1 := by
  rw [globalDim, finsum_U, qdim, scalar_eq]
  simp only [dim, v_comp, v_whiskerRight, v_coev_right, v_ev_right, canonicalPivotal_U, mul_one,
    one_pow]

/-- Test (KO (1.5)–(1.6)): in a symmetric rigid category the trivial twist `θ = id` (balancing
the symmetric identification `V ≅ V**`) is a ribbon structure. -/
theorem exists_ribbon_twist_eq_id (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [RightRigidCategory C] :
    ∃ R : RibbonCategory C, ∀ X : C, (R.twist X).hom = 𝟙 X :=
  ⟨{ twist := fun X => Iso.refl X
     twist_naturality := fun f => by simp
     twist_tensor := fun X Y => by simp
     twist_rightDual := fun X => by simp [rightAdjointMate_id] }, fun _ => rfl⟩

/-- Non-instance: for the non-symmetric braiding `2 ^ (a c)` on `ℤ`-graded lines the trivial twist
is not a ribbon structure (the balance equation would give `1 = 4` on `⟨1⟩ ⊗ ⟨1⟩`). -/
theorem not_exists_ribbon_twist_eq_id_int :
    ¬ ∃ R : RibbonCategory (Ln ℤ), ∀ X : Ln ℤ, (R.twist X).hom = 𝟙 X := by
  rintro ⟨R, h⟩
  have e := congrArg v (R.twist_tensor ⟨1⟩ ⟨1⟩)
  simp only [h, v_id, v_comp, v_braidingZ, v_tensorHom] at e
  norm_num at e

/-- The balancing `δ_X : X ≅ X**` of scalar `c` on `ℤ`-graded lines. -/
noncomputable def dbl (c : ℂ) (hc : c ≠ 0) (X : Ln ℤ) : X ≅ (Xᘁ)ᘁ :=
  ⟨ofEq (neg_neg X.as).symm c, ofEq (neg_neg X.as) c⁻¹, hom_ext (mul_inv_cancel₀ hc),
    hom_ext (inv_mul_cancel₀ hc)⟩

/-- For `δ_X` of scalar `c`, the left dimension is `c⁻¹` (the loop runs through `δ⁻¹`). -/
theorem leftDimOf_dbl (c : ℂ) (hc : c ≠ 0) (X : Ln ℤ) : v (leftDimOf (dbl c hc X)) = c⁻¹ := by
  simp only [leftDimOf, v_comp, v_whiskerLeft, v_coev_right, v_ev_right, one_mul, mul_one]
  rfl

/-- For `δ_X` of scalar `c`, the right dimension is `c` (the loop runs through `δ`). -/
theorem rightDimOf_dbl (c : ℂ) (hc : c ≠ 0) (X : Ln ℤ) : v (rightDimOf (dbl c hc X)) = c := by
  simp only [rightDimOf, v_comp, v_whiskerRight, v_coev_right, v_ev_right, one_mul, mul_one]
  rfl

/-- Non-instance: the balancing of scalar `2` is not spherical: left dimension `1/2`, right `2`. -/
theorem leftDimOf_ne_rightDimOf :
    leftDimOf (dbl 2 h2 ⟨1⟩) ≠ rightDimOf (dbl 2 h2 ⟨1⟩) := fun h => by
  have e := congrArg v h
  rw [leftDimOf_dbl, rightDimOf_dbl] at e
  norm_num at e

/-- Agreement: for `δ` the canonical pivotal structure of a ribbon category, the right dimension
is the quantum dimension `RibbonCategory.dim` (EGNO's `Tr(a_X)`). -/
theorem rightDimOf_eq_dim {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [RibbonCategory C] {X : C} (δ : X ≅ (Xᘁ)ᘁ)
    (h : δ.hom = canonicalPivotal X) : rightDimOf δ = RibbonCategory.dim X := by
  rw [rightDimOf, h, RibbonCategory.dim]

/-- Test (Schur): `⟨V, V⟩ = 1` for the simple line `V = ⟨0⟩`. -/
theorem multiplicityPairing_self : multiplicityPairing ℂ (⟨0⟩ : Ln ℤ) ⟨0⟩ = 1 := by
  rw [multiplicityPairing, finrank_hom, if_pos rfl]

/-- `⟨⟨0⟩, ⟨1⟩⟩ = 0`, the multiplicity of `⟨0⟩` in `⟨1⟩` (`dim End⟨0⟩` would be `1`). -/
theorem multiplicityPairing_ne : multiplicityPairing ℂ (⟨0⟩ : Ln ℤ) ⟨1⟩ = 0 := by
  rw [multiplicityPairing, finrank_hom, if_neg (by decide)]

/-- Degenerate: `⟨X, 0⟩ = 0`, no multiplicity in a zero object. -/
theorem multiplicityPairing_of_isZero (k : Type) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] (X : C) {Y : C} (hY : Limits.IsZero Y) :
    multiplicityPairing k X Y = 0 := by
  have : Subsingleton (X ⟶ Y) := ⟨hY.eq_of_tgt⟩
  exact Module.finrank_zero_of_subsingleton

/-- In `Vec`, `s[V] = D⁻¹ s̃_{V,𝟙} [𝟙] = D⁻¹ [V]` for every object `V` (normalised by `1/D`,
not `D`; `s̃₀₀ = 1` with the canonical pivotal structure). -/
theorem sOperator_U (D : ℂ) (V : Ln Unit) : sOperator (Ln Unit) D (clsU V) = D⁻¹ • clsU V := by
  have key : ∀ W : Ln Unit, D⁻¹ • ∑ᶠ j : SimpleClass (Ln Unit),
      qtrace ((β_ Wᘁ j.1.out).hom ≫ (β_ j.1.out Wᘁ).hom) • clsU j.1.out =
        D⁻¹ • clsU W := fun W => by
    rw [finsum_U, sTilde_U, one_smul, eq_unit (default : SimpleClass (Ln Unit)).1.out W]
  have h := Classical.epsilon_spec (p := fun s : Module.End ℂ (FusionAlgebra (Ln Unit)) =>
      ∀ W : Ln Unit, s (clsU W) = D⁻¹ • ∑ᶠ j : SimpleClass (Ln Unit),
        qtrace ((β_ Wᘁ j.1.out).hom ≫ (β_ j.1.out Wᘁ).hom) • clsU j.1.out)
    ⟨D⁻¹ • LinearMap.id, fun W => by rw [LinearMap.smul_apply, LinearMap.id_apply, key]⟩
  exact (h V).trans (key V)

/-- In `Vec`, `t[V] = ζ⁻¹ ⟨𝟙, V⟩ θ₀ [𝟙] = ζ⁻¹ [V]` for every object `V` (divided by `ζ`, not
multiplied). -/
theorem tOperator_U (ζ : ℂ) (V : Ln Unit) : tOperator (Ln Unit) ζ (clsU V) = ζ⁻¹ • clsU V := by
  have key : ∀ W : Ln Unit, ζ⁻¹ • ∑ᶠ j : SimpleClass (Ln Unit),
      ((multiplicityPairing ℂ j.1.out W : ℂ) * twistScalar j.1.out) • clsU j.1.out =
        ζ⁻¹ • clsU W := fun W => by
    rw [finsum_U, twistScalar_U, multiplicityPairing, finrank_hom, if_pos rfl,
      eq_unit (default : SimpleClass (Ln Unit)).1.out W]
    simp
  have h := Classical.epsilon_spec (p := fun t : Module.End ℂ (FusionAlgebra (Ln Unit)) =>
      ∀ W : Ln Unit, t (clsU W) = ζ⁻¹ • ∑ᶠ j : SimpleClass (Ln Unit),
        ((multiplicityPairing ℂ j.1.out W : ℂ) * twistScalar j.1.out) • clsU j.1.out)
    ⟨ζ⁻¹ • LinearMap.id, fun W => by rw [LinearMap.smul_apply, LinearMap.id_apply, key]⟩
  exact (h V).trans (key V)

/-- In `Vec`, `s[𝟙] = D⁻¹ s̃₀₀ [𝟙] = D⁻¹ [𝟙]` (normalised by `1/D`, not `D`). -/
theorem sOperator_unit (D : ℂ) :
    sOperator (Ln Unit) D (clsU (𝟙_ _)) = D⁻¹ • clsU (𝟙_ _) := sOperator_U D _

/-- In `Vec`, `t[𝟙] = ζ⁻¹ θ₀ [𝟙] = ζ⁻¹ [𝟙]` (divided by `ζ`, not multiplied). -/
theorem tOperator_unit (ζ : ℂ) :
    tOperator (Ln Unit) ζ (clsU (𝟙_ _)) = ζ⁻¹ • clsU (𝟙_ _) := tOperator_U ζ _

/-- Characterisation: in `Vec` with `D = ζ = -1`, `(st)³ = s²` on `[𝟙]`. -/
theorem st_cube_unit :
    let s := sOperator (Ln Unit) (-1)
    let t := tOperator (Ln Unit) (-1)
    s (t (s (t (s (t (clsU (𝟙_ _))))))) = s (s (clsU (𝟙_ _))) := by
  intro s t
  simp only [s, t, map_smul, sOperator_U, tOperator_U, smul_smul]
  norm_num

open scoped Classical

/-- `Vec` has `D = 1` (with `ζ = 1`). -/
theorem isModularNormalization_one : IsModularNormalization (Ln Unit) 1 1 := by
  refine ⟨by rw [globalDim_U]; norm_num, one_ne_zero, ?_, ?_⟩ <;>
    simp [sMatrix_U, diagonal_twistScalar_U]

/-- The simultaneous sign change `D = ζ = -1` is also admissible. -/
theorem isModularNormalization_neg_one : IsModularNormalization (Ln Unit) (-1) (-1) := by
  have e : ((-1 : ℂ)⁻¹ • (1 : Matrix (SimpleClass (Ln Unit)) (SimpleClass (Ln Unit)) ℂ)) = -1 := by
    rw [inv_neg, inv_one, neg_one_smul]
  refine ⟨by rw [globalDim_U]; norm_num, by norm_num, ?_, ?_⟩
  · rw [sMatrix_U, diagonal_twistScalar_U, e, neg_mul_neg, one_mul, one_pow, neg_one_sq]
  · rw [sMatrix_U, e, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_one_sq, one_pow]

/-- Non-instance: `D = i` (with `ζ = i`) satisfies `(st)³ = s²`, `s⁴ = 1` in `Vec` but not
`D² = dim C`, so it is not the rank. -/
theorem not_isModularNormalization_I :
    ¬ IsModularNormalization (Ln Unit) Complex.I Complex.I := fun h => by
  have e := h.sq_eq_globalDim
  rw [globalDim_U, Complex.I_sq] at e
  norm_num at e

noncomputable section

namespace ToricCode

/-- The anyon labels of the toric code: `ℤ/2 × ℤ/2`. -/
abbrev TC := ZMod 2 × ZMod 2

/-- The sign `(-1)^a` of `a ∈ ℤ/2`. -/
def sgn (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

theorem zmod_two_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

theorem sgn_zero : sgn 0 = 1 := if_pos rfl

theorem sgn_one : sgn 1 = -1 := if_neg (by decide)

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl
  · rw [add_zero, sgn_zero, mul_one]
  · rw [zero_add, sgn_zero, one_mul]
  · rw [add_zero, sgn_zero, mul_one]
  · rw [show (1 + 1 : ZMod 2) = 0 from rfl, sgn_zero, sgn_one]; norm_num

theorem sgn_ne_zero (a : ZMod 2) : sgn a ≠ 0 := by
  rcases zmod_two_cases a with rfl | rfl <;> simp [sgn_zero, sgn_one]

theorem sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  rcases zmod_two_cases a with rfl | rfl <;> simp [sgn_zero, sgn_one]

/-- The braiding bicharacter `b(x, y) = (-1)^{x₁ y₂}`. -/
def bc (x y : TC) : ℂ := sgn (x.1 * y.2)

/-- The twist `θ_x = (-1)^{x₁ x₂}`. -/
def q (x : TC) : ℂ := sgn (x.1 * x.2)

/-- The braiding of the toric code on `ℤ/2 × ℤ/2`-graded lines. -/
noncomputable instance braidedTC : BraidedCategory (Ln TC) :=
  braided bc (fun _ _ => sgn_ne_zero _)
    (fun x y z => by simp only [bc, Prod.fst_add, add_mul, sgn_add])
    (fun x y z => by simp only [bc, Prod.snd_add, mul_add, sgn_add])

@[simp] theorem v_braidingTC (X Y : Ln TC) : v (β_ X Y).hom = bc X.as Y.as := rfl

theorem q_add (x y : TC) : q (x + y) = bc x y * bc y x * (q x * q y) := by
  simp only [q, bc, Prod.fst_add, Prod.snd_add, add_mul, mul_add, sgn_add]
  ring

theorem q_neg (x : TC) : q (-x) = q x := by
  simp only [q, Prod.fst_neg, Prod.snd_neg, neg_mul_neg]

/-- The twist `θ_X` of scalar `q X`. -/
def twistTC (X : Ln TC) : X ≅ X :=
  ⟨ofEq rfl (q X.as), ofEq rfl (q X.as), hom_ext (sgn_mul_self _), hom_ext (sgn_mul_self _)⟩

@[simp] theorem v_twistTC_hom (X : Ln TC) : v (twistTC X).hom = q X.as := rfl

theorem v_rightAdjointMate {X Y : Ln TC} (f : X ⟶ Y) : v (rightAdjointMate f) = v f := by
  simp [rightAdjointMate]

/-- The toric code as a ribbon category. -/
noncomputable instance ribbonTC : RibbonCategory (Ln TC) where
  twist := twistTC
  twist_naturality f := hom_ext (by
    rcases deg_cases f with h | h
    · subst h; simp [mul_comm]
    · simp [h])
  twist_tensor X Y := hom_ext (by simp [q_add, mul_assoc])
  twist_rightDual X := hom_ext (by rw [v_rightAdjointMate]; simp [q_neg])

theorem neg_eq_self_TC (x : TC) : -x = x := Prod.ext (ZMod.neg_eq_self_mod_two _)
  (ZMod.neg_eq_self_mod_two _)

@[simp] theorem v_twist_TC (X : Ln TC) : v (BalancedCategory.twist X).hom = q X.as := rfl

theorem canonicalPivotal_TC (X : Ln TC) : v (canonicalPivotal X) = 1 := by
  simp only [canonicalPivotal, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_inv,
    v_leftUnitor_hom, v_associator_inv, v_coev_right, v_ev_right, v_braidingTC, v_twist_TC,
    mul_one, one_mul, rightDual_as, neg_eq_self_TC]
  exact sgn_mul_self _

theorem qtrace_TC {X : Ln TC} (f : X ⟶ X) : qtrace f = v f := by
  rw [qtrace, scalar_eq]
  simp only [v_comp, v_whiskerRight, v_coev_right, v_ev_right, canonicalPivotal_TC, one_mul,
    mul_one]

theorem qdim_TC (X : Ln TC) : qdim ℂ X = 1 := by
  rw [qdim, scalar_eq]
  simp only [dim, v_comp, v_whiskerRight, v_coev_right, v_ev_right, canonicalPivotal_TC, mul_one]

theorem twistScalar_TC (X : Ln TC) : twistScalar X = q X.as := by
  have h := congrArg v (Classical.epsilon_spec
    (p := fun c : ℂ => (BalancedCategory.twist X).hom = c • 𝟙 X)
    ⟨q X.as, hom_ext (by simp only [v_smul, v_id, v_twist_TC, mul_one])⟩)
  simp only [v_smul, v_id, v_twist_TC, mul_one] at h
  exact h.symm

/-- The four simple classes of the toric code. -/
noncomputable instance fintypeTC : Fintype (SimpleClass (Ln TC)) :=
  Fintype.ofEquiv TC simpleClassEquiv

/-- Equality of simple classes, classically. -/
noncomputable instance decEqTC : DecidableEq (SimpleClass (Ln TC)) := Classical.decEq _

/-- The labelling of the simple classes by `ℤ/2 × ℤ/2`. -/
noncomputable abbrev eTC : TC ≃ SimpleClass (Ln TC) := simpleClassEquiv

theorem eTC_symm_apply (i : SimpleClass (Ln TC)) : eTC.symm i = i.1.out.as := rfl

/-- The `S`-matrix of the toric code on labels: `S_{xy} = b(x, y) b(y, x)`. -/
def S0 : Matrix TC TC ℂ := Matrix.of fun x y => bc x y * bc y x

/-- The `T`-matrix of the toric code on labels: `T = diag(θ_x)`. -/
def T0 : Matrix TC TC ℂ := Matrix.diagonal q

theorem sMatrix_TC : sMatrix (Ln TC) = Matrix.reindexAlgEquiv ℂ ℂ eTC S0 := by
  ext i j
  rw [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, eTC_symm_apply,
    eTC_symm_apply, sMatrix, Matrix.of_apply, qtrace_TC, v_comp,
    v_braidingTC, v_braidingTC, rightDual_as, neg_eq_self_TC, S0, Matrix.of_apply]

theorem diagonal_twistScalar_TC :
    (Matrix.diagonal fun i : SimpleClass (Ln TC) => twistScalar i.1.out) =
      Matrix.reindexAlgEquiv ℂ ℂ eTC T0 := by
  ext i j
  rw [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, eTC_symm_apply,
    eTC_symm_apply, T0]
  by_cases h : i = j
  · subst h
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, twistScalar_TC]
  · rw [Matrix.diagonal_apply_ne _ h]
    exact (Matrix.diagonal_apply_ne _ fun e => h (eTC.symm.injective e)).symm

theorem globalDim_TC : globalDim (Ln TC) = 4 := by
  rw [globalDim, finsum_eq_sum_of_fintype]
  simp only [qdim_TC, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Fintype.card_congr eTC.symm]
  simp

theorem sum_zmod_two (f : ZMod 2 → ℂ) : ∑ a, f a = f 0 + f 1 := Fin.sum_univ_two f

theorem sum_TC (f : TC → ℂ) : ∑ x, f x = f (0, 0) + f (0, 1) + (f (1, 0) + f (1, 1)) := by
  rw [Fintype.sum_prod_type, sum_zmod_two, sum_zmod_two, sum_zmod_two]

/-- The normalised `S`-matrix `s = S / 2` on labels. -/
def A0 : Matrix TC TC ℂ := (2 : ℂ)⁻¹ • S0

theorem A0_mul_self : A0 * A0 = 1 := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  rcases zmod_two_cases x₁ with rfl | rfl <;> rcases zmod_two_cases x₂ with rfl | rfl <;>
    rcases zmod_two_cases y₁ with rfl | rfl <;> rcases zmod_two_cases y₂ with rfl | rfl <;>
    simp [Matrix.mul_apply, sum_TC, A0, S0, bc, sgn_zero, sgn_one] <;> norm_num

theorem A0_T0_cube : (A0 * T0) ^ 3 = 1 := by
  rw [pow_succ, pow_two]
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  rcases zmod_two_cases x₁ with rfl | rfl <;> rcases zmod_two_cases x₂ with rfl | rfl <;>
    rcases zmod_two_cases y₁ with rfl | rfl <;> rcases zmod_two_cases y₂ with rfl | rfl <;>
    simp [Matrix.mul_apply, sum_TC, A0, S0, T0, bc, q, sgn_zero, sgn_one] <;> norm_num

end ToricCode

end

open ToricCode in
/-- The toric code `D(ℤ/2)` (anyons `1, e, m, ε` on `ℤ/2 × ℤ/2`, braiding `(-1)^{x₁ y₂}`, twist
`(-1)^{x₁ x₂}`) has the normalisation `(D, ζ) = (2, 1)` of Kirillov–Ostrik (4.1): `D² = dim C = 4`,
and `s = S/2`, `t = T` satisfy `(st)³ = s² = 1`, `s⁴ = 1` (central charge `0`). Modelled on the
graded lines `Ln (ℤ/2 × ℤ/2)`, one per simple object (no direct sums). -/
theorem isModularNormalization_toricCode : IsModularNormalization (Ln ToricCode.TC) 2 1 := by
  have hA : (2 : ℂ)⁻¹ • sMatrix (Ln TC) = Matrix.reindexAlgEquiv ℂ ℂ eTC A0 := by
    rw [sMatrix_TC, A0, map_smul]
  have hT : (1 : ℂ)⁻¹ • (Matrix.diagonal fun i : SimpleClass (Ln TC) => twistScalar i.1.out) =
      Matrix.reindexAlgEquiv ℂ ℂ eTC T0 := by
    rw [diagonal_twistScalar_TC, inv_one, one_smul]
  refine ⟨by rw [globalDim_TC]; norm_num, one_ne_zero, ?_, ?_⟩
  · rw [hA, hT, ← map_mul, ← map_pow, ← map_pow, A0_T0_cube, pow_two, A0_mul_self]
  · rw [hA, ← map_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq A0, A0_mul_self, one_pow,
      map_one]

section Witness

omit [AddCommGroup G] in
theorem v_ne_zero_of_mono {X Y : Ln G} (f : X ⟶ Y) [Mono f] : v f ≠ 0 := fun h =>
  one_ne_zero (congrArg v ((cancel_mono f).1
    (hom_ext (by rw [v_comp, v_comp, h, mul_zero, mul_zero]) : 𝟙 X ≫ f = (0 : X ⟶ X) ≫ f)))

omit [AddCommGroup G] in
theorem v_ne_zero_of_epi {X Y : Ln G} (f : X ⟶ Y) [Epi f] : v f ≠ 0 := fun h =>
  one_ne_zero (congrArg v ((cancel_epi f).1
    (hom_ext (by rw [v_comp, v_comp, h, zero_mul, zero_mul]) : f ≫ 𝟙 Y = f ≫ (0 : Y ⟶ Y))))

omit [AddCommGroup G] in
/-- Graded lines have no short exact sequences (a composite of nonzero scalars is not `0`). -/
theorem not_shortExact (S : ShortComplex (Ln G)) : ¬ S.ShortExact := fun h => by
  have := h.mono_f
  have := h.epi_g
  have e : v (S.f ≫ S.g) = 0 := congrArg v S.zero
  rw [v_comp] at e
  exact mul_ne_zero (v_ne_zero_of_mono S.f) (v_ne_zero_of_epi S.g) e

/-- `K₀(Ln G) → ℤ[Skeleton (Ln G)]`, the identity lifted through the (vacuous) relations. -/
noncomputable def k0Lift : GrothendieckRing (Ln G) →+* MonoidAlgebra ℤ (Skeleton (Ln G)) :=
  RingQuot.lift ⟨RingHom.id _, fun _ _ ⟨S, hS, _⟩ => (not_shortExact S hS).elim⟩

/-- The degree of an isomorphism class of graded lines. -/
def skelDeg (s : Skeleton (Ln G)) : G :=
  _root_.Quotient.lift (s := isIsomorphicSetoid (Ln G)) (fun X : Ln G => X.as)
    (fun _ _ h => as_eq_of_iso h.some) s

/-- `ℤ` acts on `K(Ln G)` through `ℂ`. -/
instance isScalarTower_fusionAlgebra : IsScalarTower ℤ ℂ (FusionAlgebra (Ln G)) :=
  @AddCommGroup.intIsScalarTower ℂ (FusionAlgebra (Ln G)) _ _ Algebra.toModule

/-- The `ℂ`-linear endomorphism of `K(Ln G)` with `[X] ↦ w X.as`. -/
noncomputable def endOfDeg (w : G → FusionAlgebra (Ln G)) :
    Module.End ℂ (FusionAlgebra (Ln G)) :=
  LinearMap.liftBaseChange ℂ
    ((MonoidAlgebra.liftNC (Int.castAddHom _) (fun s => w (skelDeg s))).comp
      k0Lift.toAddMonoidHom).toIntLinearMap

theorem endOfDeg_cls (w : G → FusionAlgebra (Ln G)) (X : Ln G) :
    endOfDeg w ((1 : ℂ) ⊗ₜ GrothendieckRing.cls X) = w X.as := by
  change (1 : ℂ) • MonoidAlgebra.liftNC (Int.castAddHom _) (fun s => w (skelDeg s))
    (k0Lift (RingQuot.mkRingHom _ (MonoidAlgebra.of ℤ _ (toSkeleton X)))) = _
  rw [one_smul, k0Lift, RingQuot.lift_mkRingHom_apply, RingHom.id_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.liftNC_single, Int.coe_castAddHom]
  simp only [Int.cast_one, one_mul]
  rfl

end Witness

namespace ToricCode

theorem out_eTC (y : TC) : (eTC y).1.out = (⟨y⟩ : Ln TC) := congrArg Ln.mk (out_as y)

theorem finsum_TC {M : Type} [AddCommMonoid M] (f : SimpleClass (Ln TC) → M) :
    ∑ᶠ j, f j = ∑ y : TC, f (eTC y) := by
  rw [finsum_eq_sum_of_fintype]
  exact (Fintype.sum_equiv eTC _ _ fun _ => rfl).symm

theorem sum_zmod_two' {M : Type} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ a, f a = f 0 + f 1 :=
  Fin.sum_univ_two f

theorem sum_TC' {M : Type} [AddCommMonoid M] (f : TC → M) :
    ∑ x, f x = f (0, 0) + f (0, 1) + (f (1, 0) + f (1, 1)) := by
  rw [Fintype.sum_prod_type, sum_zmod_two', sum_zmod_two', sum_zmod_two']

/-- The class `[⟨x⟩] = 1 ⊗ [⟨x⟩]` in `K(Ln TC)`. -/
noncomputable abbrev clsTC (x : TC) : FusionAlgebra (Ln TC) :=
  (1 : ℂ) ⊗ₜ GrothendieckRing.cls (⟨x⟩ : Ln TC)

end ToricCode

open ToricCode in
/-- Test (KO (4.2), `θ ≠ 1`): in the toric code `t[ε] = ζ⁻¹ θ_ε [ε] = -ζ⁻¹ [ε]` for
`ε = ⟨(1, 1)⟩` (a `t` without the twist would give `ζ⁻¹ [ε]`). -/
theorem tOperator_toricCode (ζ : ℂ) :
    tOperator (Ln TC) ζ (clsTC (1, 1)) = -ζ⁻¹ • clsTC (1, 1) := by
  have key : ∀ W : Ln TC, ζ⁻¹ • ∑ᶠ j : SimpleClass (Ln TC),
      ((multiplicityPairing ℂ j.1.out W : ℂ) * twistScalar j.1.out) •
        ((1 : ℂ) ⊗ₜ GrothendieckRing.cls j.1.out : FusionAlgebra (Ln TC)) =
      ζ⁻¹ • ∑ y : TC, ((if y = W.as then 1 else 0) * q y) • clsTC y := fun W => by
    rw [finsum_TC]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [out_eTC, multiplicityPairing, finrank_hom, twistScalar_TC]
    split_ifs <;> simp <;> rfl
  have h := Classical.epsilon_spec (p := fun t : Module.End ℂ (FusionAlgebra (Ln TC)) =>
      ∀ W : Ln TC, t ((1 : ℂ) ⊗ₜ GrothendieckRing.cls W) = ζ⁻¹ • ∑ᶠ j : SimpleClass (Ln TC),
        ((multiplicityPairing ℂ j.1.out W : ℂ) * twistScalar j.1.out) •
          ((1 : ℂ) ⊗ₜ GrothendieckRing.cls j.1.out : FusionAlgebra (Ln TC)))
    ⟨endOfDeg fun x => ζ⁻¹ • ∑ᶠ j : SimpleClass (Ln TC),
        ((multiplicityPairing ℂ j.1.out (⟨x⟩ : Ln TC) : ℂ) * twistScalar j.1.out) •
          ((1 : ℂ) ⊗ₜ GrothendieckRing.cls j.1.out : FusionAlgebra (Ln TC)),
      fun W => endOfDeg_cls _ W⟩
  refine ((h ⟨(1, 1)⟩).trans (key ⟨(1, 1)⟩)).trans ?_
  rw [sum_TC']
  simp [q, sgn_zero, sgn_one]
  rw [smul_smul, mul_neg_one]

open ToricCode in
/-- Test (KO (4.2), `S` not scalar): in the toric code, for `e = ⟨(1, 0)⟩`,
`s[e] = D⁻¹ ∑_y s̃_{e,y} [y] = D⁻¹ ([⟨(0,0)⟩] - [⟨(0,1)⟩] + [⟨(1,0)⟩] - [⟨(1,1)⟩])`
(`s̃_{e,y} = (-1)^{y₂}`; with `s̃` replaced by `1` or by `d_e d_y` every sign would be `+`). -/
theorem sOperator_toricCode (D : ℂ) : sOperator (Ln TC) D (clsTC (1, 0)) =
    D⁻¹ • (clsTC (0, 0) - clsTC (0, 1) + clsTC (1, 0) - clsTC (1, 1)) := by
  have key : ∀ W : Ln TC, D⁻¹ • ∑ᶠ j : SimpleClass (Ln TC),
      qtrace ((β_ Wᘁ j.1.out).hom ≫ (β_ j.1.out Wᘁ).hom) •
        ((1 : ℂ) ⊗ₜ GrothendieckRing.cls j.1.out : FusionAlgebra (Ln TC)) =
      D⁻¹ • ∑ y : TC, (bc W.as y * bc y W.as) • clsTC y := fun W => by
    rw [finsum_TC]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [out_eTC, qtrace_TC, v_comp, v_braidingTC, v_braidingTC,
      rightDual_as, neg_eq_self_TC]
    rfl
  have h := Classical.epsilon_spec (p := fun s : Module.End ℂ (FusionAlgebra (Ln TC)) =>
      ∀ W : Ln TC, s ((1 : ℂ) ⊗ₜ GrothendieckRing.cls W) = D⁻¹ • ∑ᶠ j : SimpleClass (Ln TC),
        qtrace ((β_ Wᘁ j.1.out).hom ≫ (β_ j.1.out Wᘁ).hom) •
          ((1 : ℂ) ⊗ₜ GrothendieckRing.cls j.1.out : FusionAlgebra (Ln TC)))
    ⟨endOfDeg fun x => D⁻¹ • ∑ᶠ j : SimpleClass (Ln TC),
        qtrace ((β_ (⟨x⟩ : Ln TC)ᘁ j.1.out).hom ≫ (β_ j.1.out (⟨x⟩ : Ln TC)ᘁ).hom) •
          ((1 : ℂ) ⊗ₜ GrothendieckRing.cls j.1.out : FusionAlgebra (Ln TC)),
      fun W => endOfDeg_cls _ W⟩
  refine ((h ⟨(1, 0)⟩).trans (key ⟨(1, 0)⟩)).trans ?_
  rw [sum_TC']
  simp only [bc, sgn_zero, sgn_one, mul_zero, mul_one, one_smul]
  module

/-- Agreement (KO (1.6)): a family of isomorphisms `θ_V : V ≅ V` in a rigid braided category is the
twist of a `RibbonCategory` structure exactly when it is functorial and satisfies
`θ_{V⊗W} = R_{WV} R_{VW} (θ_V ⊗ θ_W)` (composition right to left), `θ_𝟙 = id` and
`θ_{V*} = (θ_V)*`. `θ_𝟙 = id` is derived from the other two axioms.
Catalogue: qt-def-ribbon-balanced-structure-on-a-braided-tensor-category. -/
theorem exists_ribbonCategory_iff {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θ : ∀ X : C, X ≅ X) :
    (∃ R : RibbonCategory C, ∀ X : C, R.twist X = θ X) ↔
      (∀ {X Y : C} (f : X ⟶ Y), f ≫ (θ Y).hom = (θ X).hom ≫ f) ∧
      (∀ V W : C, (θ (V ⊗ W)).hom = ((θ V).hom ⊗ₘ (θ W).hom) ≫ (β_ V W).hom ≫ (β_ W V).hom) ∧
      (θ (𝟙_ C)).hom = 𝟙 (𝟙_ C) ∧ ∀ V : C, (θ Vᘁ).hom = (θ V).homᘁ := by
  constructor
  · rintro ⟨R, hR⟩
    have nat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (θ Y).hom = (θ X).hom ≫ f := fun f => by
      simp only [← hR]
      exact R.twist_naturality f
    have bal : ∀ V W : C,
        (θ (V ⊗ W)).hom = ((θ V).hom ⊗ₘ (θ W).hom) ≫ (β_ V W).hom ≫ (β_ W V).hom := fun V W => by
      simp only [← hR]
      rw [R.twist_tensor, BraidedCategory.braiding_naturality_assoc,
        BraidedCategory.braiding_naturality]
    refine ⟨nat, bal, ?_, fun V => by simp only [← hR]; exact R.twist_rightDual V⟩
    have h1 := nat (λ_ (𝟙_ C)).hom
    rw [bal, braiding_tensorUnit_left, ← unitors_inv_equal] at h1
    simp only [Category.assoc, Iso.hom_inv_id_assoc] at h1
    rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
      rightUnitor_naturality_assoc] at h1
    have h2 := (cancel_epi (ρ_ (𝟙_ C)).hom).1 h1
    exact (cancel_epi (θ (𝟙_ C)).hom).1 (by rw [Category.comp_id]; exact h2.symm)
  · rintro ⟨nat, bal, -, dual⟩
    refine ⟨{ twist := θ
              twist_naturality := nat
              twist_tensor := fun V W => by
                rw [bal, BraidedCategory.braiding_naturality_assoc,
                  BraidedCategory.braiding_naturality]
              twist_rightDual := dual }, fun _ => rfl⟩

end CategoryTheory.ModularOperatorSanity
