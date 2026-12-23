import Canon.CategoryTheory.Monoidal.Ribbon.Coend
import Canon.Lemmas.Hopf.FDRepDualCoend
import Canon.Lemmas.TensorCat.DualCoend
import Canon.Lemmas.TensorCat.FDRepSkeleton
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

namespace CategoryTheory.RibbonCoendSanity

open MonoidalCategory RibbonCategory Limits Opposite

universe w v u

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
@[simp] theorem v_zero {X Y : Ln G} : v (0 : X ⟶ Y) = 0 := rfl

/-- The isomorphism with scalar `1` between lines of equal degree. -/
def isoOfEq {X Y : Ln G} (h : X.as = Y.as) : X ≅ Y :=
  ⟨ofEq h 1, ofEq h.symm 1, hom_ext (mul_one 1), hom_ext (mul_one 1)⟩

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
  associator X Y Z := isoOfEq (add_assoc X.as Y.as Z.as)
  leftUnitor X := isoOfEq (zero_add X.as)
  rightUnitor X := isoOfEq (add_zero X.as)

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

/-- Left duals `ᘁ⟨a⟩ = ⟨-a⟩`. -/
instance leftRigid : LeftRigidCategory (Ln G) where
  leftDual X := { leftDual := ⟨-X.as⟩, exact := pair ⟨-X.as⟩ X (neg_add_cancel X.as) }

@[simp] theorem rightDual_as (X : Ln G) : (Xᘁ).as = -X.as := rfl
@[simp] theorem leftDual_as (X : Ln G) : (ᘁX).as = -X.as := rfl
@[simp] theorem v_coev_right (X : Ln G) : v (η_ X Xᘁ) = 1 := rfl
@[simp] theorem v_ev_right (X : Ln G) : v (ε_ X Xᘁ) = 1 := rfl
@[simp] theorem v_coev_left (X : Ln G) : v (η_ (ᘁX) X) = 1 := rfl
@[simp] theorem v_ev_left (X : Ln G) : v (ε_ (ᘁX) X) = 1 := rfl

theorem v_rightAdjointMate {X Y : Ln G} (f : X ⟶ Y) : v (fᘁ) = v f := by
  simp only [rightAdjointMate, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_inv,
    v_leftUnitor_hom, v_associator_inv, v_coev_right, v_ev_right, one_mul, mul_one]

theorem v_leftAdjointMate {X Y : Ln G} (f : X ⟶ Y) : v (leftAdjointMate f) = v f := by
  simp only [leftAdjointMate, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_hom,
    v_leftUnitor_inv, v_associator_hom, v_coev_left, v_ev_left, one_mul, mul_one]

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

/-- The braiding `2 ^ (a c)` on `ℤ`-graded lines. -/
noncomputable instance braidedZ : BraidedCategory (Ln ℤ) :=
  braided (fun x y => (2 : ℂ) ^ (x * y)) (fun _ _ => zpow_ne_zero _ h2)
    (fun x y z => by simp only [add_mul, zpow_add₀ h2])
    (fun x y z => by simp only [mul_add, zpow_add₀ h2])

@[simp] theorem v_braidingZ (X Y : Ln ℤ) : v (β_ X Y).hom = (2 : ℂ) ^ (X.as * Y.as) := rfl

/-- The twist of scalar `t(a)`. -/
noncomputable def twZ (t : ℤ → ℂ) (h0 : ∀ x, t x ≠ 0) (X : Ln ℤ) : X ≅ X :=
  ⟨ofEq rfl (t X.as), ofEq rfl (t X.as)⁻¹, hom_ext (mul_inv_cancel₀ (h0 _)),
    hom_ext (inv_mul_cancel₀ (h0 _))⟩

/-- A twist `t` with `t(a + c) = b(a, c) b(c, a) t(a) t(c)` is a balancing. -/
@[instance_reducible] noncomputable def mkBalZ (t : ℤ → ℂ) (h0 : ∀ x, t x ≠ 0)
    (ht : ∀ x y, t (x + y) = 2 ^ (x * y) * (2 ^ (y * x) * (t x * t y))) :
    BalancedCategory (Ln ℤ) where
  twist := twZ t h0
  twist_naturality f := hom_ext (by
    rcases deg_cases f with h | h
    · subst h; exact mul_comm _ _
    · simp [h])
  twist_tensor X Y := hom_ext (by
    show t (X.as + Y.as) = 2 ^ (X.as * Y.as) * (2 ^ (Y.as * X.as) * (t X.as * t Y.as))
    exact ht _ _)

/-- The ribbon structure `θ_a = 2 ^ (a a)` on `ℤ`-graded lines. -/
noncomputable instance ribbonZ : RibbonCategory (Ln ℤ) :=
  { mkBalZ (fun x => (2 : ℂ) ^ (x * x)) (fun _ => zpow_ne_zero _ h2) (fun x y => by
      simp only [← zpow_add₀ h2]; congr 1; ring) with
    twist_rightDual := fun X => hom_ext (by
      rw [v_rightAdjointMate]
      show (2 : ℂ) ^ (-X.as * -X.as) = 2 ^ (X.as * X.as)
      rw [neg_mul_neg]) }

@[simp] theorem v_twistZ (X : Ln ℤ) :
    v (BalancedCategory.twist X).hom = (2 : ℂ) ^ (X.as * X.as) := rfl

@[simp] theorem v_braidingZ_inv (X Y : Ln ℤ) :
    v (β_ X Y).inv = ((2 : ℂ) ^ (X.as * Y.as))⁻¹ := rfl

@[simp] theorem v_twistZ_inv (X : Ln ℤ) :
    v (BalancedCategory.twist X).inv = ((2 : ℂ) ^ (X.as * X.as))⁻¹ := rfl

theorem v_tensor_ev (L M : Ln ℤ) : v (ε_ ((ᘁM) ⊗ (ᘁL)) (L ⊗ M)) = 1 := by
  show v (𝟙 _ ⊗≫ L ◁ (ε_ (ᘁM) M ▷ (ᘁL)) ⊗≫ ε_ (ᘁL) L) = 1
  simp [monoidalComp]

theorem v_leftDualTensorIso_inv (L M : Ln ℤ) : v (leftDualTensorIso L M).inv = 1 := by
  have key := congrArg v (@leftAdjointMate_comp_evaluation (Ln ℤ) _ _ (L ⊗ M) (L ⊗ M)
    (LeftRigidCategory.leftDual (L ⊗ M)) ⟨(ᘁM) ⊗ (ᘁL)⟩ (𝟙 _))
  rw [v_comp, v_comp, v_whiskerLeft, v_whiskerRight, v_id, one_mul] at key
  have e1 : v (ε_ (ᘁ(L ⊗ M)) (L ⊗ M)) = 1 := rfl
  rw [e1, mul_one] at key
  exact key.trans (v_tensor_ev L M)

/-- A scalar endomorphism of the unit `𝟙`. -/
def e (z : ℂ) : 𝟙_ (Ln ℤ) ⟶ 𝟙_ (Ln ℤ) := ofEq rfl z

/-- A scalar endomorphism of the unit, read as a morphism from the unit to `F = 𝟙`. -/
def u1 (z : ℂ) : 𝟙_ (Ln ℤ) ⟶ 𝟙_ (Ln ℤ) := ofEq rfl z

@[simp] theorem v_u1 (z : ℂ) : v (u1 z) = z := rfl

@[simp] theorem v_e (z : ℂ) : v (e z) = z := rfl
theorem two_zpow_ne_zero (n : ℤ) : (2 : ℂ) ^ n ≠ 0 := zpow_ne_zero n h2

/-- Non-instance: no ribbon category is in the standing setting over `ℝ`
(`-1` has no square root). -/
theorem not_standingSetting_real {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] [RibbonCategory C] [Abelian C] [Linear ℝ C]
    [MonoidalPreadditive C] [MonoidalLinear ℝ C] : ¬ StandingSetting ℝ C := by
  intro h
  obtain ⟨r, hr⟩ := h.isSquare (-1)
  nlinarith [mul_self_nonneg r]

/-- Degenerate: in the standing setting the unit is not a zero object (`End 𝟙 = k ≠ 0`). -/
theorem standingSetting_not_isZero_unit {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [RibbonCategory C] [Abelian C]
    [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [h : StandingSetting k C] :
    ¬ IsZero (𝟙_ C) := fun hz =>
  one_ne_zero (h.bijective_smul_id.1 (a₁ := (1 : k)) (a₂ := 0) (hz.eq_of_src _ _))

/-- On `Ln ℤ` the curl `leftDrinfeld ⟨a⟩` is the scalar `2 ^ (-a²)`, the inverse twist. -/
theorem v_leftDrinfeld (X : Ln ℤ) : v (leftDrinfeld X) = ((2 : ℂ) ^ (X.as * X.as))⁻¹ := by
  simp [leftDrinfeld, zpow_neg]

/-- With `F = f = 𝟙`, `γ_F = 1`, `π = 1`, the integral `μ = 1` lifts to `α = 1`. -/
theorem isFixedIntegralLift_one : IsFixedIntegralLift (e 1) (e 1) (u1 1) (u1 1) :=
  ⟨hom_ext (by simp), hom_ext (by simp)⟩

/-- Non-instance: for `γ_F = -1` no lift of `μ = 1` is `γ_F`-fixed. -/
theorem not_isFixedIntegralLift (α : 𝟙_ (Ln ℤ) ⟶ 𝟙_ (Ln ℤ)) :
    ¬ IsFixedIntegralLift (e (-1)) (e 1) (u1 1) α := by
  rintro ⟨h1, h2⟩
  have a1 := congrArg v h1
  have a2 := congrArg v h2
  simp at a1 a2
  rw [a2] at a1
  norm_num at a1

end CategoryTheory.RibbonCoendSanity

namespace HopfAlgebra.FDRep.CoendSanity

universe v u

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]

/-- Characterisation: `X∨` is the dual on which `γ(h)` acts by the transpose of `h`,
`(γ(h).ξ)(x) = ξ(h.x)`. -/
theorem dualInv_ρ_antipode (X : FDRep k H) (hS : Function.Bijective (antipode k : H →ₗ[k] H))
    (a : H) : (X.dualInv hS).ρ (antipode k a) = (X.ρ a).dualMap := by
  show (X.ρ ((antipodeEquiv hS).symm (antipode k a))).dualMap = _
  rw [show (antipodeEquiv hS).symm (antipode k a) = a from (antipodeEquiv hS).symm_apply_apply a]

/-- Agreement: for an involutive antipode (e.g. a group algebra) `X∨ = ∨X`. -/
theorem dualInv_eq_dual (X : FDRep k H) (hS : Function.Bijective (antipode k : H →ₗ[k] H))
    (hinv : ∀ a : H, antipode k (antipode k a) = a) (a : H) :
    (X.dualInv hS).ρ a = X.dual.ρ a := by
  show (X.ρ ((antipodeEquiv hS).symm a)).dualMap = (X.ρ (antipode k a)).dualMap
  rw [show (antipodeEquiv hS).symm a = antipode k a from
    (antipodeEquiv hS).symm_apply_eq.2 (hinv a).symm]

end HopfAlgebra.FDRep.CoendSanity

namespace CategoryTheory.RibbonCoendSanity

universe v u

open MonoidalCategory Limits

namespace VectPrep

/-- `Vect_ℂ`, finite-dimensional complex vector spaces. -/
abbrev V := FGModuleCat.{0} ℂ

/-- Left duals from the right duals and the braiding. -/
@[instance_reducible] noncomputable def rigidV : RigidCategory V :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

attribute [local instance] rigidV

/-- The trivial twist `θ = 𝟙` (`Vect_ℂ` is symmetric). -/
@[instance_reducible] noncomputable def ribbonV : RibbonCategory V where
  twist X := Iso.refl X
  twist_naturality f := by simp
  twist_tensor X Y := by simp
  twist_rightDual X := by simp

/-- The image of a subobject, as a subspace. -/
noncomputable def rangeSub {X : V} (S : Subobject X) : Submodule ℂ X :=
  LinearMap.range S.arrow.hom.hom

/-- Subobjects are ordered as their images. -/
theorem rangeSub_le_iff {X : V} (S T : Subobject X) : rangeSub S ≤ rangeSub T ↔ S ≤ T := by
  constructor
  · intro h
    have hT : Function.Injective T.arrow.hom.hom :=
      (ModuleCat.mono_iff_injective ((forget₂ V (ModuleCat ℂ)).map T.arrow)).1 inferInstance
    let g : (S : V) ⟶ (T : V) := ⟨ModuleCat.ofHom
      ((LinearEquiv.ofInjective T.arrow.hom.hom hT).symm.toLinearMap ∘ₗ
        S.arrow.hom.hom.codRestrict (rangeSub T) (fun s => h ⟨s, rfl⟩))⟩
    refine Subobject.le_of_comm g ?_
    ext s
    change T.arrow.hom.hom ((LinearEquiv.ofInjective T.arrow.hom.hom hT).symm _) = _
    rw [LinearEquiv.ofInjective_symm_apply]
    rfl
  · intro h
    rintro _ ⟨s, rfl⟩
    rw [← Subobject.ofLE_arrow h]
    exact ⟨(Subobject.ofLE S T h).hom.hom s, rfl⟩

/-- `(c • 𝟙) x = c x` on `𝟙 = ℂ`. -/
theorem smul_id_apply (c : ℂ) (x : ℂ) : (c • 𝟙 (𝟙_ V)).hom.hom x = c * x := by
  rw [show (c • 𝟙 (𝟙_ V)).hom = c • 𝟙 _ from rfl]
  simp

end VectPrep

attribute [local instance] VectPrep.rigidV VectPrep.ribbonV

/-- `Vect_ℂ = FGModuleCat ℂ` (symmetric braiding, left duals from the braiding, trivial twist) is
in the standing setting of Lyubashenko §1.2: a noetherian abelian ribbon category, `ℂ`-linear with
`End(𝟙) = ℂ` (every element a square), finite-dimensional Hom spaces, essentially small. It is the
category of representations of the trivial Hopf algebra; its unit `ℂ` is not a zero object
(`vect_prepWitness_not_isZero_unit`).
Catalogue: qt-def-the-standing-setting-noetherian-abelian-ribbon-category-with. -/
theorem vect_prepWitness : RibbonCategory.StandingSetting ℂ VectPrep.V where
  bijective_smul_id := by
    constructor
    · intro c d h
      have := congrArg (fun g : 𝟙_ VectPrep.V ⟶ 𝟙_ VectPrep.V => g.hom.hom (1 : ℂ)) h
      erw [VectPrep.smul_id_apply, VectPrep.smul_id_apply] at this
      simpa using this
    · intro f
      refine ⟨f.hom.hom (1 : ℂ), ?_⟩
      ext
      erw [VectPrep.smul_id_apply, mul_one]
  isSquare a := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq a two_pos
    exact ⟨z, by rw [← hz, sq]⟩
  finiteDimensional_hom X Y := inferInstance
  isNoetherianObject X := ObjectProperty.is_of_prop _
    (OrderEmbedding.ofMapLEIff (VectPrep.rangeSub (X := X))
      VectPrep.rangeSub_le_iff).strictMono.wellFoundedGT
  small_skeleton := ((essentiallySmall_iff VectPrep.V).1 inferInstance).1

/-- Non-degeneracy of `vect_prepWitness`: through the standing setting, the unit of `Vect_ℂ` is not
a zero object, so the inhabitant is not the trivial category.
Catalogue: qt-def-the-standing-setting-noetherian-abelian-ribbon-category-with. -/
theorem vect_prepWitness_not_isZero_unit : ¬ IsZero (𝟙_ VectPrep.V) :=
  standingSetting_not_isZero_unit (h := vect_prepWitness)

/-- Agreement: the source's tangle notation is Mathlib's `BraidedCategory.braiding` (positive
crossing `c`, negative crossing `c⁻¹`), `ExactPairing.evaluation` (cap `ev : X ⊗ X∨ → 𝟙`) and
`ExactPairing.coevaluation` (cup `coev : 𝟙 → X∨ ⊗ X`) for the left dual `X∨ = ᘁX`. The two
crossings cancel (Reidemeister II), cap and cup satisfy both zigzag identities, and the module's
diagrams read through them: the curl `coev`, crossing, `ev` is `leftDrinfeld`.
Catalogue: qt-not-tangle-graphical-calculus-for-ribbon-categories. -/
theorem braiding_agreement {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [LeftRigidCategory C] (X Y : C) :
    (BraidedCategory.braiding X Y).hom ≫ (BraidedCategory.braiding X Y).inv = 𝟙 (X ⊗ Y) ∧
    (BraidedCategory.braiding X Y).inv ≫ (BraidedCategory.braiding X Y).hom = 𝟙 (Y ⊗ X) ∧
    X ◁ (ExactPairing.coevaluation (ᘁX) X : 𝟙_ C ⟶ (ᘁX) ⊗ X) ≫ (α_ X (ᘁX) X).inv ≫
      (ExactPairing.evaluation (ᘁX) X : X ⊗ (ᘁX) ⟶ 𝟙_ C) ▷ X = (ρ_ X).hom ≫ (λ_ X).inv ∧
    ExactPairing.coevaluation (ᘁX) X ▷ (ᘁX) ≫ (α_ (ᘁX) X (ᘁX)).hom ≫
      (ᘁX) ◁ ExactPairing.evaluation (ᘁX) X = (λ_ (ᘁX)).hom ≫ (ρ_ (ᘁX)).inv ∧
    RibbonCategory.leftDrinfeld X = (λ_ X).inv ≫ ExactPairing.coevaluation (ᘁ(ᘁX)) (ᘁX) ▷ X ≫
      (α_ _ _ _).hom ≫ (ᘁ(ᘁX)) ◁ (BraidedCategory.braiding (ᘁX) X).hom ≫
      (ᘁ(ᘁX)) ◁ ExactPairing.evaluation (ᘁX) X ≫ (ρ_ _).hom :=
  ⟨Iso.hom_inv_id _, Iso.inv_hom_id _, ExactPairing.coevaluation_evaluation _ _,
    ExactPairing.evaluation_coevaluation _ _, rfl⟩

end CategoryTheory.RibbonCoendSanity

namespace CategoryTheory.RibbonCoendSanity

open MonoidalCategory Limits

namespace TiedPrep

/-- The cowedge `(𝟙, ev_X : X ⊗ ᘁX → 𝟙)` of a left rigid category. -/
abbrev evCowedge (C : Type*) [Category C] [MonoidalCategory C] [LeftRigidCategory C] :
    Cowedge (leftDualBifunctor C) :=
  Cowedge.mk (𝟙_ C) (fun X => ε_ (ᘁX) X) (fun _ _ f => leftAdjointMate_comp_evaluation f)

end TiedPrep

namespace TiedVect

/-- `Vect_ℂ`, finite-dimensional complex vector spaces. -/
abbrev V := FGModuleCat.{0} ℂ

/-- Left duals from the right duals and the braiding. -/
@[instance_reducible] noncomputable def rigidV : RigidCategory V :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

attribute [local instance] rigidV

/-- The points `f : 𝟙 ⟶ X` separate maps out of `X ⊗ ᘁX`. -/
theorem hom_ext_point {X Z : V} {u v : X ⊗ (ᘁX) ⟶ Z}
    (h : ∀ f : 𝟙_ V ⟶ X, f ▷ (ᘁX) ≫ u = f ▷ (ᘁX) ≫ v) : u = v := by
  ext t
  induction t using TensorProduct.induction_on with
  | zero => simp only [FGModuleCat.obj_carrier, ObjectProperty.tensorObj_obj, map_zero]
  | add a b ha hb => simp only [FGModuleCat.obj_carrier, ObjectProperty.tensorObj_obj, map_add, ha,
      hb]
  | tmul x φ =>
    have := congrArg (fun g => g.hom.hom ((1 : ℂ) ⊗ₜ φ))
      (h ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ X x)⟩)
    simp only [FGModuleCat.obj_carrier, ObjectProperty.tensorObj_obj, ObjectProperty.tensorUnit_obj,
        ObjectProperty.whiskerRight_def, ObjectProperty.FullSubcategory.comp_hom,
        ObjectProperty.homMk_hom, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
        ModuleCat.MonoidalCategory.whiskerRight_apply, ConcreteCategory.hom_ofHom] at this
    erw [LinearMap.toSpanSingleton_apply, one_smul] at this
    exact this

/-- The dual `ᘁ𝟙` of the rigid structure (not Mathlib's `𝟙 ⊣ 𝟙`). -/
@[instance_reducible] noncomputable def dualUnit : HasLeftDual (𝟙_ V) :=
  LeftRigidCategory.leftDual (𝟙_ V)

attribute [local instance] dualUnit

/-- `1 ↦ 1 ⊗ id`, the inverse of the evaluation of `𝟙`. -/
noncomputable def unitCoev : 𝟙_ V ⟶ 𝟙_ V ⊗ (ᘁ(𝟙_ V)) :=
  ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ ((𝟙_ V ⊗ (ᘁ(𝟙_ V))).obj)
    ((1 : ℂ) ⊗ₜ (by exact (LinearMap.id : Module.Dual ℂ ℂ) : (ᘁ(𝟙_ V)).obj)))⟩

/-- `ev_𝟙` is split by `unitCoev`. -/
theorem unitCoev_ev : unitCoev ≫ ε_ (ᘁ(𝟙_ V)) (𝟙_ V) = 𝟙 _ := by
  ext
  exact (one_mul _ : (1 : ℂ) * 1 = 1)

/-- `unitCoev` is inverse to `ev_𝟙`. -/
theorem ev_unitCoev : ε_ (ᘁ(𝟙_ V)) (𝟙_ V) ≫ unitCoev = 𝟙 _ := by
  ext t
  induction t using TensorProduct.induction_on with
  | zero => simp only [ObjectProperty.tensorObj_obj, ObjectProperty.tensorUnit_obj,
      ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp, map_zero,
      ObjectProperty.FullSubcategory.id_hom, ModuleCat.hom_id]
  | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]
  | tmul x φ =>
    have key (x : ℂ) (ψ : Module.Dual ℂ ℂ) :
        ψ x • ((1 : ℂ) ⊗ₜ[ℂ] (LinearMap.id : Module.Dual ℂ ℂ)) = x ⊗ₜ ψ := by
      have hψ : ψ = ψ 1 • LinearMap.id := by ext; simp only [LinearMap.smul_apply, LinearMap.id_coe,
          id_eq, smul_eq_mul, mul_one]
      have hx : ψ x = ψ 1 * x := by rw [hψ]; simp only [LinearMap.smul_apply, LinearMap.id_coe,
          id_eq, smul_eq_mul, Dual.apply_one_mul_eq, mul_one]
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, hx]
      conv_rhs => rw [hψ]
      rw [TensorProduct.tmul_smul, ← smul_eq_mul, TensorProduct.smul_tmul']
    exact key x φ

/-- The leg of `evCowedge V` at `𝟙` is an isomorphism. -/
theorem isIso_leg_unit : IsIso ((TiedPrep.evCowedge V).π (𝟙_ V)) :=
  ⟨⟨unitCoev, ev_unitCoev, unitCoev_ev⟩⟩

/-- `𝟙` with the evaluations `ev_X : X ⊗ ᘁX → 𝟙` is the coend of `Vect_ℂ`. -/
noncomputable def isColimit_evCowedge : IsColimit (TiedPrep.evCowedge V) :=
  haveI := isIso_leg_unit
  Multicofork.IsColimit.mk _ (fun E => inv ((TiedPrep.evCowedge V).π (𝟙_ V)) ≫ E.π (𝟙_ V))
    (fun E (X : V) => hom_ext_point fun f => by
      have hc : f ▷ (ᘁX) ≫ (TiedPrep.evCowedge V).π X =
          _ ◁ (ᘁf) ≫ (TiedPrep.evCowedge V).π (𝟙_ V) :=
        (Cowedge.condition (TiedPrep.evCowedge V) f).symm
      have hE : f ▷ (ᘁX) ≫ E.π X = _ ◁ (ᘁf) ≫ E.π (𝟙_ V) := (Cowedge.condition E f).symm
      calc _ = (f ▷ (ᘁX) ≫ (TiedPrep.evCowedge V).π X) ≫
            inv ((TiedPrep.evCowedge V).π (𝟙_ V)) ≫ E.π (𝟙_ V) :=
            (Category.assoc _ _ _).symm
        _ = ((_ ◁ (ᘁf)) ≫ (TiedPrep.evCowedge V).π (𝟙_ V)) ≫
            inv ((TiedPrep.evCowedge V).π (𝟙_ V)) ≫ E.π (𝟙_ V) := by rw [hc]
        _ = (_ ◁ (ᘁf)) ≫ E.π (𝟙_ V) :=
            (Category.assoc _ _ _).trans
              (congrArg _ (@IsIso.hom_inv_id_assoc _ _ _ _ _ isIso_leg_unit _ _))
        _ = _ := hE.symm)
    (fun E m hm => by have := isIso_leg_unit; rw [← hm (𝟙_ V), IsIso.inv_hom_id_assoc])

/-- The evaluation of `L ⊗ M` through `ᘁ(L ⊗ M) ≅ ᘁM ⊗ ᘁL` is the nested one. -/
theorem ev_tensor (L M : V) : (L ⊗ M) ◁ (leftDualTensorIso L M).inv ≫ ε_ (ᘁ(L ⊗ M)) (L ⊗ M) =
    𝟙 _ ⊗≫ L ◁ (ε_ (ᘁM : V) M ▷ (ᘁL : V)) ⊗≫ ε_ (ᘁL : V) L := by
  have := @leftAdjointMate_comp_evaluation V _ _ (L ⊗ M) (L ⊗ M) _ ⟨(ᘁM : V) ⊗ (ᘁL : V)⟩ (𝟙 _)
  simp only [id_whiskerRight, Category.id_comp] at this
  exact this

/-- The square (1.2.2) for `m = λ` on `evCowedge V`. -/
theorem isMul_left (L M : V) : (ε_ (ᘁL : V) L ⊗ₘ ε_ (ᘁM : V) M) ≫ (λ_ (𝟙_ V)).hom =
    (α_ L (ᘁL : V) (M ⊗ (ᘁM : V))).hom ≫ L ◁ (β_ (ᘁL : V) (M ⊗ (ᘁM : V))).hom ≫
      L ◁ (α_ M (ᘁM : V) (ᘁL : V)).hom ≫ (α_ L M ((ᘁM : V) ⊗ (ᘁL : V))).inv ≫
      (L ⊗ M) ◁ (leftDualTensorIso L M).inv ≫ ε_ (ᘁ(L ⊗ M)) (L ⊗ M) := by
  rw [ev_tensor]
  calc _ = (L ⊗ (ᘁL : V)) ◁ ε_ (ᘁM : V) M ≫ ε_ (ᘁL : V) L ▷ 𝟙_ V ≫ (λ_ (𝟙_ V)).hom := by
        rw [tensorHom_def'_assoc]
    _ = (α_ L (ᘁL : V) (M ⊗ (ᘁM : V))).hom ≫
        L ◁ ((ᘁL : V) ◁ ε_ (ᘁM : V) M ≫ (β_ (ᘁL : V) (𝟙_ V)).hom) ≫ L ◁ (λ_ (ᘁL : V)).hom ≫
        ε_ (ᘁL : V) L := by
      rw [braiding_tensorUnit_right]; monoidal
    _ = (α_ L (ᘁL : V) (M ⊗ (ᘁM : V))).hom ≫
        L ◁ ((β_ (ᘁL : V) (M ⊗ (ᘁM : V))).hom ≫ ε_ (ᘁM : V) M ▷ (ᘁL : V)) ≫
        L ◁ (λ_ (ᘁL : V)).hom ≫ ε_ (ᘁL : V) L := by
      rw [BraidedCategory.braiding_naturality_right]
    _ = _ := by monoidal

/-- The square (1.2.3) for `m = λ` on `evCowedge V`. -/
theorem isMul_right (L M : V) : (ε_ (ᘁL : V) L ⊗ₘ ε_ (ᘁM : V) M) ≫ (λ_ (𝟙_ V)).hom =
    (α_ (L ⊗ (ᘁL : V)) M (ᘁM : V)).inv ≫ (β_ (L ⊗ (ᘁL : V)) M).hom ▷ (ᘁM : V) ≫
      (α_ M L (ᘁL : V)).inv ▷ (ᘁM : V) ≫ (α_ (M ⊗ L) (ᘁL : V) (ᘁM : V)).hom ≫
      (M ⊗ L) ◁ (leftDualTensorIso M L).inv ≫ ε_ (ᘁ(M ⊗ L)) (M ⊗ L) := by
  rw [ev_tensor]
  calc _ = ε_ (ᘁL : V) L ▷ (M ⊗ (ᘁM : V)) ≫ 𝟙_ V ◁ ε_ (ᘁM : V) M ≫ (λ_ (𝟙_ V)).hom := by
        rw [tensorHom_def_assoc]
    _ = (α_ (L ⊗ (ᘁL : V)) M (ᘁM : V)).inv ≫
        (ε_ (ᘁL : V) L ▷ M ≫ (β_ (𝟙_ V) M).hom) ▷ (ᘁM : V) ≫
        (ρ_ M).hom ▷ (ᘁM : V) ≫ ε_ (ᘁM : V) M := by
      rw [braiding_tensorUnit_left]; monoidal
    _ = (α_ (L ⊗ (ᘁL : V)) M (ᘁM : V)).inv ≫
        ((β_ (L ⊗ (ᘁL : V)) M).hom ≫ M ◁ ε_ (ᘁL : V) L) ▷ (ᘁM : V) ≫
        (ρ_ M).hom ▷ (ᘁM : V) ≫ ε_ (ᘁM : V) M := by
      rw [BraidedCategory.braiding_naturality_left]
    _ = _ := by monoidal

end TiedVect

end CategoryTheory.RibbonCoendSanity

namespace HopfAlgebra.FDRep.CoendSanity

universe v u

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]

/-- Agreement: `FDRep k H` is the source's `H-mod`: an object is a finite-dimensional `k`-space
on which `H` acts as a module (`(a b).x = a.(b.x)`, `1.x = x`), a morphism `FDRep.Hom X Y` is
exactly an `H`-linear map (a `k`-linear `f` underlies one iff `f (a.x) = a.f(x)`), and the
module's `X∨ = dualInv` is again an object of `H-mod` on `Module.Dual k X`.
Catalogue: qt-not-categories-of-modules-and-comodules-over-a-hopf-algebra. -/
theorem fdRep_agreement (X Y : FDRep k H) (f : X →ₗ[k] Y)
    (hS : Function.Bijective (antipode k : H →ₗ[k] H)) :
    FiniteDimensional k X ∧ (∀ (a b : H) (x : X), X.ρ (a * b) x = X.ρ a (X.ρ b x)) ∧
    (∀ x : X, X.ρ 1 x = x) ∧ (X ⟶ Y) = FDRep.Hom X Y ∧
    ((∃ g : FDRep.Hom X Y, g.toLinearMap = f) ↔
      ∀ (a : H) (x : X), f (X.ρ a x) = Y.ρ a (f x)) ∧
    ((X.dualInv hS : FDRep k H) : Type u) = Module.Dual k X := by
  refine ⟨inferInstance, fun a b x => by rw [map_mul]; rfl, fun x => by rw [map_one]; rfl, rfl,
    ⟨?_, fun h => ⟨⟨f, fun a => LinearMap.ext (h a)⟩, rfl⟩⟩, rfl⟩
  rintro ⟨g, rfl⟩ a x
  exact LinearMap.congr_fun (g.comm a) x

end HopfAlgebra.FDRep.CoendSanity

namespace CategoryTheory.RibbonCoendSanity

open MonoidalCategory RibbonCategory Limits

/-- Non-instance: a lift `α` of `μ` (`π α = μ`) need not be `γ_F`-fixed: on `Ln ℤ` with
`F = f = 𝟙`, `γ_F = -1`, `π = 1`, `μ = α = 1`.
Catalogue: qt-not-fixed-morphism-i-f-with-f-and. -/
theorem exists_lift_not_isFixedIntegralLift :
    ∃ (C : Type) (_ : Category.{0} C) (_ : MonoidalCategory C) (F f : C) (γ : F ⟶ F) (π : F ⟶ f)
      (μ : 𝟙_ C ⟶ f) (α : 𝟙_ C ⟶ F), ¬ IsFixedIntegralLift γ π μ α ∧ α ≫ π = μ :=
  ⟨Ln ℤ, inferInstance, inferInstance, 𝟙_ (Ln ℤ), 𝟙_ (Ln ℤ), e (-1), e 1, u1 1, u1 1,
    not_isFixedIntegralLift _, hom_ext (by simp)⟩

/-- On `Ln ℤ` (braiding `2 ^ (a c)`) the curl `u` through `c_{ᘁX,X}` on the line of
degree `2` is the scalar `2 ^ (2 · (-2)) = 1/16`, the crossing of `ᘁX = ⟨-2⟩` past `X = ⟨2⟩`
closed by the unit and counit `1`. A curl without its crossing would give `1`; the curl through
the opposite crossing `c_{X,ᘁX}⁻¹` gives `16`.
Catalogue: qt-con-functorial-isomorphisms-u-between-x-and-its-iterated-duals-a. -/
theorem v_leftDrinfeld_two : v (leftDrinfeld (⟨2⟩ : Ln ℤ)) = 1 / 16 := by
  norm_num [leftDrinfeld]

/-- The balancing `θ_a = 3 ^ a · 2 ^ (a a)` of `Ln ℤ`, the ribbon twist `2 ^ (a a)` times
the character `3 ^ a`. -/
@[instance_reducible] noncomputable def balZ3 : BalancedCategory (Ln ℤ) :=
  mkBalZ (fun x => (3 : ℂ) ^ x * 2 ^ (x * x))
    (fun _ => mul_ne_zero (zpow_ne_zero _ three_ne_zero) (zpow_ne_zero _ h2)) (fun x y => by
      rw [zpow_add₀ three_ne_zero,
        show (x + y) * (x + y) = x * y + (y * x + (x * x + y * y)) by ring,
        zpow_add₀ h2, zpow_add₀ h2, zpow_add₀ h2]
      ring)

/-- On `Ln ℤ` the dual bifunctor sends `(⟨2⟩, ⟨5⟩)` to `⟨5⟩ ⊗ ᘁ⟨2⟩ = ⟨3⟩`, and sends the
endomorphism of scalar `3` of `⟨2⟩`, in its contravariant slot, to `⟨5⟩ ◁ (its transpose)`, of
scalar `3`. A bifunctor that ignores its first slot, or acts there by identities, gives `1`.
-/
theorem leftDualBifunctor_two_five :
    ((leftDualBifunctor (Ln ℤ)).obj (Opposite.op ⟨2⟩)).obj ⟨5⟩ = ⟨3⟩ ∧
      v (((leftDualBifunctor (Ln ℤ)).map (ofEq rfl 3 : (⟨2⟩ : Ln ℤ) ⟶ ⟨2⟩).op).app ⟨5⟩) =
        3 := by
  refine ⟨rfl, ?_⟩
  show v (leftAdjointMate (ofEq rfl 3 : (⟨2⟩ : Ln ℤ) ⟶ ⟨2⟩)) = 3
  rw [v_leftAdjointMate, v_ofEq]

end CategoryTheory.RibbonCoendSanity

namespace CategoryTheory.RibbonCoendSanity.DualBifunctorChecks

universe u

open MonoidalCategory Limits Opposite TensorCat

/-- The discrete category of a group is left rigid, `ᘁg = g⁻¹`. -/
@[instance_reducible] def groupLeftRigid (G : Type) [Group G] : LeftRigidCategory (Discrete G) where
  leftDual g :=
    { leftDual := ⟨g.as⁻¹⟩
      exact :=
        { coevaluation' := Discrete.eqToHom (show (1 : G) = g.as⁻¹ * g.as by simp)
          evaluation' := Discrete.eqToHom (show g.as * g.as⁻¹ = 1 by simp)
          coevaluation_evaluation' := Subsingleton.elim _ _
          evaluation_coevaluation' := Subsingleton.elim _ _ } }

attribute [local instance] groupLeftRigid

/-- In the discrete category of a non-commutative group the bifunctor sends the pair
`(b, a)` to `a * b⁻¹`, the dual standing on the right; on three letters this is not `b⁻¹ * a`. -/
theorem leftDualBifunctor_obj_perm (a b : Equiv.Perm (Fin 3)) :
    ((leftDualBifunctor (Discrete (Equiv.Perm (Fin 3)))).obj (op ⟨b⟩)).obj ⟨a⟩ = ⟨a * b⁻¹⟩ :=
  rfl

/-- A cowedge of the bifunctor, carried into a preadditive category with the two direct sums, is
a coend exactly when the sum of its legs is a cokernel of the map which on the summand of
`f : A ⟶ B` is `f ⊗ B∨ - A ⊗ f^t`: the exact sequence that presents the coend. -/
theorem isColimit_cowedge_iff_cokernel {C : Type*} [Category C] [MonoidalCategory C]
    [LeftRigidCategory C] {D : Type*} [Category D] [Preadditive D] {ι : C ⥤ D}
    [HasCoproduct fun f : Arrow C => ι.obj (f.left ⊗ (ᘁf.right : C))]
    [HasCoproduct fun L : C => ι.obj (L ⊗ (ᘁL : C))]
    (c : Cowedge (leftDualBifunctor C ⋙ (Functor.whiskeringRight C C D).obj ι)) :
    Nonempty (IsColimit c) ↔
      ∃ w : dualCoendDiff ι ≫
          Sigma.desc (f := fun L : C => ι.obj (L ⊗ (ᘁL : C))) (fun L => c.π L) = 0,
        Nonempty (IsColimit (CokernelCofork.ofπ
          (Sigma.desc (f := fun L : C => ι.obj (L ⊗ (ᘁL : C))) (fun L => c.π L)) w)) :=
  (isDualCoend_iff_isColimit c).symm.trans (isDualCoend_iff_isColimit_cokernelCofork _)

open Hopf Hopf.FDRep TensorProduct

/-- The example of the source: the matrix coefficients `l ⊗ φ ↦ (x ↦ φ (x • l))`, a cowedge of the bifunctor of the
finite-dimensional representations of a Hopf algebra with a universal R-matrix, with apex the
dual of the algebra under the coadjoint action. -/
theorem exists_isColimit_coadjoint {k A : Type u} [Field k] [Ring A] [HopfAlgebra k A]
    [Module.Finite k A] {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    letI := braidedCategory hR
    letI : LeftRigidCategory (Hopf.FDRep k A) :=
      BraidedCategory.leftRigidCategoryOfRightRigidCategory
    ∃ (c : Cowedge (leftDualBifunctor (Hopf.FDRep k A))) (e : c.pt = coadjoint k A),
      Nonempty (IsColimit c) ∧ ∀ L, c.π L ≫ eqToHom e = coendLeg L := by
  intros
  let _ := braidedCategory hR
  let _ : LeftRigidCategory (Hopf.FDRep k A) :=
    BraidedCategory.leftRigidCategoryOfRightRigidCategory
  have dinat : ∀ ⦃L M : Hopf.FDRep k A⦄ (f : L ⟶ M),
      L ◁ (ᘁf) ≫ coendLeg L = f ▷ (ᘁM) ≫ coendLeg M := fun L M f => by
    have h := whiskerRight_comp_coendLeg f
    rw [← leftAdjointMate_eq_rightAdjointMate_of_braidedDuals f] at h
    exact h.symm
  let c : Cowedge (leftDualBifunctor (Hopf.FDRep k A)) :=
    Cowedge.mk (coadjoint k A) (fun L => coendLeg L) (fun _ _ f => dinat f)
  refine ⟨c, rfl, (isDualCoend_id_iff_isColimit c).mp
    ⟨fun L M f => (dinat f).symm, fun Z g hg => ?_⟩, fun L => Category.comp_id _⟩
  exact existsUnique_coendLeg_comp g fun L M f => by
    have h := hg f
    rw [leftAdjointMate_eq_rightAdjointMate_of_braidedDuals f] at h
    exact h

end CategoryTheory.RibbonCoendSanity.DualBifunctorChecks

namespace CategoryTheory.RibbonCoendSanity.CyclicRepChecks

open MonoidalCategory Limits

universe v u

/-- The representations of the cyclic group of order three. -/
abbrev R := FDRep ℂ (Multiplicative (ZMod 3))

/-- Left duals from the right duals and the symmetry. -/
@[instance_reducible] noncomputable def rigidR : RigidCategory R :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

attribute [local instance] rigidR

/-- The symmetric category of representations with the identity twist. -/
@[instance_reducible] noncomputable def ribbonR : RibbonCategory R where
  twist X := Iso.refl X
  twist_naturality f := by simp
  twist_tensor X Y := by simp
  twist_rightDual X := by simp

attribute [local instance] ribbonR

/-- The example of the source: the modules over a ribbon Hopf algebra, here the group algebra of
the cyclic group of order three, are in the standing setting. -/
theorem standingSetting_cyclicRep : RibbonCategory.StandingSetting ℂ R where
  bijective_smul_id := by
    have h : (fun c : ℂ => c • 𝟙 (𝟙_ R)) = algebraMap ℂ (End (𝟙_ R)) :=
      funext fun c => (Algebra.algebraMap_eq_smul_one (A := End (𝟙_ R)) c).symm
    rw [h]
    exact TensorCat.fdRep_unit_end_bijective ℂ (Multiplicative (ZMod 3))
  isSquare a := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq a two_pos
    exact ⟨z, by rw [← hz, sq]⟩
  finiteDimensional_hom _ _ := inferInstance
  isNoetherianObject X := TensorCat.fdRep_isNoetherianObject ℂ _ X
  small_skeleton := TensorCat.fdRep_small_skeleton ℂ _

end CategoryTheory.RibbonCoendSanity.CyclicRepChecks
