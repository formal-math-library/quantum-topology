import Canon.CategoryTheory.Linear.FiniteAbelian
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Dimension
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Graded lines with a bicharacter braiding

A small model of a braided rigid linear monoidal category: the lines over `ℂ` graded by an
additive commutative group `G`, with one line in each degree, tensor product adding the degrees,
duals negating them, and the braiding given by a bicharacter of `G`. Two instances are singled
out: `ℤ`-graded lines with the bicharacter `2 ^ (a c)`, and super lines, graded by `ZMod 2` with
the sign rule. The category carries no twist here; tests and counterexamples for balanced and
ribbon structures put one on it.
-/

namespace CategoryTheory.RibbonBalancedSanity

open MonoidalCategory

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

/-- Two morphisms of graded lines with the same scalar are equal. -/
theorem hom_ext {X Y : Ln G} {f g : X ⟶ Y} (h : v f = v g) : f = g := Subtype.ext h

/-- The scalar of a morphism between lines of different degrees is zero. -/
theorem v_eq_zero {X Y : Ln G} (f : X ⟶ Y) (h : X.as ≠ Y.as) : v f = 0 :=
  ((f : homSub X Y).2 : X.as ≠ Y.as → v f = 0) h

/-- The morphism with scalar `z` between lines of equal degree. -/
def ofEq {X Y : Ln G} (h : X.as = Y.as) (z : ℂ) : X ⟶ Y :=
  ⟨z, show X.as ≠ Y.as → z = 0 from fun h' => (h' h).elim⟩

/-- The morphism with scalar `z`, given that `z = 0` across degrees. -/
def mk {X Y : Ln G} (z : ℂ) (hz : X.as ≠ Y.as → z = 0) : X ⟶ Y := ⟨z, hz⟩

/-- The scalar of the morphism `ofEq h z` is `z`. -/
@[simp] theorem v_ofEq {X Y : Ln G} (h : X.as = Y.as) (z : ℂ) : v (ofEq h z) = z := rfl
/-- The scalar of the morphism `mk z hz` is `z`. -/
@[simp] theorem v_mk {X Y : Ln G} (z : ℂ) (hz : X.as ≠ Y.as → z = 0) : v (mk z hz) = z := rfl
/-- The scalar of an identity morphism is `1`. -/
@[simp] theorem v_id (X : Ln G) : v (𝟙 X) = 1 := rfl
/-- The scalar of a composite is the product of the scalars of the factors. -/
@[simp] theorem v_comp {X Y Z : Ln G} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl

/-- A morphism is zero or between equal objects. -/
theorem deg_cases {X Y : Ln G} (f : X ⟶ Y) : X = Y ∨ v f = 0 := by
  by_cases h : X.as = Y.as
  · exact Or.inl (congrArg Ln.mk h)
  · exact Or.inr (v_eq_zero f h)

/-- Isomorphic graded lines have the same degree. -/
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

/-- The scalar of the sum of two morphisms is the sum of their scalars. -/
@[simp] theorem v_add {X Y : Ln G} (f g : X ⟶ Y) : v (f + g) = v f + v g := rfl
/-- The scalar of the multiple `c • f` is `c` times the scalar of `f`. -/
@[simp] theorem v_smul {X Y : Ln G} (c : ℂ) (f : X ⟶ Y) : v (c • f) = c * v f := rfl
/-- The scalar of the zero morphism is zero. -/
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

/-- The degree of a tensor product of graded lines is the sum of the degrees. -/
@[simp] theorem tensorObj_as (X Y : Ln G) : (X ⊗ Y).as = X.as + Y.as := rfl
/-- Whiskering a morphism on the left with a line does not change its scalar. -/
@[simp] theorem v_whiskerLeft (X : Ln G) {Y Z : Ln G} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl
/-- Whiskering a morphism on the right with a line does not change its scalar. -/
@[simp] theorem v_whiskerRight {X Y : Ln G} (f : X ⟶ Y) (Z : Ln G) : v (f ▷ Z) = v f := rfl
/-- The scalar of the tensor product of two morphisms is the product of their scalars. -/
@[simp] theorem v_tensorHom {X₁ Y₁ X₂ Y₂ : Ln G} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl
/-- The associator of graded lines has scalar `1`. -/
@[simp] theorem v_associator_hom (X Y Z : Ln G) : v (α_ X Y Z).hom = 1 := rfl
/-- The inverse of the associator of graded lines has scalar `1`. -/
@[simp] theorem v_associator_inv (X Y Z : Ln G) : v (α_ X Y Z).inv = 1 := rfl
/-- The left unitor of a graded line has scalar `1`. -/
@[simp] theorem v_leftUnitor_hom (X : Ln G) : v (λ_ X).hom = 1 := rfl
/-- The inverse of the left unitor of a graded line has scalar `1`. -/
@[simp] theorem v_leftUnitor_inv (X : Ln G) : v (λ_ X).inv = 1 := rfl
/-- The right unitor of a graded line has scalar `1`. -/
@[simp] theorem v_rightUnitor_hom (X : Ln G) : v (ρ_ X).hom = 1 := rfl
/-- The inverse of the right unitor of a graded line has scalar `1`. -/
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

/-- The degree of the right dual of a graded line is the opposite of its degree. -/
@[simp] theorem rightDual_as (X : Ln G) : (Xᘁ).as = -X.as := rfl
/-- The degree of the left dual of a graded line is the opposite of its degree. -/
@[simp] theorem leftDual_as (X : Ln G) : (ᘁX).as = -X.as := rfl
/-- The coevaluation of a graded line and its right dual has scalar `1`. -/
@[simp] theorem v_coev_right (X : Ln G) : v (η_ X Xᘁ) = 1 := rfl
/-- The evaluation of a graded line and its right dual has scalar `1`. -/
@[simp] theorem v_ev_right (X : Ln G) : v (ε_ X Xᘁ) = 1 := rfl
/-- The coevaluation of the left dual of a graded line and the line has scalar `1`. -/
@[simp] theorem v_coev_left (X : Ln G) : v (η_ (ᘁX) X) = 1 := rfl
/-- The evaluation of the left dual of a graded line and the line has scalar `1`. -/
@[simp] theorem v_ev_left (X : Ln G) : v (ε_ (ᘁX) X) = 1 := rfl

/-- The right adjoint mate of a morphism of graded lines has the scalar of the morphism. -/
theorem v_rightAdjointMate {X Y : Ln G} (f : X ⟶ Y) : v (fᘁ) = v f := by
  simp only [rightAdjointMate, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_inv,
    v_leftUnitor_hom, v_associator_inv, v_coev_right, v_ev_right, one_mul, mul_one]

/-- The left adjoint mate of a morphism of graded lines has the scalar of the morphism. -/
theorem v_leftAdjointMate {X Y : Ln G} (f : X ⟶ Y) : v (leftAdjointMate f) = v f := by
  simp only [leftAdjointMate, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_hom,
    v_leftUnitor_inv, v_associator_hom, v_coev_left, v_ev_left, one_mul, mul_one]

/-- The unit is absolutely simple. -/
instance absolutelySimple : IsAbsolutelySimple ℂ (𝟙_ (Ln G)) where
  toSimple := simple _
  surjective_algebraMap f :=
    ⟨v f, hom_ext (by rw [Algebra.algebraMap_eq_smul_one]; exact mul_one (v f))⟩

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

/-- The complex number `2` is not zero. -/
theorem h2 : (2 : ℂ) ≠ 0 := two_ne_zero

/-- The braiding `2 ^ (a c)` on `ℤ`-graded lines. -/
noncomputable instance braidedZ : BraidedCategory (Ln ℤ) :=
  braided (fun x y => (2 : ℂ) ^ (x * y)) (fun _ _ => zpow_ne_zero _ h2)
    (fun x y z => by simp only [add_mul, zpow_add₀ h2])
    (fun x y z => by simp only [mul_add, zpow_add₀ h2])

/-- The braiding of two `ℤ`-graded lines of degrees `a` and `c` has scalar `2 ^ (a * c)`. -/
@[simp] theorem v_braidingZ (X Y : Ln ℤ) : v (β_ X Y).hom = (2 : ℂ) ^ (X.as * Y.as) := rfl

/-- The twist of scalar `t(a)`. -/
noncomputable def twZ (t : ℤ → ℂ) (h0 : ∀ x, t x ≠ 0) (X : Ln ℤ) : X ≅ X :=
  ⟨ofEq rfl (t X.as), ofEq rfl (t X.as)⁻¹, hom_ext (mul_inv_cancel₀ (h0 _)),
    hom_ext (inv_mul_cancel₀ (h0 _))⟩

/-- The super sign, `-1` iff both degrees are odd. -/
def sz (x y : ZMod 2) : ℤ := if x = 1 ∧ y = 1 then -1 else 1

/-- The super sign is multiplicative in its first argument. -/
theorem sz_add_left : ∀ x y z : ZMod 2, sz (x + y) z = sz x z * sz y z := by decide
/-- The super sign is multiplicative in its second argument. -/
theorem sz_add_right : ∀ x y z : ZMod 2, sz x (y + z) = sz x y * sz x z := by decide
/-- The super signs of `(x, y)` and of `(y, x)` have product `1`. -/
theorem sz_symm : ∀ x y : ZMod 2, sz x y * sz y x = 1 := by decide
/-- The super sign is never zero. -/
theorem sz_ne_zero : ∀ x y : ZMod 2, sz x y ≠ 0 := by decide

/-- The super braiding on `ZMod 2`-graded lines. -/
noncomputable instance braidedS : BraidedCategory (Ln (ZMod 2)) :=
  braided (fun x y => (sz x y : ℂ)) (fun x y => Int.cast_ne_zero.2 (sz_ne_zero x y))
    (fun x y z => by simp only [sz_add_left x y z, Int.cast_mul])
    (fun x y z => by simp only [sz_add_right x y z, Int.cast_mul])

/-- The braiding of two `ZMod 2`-graded lines has the super sign of their degrees as its scalar. -/
@[simp] theorem v_braidingS (X Y : Ln (ZMod 2)) : v (β_ X Y).hom = (sz X.as Y.as : ℂ) := rfl

end CategoryTheory.RibbonBalancedSanity
