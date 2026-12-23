import Canon.CategoryTheory.Monoidal.Fusion.Grothendieck
import Canon.Lemmas.FusionMat.FibonacciComplex
import Canon.Lemmas.Grothendieck.BasedEquivalence
import Canon.Lemmas.Grothendieck.SimpleClasses
import Canon.TensorCat.BasedGrothendieckEquivalence
import Canon.TensorCat.GrothendieckEquivalence.Sanity
import Canon.TensorCat.Verlinde
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace CategoryTheory.FusionGrothendieckSanity

open MonoidalCategory RibbonCategory Limits

universe w v v' u u'

variable (k : Type w) [Field k]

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

section AddMonoid

variable [AddMonoid G]

/-- The tensor product adds degrees, in the given order, and multiplies scalars; the
degrees form any additive monoid, commutative or not. -/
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
  tensorHom_def _ _ := hom_ext (by simp only [v_tensorHom, v_comp, v_whiskerRight, v_whiskerLeft])
  id_tensorHom_id _ _ := hom_ext (by simp only [v_tensorHom, v_id, mul_one])
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp only [v_comp, v_tensorHom, mul_left_comm,
      mul_assoc])
  whiskerLeft_id _ _ := hom_ext (by simp only [v_whiskerLeft, v_id])
  id_whiskerRight _ _ := hom_ext (by simp only [v_whiskerRight, v_id])
  associator_naturality _ _ _ := hom_ext (by simp only [v_comp, v_tensorHom, mul_assoc,
      v_associator_hom, mul_one, one_mul])
  leftUnitor_naturality _ := hom_ext (by simp only [v_comp, v_whiskerLeft, v_leftUnitor_hom,
      mul_one, one_mul])
  rightUnitor_naturality _ := hom_ext (by simp only [v_comp, v_whiskerRight, v_rightUnitor_hom,
      mul_one, one_mul])
  pentagon _ _ _ _ := hom_ext (by simp only [v_comp, v_whiskerRight, v_associator_hom,
      v_whiskerLeft, mul_one])
  triangle _ _ := hom_ext (by simp only [v_comp, v_associator_hom, v_whiskerLeft, v_leftUnitor_hom,
      mul_one, v_whiskerRight, v_rightUnitor_hom])

end AddMonoid

variable [AddCommGroup G]

/-- Lines of opposite degrees are dual, unit and counit of scalar `1`. -/
@[instance_reducible] def pair (X Y : Ln G) (h : X.as + Y.as = 0) : ExactPairing X Y where
  coevaluation' := ofEq h.symm 1
  evaluation' := ofEq ((add_comm Y.as X.as).trans h) 1
  coevaluation_evaluation' := hom_ext (by simp only [v_comp, v_whiskerLeft, v_ofEq,
      v_associator_inv, v_whiskerRight, mul_one, v_rightUnitor_hom, v_leftUnitor_inv])
  evaluation_coevaluation' := hom_ext (by simp only [v_comp, v_whiskerRight, v_ofEq,
      v_associator_hom, v_whiskerLeft, mul_one, v_leftUnitor_hom, v_rightUnitor_inv])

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
    · subst h; simp only [v_comp, v_whiskerLeft, v_ofEq, mul_comm, v_whiskerRight]
    · simp only [v_comp, v_whiskerLeft, h, v_ofEq, zero_mul, v_whiskerRight, mul_zero])
  braiding_naturality_left f _ := hom_ext (by
    rcases deg_cases f with h | h
    · subst h; simp only [v_comp, v_whiskerRight, v_ofEq, mul_comm, v_whiskerLeft]
    · simp only [v_comp, v_whiskerRight, h, v_ofEq, zero_mul, v_whiskerLeft, mul_zero])
  hexagon_forward _ _ _ := hom_ext (by simp only [tensorObj_as, hr, v_comp, v_associator_hom,
      v_ofEq, mul_one, one_mul, v_whiskerRight, v_whiskerLeft])
  hexagon_reverse _ _ _ := hom_ext (by simp only [tensorObj_as, hl, v_comp, v_associator_inv,
      v_ofEq, mul_one, mul_comm, v_whiskerLeft, v_whiskerRight])

/-- The super sign, `-1` iff both degrees are odd. -/
def sz (x y : ZMod 2) : ℤ := if x = 1 ∧ y = 1 then -1 else 1

theorem sz_add_left : ∀ x y z : ZMod 2, sz (x + y) z = sz x z * sz y z := by decide
theorem sz_add_right : ∀ x y z : ZMod 2, sz x (y + z) = sz x y * sz x z := by decide
theorem sz_symm : ∀ x y : ZMod 2, sz x y * sz y x = 1 := by decide
theorem sz_ne_zero : ∀ x y : ZMod 2, sz x y ≠ 0 := by decide

/-- The super braiding on `ZMod 2`-graded lines. -/
noncomputable instance braidedS : BraidedCategory (Ln (ZMod 2)) :=
  braided (fun x y => (sz x y : ℂ)) (fun x y => Int.cast_ne_zero.2 (sz_ne_zero x y))
    (fun x y z => by simp only [sz_add_left x y z, Int.cast_mul])
    (fun x y z => by simp only [sz_add_right x y z, Int.cast_mul])

@[simp] theorem v_braidingS (X Y : Ln (ZMod 2)) : v (β_ X Y).hom = (sz X.as Y.as : ℂ) := rfl

/-- Super lines with the trivial twist are a ribbon category. -/
noncomputable instance ribbonS : RibbonCategory (Ln (ZMod 2)) where
  twist X := Iso.refl X
  twist_naturality f := by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  twist_tensor X Y := hom_ext (by
    show (1 : ℂ) = (sz X.as Y.as : ℂ) * ((sz Y.as X.as : ℂ) * (1 * 1))
    simp only [mul_one]
    rw [← Int.cast_mul, sz_symm, Int.cast_one])
  twist_rightDual X := by simp only [Iso.refl_hom, rightAdjointMate_id]

@[simp] theorem v_twistS (X : Ln (ZMod 2)) : v (BalancedCategory.twist X).hom = 1 := rfl

theorem v_pivotalS (g : ZMod 2) :
    v (canonicalPivotal (⟨g⟩ : Ln (ZMod 2))) = (sz g (-g) : ℂ) := by
  simp only [canonicalPivotal, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_inv,
    v_leftUnitor_hom, v_associator_inv, v_coev_right, v_ev_right, v_braidingS, v_twistS,
    rightDual_as, one_mul, mul_one]

theorem qdim_super (g : ZMod 2) : qdim ℂ (⟨g⟩ : Ln (ZMod 2)) = (sz g (-g) : ℂ) := by
  rw [qdim, scalar_eq, ← v_pivotalS]
  simp only [dim, v_comp, v_whiskerRight, v_coev_right, v_ev_right, one_mul, mul_one]

omit [AddCommGroup G] in
theorem cls_out_as (g : G) : (simpleClassEquiv g).1.out.as = g := out_as g

omit [AddCommGroup G] in
/-- `dim Hom(⟨a⟩, ⟨b⟩)` is `1` if `a = b` and `0` otherwise. -/
theorem finrank_hom_ln [DecidableEq G] (X Y : Ln G) :
    Module.finrank ℂ (X ⟶ Y) = if X.as = Y.as then 1 else 0 := by
  by_cases h : X.as = Y.as
  · rw [if_pos h]
    let e : (X ⟶ Y) ≃ₗ[ℂ] ℂ :=
      { toFun := v
        invFun := fun z => ofEq h z
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [e.finrank_eq, Module.finrank_self]
  · rw [if_neg h]
    have : Subsingleton (X ⟶ Y) :=
      ⟨fun f g => hom_ext ((v_eq_zero f h).trans (v_eq_zero g h).symm)⟩
    exact Module.finrank_zero_of_subsingleton

/-- `Ln (ZMod 3)` (the pointed category `Vec_{ℤ/3}` without sums) has rank `3`. -/
theorem rank_ln_zmod3 : SimpleClass.rank (Ln (ZMod 3)) = 3 := by
  rw [SimpleClass.rank, ← Nat.card_congr (simpleClassEquiv (G := ZMod 3)), Nat.card_zmod]

/-- In `Ln (ZMod 3)` the dual label of `1` is `2`, different from `1`. -/
theorem dualClass_ln :
    dualClass (_root_.Quotient.mk (isIsomorphicSetoid (Ln (ZMod 3))) ⟨1⟩) =
        _root_.Quotient.mk _ ⟨2⟩ ∧
      dualClass (_root_.Quotient.mk (isIsomorphicSetoid (Ln (ZMod 3))) ⟨1⟩) ≠
        _root_.Quotient.mk _ ⟨1⟩ := by
  have h : dualClass (_root_.Quotient.mk (isIsomorphicSetoid (Ln (ZMod 3))) ⟨1⟩) =
      _root_.Quotient.mk _ ⟨2⟩ :=
    congrArg (_root_.Quotient.mk _) (congrArg Ln.mk (by decide : (-1 : ZMod 3) = 2))
  refine ⟨h, fun h' => ?_⟩
  rw [h] at h'
  exact absurd (as_eq_of_iso (Nonempty.some (α := (⟨2⟩ : Ln (ZMod 3)) ≅ ⟨1⟩)
    (_root_.Quotient.exact h'))) (by decide)

section General

variable {C : Type u} [Category.{v} C]

/-- The dual of the unit class is the unit class, `0̂ = 0`. -/
theorem dualClass_unit [MonoidalCategory C] [RightRigidCategory C] :
    dualClass (_root_.Quotient.mk (isIsomorphicSetoid C) (𝟙_ C)) = _root_.Quotient.mk _ (𝟙_ C) :=
  _root_.Quotient.sound
    (show IsIsomorphic (HasRightDual.rightDual (self := RightRigidCategory.rightDual (𝟙_ C)))
        (𝟙_ C) from
      ⟨rightDualIso (HasRightDual.exact (self := RightRigidCategory.rightDual (𝟙_ C)))
        exactPairingUnit⟩)

/-- The label `0` is represented by the unit, `V_0 ≅ 𝟙`. -/
theorem unit_out_iso [Preadditive C] [MonoidalCategory C] [Simple (𝟙_ C)] :
    Nonempty ((SimpleClass.unit (C := C)).1.out ≅ 𝟙_ C) :=
  _root_.Quotient.mk_out (s := isIsomorphicSetoid C) (𝟙_ C)

/-- Characterisation: every simple object is isomorphic to a member of `A_C`. -/
theorem exists_mem_representatives [Preadditive C] (X : C) [Simple X] :
    ∃ Y ∈ SimpleClass.representatives C, Nonempty (X ≅ Y) :=
  let e := Nonempty.some (α := _ ≅ X) (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) X)
  ⟨_, ⟨⟨_root_.Quotient.mk _ X, Simple.of_iso e⟩, rfl⟩, ⟨e.symm⟩⟩

/-- Characterisation: isomorphic members of `A_C` are equal (one representative per class). -/
theorem eq_of_iso_of_mem_representatives [Preadditive C] {Y₁ Y₂ : C}
    (h₁ : Y₁ ∈ SimpleClass.representatives C) (h₂ : Y₂ ∈ SimpleClass.representatives C)
    (e : Y₁ ≅ Y₂) : Y₁ = Y₂ := by
  obtain ⟨i, rfl⟩ := h₁
  obtain ⟨j, rfl⟩ := h₂
  exact congrArg _root_.Quotient.out ((_root_.Quotient.out_eq i.1).symm.trans
    ((_root_.Quotient.sound (show IsIsomorphic i.1.out j.1.out from ⟨e⟩)).trans
      (_root_.Quotient.out_eq j.1)))

/-- Degenerate case: the empty labelled tensor product `X_{[]}` is the unit. -/
theorem tensorList_nil_eq_unit [MonoidalCategory C] : tensorList ([] : List C) = 𝟙_ C := rfl

/-- Characterisation: `X_{[a, b]} ≅ a ⊗ b`, in this order. -/
theorem tensorList_pair [MonoidalCategory C] (X Y : C) : Nonempty (tensorList [X, Y] ≅ X ⊗ Y) :=
  ⟨Iso.refl _⟩

/-- Characterisation (Frobenius reciprocity): `V^c_{ab} = Hom(a ⊗ b, c) ≃ Hom(a, c ⊗ b*)`. -/
theorem fusionSpace_equiv [MonoidalCategory C] [RightRigidCategory C] (a b c : C) :
    Nonempty (fusionSpace a b c ≃ (a ⟶ c ⊗ bᘁ)) :=
  ⟨tensorRightHomEquiv a b bᘁ c⟩

/-- Characterisation: `V^c_{𝟙 b} ≅ Hom(b, c)` linearly. -/
theorem fusionSpace_tensorUnit_left [Preadditive C] [Linear k C] [MonoidalCategory C] (b c : C) :
    Nonempty (fusionSpace (𝟙_ C) b c ≃ₗ[k] (b ⟶ c)) :=
  ⟨Linear.homCongr k (λ_ b) (Iso.refl c)⟩

end General

/-- In graded lines the labelled tensor product has the sum of the degrees. -/
theorem tensorList_as : (l : List (Ln G)) → (tensorList l).as = (l.map Ln.as).sum
  | [] => rfl
  | [X] => by simp
  | X :: Y :: l => by
    rw [tensorList_cons_cons, tensorObj_as, tensorList_as (Y :: l), List.map_cons (l := Y :: l),
      List.sum_cons]

/-- The fusion rules of graded lines are the law of the monoid of degrees,
`N^c_{a,b} = δ_{c, a+b}`. -/
theorem fusionCoeff_ln {G : Type} [AddMonoid G] [DecidableEq G] (a b c : G) :
    fusionCoeff ℂ (simpleClassEquiv a) (simpleClassEquiv b) (simpleClassEquiv c) =
      if c = a + b then 1 else 0 := by
  simp only [fusionCoeff, finrank_hom_ln, tensorObj_as, cls_out_as]

/-- In `Vec_{ℤ/3}`-lines `V_1 ⊗ V_1 ≅ V_2`: `N^2_{1,1} = 1` and `N^1_{1,1} = 0`. -/
theorem fusionCoeff_zmod3 :
    fusionCoeff ℂ (simpleClassEquiv (1 : ZMod 3)) (simpleClassEquiv 1) (simpleClassEquiv 2) = 1 ∧
      fusionCoeff ℂ (simpleClassEquiv (1 : ZMod 3)) (simpleClassEquiv 1) (simpleClassEquiv 1) =
        0 := by
  rw [fusionCoeff_ln, fusionCoeff_ln]
  decide

/-- The fusion matrix of `a` in graded lines, `(N_a)_{c,b} = δ_{c, a+b}`. -/
theorem fusionMatrix_ln {G : Type} [AddMonoid G] [DecidableEq G] (a b c : G) :
    fusionMatrix ℂ (simpleClassEquiv a) (simpleClassEquiv c) (simpleClassEquiv b) =
      if c = a + b then 1 else 0 :=
  fusionCoeff_ln a b c

open scoped Classical in
/-- The fusion matrix of the unit label is the identity matrix. -/
theorem fusionMatrix_unit_ln : fusionMatrix ℂ (simpleClassEquiv (0 : G)) = 1 := by
  ext l j
  obtain ⟨c, rfl⟩ := simpleClassEquiv.surjective l
  obtain ⟨b, rfl⟩ := simpleClassEquiv.surjective j
  rw [fusionMatrix_ln]
  by_cases h : c = b
  · subst h
    rw [if_pos (zero_add c).symm, Matrix.one_apply_eq]
  · rw [if_neg fun h' => h (h'.trans (zero_add b)),
      Matrix.one_apply_ne (simpleClassEquiv.injective.ne h)]

/-- Characterisation (dim Hom, not `Linear.multiplicity`): `N^j_{0,j} = dim_k End(V_j)`, which is
not `1` when `V_j` is simple but not absolutely simple. -/
theorem fusionCoeff_unit_left_self {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [Linear k C] [Simple (𝟙_ C)] (j : SimpleClass C) :
    fusionCoeff k SimpleClass.unit j j = Module.finrank k (j.1.out ⟶ j.1.out) := by
  unfold fusionCoeff
  obtain ⟨e⟩ := unit_out_iso (C := C)
  exact (Linear.homCongr k (Iso.refl _) (whiskerRightIso e _ ≪≫ λ_ _)).finrank_eq

section K0

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- Characterisation: the product of `K₀(C)` is induced by `⊗`, `[X ⊗ Y] = [X][Y]`. -/
theorem cls_tensor (X Y : C) :
    GrothendieckRing.cls (X ⊗ Y) = GrothendieckRing.cls X * GrothendieckRing.cls Y := by
  simp only [GrothendieckRing.cls, Skeleton.toSkeleton_tensorObj, map_mul]

/-- Characterisation: the unit of `K₀(C)` is `[𝟙]`. -/
theorem cls_tensorUnit : GrothendieckRing.cls (𝟙_ C) = 1 := by
  simp only [GrothendieckRing.cls, ← Skeleton.one_eq, map_one]

/-- Degenerate case: a zero object has class `0` in `K₀(C)`. -/
theorem cls_of_isZero {Z : C} (hZ : IsZero Z) : GrothendieckRing.cls Z = 0 := by
  let S : ShortComplex C := ShortComplex.mk (𝟙 Z) (𝟙 Z) (hZ.eq_of_src _ _)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_isZero_X₂ (S := S) hZ
      mono_f := ⟨fun g h _ => hZ.eq_of_tgt g h⟩
      epi_g := ⟨fun g h _ => hZ.eq_of_src g h⟩ }
  have h : GrothendieckRing.cls Z = GrothendieckRing.cls Z + GrothendieckRing.cls Z := by
    have := RingQuot.mkRingHom_rel (r := grothendieckRel C)
      (x := MonoidAlgebra.of ℤ _ (toSkeleton Z))
      (y := MonoidAlgebra.of ℤ _ (toSkeleton Z) + MonoidAlgebra.of ℤ _ (toSkeleton Z))
      ⟨S, hS, rfl, rfl⟩
    rw [map_add] at this
    exact this
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- Characterisation: `[X ⊕ Y] = [X] + [Y]`. -/
theorem cls_biprod [HasZeroObject C] [HasBinaryBiproducts C] (X Y : C) :
    GrothendieckRing.cls (X ⊞ Y) = GrothendieckRing.cls X + GrothendieckRing.cls Y := by
  have := RingQuot.mkRingHom_rel (r := grothendieckRel C)
    (x := MonoidAlgebra.of ℤ _ (toSkeleton (X ⊞ Y)))
    (y := MonoidAlgebra.of ℤ _ (toSkeleton X) + MonoidAlgebra.of ℤ _ (toSkeleton Y))
    ⟨_, (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact, rfl, rfl⟩
  rw [map_add] at this
  exact this

/-- Characterisation: Grothendieck equivalence is reflexive. -/
theorem isGrothendieckEquivalent_refl : IsGrothendieckEquivalent C C :=
  ⟨RingEquiv.refl _, fun i => ⟨i, rfl⟩, fun j => ⟨j, rfl⟩⟩

/-- Characterisation: Grothendieck equivalence is symmetric. -/
theorem isGrothendieckEquivalent_symm {D : Type u'} [Category.{v'} D] [Preadditive D]
    [MonoidalCategory D] (h : IsGrothendieckEquivalent C D) : IsGrothendieckEquivalent D C := by
  obtain ⟨e, h₁, h₂⟩ := h
  exact ⟨e.symm, h₂, fun i => by simpa only [RingEquiv.symm_symm] using h₁ i⟩

/-- Isomorphic objects have the same class. -/
theorem cls_iso {X Y : C} (e : X ≅ Y) : GrothendieckRing.cls X = GrothendieckRing.cls Y := by
  unfold GrothendieckRing.cls
  rw [congr_toSkeleton_of_iso e]

end K0

/-- Vector spaces over `ℚ`, with one simple object up to isomorphism. -/
abbrev VecQ := ModuleCat.{0} ℚ

/-- Modules over the zero ring, where every object is a zero object. -/
abbrev ZeroCat := ModuleCat.{0} PUnit.{1}

/-- The unit `ℚ` of `Vec_ℚ` is simple. -/
instance simpleUnitVecQ : Simple (𝟙_ VecQ) := inferInstanceAs (Simple (ModuleCat.of ℚ ℚ))

theorem isZero_zeroCat (X : ZeroCat) : IsZero X := by
  have := Module.subsingleton PUnit.{1} X
  exact ModuleCat.isZero_of_subsingleton X

/-- The zero category has no simple objects. -/
instance isEmpty_simpleClass_zeroCat : IsEmpty (SimpleClass ZeroCat) :=
  ⟨fun (i : SimpleClass ZeroCat) => by
    have : Simple i.1.out := i.2
    exact Simple.not_isZero i.1.out (isZero_zeroCat _)⟩

/-- `ℚ × ℚ^ℕ ≃ ℚ^ℕ`, the shift behind the Eilenberg swindle. -/
def swindleEquiv : (ℚ × (ℕ → ℚ)) ≃ₗ[ℚ] (ℕ → ℚ) :=
  (LinearEquiv.prodComm ℚ ℚ (ℕ → ℚ)) ≪≫ₗ
    (LinearEquiv.prodCongr (LinearEquiv.refl ℚ (ℕ → ℚ))
      (LinearEquiv.funUnique PUnit.{1} ℚ ℚ).symm) ≪≫ₗ
    (LinearEquiv.sumArrowLequivProdArrow ℕ PUnit.{1} ℚ ℚ).symm ≪≫ₗ
    LinearEquiv.funCongrLeft ℚ ℚ Equiv.natEquivNatSumPUnit

/-- `K₀` of the zero category is the zero ring. -/
theorem grothendieckRing_zeroCat_subsingleton : Subsingleton (GrothendieckRing ZeroCat) := by
  have h : (1 : GrothendieckRing ZeroCat) = 0 := by
    rw [← cls_tensorUnit]
    exact cls_of_isZero (isZero_zeroCat _)
  exact subsingleton_of_zero_eq_one h.symm

/-- Helper (Eilenberg swindle): `K₀` of all `ℚ`-vector spaces is the zero ring. -/
theorem grothendieckRing_vecQ_subsingleton : Subsingleton (GrothendieckRing VecQ) := by
  let W : VecQ := ModuleCat.of ℚ (ℕ → ℚ)
  have e : (ModuleCat.of ℚ ℚ ⊞ W : VecQ) ≅ W :=
    ModuleCat.biprodIsoProd _ _ ≪≫ swindleEquiv.toModuleIso
  have h1 := cls_biprod (ModuleCat.of ℚ ℚ : VecQ) W
  rw [cls_iso e] at h1
  have h0 : GrothendieckRing.cls (ModuleCat.of ℚ ℚ : VecQ) = 0 := by simpa using h1
  have h : (1 : GrothendieckRing VecQ) = 0 := by
    rw [← cls_tensorUnit]
    exact h0
  exact subsingleton_of_zero_eq_one h.symm

/-- Non-instance separating based from plain ring isomorphisms: the zero category and `Vec_ℚ` have
isomorphic (zero) Grothendieck rings but are not Grothendieck equivalent, since the simple class of
`Vec_ℚ` has no preimage. -/
theorem ringIso_but_not_grothendieckEquivalent :
    Nonempty (GrothendieckRing ZeroCat ≃+* GrothendieckRing VecQ) ∧
      ¬ IsGrothendieckEquivalent ZeroCat VecQ := by
  have := grothendieckRing_zeroCat_subsingleton
  have := grothendieckRing_vecQ_subsingleton
  refine ⟨⟨{
    toFun := fun _ => 0
    invFun := fun _ => 0
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _
    map_mul' := fun _ _ => Subsingleton.elim _ _
    map_add' := fun _ _ => Subsingleton.elim _ _ }⟩, ?_⟩
  rintro ⟨e, -, h2⟩
  obtain ⟨i, -⟩ := h2 SimpleClass.unit
  exact isEmptyElim i

/-- A diagonal matrix has an eigenvector for `r` iff `r` is a diagonal entry. -/
theorem exists_eigen_diagonal_iff {ι : Type*} [DecidableEq ι] (d : ι → ℝ) (r : ℝ) :
    (∃ x : ι → ℝ, x ≠ 0 ∧ ∀ i, ∑ᶠ j, Matrix.diagonal d i j * x j = r * x i) ↔ ∃ i, d i = r := by
  have key : ∀ (x : ι → ℝ) i, ∑ᶠ j, Matrix.diagonal d i j * x j = d i * x i := fun x i => by
    rw [finsum_eq_single _ i fun j hj => by simp only [Matrix.diagonal_apply_ne d (Ne.symm hj),
        zero_mul]]
    simp only [Matrix.diagonal_apply_eq]
  simp only [key]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact ⟨i, mul_right_cancel₀ hi (h i)⟩
  · rintro ⟨i, rfl⟩
    refine ⟨Pi.single i 1, fun h => by simpa using congr_fun h i, fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; rfl
    · simp only [ne_eq, hj, not_false_eq_true, Pi.single_eq_of_ne, mul_zero]

/-- The Frobenius–Perron root of the scalar matrix `c` (`c ≥ 0`) is `c`. -/
theorem perronRoot_diagonal_const {ι : Type*} [DecidableEq ι] [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) :
    Matrix.perronRoot (Matrix.diagonal fun _ : ι => c) = c := by
  have hs : {r : ℝ | 0 ≤ r ∧ ∃ x : ι → ℝ, x ≠ 0 ∧
      ∀ i, ∑ᶠ j, Matrix.diagonal (fun _ : ι => c) i j * x j = r * x i} = {c} := by
    ext r
    rw [Set.mem_ofPred_eq, exists_eigen_diagonal_iff, Set.mem_singleton_iff]
    simp only [exists_const]
    constructor
    · rintro ⟨-, rfl⟩; rfl
    · rintro rfl; exact ⟨hc, rfl⟩
  rw [Matrix.perronRoot, hs, csSup_singleton]

section FPdim

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

omit [MonoidalCategory C] in
/-- A simple object occurs once in any object isomorphic to it. -/
theorem multiplicity_of_iso {Z W : C} [Simple Z] [FiniteDimensional k (Z ⟶ Z)] (e : Z ≅ W) :
    Linear.multiplicity k Z W = 1 := by
  unfold Linear.multiplicity
  rw [← (Linear.homCongr k (Iso.refl Z) e).finrank_eq]
  have : Nontrivial (Z ⟶ Z) := ⟨⟨𝟙 Z, 0, id_nonzero Z⟩⟩
  exact Nat.div_self Module.finrank_pos

omit [MonoidalCategory C] in
/-- A simple object does not occur in a non-isomorphic simple object. -/
theorem multiplicity_of_not_iso [HasKernels C] {Z W : C} [Simple Z] [Simple W]
    (h : ¬ Nonempty (Z ≅ W)) : Linear.multiplicity k Z W = 0 := by
  have key : ∀ f : Z ⟶ W, f = 0 := fun f => by
    by_contra hf
    have := isIso_of_hom_simple hf
    exact h ⟨asIso f⟩
  have : Subsingleton (Z ⟶ W) := ⟨fun f g => by rw [key f, key g]⟩
  simp only [Linear.multiplicity, Module.finrank_zero_of_subsingleton, Nat.zero_div]

omit [Linear k C] [MonoidalCategory C] in
/-- Distinct classes of simple objects have non-isomorphic representatives. -/
theorem simpleClass_not_iso {Z Y : SimpleClass C} (h : Z ≠ Y) :
    ¬ Nonempty (Z.1.out ≅ Y.1.out) :=
  fun ⟨e⟩ => h <| Subtype.ext <| (_root_.Quotient.out_eq Z.1).symm.trans <|
    (_root_.Quotient.sound (show IsIsomorphic Z.1.out Y.1.out from ⟨e⟩)).trans
      (_root_.Quotient.out_eq Y.1)

/-- `FPdim(𝟙) = 1`. -/
theorem frobeniusPerronDim_tensorUnit [HasKernels C] [Simple (𝟙_ C)]
    (hfin : ∀ Z : C, Simple Z → FiniteDimensional k (Z ⟶ Z)) :
    frobeniusPerronDim k (𝟙_ C) = 1 := by
  classical
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit⟩
  have hM : (fun Z Y : SimpleClass C => (Linear.multiplicity k Z.1.out (𝟙_ C ⊗ Y.1.out) : ℝ)) =
      Matrix.diagonal fun _ => (1 : ℝ) := by
    funext Z Y
    have := Z.2
    have := Y.2
    have := hfin _ Z.2
    have : Simple (𝟙_ C ⊗ Y.1.out) := Simple.of_iso (λ_ _)
    by_cases hZY : Z = Y
    · subst hZY
      rw [Matrix.diagonal_apply_eq, multiplicity_of_iso k (λ_ _).symm, Nat.cast_one]
    · rw [Matrix.diagonal_apply_ne _ hZY, multiplicity_of_not_iso k, Nat.cast_zero]
      exact fun ⟨e'⟩ => simpleClass_not_iso hZY ⟨e' ≪≫ λ_ _⟩
  rw [frobeniusPerronDim, hM, perronRoot_diagonal_const zero_le_one]

/-- A zero object has `FPdim 0` (when some simple object exists). -/
theorem frobeniusPerronDim_of_isZero [MonoidalPreadditive C] [Nonempty (SimpleClass C)] {X : C}
    (hX : IsZero X) : frobeniusPerronDim k X = 0 := by
  classical
  have hM : (fun Z Y : SimpleClass C => (Linear.multiplicity k Z.1.out (X ⊗ Y.1.out) : ℝ)) =
      Matrix.diagonal fun _ => (0 : ℝ) := by
    funext Z Y
    have : Subsingleton (Z.1.out ⟶ X ⊗ Y.1.out) := ⟨fun f g => by
      have h0 : 𝟙 (X ⊗ Y.1.out) = 0 := by
        rw [← id_whiskerRight, hX.eq_of_src (𝟙 X) 0, MonoidalPreadditive.zero_whiskerRight]
      rw [← Category.comp_id f, ← Category.comp_id g, h0, comp_zero, comp_zero]⟩
    rw [Matrix.diagonal_zero, Matrix.zero_apply]
    simp only [Linear.multiplicity, Module.finrank_zero_of_subsingleton, Nat.zero_div,
        CharP.cast_eq_zero]
  rw [frobeniusPerronDim, hM, perronRoot_diagonal_const le_rfl]

/-- Characterisation: if `dim Hom(X^{⊗n}, 𝟙) = cⁿ` for all large `n`, then `d_X = c`. -/
theorem asymptoticDim_eq_of_eventually (X : C) (c : ℕ)
    (h : ∀ᶠ n in Filter.atTop,
      Module.finrank k (tensorList (List.replicate n X) ⟶ 𝟙_ C) = c ^ n) :
    asymptoticDim k X = c := by
  unfold asymptoticDim
  refine IsLeast.csInf_eq ⟨⟨Nat.cast_nonneg c, h.mono fun n hn => by rw [hn, Nat.cast_pow]⟩, ?_⟩
  rintro r ⟨hr, hev⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨n, ⟨h₁, h₂⟩, h₃⟩ := ((hev.and h).and (Filter.eventually_ge_atTop 1)).exists
  rw [h₂, Nat.cast_pow] at h₁
  exact absurd h₁ (not_le.2 (pow_lt_pow_left₀ hlt hr (by omega)))

omit [Preadditive C] [Linear k C] in
/-- `𝟙^{⊗n} ≅ 𝟙`. -/
def replicateUnitIso : (n : ℕ) → tensorList (List.replicate n (𝟙_ C)) ≅ 𝟙_ C
  | 0 => Iso.refl _
  | 1 => Iso.refl _
  | n + 2 => whiskerLeftIso (𝟙_ C) (replicateUnitIso (n + 1)) ≪≫ λ_ (𝟙_ C)

/-- The vacuum has quantum dimension `d_𝟙 = 1` (when `End(𝟙) = k`). -/
theorem asymptoticDim_tensorUnit (h1 : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1) :
    asymptoticDim k (𝟙_ C) = 1 := by
  have := asymptoticDim_eq_of_eventually k (𝟙_ C) 1 (Filter.Eventually.of_forall fun n => by
    rw [one_pow, ← h1]
    exact (Linear.homCongr k (replicateUnitIso (C := C) n) (Iso.refl _)).finrank_eq)
  simpa using this

end FPdim

/-- Super lines (trivial twist) are integral: `d_even = 1`, `d_odd = -1`. -/
theorem hasIntegralQdim_super : HasIntegralQdim ℂ (Ln (ZMod 2)) :=
  fun X _ => ⟨sz X.as (-X.as), qdim_super X.as⟩

/-- Non-instance of the positive reading: the integer witnessing `d_odd` is `-1`, not in `ℕ`. -/
theorem qdim_super_odd_int (n : ℤ) (h : qdim ℂ (⟨1⟩ : Ln (ZMod 2)) = n) : n = -1 := by
  rw [qdim_super, show sz 1 (-1) = -1 from by decide] at h
  exact_mod_cast h.symm

/-- A copy of `ZMod 2`, so that the lines graded by it carry the trivial braiding. -/
def Z2 : Type := ZMod 2

/-- `Z2` is the group `ℤ/2`. -/
instance : AddCommGroup Z2 := inferInstanceAs (AddCommGroup (ZMod 2))

/-- The trivial (symmetric) braiding, that of `Rep(ℤ/2)` on its two characters. -/
noncomputable instance braidedT : BraidedCategory (Ln Z2) :=
  braided (fun _ _ => 1) (fun _ _ => one_ne_zero) (fun _ _ _ => (mul_one 1).symm)
    (fun _ _ _ => (mul_one 1).symm)

@[simp] theorem v_braidingT (X Y : Ln Z2) : v (β_ X Y).hom = 1 := rfl

/-- `Rep(ℤ/2)` (its characters) with the trivial twist is a ribbon category. -/
noncomputable instance ribbonT : RibbonCategory (Ln Z2) where
  twist X := Iso.refl X
  twist_naturality f := by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  twist_tensor X Y := hom_ext (by
    show (1 : ℂ) = 1 * (1 * (1 * 1))
    simp only [mul_one])
  twist_rightDual X := by simp only [Iso.refl_hom, rightAdjointMate_id]

@[simp] theorem v_twistT (X : Ln Z2) : v (BalancedCategory.twist X).hom = 1 := rfl

theorem qdim_repZ2 (X : Ln Z2) : qdim ℂ X = 1 := by
  rw [qdim, scalar_eq]
  simp only [dim, canonicalPivotal, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_inv,
    v_leftUnitor_hom, v_associator_inv, v_coev_right, v_ev_right, v_braidingT, v_twistT,
    mul_one]

/-- Test (`Rep(G)` for `G = ℤ/2`): with the trivial braiding and twist both characters have
`d = 1`, their dimension, so the category is integral. -/
theorem hasIntegralQdim_repZ2 : HasIntegralQdim ℂ (Ln Z2) :=
  fun X _ => ⟨1, by rw [qdim_repZ2, Int.cast_one]⟩

section Unknot

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C] [IsAbsolutelySimple k (𝟙_ C)]

/-- Agreement (`d_a` is the invariant of the unknot coloured `a`): for a label `a ∈ Π_C`, the
graphical-calculus value of the unknot coloured `V_a = a.1.out`, the closed loop
`𝟙 → V_a ⊗ V_a* → V_a** ⊗ V_a* → 𝟙` closed with the canonical pivotal structure, is `c • 𝟙_𝟙`
exactly for `c = qdim k V_a`.
Catalogue: qt-not-quantum-dimension-2. -/
theorem qdim_unknot_agreement (a : SimpleClass C) (c : k) :
    c • 𝟙 (𝟙_ C) = η_ a.1.out (a.1.out)ᘁ ≫ canonicalPivotal a.1.out ▷ (a.1.out)ᘁ ≫
      ε_ (a.1.out)ᘁ ((a.1.out)ᘁ)ᘁ ↔ c = qdim k a.1.out := by
  have hq : qdim k a.1.out • 𝟙 (𝟙_ C) = η_ a.1.out (a.1.out)ᘁ ≫
      canonicalPivotal a.1.out ▷ (a.1.out)ᘁ ≫ ε_ (a.1.out)ᘁ ((a.1.out)ᘁ)ᘁ := by
    have hs := Classical.choose_spec
      (IsAbsolutelySimple.surjective_algebraMap (k := k) (X := 𝟙_ C) (dim a.1.out))
    rw [Algebra.algebraMap_eq_smul_one] at hs
    exact hs
  constructor
  · intro h
    by_contra hne
    have h2 : (c - qdim k a.1.out) • 𝟙 (𝟙_ C) = 0 := by rw [sub_smul, h, hq, sub_self]
    have h3 := congrArg ((c - qdim k a.1.out)⁻¹ • ·) h2
    simp only [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul, smul_zero] at h3
    exact id_nonzero (𝟙_ C) h3
  · rintro rfl
    exact hq

end Unknot

/-- An absolutely simple object has a one-dimensional endomorphism space,
`End X = k · 𝟙_X`. -/
theorem finrank_end_of_isAbsolutelySimple {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] (X : C) [IsAbsolutelySimple k X] : Module.finrank k (X ⟶ X) = 1 := by
  refine (finrank_eq_one_iff_of_nonzero' (𝟙 X) (id_nonzero X)).2 fun f => ?_
  obtain ⟨c, hc⟩ := IsAbsolutelySimple.surjective_algebraMap (k := k) (X := X) f
  refine ⟨c, ?_⟩
  rw [← hc, Algebra.algebraMap_eq_smul_one]
  rfl

omit [AddCommGroup G] in
/-- Every graded line is absolutely simple over `ℂ`, its endomorphisms being scalars. -/
theorem isAbsolutelySimple_ln (X : Ln G) : IsAbsolutelySimple ℂ X where
  toSimple := simple X
  surjective_algebraMap f :=
    ⟨v f, hom_ext (by rw [Algebra.algebraMap_eq_smul_one]; exact mul_one (v f))⟩

/-- Characterisation (Kitaev's vacuum `1 ∈ M` is a unit of the fusion rules, right side): for an
absolutely simple `V_a`, `N^a_{a,1} = dim_k Hom(V_a, V_a ⊗ V_1) = 1`, since `V_a ⊗ V_1 ≅ V_a` by
the right unitor and `End V_a = k`.
Catalogue: qt-def-vacuum-sector-trivial-anyon. -/
theorem fusionCoeff_unit_right {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [Linear k C] [Simple (𝟙_ C)] (a : SimpleClass C)
    [IsAbsolutelySimple k a.1.out] :
    fusionCoeff k a SimpleClass.unit a = 1 := by
  unfold fusionCoeff
  obtain ⟨e⟩ := unit_out_iso (C := C)
  rw [(Linear.homCongr k (Iso.refl _) (whiskerLeftIso _ e ≪≫ ρ_ _)).finrank_eq]
  exact finrank_end_of_isAbsolutelySimple k _

/-- Characterisation (Kitaev's vacuum `1 ∈ M` is a unit of the fusion rules, left side): for an
absolutely simple `V_a`, `N^a_{1,a} = dim_k Hom(V_a, V_1 ⊗ V_a) = 1`, since `V_1 ⊗ V_a ≅ V_a` by
the left unitor and `End V_a = k`.
Catalogue: qt-def-vacuum-sector-trivial-anyon. -/
theorem fusionCoeff_unit_left {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [Linear k C] [Simple (𝟙_ C)] (a : SimpleClass C)
    [IsAbsolutelySimple k a.1.out] :
    fusionCoeff k SimpleClass.unit a a = 1 := by
  rw [fusionCoeff_unit_left_self k a]
  exact finrank_end_of_isAbsolutelySimple k _

/-- On graded lines the vacuum label fuses trivially on both sides,
`N^g_{g,1} = N^g_{1,g} = 1` for every degree `g`.
Catalogue: qt-def-vacuum-sector-trivial-anyon. -/
theorem fusionCoeff_unit_ln (g : G) :
    fusionCoeff ℂ (simpleClassEquiv g) SimpleClass.unit (simpleClassEquiv g) = 1 ∧
      fusionCoeff ℂ SimpleClass.unit (simpleClassEquiv g) (simpleClassEquiv g) = 1 := by
  have := isAbsolutelySimple_ln (simpleClassEquiv g).1.out
  exact ⟨fusionCoeff_unit_right ℂ _, fusionCoeff_unit_left ℂ _⟩

/-- Characterisation (Kitaev's vacuum `1 ∈ M` is a unit of the fusion rules on both sides), from
a one-dimensional `End V_a` alone, with no absolute simplicity asked:
`N^a_{a,1} = N^a_{1,a} = 1`, since `V_a ⊗ V_1 ≅ V_a ≅ V_1 ⊗ V_a` by the unitors.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.2, unnumbered, pp. 68–69.
Catalogue: qt-def-vacuum-sector-trivial-anyon. -/
theorem fusionCoeff_unit_of_finrank_end {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [Linear k C] [Simple (𝟙_ C)] (a : SimpleClass C)
    (h : Module.finrank k (a.1.out ⟶ a.1.out) = 1) :
    fusionCoeff k a SimpleClass.unit a = 1 ∧ fusionCoeff k SimpleClass.unit a a = 1 := by
  refine ⟨?_, (fusionCoeff_unit_left_self k a).trans h⟩
  unfold fusionCoeff
  obtain ⟨e⟩ := unit_out_iso (C := C)
  rw [(Linear.homCongr k (Iso.refl _) (whiskerLeftIso _ e ≪≫ ρ_ _)).finrank_eq]
  exact h

/-- On `Vec_{ℤ/3}`-lines the one-dimensional `End V_1` alone gives
`N^1_{1,0} = N^1_{0,1} = 1`.
Catalogue: qt-def-vacuum-sector-trivial-anyon. -/
theorem fusionCoeff_unit_of_finrank_end_zmod3 :
    fusionCoeff ℂ (simpleClassEquiv (1 : ZMod 3)) SimpleClass.unit (simpleClassEquiv 1) = 1 ∧
      fusionCoeff ℂ SimpleClass.unit (simpleClassEquiv (1 : ZMod 3)) (simpleClassEquiv 1) = 1 :=
  fusionCoeff_unit_of_finrank_end ℂ _ (by rw [finrank_hom_ln, if_pos rfl])

section IntegralCharZero

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] [Preadditive C] [Linear k C]
  [IsAbsolutelySimple k (𝟙_ C)]

/-- Degenerate case, over a field of characteristic `0`: with no simple object, a ribbon
category is integral. -/
theorem hasIntegralQdim_of_no_simple_charZero [CharZero k] (h : ∀ X : C, ¬ Simple X) :
    HasIntegralQdim k C :=
  fun X hX => absurd hX (h X)

/-- Characterisation, over a field of characteristic `0`: in an integral ribbon category every
simple object has quantum dimension the image of an integer. -/
theorem hasIntegralQdim_exists_int_charZero [CharZero k] (hC : HasIntegralQdim k C) (X : C)
    [Simple X] : ∃ n : ℤ, qdim k X = n :=
  hC X inferInstance

end IntegralCharZero

omit [AddCommGroup G] in
/-- Graded lines are also `ℝ`-linear, by restriction of scalars. -/
instance linearReal : Linear ℝ (Ln G) where
  homModule X Y := inferInstanceAs (Module ℝ (homSub X Y))
  smul_comp _ _ _ c f g := hom_ext (mul_assoc (c : ℂ) (v f) (v g))
  comp_smul _ _ _ f c g := hom_ext (mul_left_comm (v f) (c : ℂ) (v g))

omit [AddCommGroup G] in
/-- Over `ℝ`, `dim Hom(⟨a⟩, ⟨b⟩)` is `2` if `a = b` and `0` otherwise. -/
theorem finrank_real_hom_ln [DecidableEq G] (X Y : Ln G) :
    Module.finrank ℝ (X ⟶ Y) = if X.as = Y.as then 2 else 0 := by
  by_cases h : X.as = Y.as
  · rw [if_pos h]
    let e : (X ⟶ Y) ≃ₗ[ℝ] ℂ :=
      { toFun := v
        invFun := fun z => ofEq h z
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [e.finrank_eq, Complex.finrank_real_complex]
  · rw [if_neg h]
    have : Subsingleton (X ⟶ Y) :=
      ⟨fun f g => hom_ext ((v_eq_zero f h).trans (v_eq_zero g h).symm)⟩
    exact Module.finrank_zero_of_subsingleton

/-- Test (the fusion rule is a dimension of `Hom`, not a multiplicity): regarded over `ℝ`, a
graded line has `End V_g = ℂ` of real dimension `2`, so `N^g_{1,g} = 2`, where dividing by
`dim End V_g` would give `1`. -/
theorem fusionCoeff_real_ln (g : G) :
    fusionCoeff ℝ SimpleClass.unit (simpleClassEquiv g) (simpleClassEquiv g) = 2 := by
  classical
  have h0 : (SimpleClass.unit (C := Ln G)).1.out.as = 0 := out_as 0
  simp only [fusionCoeff, finrank_real_hom_ln, tensorObj_as, cls_out_as, h0, zero_add, if_true]

section FusionSpace

/-- Test (graded lines, the pointed anyon model on `G`): `V^c_{ab}` is a line when `a + b = c`
and zero otherwise. -/
theorem finrank_fusionSpace_ln {G : Type} [AddMonoid G] [DecidableEq G] (a b c : G) :
    Module.finrank ℂ (fusionSpace (⟨a⟩ : Ln G) ⟨b⟩ ⟨c⟩) = if a + b = c then 1 else 0 :=
  finrank_hom_ln _ _

/-- Test (the `ℤ/2` fusion rules, those of the semion): `V^0_{11}` is a line and
`V^1_{11} = 0`. -/
theorem finrank_fusionSpace_zmod2 :
    Module.finrank ℂ (fusionSpace (⟨1⟩ : Ln (ZMod 2)) ⟨1⟩ ⟨0⟩) = 1 ∧
      Module.finrank ℂ (fusionSpace (⟨1⟩ : Ln (ZMod 2)) ⟨1⟩ ⟨1⟩) = 0 := by
  rw [finrank_fusionSpace_ln, finrank_fusionSpace_ln]
  decide

/-- On the chosen simple objects of graded lines, `dim V^c_{ab}` is the fusion rule
`N^c_{ab}`. -/
theorem finrank_fusionSpace_eq_fusionCoeff_ln {G : Type} [AddMonoid G] [DecidableEq G]
    (a b c : G) :
    Module.finrank ℂ (fusionSpace (simpleClassEquiv a).1.out (simpleClassEquiv b).1.out
      (simpleClassEquiv c).1.out) =
      fusionCoeff ℂ (simpleClassEquiv a) (simpleClassEquiv b) (simpleClassEquiv c) := by
  rw [fusionCoeff_ln]
  simp only [finrank_hom_ln, tensorObj_as, cls_out_as, eq_comm]

/-- Non-example (the direction matters): for types under the cartesian product, with `a = c` a
point and `b` empty, `V^c_{ab}` contains the projection, while there is no map `c ⟶ a ⊗ b`. -/
theorem fusionSpace_type_direction :
    Nonempty (fusionSpace (C := Type) PUnit PEmpty PUnit) ∧
      IsEmpty ((PUnit : Type) ⟶ (PUnit : Type) ⊗ (PEmpty : Type)) :=
  ⟨⟨TypeCat.ofHom fun _ => PUnit.unit⟩, ⟨fun f => ((ConcreteCategory.hom f) PUnit.unit).2.elim⟩⟩

/-- Characterisation: in a braided category the braiding identifies `V^c_{ab}` with
`V^c_{ba}`. -/
theorem fusionSpace_braiding {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (a b c : C) :
    Nonempty (fusionSpace a b c ≃ fusionSpace b a c) :=
  ⟨Iso.homCongr (β_ a b) (Iso.refl c)⟩

end FusionSpace

section Noncommutative

/-- The symmetric group `S₃`, written additively, as a monoid of degrees; the lines
graded by it are the simple objects of `Vec_{S₃}`. -/
abbrev S3 : Type := Additive (Equiv.Perm (Fin 3))

/-- The transposition `s = (0 1)`. -/
def s01 : S3 := Additive.ofMul (Equiv.swap 0 1)

/-- The transposition `t = (1 2)`. -/
def s12 : S3 := Additive.ofMul (Equiv.swap 1 2)

theorem s01_add_s12_ne : s01 + s12 ≠ s12 + s01 := by decide

/-- Test (a non-commutative example: the order of the two lower labels): on the lines graded by
`S₃`, `N^{st}_{s,t} = 1` while `N^{st}_{t,s} = 0`. -/
theorem fusionCoeff_perm3 :
    fusionCoeff ℂ (simpleClassEquiv s01) (simpleClassEquiv s12) (simpleClassEquiv (s01 + s12)) =
        1 ∧
      fusionCoeff ℂ (simpleClassEquiv s12) (simpleClassEquiv s01) (simpleClassEquiv (s01 + s12)) =
        0 := by
  rw [fusionCoeff_ln, fusionCoeff_ln, if_pos rfl, if_neg s01_add_s12_ne]
  exact ⟨rfl, rfl⟩

/-- Test (the same example): `N_a` is the matrix of the tensor product with `a` on the left,
`(N_s)_{st,t} = 1` while `(N_t)_{st,s} = 0`. -/
theorem fusionMatrix_perm3 :
    fusionMatrix ℂ (simpleClassEquiv s01) (simpleClassEquiv (s01 + s12)) (simpleClassEquiv s12) =
        1 ∧
      fusionMatrix ℂ (simpleClassEquiv s12) (simpleClassEquiv (s01 + s12)) (simpleClassEquiv s01) =
        0 :=
  fusionCoeff_perm3

/-- Test (the same example, the order of `a` and `b`): `V^{st}_{s,t}` is not zero, while
`V^{st}_{t,s}` has the zero morphism alone. -/
theorem fusionSpace_perm3 :
    Nontrivial (fusionSpace (⟨s01⟩ : Ln S3) ⟨s12⟩ ⟨s01 + s12⟩) ∧
      Subsingleton (fusionSpace (⟨s12⟩ : Ln S3) ⟨s01⟩ ⟨s01 + s12⟩) :=
  ⟨⟨ofEq rfl 1, ofEq rfl 0, fun h => one_ne_zero (congrArg v h)⟩, ⟨fun f g => hom_ext
    ((v_eq_zero f s01_add_s12_ne.symm).trans (v_eq_zero g s01_add_s12_ne.symm).symm)⟩⟩

variable {G : Type} [AddMonoid G] [Fintype G] [DecidableEq G]

/-- On graded lines with finitely many degrees, `N_a N_b = N_{a+b}`. -/
theorem fusionMatrix_mul_ln (a b : G) :
    letI : Fintype (SimpleClass (Ln G)) := Fintype.ofEquiv G simpleClassEquiv
    fusionMatrix ℂ (simpleClassEquiv a) * fusionMatrix ℂ (simpleClassEquiv b) =
      fusionMatrix ℂ (simpleClassEquiv (a + b)) := by
  letI : Fintype (SimpleClass (Ln G)) := Fintype.ofEquiv G simpleClassEquiv
  ext l j
  obtain ⟨c, rfl⟩ := simpleClassEquiv.surjective l
  obtain ⟨d, rfl⟩ := simpleClassEquiv.surjective j
  rw [Matrix.mul_apply, ← Equiv.sum_comp simpleClassEquiv]
  simp only [fusionMatrix_ln]
  rw [Finset.sum_eq_single (b + d) (fun m _ hm => by rw [if_neg hm, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, mul_one, add_assoc]

/-- Test (the fusion rules are the structure constants of the fusion matrices):
`N_a N_b = ∑_c N^c_{a,b} N_c` on graded lines with finitely many degrees. -/
theorem fusionMatrix_mul_eq_sum_ln (a b : G) :
    letI : Fintype (SimpleClass (Ln G)) := Fintype.ofEquiv G simpleClassEquiv
    fusionMatrix ℂ (simpleClassEquiv a) * fusionMatrix ℂ (simpleClassEquiv b) =
      ∑ c : G, fusionCoeff ℂ (simpleClassEquiv a) (simpleClassEquiv b) (simpleClassEquiv c) •
        fusionMatrix ℂ (simpleClassEquiv c) := by
  rw [fusionMatrix_mul_ln]
  simp only [fusionCoeff_ln, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

/-- Test (the fusion rules are the structure constants of `K₀` in the classes of the simple
objects): `[⟨a⟩][⟨b⟩] = ∑_c N^c_{a,b} [⟨c⟩]` on graded lines with finitely many degrees. -/
theorem cls_mul_ln (a b : G) :
    GrothendieckRing.cls (⟨a⟩ : Ln G) * GrothendieckRing.cls (⟨b⟩ : Ln G) =
      ∑ c : G, (fusionCoeff ℂ (simpleClassEquiv a) (simpleClassEquiv b) (simpleClassEquiv c) :
        GrothendieckRing (Ln G)) * GrothendieckRing.cls (⟨c⟩ : Ln G) := by
  simp only [fusionCoeff_ln, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← cls_tensor]
  rfl

/-- For commuting degrees the fusion matrices commute. -/
theorem fusionMatrix_mul_comm_ln {G : Type} [AddCommMonoid G] [Fintype G] [DecidableEq G]
    (a b : G) :
    letI : Fintype (SimpleClass (Ln G)) := Fintype.ofEquiv G simpleClassEquiv
    fusionMatrix ℂ (simpleClassEquiv a) * fusionMatrix ℂ (simpleClassEquiv b) =
      fusionMatrix ℂ (simpleClassEquiv b) * fusionMatrix ℂ (simpleClassEquiv a) := by
  rw [fusionMatrix_mul_ln, fusionMatrix_mul_ln, add_comm]

/-- On the lines graded by `S₃` the fusion matrices of `s` and `t` do not commute. -/
theorem fusionMatrix_mul_perm3_ne :
    letI : Fintype (SimpleClass (Ln S3)) := Fintype.ofEquiv S3 simpleClassEquiv
    fusionMatrix ℂ (simpleClassEquiv s01) * fusionMatrix ℂ (simpleClassEquiv s12) ≠
      fusionMatrix ℂ (simpleClassEquiv s12) * fusionMatrix ℂ (simpleClassEquiv s01) := by
  intro h
  rw [fusionMatrix_mul_ln, fusionMatrix_mul_ln] at h
  have h1 := congrFun (congrFun h (simpleClassEquiv (s01 + s12))) (simpleClassEquiv 0)
  rw [fusionMatrix_ln, fusionMatrix_ln, if_pos (add_zero _).symm,
    if_neg (by rw [add_zero]; exact s01_add_s12_ne)] at h1
  exact one_ne_zero h1

end Noncommutative

/-- Characterisation (the link with `TensorCat.fusionMatrix`): in a fusion category over an
algebraically closed field the two fusion matrices have the same entries, at classes with
isomorphic representatives. -/
theorem fusionMatrix_eq_tensorCat {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [IsAlgClosed k] [Linear k C] [TensorCat.IsFusion k C]
    (i l j : SimpleClass C) (y w z : TensorCat.SimpleClass C) (ei : i.1.out ≅ y.out)
    (el : l.1.out ≅ w.out) (ej : j.1.out ≅ z.out) :
    TensorCat.fusionMatrix k ℕ y w z = fusionMatrix k i l j :=
  (Nat.cast_id _).trans (Linear.homCongr k el (tensorIso ei ej)).finrank_eq.symm

section K0Presentation

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The identity map, as a ring isomorphism onto `TensorCat.GrothendieckRing C`: the two
rings are the same quotient of the monoid ring of the isomorphism classes. -/
def toTensorCat : GrothendieckRing C ≃+* TensorCat.GrothendieckRing C :=
  RingEquiv.refl (RingQuot (grothendieckRel C))

/-- Link (the two Grothendieck rings of the library): `K₀(C)` is `TensorCat.GrothendieckRing C`,
by a ring isomorphism that carries the class `[X]` to `TensorCat.GrothendieckRing.mk X`. -/
theorem exists_ringEquiv_tensorCat :
    ∃ e : GrothendieckRing C ≃+* TensorCat.GrothendieckRing C,
      ∀ X : C, e (GrothendieckRing.cls X) = TensorCat.GrothendieckRing.mk X :=
  ⟨toTensorCat, fun _ => rfl⟩

/-- Characterisation: the class is additive on short exact sequences, `[Y] = [X] + [Z]` for
`0 ⟶ X ⟶ Y ⟶ Z ⟶ 0`. -/
theorem cls_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    GrothendieckRing.cls S.X₂ = GrothendieckRing.cls S.X₁ + GrothendieckRing.cls S.X₃ :=
  TensorCat.GrothendieckRing.mk_shortExact hS

/-- Characterisation (the universal property, which determines the ring and the classes): a
function on objects with values in a ring that is constant on isomorphism classes, sends `⊗` to
the product and the unit object to `1`, and is additive on short exact sequences, factors through
`X ↦ [X]` by exactly one ring homomorphism. -/
theorem existsUnique_ringHom {R : Type*} [Ring R] (φ : C → R)
    (hiso : ∀ X Y : C, Nonempty (X ≅ Y) → φ X = φ Y) (hunit : φ (𝟙_ C) = 1)
    (hmul : ∀ X Y : C, φ (X ⊗ Y) = φ X * φ Y)
    (hadd : ∀ S : ShortComplex C, S.ShortExact → φ S.X₂ = φ S.X₁ + φ S.X₃) :
    ∃! f : GrothendieckRing C →+* R, ∀ X : C, f (GrothendieckRing.cls X) = φ X := by
  let ψ : Skeleton C →* R :=
    { toFun := _root_.Quotient.lift φ fun X Y h => hiso X Y h
      map_one' := by
        rw [Skeleton.one_eq]
        exact hunit
      map_mul' := by
        intro x y
        induction x using _root_.Quotient.inductionOn with
        | _ X =>
          induction y using _root_.Quotient.inductionOn with
          | _ Y =>
            rw [show (toSkeleton X * toSkeleton Y : Skeleton C) = toSkeleton (X ⊗ Y) from
              (Skeleton.toSkeleton_tensorObj X Y).symm]
            exact hmul X Y }
  exact ⟨TensorCat.GrothendieckRing.liftRingHom ψ fun S hS => hadd S hS,
    fun X => TensorCat.GrothendieckRing.liftRingHom_mk ψ _ X,
    fun g hg => TensorCat.GrothendieckRing.ringHom_ext fun X =>
      (hg X).trans (TensorCat.GrothendieckRing.liftRingHom_mk ψ _ X).symm⟩

/-- The source's notion back (the Grothendieck group `Gr(C)`, multiplied by `[X][Y] = [X ⊗ Y]`):
when the tensor product is additive and exact in each variable, as in a multiring category, the
additive group of `K₀(C)` is the Grothendieck group of `C`: a function on objects with values in
an abelian group that is constant on isomorphism classes and additive on short exact sequences
factors through `X ↦ [X]` by exactly one additive map. -/
theorem existsUnique_addMonoidHom_of_exact_tensor [MonoidalPreadditive C]
    [∀ U : C, PreservesFiniteLimits (tensorLeft U)]
    [∀ U : C, PreservesFiniteColimits (tensorLeft U)]
    [∀ V : C, PreservesFiniteLimits (tensorRight V)]
    [∀ V : C, PreservesFiniteColimits (tensorRight V)]
    {A : Type*} [AddCommGroup A] (φ : C → A)
    (hiso : ∀ X Y : C, Nonempty (X ≅ Y) → φ X = φ Y)
    (hadd : ∀ S : ShortComplex C, S.ShortExact → φ S.X₂ = φ S.X₁ + φ S.X₃) :
    ∃! f : GrothendieckRing C →+ A, ∀ X : C, f (GrothendieckRing.cls X) = φ X := by
  obtain ⟨m, hm⟩ := TensorCat.GrothendieckRing.exists_addMonoidHom_of_shortExact φ hiso
    fun S hS U V => hadd _ ((hS.map_of_exact (tensorLeft U)).map_of_exact (tensorRight V))
  exact ⟨m, hm, fun g hg => TensorCat.GrothendieckRing.addMonoidHom_ext fun X =>
    (hg X).trans (hm X).symm⟩

end K0Presentation

section Values

/-- Test (the basic multiring category, which is also fusion): the Grothendieck ring of the
finite-dimensional vector spaces over a field is `ℤ`, the class of a space being its dimension. -/
theorem exists_ringEquiv_int_fgModuleCat :
    ∃ e : GrothendieckRing (FGModuleCat.{w} k) ≃+* ℤ,
      ∀ V : FGModuleCat.{w} k, e (GrothendieckRing.cls V) = (Module.finrank k V : ℤ) :=
  ⟨toTensorCat.trans (TensorCat.GrothendieckRing.intEquivFGModuleCat k).symm,
    fun V => TensorCat.GrothendieckRing.intEquivFGModuleCat_symm_mk k V⟩

/-- Two finite-dimensional vector spaces have the same class exactly when they have the
same dimension; so a plane and a line have different classes, and the class of a plane is twice
the class of a line. -/
theorem cls_fgModuleCat_eq_iff (V W : FGModuleCat.{w} k) :
    GrothendieckRing.cls V = GrothendieckRing.cls W ↔
      Module.finrank k V = Module.finrank k W := by
  obtain ⟨e, he⟩ := exists_ringEquiv_int_fgModuleCat k
  constructor
  · intro h
    have h' := congrArg e h
    rw [he, he] at h'
    exact_mod_cast h'
  · intro h
    apply e.injective
    rw [he, he, h]

/-- Test (pointed fusion categories): for every group `Γ`, field `k` and 3-cocycle `ω`, the
Grothendieck ring of `Vec_Γ^ω` is the group ring `ℤ[Γ]`, a group element going to the class of
the one-dimensional object of its degree. The product of classes follows the order of the tensor
product: it is not commutative when `Γ` is not. -/
theorem exists_ringEquiv_monoidAlgebra_vecG {Γ : Type v} [Group Γ]
    (ω : groupCohomology.mulCocycles₃ Γ kˣ) :
    ∃ e : MonoidAlgebra ℤ Γ ≃+* GrothendieckRing (TensorCat.VecG k ω),
      ∀ g : Γ, e (MonoidAlgebra.of ℤ Γ g) =
        GrothendieckRing.cls (TensorCat.VecG.single k ω g) := by
  obtain ⟨e, he, -⟩ := TensorCat.VecG.exists_ringEquiv_grothendieckRing k ω
  exact ⟨e.trans toTensorCat.symm, he⟩

/-- Characterisation (a `ℤ₊`-ring with unit `[𝟙]`, free on the simple classes): in a semisimple
multitensor category, such as a multifusion category, the classes of representatives of the
isomorphism classes of simple objects form a basis of `K₀(C)` over `ℤ` in which the products of
basis elements and the unit `1 = [𝟙]` have non-negative coordinates. -/
theorem exists_basis_isZPlusRing {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [TensorCat.IsMultitensor k C] [TensorCat.IsSemisimple C] :
    ∃ b : Module.Basis (TensorCat.SimpleClass C) ℤ (GrothendieckRing C),
      (∀ a, b a = GrothendieckRing.cls a.out) ∧ IsZPlusRing b := by
  obtain ⟨b, hb⟩ := TensorCat.GrothendieckRing.exists_basis_simpleClass k (C := C)
  refine ⟨b, hb, TensorCat.GrothendieckRing.isZPlusRing_of_range_eq k C b ?_⟩
  rw [← TensorCat.GrothendieckRing.range_mk_out_eq_simpleClasses (C := C)]
  exact congrArg Set.range (funext hb)

end Values

section Equivalence

universe v'' u''

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [MonoidalCategory D]

/-- Characterisation (the choice of the representatives `V_i` does not matter): the classes of
the chosen representatives are the classes of all the simple objects. -/
theorem range_cls_out :
    Set.range (fun i : SimpleClass C => GrothendieckRing.cls i.1.out) =
      {x | ∃ X : C, Simple X ∧ x = GrothendieckRing.cls X} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.1.out, i.2, rfl⟩
  · rintro ⟨X, hX, rfl⟩
    have e : (_root_.Quotient.mk (isIsomorphicSetoid C) X).out ≅ X :=
      Nonempty.some (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) X)
    exact ⟨⟨_root_.Quotient.mk _ X, Simple.of_iso e⟩, cls_iso e⟩

/-- Characterisation (an isomorphism of based rings): `C` and `D` are Grothendieck equivalent
exactly when some ring isomorphism `K₀(C) ≅ K₀(D)` maps the set of classes of simple objects of
`C` onto the set of classes of simple objects of `D`. -/
theorem isGrothendieckEquivalent_iff_image :
    IsGrothendieckEquivalent C D ↔
      ∃ e : GrothendieckRing C ≃+* GrothendieckRing D,
        e '' {x | ∃ X : C, Simple X ∧ x = GrothendieckRing.cls X} =
          {y | ∃ Y : D, Simple Y ∧ y = GrothendieckRing.cls Y} := by
  rw [← range_cls_out, ← range_cls_out]
  constructor
  · rintro ⟨e, h₁, h₂⟩
    refine ⟨e, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      obtain ⟨j, hj⟩ := h₁ i
      exact ⟨j, hj.symm⟩
    · rintro _ ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := h₂ j
      exact ⟨_, ⟨i, rfl⟩, (congrArg e hi.symm).trans (e.apply_symm_apply _)⟩
  · rintro ⟨e, he⟩
    refine ⟨e, fun i => ?_, fun j => ?_⟩
    · have hmem : e (GrothendieckRing.cls i.1.out) ∈
          Set.range fun j : SimpleClass D => GrothendieckRing.cls j.1.out := by
        rw [← he]
        exact ⟨_, ⟨i, rfl⟩, rfl⟩
      obtain ⟨j, hj⟩ := hmem
      exact ⟨j, hj.symm⟩
    · have hmem : GrothendieckRing.cls j.1.out ∈
          e '' Set.range fun i : SimpleClass C => GrothendieckRing.cls i.1.out := by
        rw [he]
        exact ⟨j, rfl⟩
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hmem
      exact ⟨i, (congrArg e.symm hi.symm).trans (e.symm_apply_apply _)⟩

/-- Link (the relation of the same name on `TensorCat.GrothendieckRing`): the two relations
agree on every pair of preadditive monoidal categories. -/
theorem isGrothendieckEquivalent_iff_tensorCat :
    IsGrothendieckEquivalent C D ↔ TensorCat.IsGrothendieckEquivalent C D :=
  isGrothendieckEquivalent_iff_image

/-- Link (the based form `TensorCat.IsBasedGrothendieckEquivalent`, which asks that the classes
of simple objects correspond bijectively): the two relations agree. -/
theorem isGrothendieckEquivalent_iff_based :
    IsGrothendieckEquivalent C D ↔ TensorCat.IsBasedGrothendieckEquivalent C D := by
  rw [isGrothendieckEquivalent_iff_tensorCat]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, he ▸ e.injective.injOn.bijOn_image⟩
  · rintro ⟨e, he⟩
    exact ⟨e, he.image_eq⟩

/-- Characterisation: Grothendieck equivalence is transitive. -/
theorem isGrothendieckEquivalent_trans {E : Type u''} [Category.{v''} E] [Preadditive E]
    [MonoidalCategory E] (h₁ : IsGrothendieckEquivalent C D)
    (h₂ : IsGrothendieckEquivalent D E) : IsGrothendieckEquivalent C E :=
  isGrothendieckEquivalent_iff_tensorCat.2 (TensorCat.isGrothendieckEquivalent_trans
    (isGrothendieckEquivalent_iff_tensorCat.1 h₁) (isGrothendieckEquivalent_iff_tensorCat.1 h₂))

/-- Characterisation: a monoidal functor that is an equivalence of categories and preserves zero
morphisms gives a Grothendieck equivalence. -/
theorem isGrothendieckEquivalent_of_monoidal_equivalence (F : C ⥤ D) [F.Monoidal]
    [F.PreservesZeroMorphisms] [F.IsEquivalence] : IsGrothendieckEquivalent C D :=
  isGrothendieckEquivalent_iff_tensorCat.2
    (TensorCat.isGrothendieckEquivalent_of_monoidal_equivalence F)

omit [MonoidalCategory C] in
/-- The labels `SimpleClass C` against the classes `TensorCat.SimpleClass C`. -/
def simpleClassEquivTensorCat : SimpleClass C ≃ TensorCat.SimpleClass C where
  toFun i := @TensorCat.SimpleClass.mk C _ _ i.1.out i.2
  invFun a := ⟨_root_.Quotient.mk _ a.out, Simple.of_iso
    (Nonempty.some (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) a.out))⟩
  left_inv i := by
    have : Simple i.1.out := i.2
    refine Subtype.ext ?_
    exact (_root_.Quotient.sound (TensorCat.SimpleClass.nonempty_out_mk_iso i.1.out)).trans
      (_root_.Quotient.out_eq i.1)
  right_inv a := by
    have hs : Simple (_root_.Quotient.mk (isIsomorphicSetoid C) a.out).out := Simple.of_iso
      (Nonempty.some (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) a.out))
    obtain ⟨e₁⟩ := TensorCat.SimpleClass.nonempty_out_mk_iso
      (_root_.Quotient.mk (isIsomorphicSetoid C) a.out).out
    obtain ⟨e₂⟩ := _root_.Quotient.mk_out (s := isIsomorphicSetoid C) a.out
    exact TensorCat.SimpleClass.eq_of_nonempty_out_iso ⟨e₁ ≪≫ e₂⟩

omit [MonoidalCategory C] in
/-- The representative of the class that belongs to a label is isomorphic to the
representative of the label. -/
theorem nonempty_out_simpleClassEquivTensorCat_iso (i : SimpleClass C) :
    Nonempty ((simpleClassEquivTensorCat i).out ≅ i.1.out) :=
  @TensorCat.SimpleClass.nonempty_out_mk_iso C _ _ i.1.out i.2

end Equivalence

section FusionRules

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- The fusion rule at three labels is the multiplicity `TensorCat.fusionCoeff` at any
objects isomorphic to their representatives. -/
theorem fusionCoeff_eq_tensorCat (i j l : SimpleClass C) {X Y Z : C} (eX : i.1.out ≅ X)
    (eY : j.1.out ≅ Y) (eZ : l.1.out ≅ Z) :
    fusionCoeff k i j l = TensorCat.fusionCoeff k X Y Z :=
  (Linear.homCongr k eZ (tensorIso eX eY)).finrank_eq

/-- The source's second form, on the source's domain (fusion categories, over an algebraically
closed field): `C` and `D` are Grothendieck equivalent exactly when there is a bijection
`φ : Π_C → Π_D` of the labels that preserves the fusion rules,
`N^{φ(l)}_{φ(i),φ(j)} = N^l_{i,j}`. -/
theorem isGrothendieckEquivalent_iff_exists_equiv_fusionCoeff_eq [IsAlgClosed k]
    [TensorCat.IsFusion k C] [TensorCat.IsFusion k D] :
    IsGrothendieckEquivalent C D ↔
      ∃ φ : SimpleClass C ≃ SimpleClass D, ∀ i j l : SimpleClass C,
        fusionCoeff k (φ i) (φ j) (φ l) = fusionCoeff k i j l := by
  classical
  have : Finite (TensorCat.SimpleClass C) := TensorCat.SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite (TensorCat.SimpleClass D) := TensorCat.SimpleClass.finite_of_isFiniteAbelian k D
  have : Fintype (TensorCat.SimpleClass C) := Fintype.ofFinite _
  have : Fintype (TensorCat.SimpleClass D) := Fintype.ofFinite _
  have hC : ∀ x : SimpleClass C, Nonempty (x.1.out ≅ (simpleClassEquivTensorCat x).out) :=
    fun x => ⟨(nonempty_out_simpleClassEquivTensorCat_iso x).some.symm⟩
  have hD : ∀ y : SimpleClass D, Nonempty (y.1.out ≅ (simpleClassEquivTensorCat y).out) :=
    fun y => ⟨(nonempty_out_simpleClassEquivTensorCat_iso y).some.symm⟩
  constructor
  · intro h
    obtain ⟨σ, -, hσ⟩ := TensorCat.exists_equiv_fusionCoeff_eq_of_isGrothendieckEquivalent k
      (isGrothendieckEquivalent_iff_tensorCat.1 h)
    refine ⟨(simpleClassEquivTensorCat.trans σ).trans simpleClassEquivTensorCat.symm,
      fun i j l => ?_⟩
    have hφ : ∀ x : SimpleClass C, Nonempty
        ((((simpleClassEquivTensorCat.trans σ).trans simpleClassEquivTensorCat.symm) x).1.out ≅
          (σ (simpleClassEquivTensorCat x)).out) := fun x => by
      obtain ⟨e⟩ := hD (((simpleClassEquivTensorCat.trans σ).trans simpleClassEquivTensorCat.symm) x)
      rw [Equiv.trans_apply, Equiv.apply_symm_apply] at e
      exact ⟨e⟩
    obtain ⟨ei⟩ := hφ i
    obtain ⟨ej⟩ := hφ j
    obtain ⟨el⟩ := hφ l
    obtain ⟨fi⟩ := hC i
    obtain ⟨fj⟩ := hC j
    obtain ⟨fl⟩ := hC l
    rw [fusionCoeff_eq_tensorCat k _ _ _ ei ej el, hσ,
      ← fusionCoeff_eq_tensorCat k i j l fi fj fl]
  · rintro ⟨φ, hφ⟩
    have hσ : ∀ a b c : TensorCat.SimpleClass C,
        TensorCat.fusionCoeff k
            (((simpleClassEquivTensorCat.symm.trans φ).trans simpleClassEquivTensorCat) a).out
            (((simpleClassEquivTensorCat.symm.trans φ).trans simpleClassEquivTensorCat) b).out
            (((simpleClassEquivTensorCat.symm.trans φ).trans simpleClassEquivTensorCat) c).out =
          TensorCat.fusionCoeff k a.out b.out c.out := by
      intro a b c
      obtain ⟨i, rfl⟩ := simpleClassEquivTensorCat.surjective a
      obtain ⟨j, rfl⟩ := simpleClassEquivTensorCat.surjective b
      obtain ⟨l, rfl⟩ := simpleClassEquivTensorCat.surjective c
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      obtain ⟨ei⟩ := hD (φ i)
      obtain ⟨ej⟩ := hD (φ j)
      obtain ⟨el⟩ := hD (φ l)
      obtain ⟨fi⟩ := hC i
      obtain ⟨fj⟩ := hC j
      obtain ⟨fl⟩ := hC l
      rw [← fusionCoeff_eq_tensorCat k (φ i) (φ j) (φ l) ei ej el, hφ,
        fusionCoeff_eq_tensorCat k i j l fi fj fl]
    obtain ⟨e, -, he⟩ := TensorCat.GrothendieckRing.exists_ringEquiv_of_fusionCoeff_eq k _ hσ
    exact isGrothendieckEquivalent_iff_tensorCat.2 ⟨e, he⟩

end FusionRules

section EquivalenceExamples

universe w' x₁ x₂

/-- Test (pointed fusion categories): `Vec_Γ^ω` over `k` and `Vec_H^ω'` over `k'` are
Grothendieck equivalent exactly when the groups `Γ` and `H` are isomorphic, whatever the fields
and the 3-cocycles. -/
theorem isGrothendieckEquivalent_vecG_iff {Γ : Type x₁} [Group Γ]
    (ω : groupCohomology.mulCocycles₃ Γ kˣ) (k' : Type w') [Field k'] {H : Type x₂} [Group H]
    (ω' : groupCohomology.mulCocycles₃ H k'ˣ) :
    IsGrothendieckEquivalent (TensorCat.VecG k ω) (TensorCat.VecG k' ω') ↔ Nonempty (Γ ≃* H) :=
  isGrothendieckEquivalent_iff_based.trans
    (TensorCat.VecG.exists_ringEquiv_bijOn_simpleClasses_iff k ω k' ω')

/-- Test (the associativity constraint is not seen): for one group and any two 3-cocycles the
categories of graded vector spaces are Grothendieck equivalent. -/
theorem isGrothendieckEquivalent_vecG_of_cocycles {Γ : Type x₁} [Group Γ]
    (ω ω' : groupCohomology.mulCocycles₃ Γ kˣ) :
    IsGrothendieckEquivalent (TensorCat.VecG k ω) (TensorCat.VecG k ω') :=
  (isGrothendieckEquivalent_vecG_iff k ω k ω').2 ⟨MulEquiv.refl Γ⟩

/-- Non-example (fusion categories of the same rank four): the vector spaces graded by the cyclic
group of order four and those graded by the Klein group, over `ℂ`, are not Grothendieck
equivalent. -/
theorem not_isGrothendieckEquivalent_vecG_zmod_four_klein :
    ¬ IsGrothendieckEquivalent
      (TensorCat.VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 4)) ℂˣ))
      (TensorCat.VecG ℂ
        (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)) := by
  rw [isGrothendieckEquivalent_vecG_iff]
  rintro ⟨t⟩
  have h1 : ∀ y : Multiplicative (ZMod 2 × ZMod 2), y * y = 1 := by decide
  have h2 : (Multiplicative.ofAdd (1 : ZMod 4)) * Multiplicative.ofAdd (1 : ZMod 4) ≠ 1 := by
    decide
  exact h2 (t.injective (by rw [map_mul, h1, map_one]))

/-- Test (strictly weaker than an equivalence of categories): the rational and the real
finite-dimensional vector spaces are Grothendieck equivalent, and no equivalence of categories
relates them. -/
theorem isGrothendieckEquivalent_vec_rat_real_and_isEmpty_equivalence :
    IsGrothendieckEquivalent (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℝ) ∧
      IsEmpty (FGModuleCat.{0} ℚ ≌ FGModuleCat.{0} ℝ) :=
  ⟨isGrothendieckEquivalent_iff_tensorCat.2 (TensorCat.isGrothendieckEquivalent_vec_vec ℚ ℝ),
    TensorCat.isEmpty_equivalence_vec_rat_real⟩

/-- Non-example (fusion categories of the same rank two with different fusion rules): a complex
Fibonacci category, with `τ ⊗ τ ≅ 𝟙 ⊕ τ`, is not Grothendieck equivalent to the complex
representations of the group with two elements, where the sign representation squares to `𝟙`. -/
theorem not_isGrothendieckEquivalent_fib_fdRep_intUnits :
    ¬ IsGrothendieckEquivalent (FSymbol.Fibonacci.Fib FSymbol.Fibonacci.complexDatum)
      (FDRep ℂ ℤˣ) :=
  fun h => TensorCat.not_isGrothendieckEquivalent_fib_fdRep_intUnits two_ne_zero
    FSymbol.Fibonacci.complexDatum (isGrothendieckEquivalent_iff_tensorCat.1 h)

/-- Non-example (a ring isomorphism alone is not enough): finitely generated abelian groups and
finite-dimensional rational vector spaces both have `ℤ` as Grothendieck ring, by the rank and by
the dimension, but the class of a simple object is `0` for the first (a group of prime order is
a quotient of `ℤ` by a copy of `ℤ`) and `1` for the second: they are not Grothendieck
equivalent. -/
theorem nonempty_ringEquiv_and_not_isGrothendieckEquivalent_fgModuleCat_int_rat :
    Nonempty (GrothendieckRing (FGModuleCat.{0} ℤ) ≃+* GrothendieckRing (FGModuleCat.{0} ℚ)) ∧
      ¬ IsGrothendieckEquivalent (FGModuleCat.{0} ℤ) (FGModuleCat.{0} ℚ) :=
  ⟨TensorCat.nonempty_ringEquiv_and_not_isGrothendieckEquivalent_fgModuleCat_int_rat.1,
    fun h => TensorCat.nonempty_ringEquiv_and_not_isGrothendieckEquivalent_fgModuleCat_int_rat.2.2.2
      (isGrothendieckEquivalent_iff_tensorCat.1 h)⟩

end EquivalenceExamples

end CategoryTheory.FusionGrothendieckSanity
