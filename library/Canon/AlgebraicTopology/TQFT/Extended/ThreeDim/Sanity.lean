import Canon.AlgebraicTopology.TQFT.Extended.ThreeDim
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Canon.AlgebraicTopology.TQFT.Extended.Basic

namespace CategoryTheory.ThreeDimSanity

open MonoidalCategory RibbonCategory PivotalCategory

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
  twist_naturality f := by simp
  twist_tensor X Y := hom_ext (by
    show (1 : ℂ) = (sz X.as Y.as : ℂ) * ((sz Y.as X.as : ℂ) * (1 * 1))
    simp only [mul_one]
    rw [← Int.cast_mul, sz_symm, Int.cast_one])
  twist_rightDual X := by simp [rightAdjointMate_id]

@[simp] theorem v_twistS (X : Ln (ZMod 2)) : v (BalancedCategory.twist X).hom = 1 := rfl

section Helpers

variable {G : Type} [AddCommGroup G]

omit [AddCommGroup G] in
@[simp] theorem v_eqToHom {X Y : Ln G} (h : X = Y) : v (eqToHom h) = 1 := by subst h; rfl
@[simp] theorem tensorUnit_as : (𝟙_ (Ln G)).as = 0 := rfl

/-- Hom spaces are free. -/
instance moduleFree (X Y : Ln G) : Module.Free ℂ (X ⟶ Y) :=
  inferInstanceAs (Module.Free ℂ (homSub X Y))

/-- Hom spaces are finite. -/
instance moduleFinite (X Y : Ln G) : Module.Finite ℂ (X ⟶ Y) :=
  inferInstanceAs (Module.Finite ℂ (homSub X Y))

omit [AddCommGroup G] in
theorem finrank_hom [DecidableEq G] (X Y : Ln G) :
    Module.finrank ℂ (X ⟶ Y) = if X.as = Y.as then 1 else 0 := by
  change Module.finrank ℂ (homSub X Y) = _
  split_ifs with h
  · rw [show homSub X Y = ⊤ from Submodule.eq_top_iff'.2 fun z =>
      (fun h' => (h' h).elim : X.as ≠ Y.as → z = 0), finrank_top, Module.finrank_self]
  · rw [show homSub X Y = ⊥ from (Submodule.eq_bot_iff _).2 fun z hz =>
      (hz : X.as ≠ Y.as → z = 0) h, finrank_bot]

/-- `⊗` of graded lines is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive (Ln G) where
  whiskerLeft_zero := by intros; exact hom_ext rfl
  zero_whiskerRight := by intros; exact hom_ext rfl
  whiskerLeft_add := by intros; exact hom_ext rfl
  add_whiskerRight := by intros; exact hom_ext rfl

/-- `⊗` of graded lines is `ℂ`-linear in each variable. -/
instance monoidalLinear : MonoidalLinear ℂ (Ln G) where
  whiskerLeft_smul := by intros; exact hom_ext rfl
  smul_whiskerRight := by intros; exact hom_ext rfl

omit [AddCommGroup G] in
theorem he (g : G) : ((simpleClassEquiv g).1.out : Ln G) = ⟨g⟩ := congrArg Ln.mk (out_as g)

theorem finsum_two (f : SimpleClass (Ln (ZMod 2)) → ℂ) :
    ∑ᶠ i, f i = f (simpleClassEquiv 0) + f (simpleClassEquiv 1) := by
  rw [← finsum_comp_equiv (simpleClassEquiv (G := ZMod 2)), finsum_eq_sum_of_fintype,
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide, Finset.sum_pair (by decide)]

variable [BraidedCategory (Ln G)] [RibbonCategory (Ln G)]

theorem qtrace_eq {X : Ln G} (f : X ⟶ X) : qtrace f = v f * v (canonicalPivotal X) := by
  rw [qtrace, scalar_eq]
  simp only [v_comp, v_whiskerRight, v_coev_right, v_ev_right, one_mul, mul_one]

theorem qdim_eq (X : Ln G) : qdim ℂ X = v (canonicalPivotal X) := by
  rw [qdim, scalar_eq]
  simp only [dim, v_comp, v_whiskerRight, v_coev_right, v_ev_right, one_mul, mul_one]

theorem twistScalar_eq (X : Ln G) : twistScalar X = v (BalancedCategory.twist X).hom := by
  have h := congrArg v (Classical.epsilon_spec
    (p := fun c : ℂ => (BalancedCategory.twist X).hom = c • 𝟙 X)
    ⟨v (BalancedCategory.twist X).hom, hom_ext (by simp only [v_smul, v_id, mul_one])⟩)
  simp only [v_smul, v_id, mul_one] at h
  exact h.symm

end Helpers

theorem canonicalPivotal_int (X : Ln ℤ) : v (canonicalPivotal X) = 1 := by
  simp only [canonicalPivotal, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_inv,
    v_leftUnitor_hom, v_associator_inv, v_coev_right, v_ev_right, v_braidingZ, v_twistZ,
    rightDual_as, one_mul, mul_one]
  rw [← zpow_add₀ h2, mul_neg, add_neg_cancel, zpow_zero]

/-- The quantum trace of `𝟙_⟨1⟩` is `d = 1` (the canonical pivotal structure, twist
included, not the bare Drinfeld morphism, which gives `1/2`). -/
theorem qtrace_int : qtrace (𝟙 (⟨1⟩ : Ln ℤ)) = 1 := by
  rw [qtrace_eq, v_id, canonicalPivotal_int, one_mul]

/-- The twist of `⟨1⟩` is the scalar `θ = 2` (not `θ⁻¹ = 1/2`). -/
theorem twistScalar_int : twistScalar (⟨1⟩ : Ln ℤ) = 2 := by
  rw [twistScalar_eq, v_twistZ]; norm_num

/-- `S_{⟨1⟩,⟨1⟩} = tr(c_{⟨1⟩,⟨1⟩*} c_{⟨1⟩*,⟨1⟩}) = 2⁻¹ · 2⁻¹ = 1/4`, with the dual on the
row label (without it, `4`). -/
theorem sMatrix_int : sMatrix (Ln ℤ) (simpleClassEquiv 1) (simpleClassEquiv 1) = 1 / 4 := by
  rw [sMatrix, Matrix.of_apply, he, qtrace_eq, canonicalPivotal_int]
  simp only [v_comp, v_braidingZ, rightDual_as]
  norm_num

theorem qdimS (g : ZMod 2) : qdim ℂ (⟨g⟩ : Ln (ZMod 2)) = (sz g (-g) : ℂ) := by
  rw [qdim_eq]
  simp only [canonicalPivotal, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_inv,
    v_leftUnitor_hom, v_associator_inv, v_coev_right, v_ev_right, v_braidingS, v_twistS,
    rightDual_as, one_mul, mul_one]

/-- Super lines have `dim = d_even² + d_odd² = 1 + 1 = 2` (a sum of `d_i` gives `0`). -/
theorem globalDim_super : globalDim (Ln (ZMod 2)) = 2 := by
  rw [globalDim, finsum_two, he, he, qdimS, qdimS,
    show sz 0 (-0) = 1 from by decide, show sz 1 (-1) = -1 from by decide]
  norm_num

/-- The Gauss sum of super lines is `∑ d_i² θ_i = 2` (`∑ d_i θ_i` gives `0`). -/
theorem gaussSum_super : gaussSum (Ln (ZMod 2)) = 2 := by
  rw [gaussSum, finsum_two, he, he, qdimS, qdimS, twistScalar_eq, twistScalar_eq, v_twistS,
    v_twistS, show sz 0 (-0) = 1 from by decide, show sz 1 (-1) = -1 from by decide]
  norm_num

theorem ipow_add (a b : ZMod 4) :
    Complex.I ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 4, pow_add, pow_mul, Complex.I_pow_four,
    one_pow, mul_one]

theorem ipow_ne_zero (a : ZMod 4) : Complex.I ^ a.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero

/-- The braiding `i ^ (a c)` on `ZMod 4`-graded lines. -/
noncomputable instance braided4 : BraidedCategory (Ln (ZMod 4)) :=
  braided (fun x y => Complex.I ^ (x * y).val) (fun _ _ => ipow_ne_zero _)
    (fun x y z => by simp only [add_mul, ipow_add])
    (fun x y z => by simp only [mul_add, ipow_add])

@[simp] theorem v_braiding4 (X Y : Ln (ZMod 4)) :
    v (β_ X Y).hom = Complex.I ^ (X.as * Y.as).val := rfl

/-- The ribbon structure `θ_a = i ^ (a a)` on `ZMod 4`-graded lines. -/
noncomputable instance ribbon4 : RibbonCategory (Ln (ZMod 4)) where
  twist X := ⟨ofEq rfl (Complex.I ^ (X.as * X.as).val), ofEq rfl (Complex.I ^ (X.as * X.as).val)⁻¹,
    hom_ext (mul_inv_cancel₀ (ipow_ne_zero _)), hom_ext (inv_mul_cancel₀ (ipow_ne_zero _))⟩
  twist_naturality f := hom_ext (by
    rcases deg_cases f with h | h
    · subst h; exact mul_comm _ _
    · simp [h])
  twist_tensor X Y := hom_ext (by
    show Complex.I ^ ((X.as + Y.as) * (X.as + Y.as)).val = Complex.I ^ (X.as * Y.as).val *
      (Complex.I ^ (Y.as * X.as).val *
        (Complex.I ^ (X.as * X.as).val * Complex.I ^ (Y.as * Y.as).val))
    rw [show (X.as + Y.as) * (X.as + Y.as) =
      X.as * Y.as + (Y.as * X.as + (X.as * X.as + Y.as * Y.as)) by ring]
    simp only [ipow_add])
  twist_rightDual X := hom_ext (by
    rw [v_rightAdjointMate]
    show Complex.I ^ (-X.as * -X.as).val = Complex.I ^ (X.as * X.as).val
    rw [neg_mul_neg])

@[simp] theorem v_twist4 (X : Ln (ZMod 4)) :
    v (BalancedCategory.twist X).hom = Complex.I ^ (X.as * X.as).val := rfl

theorem qdim4 (g : ZMod 4) : qdim ℂ (⟨g⟩ : Ln (ZMod 4)) = 1 := by
  rw [qdim_eq]
  simp only [canonicalPivotal, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_inv,
    v_leftUnitor_hom, v_associator_inv, v_coev_right, v_ev_right, v_braiding4, v_twist4,
    rightDual_as, one_mul, mul_one]
  rw [← ipow_add]
  simp [mul_neg]

theorem finsum_four (f : SimpleClass (Ln (ZMod 4)) → ℂ) :
    ∑ᶠ i, f i = f (simpleClassEquiv 0) + (f (simpleClassEquiv 1) +
      (f (simpleClassEquiv 2) + f (simpleClassEquiv 3))) := by
  rw [← finsum_comp_equiv (simpleClassEquiv (G := ZMod 4)), finsum_eq_sum_of_fintype,
    show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]

open Limits

open ClosedOrientedManifold
open scoped Manifold

/-- The point `ℝ⁰` with the positive orientation. -/
noncomputable def ptPos : ClosedOrientedManifold.{0} 0 where
  carrier := EuclideanSpace ℝ (Fin 0)
  orientation :=
    { toFun := fun _ => positiveOrientation
      exists_frame := fun _ => ⟨Set.univ, Filter.univ_mem, fun i => i.elim0, fun i => i.elim0,
        true, fun _ _ => ⟨(EuclideanSpace.basisFun (Fin 0) ℝ).toBasis, fun i => i.elim0,
          ⟨fun _ => rfl, fun _ => Module.Basis.orientation_isEmpty _⟩⟩⟩ }

/-- The empty 0-manifold. -/
noncomputable def emptyMfd : ClosedOrientedManifold.{0} 0 :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Empty := ChartedSpace.empty _ _
  { carrier := Empty
    orientation := ⟨fun x => x.elim, fun x => x.elim⟩ }

/-- Non-instance: `Bord_0` remembers orientations: the positive and the negative point have
different classes (mere diffeomorphism classes would identify them).
Catalogue: qt-not-reuse-of-the-symbol-bord-n-for-the-set-of-diffeomorphism-cla. -/
theorem toDiffeoClass_ptPos_ne_neg : ptPos.toDiffeoClass ≠ ptPos.neg.toDiffeoClass := by
  intro h
  have key : ∀ M N : ClosedOrientedManifold.{0} 0, Relation.EqvGen IsOrientedDiffeomorphic M N →
      ((∀ x : M, M.orientation.toFun x = positiveOrientation) ↔
        ∀ y : N, N.orientation.toFun y = positiveOrientation) := by
    intro M N hMN
    induction hMN with
    | rel M N h =>
      obtain ⟨f, hf⟩ := h
      have key : ∀ x : M, (positiveOrientation = M.orientation.toFun x ↔
          positiveOrientation = N.orientation.toFun (f x)) := fun x => by
        have h := hf x (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis (fun i => i.elim0)
        have e : (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.orientation = positiveOrientation :=
          Module.Basis.orientation_isEmpty _
        exact ⟨fun h₁ => e.symm.trans (h.1 (e.trans h₁)), fun h₂ => e.symm.trans (h.2 (e.trans h₂))⟩
      constructor
      · intro hM y
        obtain ⟨x, rfl⟩ := f.surjective y
        exact ((key x).1 (hM x).symm).symm
      · intro hN x
        exact ((key x).2 (hN (f x)).symm).symm
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have x : ptPos := (0 : EuclideanSpace ℝ (Fin 0))
  have hx := (key _ _ (Quot.eqvGen_exact (r := IsOrientedDiffeomorphic) h)).1 (fun _ => rfl) x
  exact Module.Ray.ne_neg_self
    (positiveOrientation : Orientation ℝ (TangentSpace (𝓡 0) x) (Fin 0)) hx.symm

/-- Degenerate: the empty 0-manifold is a class of `Bord_0`, different from the class of a point
(`Bord_0` is not the oriented cobordism group, where signed counts are all that is left).
Catalogue: qt-not-reuse-of-the-symbol-bord-n-for-the-set-of-diffeomorphism-cla. -/
theorem toDiffeoClass_empty_ne_ptPos : emptyMfd.toDiffeoClass ≠ ptPos.toDiffeoClass := by
  intro h
  have key : ∀ M N : ClosedOrientedManifold.{0} 0, Relation.EqvGen IsOrientedDiffeomorphic M N →
      (Nonempty M ↔ Nonempty N) := by
    intro M N hMN
    induction hMN with
    | rel _ _ h =>
      obtain ⟨f, -⟩ := h
      exact ⟨fun ⟨x⟩ => ⟨f x⟩, fun ⟨y⟩ => ⟨f.symm y⟩⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨x⟩ := (key _ _ (Quot.eqvGen_exact (r := IsOrientedDiffeomorphic) h)).2
    ⟨(0 : EuclideanSpace ℝ (Fin 0))⟩
  exact Empty.elim x

/-- Agreement: every strong monoidal functor `F` (Mathlib's `Functor.Monoidal`) gives comparison
data, `γ = F.obj`, `γ(f) = F(f)`, `γ⁰ = ε`, `γ² = μ` (same direction as Mathlib's `μ`).
Catalogue: qt-con-comparison-data-gamma-for-a-candidate-symmetric-monoidal-fun. -/
theorem nonempty_monoidalComparisonData_of_monoidal {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] [RightRigidCategory C] {D : Type u}
    [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D] (F : C ⥤ D) [F.Monoidal] :
    Nonempty (MonoidalComparisonData C D) :=
  ⟨⟨F.obj, F.map, Functor.Monoidal.εIso F, Functor.Monoidal.μIso F⟩⟩

/-- Characterisation: `γ(f)` exists for every `f : 1 → X`, so for `Type`-valued comparison data
on `Vec_ℚ` every `γ(X)` is inhabited (image of the point `γ⁰(*)` under `γ(0)`); data with `γ(f)`
only for `f : X → 1` would allow `γ(X) = ∅` whenever `dim X ≠ 1`.
Catalogue: qt-con-comparison-data-gamma-for-a-candidate-symmetric-monoidal-fun. -/
theorem nonempty_obj (γ : MonoidalComparisonData (FGModuleCat.{0} ℚ) (Type))
    (X : FGModuleCat.{0} ℚ) : Nonempty (γ.obj X) :=
  ⟨γ.map 0 (γ.unitIso.hom PUnit.unit)⟩

/-- The forgetful functor `vect_ℚ → Vect_ℚ` (the inclusion of the finite-dimensional
spaces), a strong monoidal functor between symmetric monoidal categories; `vect_ℚ` has duals. -/
abbrev forgetFG : FGModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ := (ModuleCat.isFG.{0} ℚ).ι

/-- Model: comparison data `γ` for the forgetful functor `vect_ℚ → Vect_ℚ`: `γ(X)` the underlying
space, `γ(f)` the underlying linear map for `f : ℚ → X`, `γ⁰ = ε` and `γ² = μ` of the strong
monoidal structure of the inclusion (so `γ` does extend to a symmetric monoidal functor, the case
(i) of Lemma A.1). A non-identity functor between two named carriers.
Catalogue: qt-con-comparison-data-gamma-for-a-candidate-symmetric-monoidal-fun. -/
def forgetComparison : MonoidalComparisonData (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) where
  obj := forgetFG.obj
  map f := forgetFG.map f
  unitIso := Functor.Monoidal.εIso forgetFG
  tensorIso := Functor.Monoidal.μIso forgetFG

/-- Test (rank 2): `γ(ℚ²)` is the plane, of dimension `2`.
Catalogue: qt-con-comparison-data-gamma-for-a-candidate-symmetric-monoidal-fun. -/
theorem finrank_forgetComparison_obj_plane :
    Module.finrank ℚ (forgetComparison.obj (FGModuleCat.of ℚ (Fin 2 → ℚ))) = 2 := by
  change Module.finrank ℚ (Fin 2 → ℚ) = 2
  simp

/-- `x ↦ 2x` on the line `ℚ`, as a morphism `1 → ℚ` of `vect_ℚ`. -/
def twoMap : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ FGModuleCat.of ℚ ℚ :=
  FGModuleCat.ofHom ((2 : ℚ) • LinearMap.id : ℚ →ₗ[ℚ] ℚ)

/-- `γ(f)` is the underlying linear map, so `γ(2·)` sends `1` to `2` in `Vect_ℚ`.
Catalogue: qt-con-comparison-data-gamma-for-a-candidate-symmetric-monoidal-fun. -/
theorem forgetComparison_map_two :
    @Eq ℚ ((forgetComparison.map twoMap).hom (1 : ℚ)) 2 := by
  change @Eq ℚ (((2 : ℚ) • LinearMap.id : ℚ →ₗ[ℚ] ℚ) 1) 2
  simp

end CategoryTheory.ThreeDimSanity
