import Canon.CategoryTheory.Monoidal.Fusion.Anyon.Modular
import Canon.Lemmas.TensorCat.PointedCyclic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace CategoryTheory.AnyonModularSanity

open MonoidalCategory RibbonCategory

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
      exact ⟨⟨ofEq hd.symm (v f)⁻¹, hom_ext (mul_inv_cancel₀ hv),
        hom_ext (inv_mul_cancel₀ hv)⟩⟩

/-- Simple classes of graded lines are the degrees. -/
theorem out_as (g : G) :
    (_root_.Quotient.mk (isIsomorphicSetoid (Ln G)) (⟨g⟩ : Ln G)).out.as = g := by
  have h :
      Nonempty ((_root_.Quotient.mk (isIsomorphicSetoid (Ln G)) (⟨g⟩ : Ln G)).out ≅ ⟨g⟩) :=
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

/-- The braiding `2 ^ (a c)` on `ℤ`-graded lines. -/
noncomputable instance braidedZ : BraidedCategory (Ln ℤ) :=
  braided (fun x y => (2 : ℂ) ^ (x * y)) (fun _ _ => zpow_ne_zero _ two_ne_zero)
    (fun x y z => by simp only [add_mul, zpow_add₀ (two_ne_zero' ℂ)])
    (fun x y z => by simp only [mul_add, zpow_add₀ (two_ne_zero' ℂ)])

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
  { mkBalZ (fun x => (2 : ℂ) ^ (x * x)) (fun _ => zpow_ne_zero _ two_ne_zero) (fun x y => by
      simp only [← zpow_add₀ (two_ne_zero' ℂ)]; congr 1; ring) with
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

/-- The trivial braiding on `Unit`-graded lines. -/
noncomputable instance braidedU : BraidedCategory (Ln Unit) :=
  braided (fun _ _ => 1) (fun _ _ => one_ne_zero) (fun _ _ _ => (one_mul 1).symm)
    (fun _ _ _ => (one_mul 1).symm)

/-- `Vec` with the trivial twist. -/
noncomputable instance ribbonU : RibbonCategory (Ln Unit) where
  twist X := Iso.refl X
  twist_naturality f := by simp
  twist_tensor X Y := hom_ext (by show (1 : ℂ) = 1 * (1 * (1 * 1)); norm_num)
  twist_rightDual X := by simp [rightAdjointMate_id]

@[simp] theorem v_braidingU (X Y : Ln Unit) : v (β_ X Y).hom = 1 := rfl
@[simp] theorem v_twistU (X : Ln Unit) : v (BalancedCategory.twist X).hom = 1 := rfl

theorem v_pivotU (X : Ln Unit) : v (canonicalPivotal X) = 1 := by
  simp only [canonicalPivotal, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_inv,
    v_leftUnitor_hom, v_associator_inv, v_coev_right, v_ev_right, v_braidingU, v_twistU, one_mul]

/-- Finitely many simple classes. -/
noncomputable instance : Fintype (SimpleClass (Ln Unit)) := Fintype.ofEquiv _ simpleClassEquiv

/-- Decidable equality of simple classes. -/
noncomputable instance : DecidableEq (SimpleClass (Ln Unit)) := Classical.decEq _

theorem eq_of_unit (i j : SimpleClass (Ln Unit)) : i = j :=
  (simpleClassEquiv (G := Unit)).symm.injective (Subsingleton.elim _ _)

/-- The class of the line of degree `g`. -/
abbrev cls {G : Type} (g : G) : SimpleClass (Ln G) := simpleClassEquiv g

theorem cls_as {G : Type} (g : G) : (cls g).1.out.as = g := out_as g

theorem finsum_two' {M : Type*} [AddCommMonoid M] (f : SimpleClass (Ln (ZMod 2)) → M) :
    ∑ᶠ i, f i = f (cls 0) + f (cls 1) := by
  rw [← finsum_comp_equiv (simpleClassEquiv (G := ZMod 2)), finsum_eq_sum_of_fintype,
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide, Finset.sum_pair (by decide)]

theorem finsum_unit {M : Type*} [AddCommMonoid M] (f : SimpleClass (Ln Unit) → M) :
    ∑ᶠ i, f i = f (cls ()) := by
  rw [finsum_eq_sum_of_fintype, Fintype.sum_eq_single (cls ())
    (fun i hi => (hi (eq_of_unit _ _)).elim)]

theorem v_finsum {X Y : Ln (ZMod 2)} (f : SimpleClass (Ln (ZMod 2)) → (X ⟶ Y)) :
    v (∑ᶠ i, f i) = v (f (cls 0)) + v (f (cls 1)) := by
  rw [finsum_two']; rfl

theorem v_braidingS_inv (X Y : Ln (ZMod 2)) : v (β_ X Y).inv = (sz X.as Y.as : ℂ)⁻¹ := rfl
theorem v_braidingZ_inv (X Y : Ln ℤ) : v (β_ X Y).inv = ((2 : ℂ) ^ (X.as * Y.as))⁻¹ := rfl

theorem pivotS (X : Ln (ZMod 2)) : v (canonicalPivotal X) = (sz X.as (-X.as) : ℂ) := by
  simp only [canonicalPivotal, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_inv,
    v_leftUnitor_hom, v_associator_inv, v_coev_right, v_ev_right, v_braidingS, v_twistS,
    rightDual_as, one_mul, mul_one]

/-- Finitely many super-line classes. -/
noncomputable instance : Fintype (SimpleClass (Ln (ZMod 2))) :=
  Fintype.ofEquiv _ simpleClassEquiv

theorem v_rightPartialTrace {G : Type} [AddCommGroup G] [BraidedCategory (Ln G)]
    [RibbonCategory (Ln G)] {a b w : Ln G} (g : a ⊗ b ⟶ w ⊗ b) :
    v (rightPartialTrace g) = v g * v (canonicalPivotal b) := by
  simp only [rightPartialTrace, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_inv,
    v_rightUnitor_hom, v_associator_inv, v_associator_hom, v_coev_right, v_ev_right, one_mul,
    mul_one]

theorem cc_apply {G : Type} [AddCommGroup G] [DecidableEq G] [BraidedCategory (Ln G)]
    [RibbonCategory (Ln G)] (g h : G) :
    chargeConjugationMatrix (Ln G) (cls g) (cls h) = if -g = h then 1 else 0 := by
  rw [chargeConjugationMatrix, Matrix.of_apply]
  by_cases hgh : -g = h
  · subst hgh
    rw [if_pos (show dualClass (cls g).1 = (cls (-g)).1 from rfl), if_pos rfl]
  · rw [if_neg hgh, if_neg]
    intro hq
    have hq' : _root_.Quotient.mk (isIsomorphicSetoid (Ln G)) ((⟨g⟩ : Ln G)ᘁ) =
        _root_.Quotient.mk (isIsomorphicSetoid (Ln G)) ⟨h⟩ := hq
    exact hgh (as_eq_of_iso (_root_.Quotient.exact hq').some)

/-- `C_{⟨1⟩,⟨-1⟩} = 1`, the antiparticle of `⟨1⟩` being `⟨-1⟩`. -/
theorem chargeConjugation_int_dual :
    chargeConjugationMatrix (Ln ℤ) (cls 1) (cls (-1)) = 1 := by
  rw [cc_apply, if_pos rfl]

/-- Non-instance: `C_{⟨1⟩,⟨1⟩} = 0`, so `C` is not the identity matrix. -/
theorem chargeConjugation_int_diag :
    chargeConjugationMatrix (Ln ℤ) (cls 1) (cls 1) = 0 := by
  rw [cc_apply, if_neg (by decide)]

/-- `C² = I` (Eq. 232), entrywise on `ℤ`-graded lines:
`∑_b C_{⟨g⟩ b} C_{b ⟨h⟩} = δ_{gh}`, the antiparticle of the antiparticle being the particle. -/
theorem chargeConjugation_int_sq (g h : ℤ) :
    ∑ᶠ b, chargeConjugationMatrix (Ln ℤ) (cls g) b * chargeConjugationMatrix (Ln ℤ) b (cls h) =
      if g = h then 1 else 0 := by
  rw [← finsum_comp_equiv (simpleClassEquiv (G := ℤ))]
  change ∑ᶠ k : ℤ, chargeConjugationMatrix (Ln ℤ) (cls g) (cls k) *
    chargeConjugationMatrix (Ln ℤ) (cls k) (cls h) = _
  simp only [cc_apply]
  rw [finsum_eq_single _ (-g) (fun k hk => by rw [if_neg (Ne.symm hk), zero_mul]), if_pos rfl,
    one_mul, neg_neg]

/-- The torus space of super lines is `ℂ²`, one dimension per label. -/
theorem finrank_torusSpace_super : Module.finrank ℂ (torusSpace (Ln (ZMod 2))) = 2 := by
  rw [finrank_euclideanSpace, Fintype.card_congr (simpleClassEquiv (G := ZMod 2)).symm,
    ZMod.card]

/-- Degenerate: the torus space of `Vec` is `ℂ`. -/
theorem finrank_torusSpace_vec : Module.finrank ℂ (torusSpace (Ln Unit)) = 1 := by
  rw [finrank_euclideanSpace, Fintype.card_congr (simpleClassEquiv (G := Unit)).symm,
    Fintype.card_unit]

/-- The vacuum vertex `ρ⁻¹ ∈ V_b^{b1}` in every sector. -/
def ψ₀ {G : Type} [AddCommGroup G] :
    ∀ b : SimpleClass (Ln G), b.1.out ⟶ b.1.out ⊗ 𝟙_ (Ln G) :=
  fun b => (ρ_ b.1.out).inv

/-- `T_1` multiplies the `⟨1⟩`-sector of `ℤ`-graded lines by `θ = 2`
(not `θ⁻¹`). -/
theorem puncturedT_int : v (puncturedT (𝟙_ (Ln ℤ)) ψ₀ (cls 1)) = 2 := by
  simp only [puncturedT, v_smul]
  rw [twistScalar_eq, v_twistZ, cls_as]
  simp [ψ₀]

/-- Degenerate: `T_1` fixes the vacuum sector, `θ_1 = 1`. -/
theorem puncturedT_int_vacuum : v (puncturedT (𝟙_ (Ln ℤ)) ψ₀ (cls 0)) = 1 := by
  simp only [puncturedT, v_smul]
  rw [twistScalar_eq, v_twistZ, cls_as]
  simp [ψ₀]

theorem v_rotateVertex {G : Type} [AddCommGroup G] [BraidedCategory (Ln G)] {b z : Ln G}
    (φ : b ⟶ b ⊗ z) : v (rotateVertex φ) = v φ * v (β_ z bᘁ).hom := by
  simp only [rotateVertex, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_inv, v_coev_right,
    v_ev_right, v_associator_hom, v_associator_inv, v_leftUnitor_hom, one_mul]

/-- `C_1 = C` (Eq. 235 at `z = 1`), entrywise on `ℤ`-graded lines:
`(C_1 ψ)_{⟨g⟩} = ψ_{⟨-g⟩}` with no twist factor. -/
theorem puncturedC_int_apply (ψ : puncturedTorusSpace (Ln ℤ) (𝟙_ (Ln ℤ))) (g : ℤ) :
    v (puncturedC (𝟙_ (Ln ℤ)) ψ (cls g)) = v (ψ (cls (-g))) := by
  have hex : ∃ b : SimpleClass (Ln ℤ), Nonempty ((b.1.out)ᘁ ≅ (cls g).1.out) :=
    ⟨cls (-g), ⟨isoOfEq (by rw [rightDual_as, cls_as, cls_as, neg_neg])⟩⟩
  have hb : hex.choose = cls (-g) := by
    have h := as_eq_of_iso hex.choose_spec.some
    rw [rightDual_as, cls_as] at h
    rw [← (simpleClassEquiv (G := ℤ)).apply_symm_apply hex.choose]
    exact congrArg simpleClassEquiv (show hex.choose.1.out.as = -g by linarith)
  have hψ : v (ψ hex.choose) = v (ψ (cls (-g))) := by rw [hb]
  have hinv := congrArg v hex.choose_spec.some.inv_hom_id
  simp only [v_comp, v_id] at hinv
  simp only [puncturedC, dif_pos hex, v_comp, v_whiskerRight, v_rotateVertex, v_braidingZ,
    tensorUnit_as, zero_mul, zpow_zero, mul_one, hψ]
  linear_combination v (ψ (cls (-g))) * hinv

/-- `C_1` sends the `⟨-1⟩`-sector vacuum vertex to the `⟨1⟩`-sector vacuum vertex with
factor `1` (`C_{⟨1⟩⟨-1⟩} = 1`; the uncompensated `θ_{-1}^* = 2` is excluded). -/
theorem puncturedC_int : v (puncturedC (𝟙_ (Ln ℤ)) ψ₀ (cls 1)) = 1 := by
  rw [puncturedC_int_apply]; rfl

/-- `C_1² = 1` (Eq. 232), on every vector of `L_1` of `ℤ`-graded lines. -/
theorem puncturedC_int_sq (ψ : puncturedTorusSpace (Ln ℤ) (𝟙_ (Ln ℤ))) (g : ℤ) :
    v (puncturedC (𝟙_ (Ln ℤ)) (puncturedC (𝟙_ (Ln ℤ)) ψ) (cls g)) = v (ψ (cls g)) := by
  rw [puncturedC_int_apply, puncturedC_int_apply, neg_neg]

open scoped Classical in
/-- The vacuum vertex in the odd sector only. -/
def ψ₁ : ∀ b : SimpleClass (Ln (ZMod 2)), b.1.out ⟶ b.1.out ⊗ 𝟙_ (Ln (ZMod 2)) :=
  fun b => if b = cls 1 then (ρ_ b.1.out).inv else 0

/-- `S_1` on super lines, odd sector to odd sector: `D⁻¹ d_ψ d_ψ = 1/√2`
(`d_ψ = -1`, `D = √2`). -/
theorem puncturedS_super :
    v (puncturedS (𝟙_ (Ln (ZMod 2))) ψ₁ (cls 1)) = (Real.sqrt 2 : ℂ)⁻¹ := by
  classical
  simp only [puncturedS, v_smul, v_finsum, v_rightPartialTrace, globalDim_super, qdim_eq, pivotS]
  have h0 : ψ₁ (cls 0) = 0 := if_neg ((simpleClassEquiv (G := ZMod 2)).injective.ne (by decide))
  have h1 : ψ₁ (cls 1) = (ρ_ _).inv := if_pos rfl
  rw [h0, h1]
  simp only [v_comp, v_whiskerLeft, v_braidingS_inv, v_braidingS, v_associator_inv,
    v_rightUnitor_inv, cls_as, tensorUnit_as, v_zero]
  norm_num [show sz 1 1 = -1 from by decide, show sz 1 0 = 1 from by decide,
    show sz 0 1 = 1 from by decide, show sz 1 (-1) = -1 from by decide,
    show sz 0 (-0) = 1 from by decide, show sz (-1) 0 = 1 from by decide,
    show sz 0 0 = 1 from by decide, show sz (-1) (-(-1)) = -1 from by decide,
    show sz 0 (-1) = 1 from by decide, show sz (-1) 1 = -1 from by decide,
    show sz (-1) (-1) = -1 from by decide, show sz (-0) 0 = 1 from by decide]

open scoped Classical in
/-- The vacuum vertex in the even sector only. -/
def ψ₂ : ∀ b : SimpleClass (Ln (ZMod 2)), b.1.out ⟶ b.1.out ⊗ 𝟙_ (Ln (ZMod 2)) :=
  fun b => if b = cls 0 then (ρ_ b.1.out).inv else 0

/-- `S_1 = s = D⁻¹ S` on super lines, even sector to odd sector:
`s_{ψ1} = D⁻¹ d_ψ = -1/√2` (`d_ψ = -1`, `D = √2`). -/
theorem puncturedS_super_even :
    v (puncturedS (𝟙_ (Ln (ZMod 2))) ψ₂ (cls 1)) = -(Real.sqrt 2 : ℂ)⁻¹ := by
  classical
  simp only [puncturedS, v_smul, v_finsum, v_rightPartialTrace, globalDim_super, qdim_eq, pivotS]
  have h0 : ψ₂ (cls 0) = (ρ_ _).inv := if_pos rfl
  have h1 : ψ₂ (cls 1) = 0 := if_neg ((simpleClassEquiv (G := ZMod 2)).injective.ne (by decide))
  rw [h0, h1]
  simp only [v_comp, v_whiskerLeft, v_braidingS_inv, v_braidingS, v_associator_inv,
    v_rightUnitor_inv, cls_as, tensorUnit_as, v_zero]
  norm_num [show sz 1 1 = -1 from by decide, show sz 1 0 = 1 from by decide,
    show sz 0 1 = 1 from by decide, show sz 1 (-1) = -1 from by decide,
    show sz 0 (-0) = 1 from by decide, show sz (-1) 0 = 1 from by decide,
    show sz 0 0 = 1 from by decide, show sz (-1) (-(-1)) = -1 from by decide,
    show sz 0 (-1) = 1 from by decide, show sz (-1) 1 = -1 from by decide,
    show sz (-1) (-1) = -1 from by decide, show sz (-0) 0 = 1 from by decide]

open scoped Classical in
/-- The partition functions of the vacuum sector only, `Z_1 = 1`, `Z_ψ = 0`. -/
def Zvac : SimpleClass (Ln (ZMod 2)) → ℂ := Pi.single (cls 0) 1

/-- For super lines, `Z̃_ψ = s_{ψ1} Z_1 = D⁻¹ S_{ψ1} = -1/√2`. -/
theorem edgeCharacter_super : edgeCharacter Zvac (cls 1) = -(Real.sqrt 2 : ℂ)⁻¹ := by
  classical
  rw [edgeCharacter, finsum_two']
  simp only [finsum_two', cc_apply, globalDim_super, sMatrix, Matrix.of_apply, qtrace_eq, Zvac,
    Pi.single_apply, (simpleClassEquiv (G := ZMod 2)).apply_eq_iff_eq,
    v_comp, v_braidingS, pivotS, rightDual_as, cls_as]
  norm_num [show sz 1 1 = -1 from by decide, show sz 1 0 = 1 from by decide,
    show sz 0 1 = 1 from by decide, show sz 1 (-1) = -1 from by decide,
    show sz 0 (-0) = 1 from by decide, show sz (-1) 0 = 1 from by decide,
    show sz 0 0 = 1 from by decide, show sz (-1) (-(-1)) = -1 from by decide,
    show sz 0 (-1) = 1 from by decide, show sz (-1) 1 = -1 from by decide,
    show sz (-1) (-1) = -1 from by decide, show sz (-0) 0 = 1 from by decide, cls_as, tensorObj_as,
    show sz (1 + 0) (0 + 1) = -1 from by decide]

/-- Degenerate: in `Vec` (`D = 1`, `S = 1`, `C = 1`), `Z̃_1 = Z_1`. -/
theorem edgeCharacter_vec (Z : SimpleClass (Ln Unit) → ℂ) :
    edgeCharacter Z (cls ()) = Z (cls ()) := by
  classical
  have hD : globalDim (Ln Unit) = 1 := by
    rw [globalDim, finsum_unit, qdim_eq, v_pivotU]; norm_num
  rw [edgeCharacter, finsum_unit, finsum_unit, cc_apply, if_pos rfl, hD]
  simp only [sMatrix, Matrix.of_apply, qtrace_eq, v_comp, v_braidingU,
    v_pivotU]
  norm_num

/-- Degenerate: with `H_a = 0` on `ℂ²`, `Z_a = Tr 1 = 2`. -/
theorem anyonPartitionFunction_zero :
    Matrix.anyonPartitionFunction (fun _ : Unit => (0 : Matrix (Fin 2) (Fin 2) ℂ)) 1 () = 2 := by
  simp [Matrix.anyonPartitionFunction, Matrix.partitionFunction, NormedSpace.exp_zero]

/-- With `H_a = diag(1, 0)` at `T = 1`, `Z_a = e^{-1} + 1` (the Boltzmann weight
`e^{-E/T}`, not `e^{E/T}`). -/
theorem anyonPartitionFunction_diag :
    Matrix.anyonPartitionFunction (fun _ : Unit => Matrix.diagonal ![(1 : ℂ), 0]) 1 () =
      Complex.exp (-1) + 1 := by
  rw [Matrix.anyonPartitionFunction, Matrix.partitionFunction, Complex.ofReal_one, inv_one,
    one_smul,
    show -Matrix.diagonal ![(1 : ℂ), 0] = Matrix.diagonal (-![(1 : ℂ), 0]) from
      Matrix.diagonal_neg _, Matrix.exp_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two,
    Pi.coe_exp, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  simp

/-- `rightPartialTrace` closes the `b`-loop with the spherical pivotal structure, no curl:
on `ℤ`-graded lines (`θ_⟨1⟩ = 2`), the `⟨1⟩`-loop of the identity is `d_⟨1⟩ = 2 · 2⁻¹ = 1`.
Catches a loop closed by the bare braiding (uncompensated curl `θ⁻¹`), which gives `1/2`; super
lines have trivial twist and do not separate the two.
Catalogue: qt-con-generalized-s-matrix-operator-s-z-on-the-punctured-torus-spa. -/
theorem rightPartialTrace_int_one :
    v (rightPartialTrace (𝟙 (𝟙_ (Ln ℤ) ⊗ (⟨1⟩ : Ln ℤ)))) = 1 := by
  rw [v_rightPartialTrace]
  simp only [canonicalPivotal, v_id, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_inv,
    v_leftUnitor_hom, v_associator_inv, v_coev_right, v_ev_right, v_braidingZ, v_twistZ,
    rightDual_as, one_mul, mul_one]
  norm_num

/-- Agreement: `ManyBodyQuantumSystem.energyCurrentOp` is the source's `f̂_jk = -i[H_j, H_k]`,
the commutator of the local terms written as the ring Lie bracket `⁅H_j, H_k⁆`.
Catalogue: qt-def-quantum-energy-current-operator-between-two-hamiltonian-term. -/
theorem energyCurrentOp_agreement {ι n : Type*} [Fintype n] [DecidableEq n]
    (h : ι → Matrix n n ℂ) (j k : ι) :
    ManyBodyQuantumSystem.energyCurrentOp h j k = -Complex.I • ⁅h j, h k⁆ := by
  rw [ManyBodyQuantumSystem.energyCurrentOp, Ring.lie_def, neg_smul]

end CategoryTheory.AnyonModularSanity

namespace CategoryTheory.AnyonModularDagSanity

open MonoidalCategory

/-- A line of degree `as`, with a tag invisible to morphisms. -/
structure Ln (G : Type) where
  /-- The degree. -/
  as : G
  /-- The tag. -/
  tag : Bool

variable {G : Type}

/-- The untagged line of degree `g`. -/
def L (g : G) : Ln G := ⟨g, false⟩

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

theorem v_sum {X Y : Ln G} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    v (∑ i ∈ s, f i) = ∑ i ∈ s, v (f i) :=
  map_sum (AddMonoidHom.mk' (fun g : X ⟶ Y => v g) (fun _ _ => rfl)) f s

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
      exact ⟨⟨ofEq hd.symm (v f)⁻¹, hom_ext (mul_inv_cancel₀ hv),
        hom_ext (inv_mul_cancel₀ hv)⟩⟩

/-- The dagger is complex conjugation of scalars. -/
instance dagger : DaggerCategory (Ln G) where
  dagger f := mk (starRingEnd ℂ (v f))
    (fun h => by rw [v_eq_zero f (fun e => h e.symm), map_zero])
  dagger_id _ := hom_ext (map_one _)
  dagger_comp f g := hom_ext (by
    show starRingEnd ℂ (v f * v g) = starRingEnd ℂ (v g) * starRingEnd ℂ (v f)
    rw [map_mul, mul_comm])
  dagger_dagger f := hom_ext (Complex.conj_conj (v f))

@[simp] theorem v_dagger {X Y : Ln G} (f : X ⟶ Y) : v (f†) = starRingEnd ℂ (v f) := rfl

/-- Every line is absolutely simple. -/
instance absolutelySimple (X : Ln G) : IsAbsolutelySimple ℂ X where
  toSimple := simple X
  surjective_algebraMap f :=
    ⟨v f, hom_ext (by rw [Algebra.algebraMap_eq_smul_one]; exact mul_one (v f))⟩

theorem scalar_eq {X : Ln G} [IsAbsolutelySimple ℂ X] (f : X ⟶ X) :
    IsAbsolutelySimple.scalar ℂ f = v f := by
  have h := congrArg v (Classical.choose_spec
    (IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := X) f))
  rw [Algebra.algebraMap_eq_smul_one] at h
  exact (mul_one _).symm.trans h

theorem as_eq_of_iso {X Y : Ln G} (e : X ≅ Y) : X.as = Y.as := by
  by_contra h
  have h1 : v e.hom * v e.inv = 1 := congrArg v e.hom_inv_id
  rw [v_eq_zero e.hom h, zero_mul] at h1
  exact zero_ne_one h1

/-- The isomorphism with scalar `1` between lines of equal degree. -/
def isoOfEq {X Y : Ln G} (h : X.as = Y.as) : X ≅ Y :=
  ⟨ofEq h 1, ofEq h.symm 1, hom_ext (mul_one 1), hom_ext (mul_one 1)⟩

/-- Simple classes of graded lines are the degrees. -/
def simpleClassEquiv : G ≃ SimpleClass (Ln G) where
  toFun g := ⟨_root_.Quotient.mk (isIsomorphicSetoid (Ln G)) (L g), simple _⟩
  invFun i := i.1.out.as
  left_inv g := as_eq_of_iso
    (_root_.Quotient.mk_out (s := isIsomorphicSetoid (Ln G)) (L g)).some
  right_inv i := Subtype.ext ((_root_.Quotient.sound
    (show IsIsomorphic (L i.1.out.as) i.1.out from ⟨isoOfEq rfl⟩)).trans
      (_root_.Quotient.out_eq (s := isIsomorphicSetoid (Ln G)) i.1))

theorem cls_out_as (g : G) : (simpleClassEquiv g).1.out.as = g := simpleClassEquiv.left_inv g

variable [AddMonoid G]

/-- The tensor product adds degrees and multiplies scalars. -/
instance monoidalStruct : MonoidalCategoryStruct (Ln G) where
  tensorObj X Y := ⟨X.as + Y.as, false⟩
  whiskerLeft X _ _ f := mk (v f) (fun h => v_eq_zero f (fun e => h (congrArg (X.as + ·) e)))
  whiskerRight f Y := mk (v f) (fun h => v_eq_zero f (fun e => h (congrArg (· + Y.as) e)))
  tensorHom {X₁ Y₁ X₂ Y₂} f g := mk (v f * v g) (fun h => by
    by_cases hf : X₁.as = Y₁.as
    · rw [v_eq_zero g (fun e => h (show X₁.as + X₂.as = Y₁.as + Y₂.as by rw [hf, e])),
        mul_zero]
    · rw [v_eq_zero f hf, zero_mul])
  tensorUnit := ⟨0, false⟩
  associator X Y Z := isoOfEq (add_assoc X.as Y.as Z.as)
  leftUnitor X := isoOfEq (zero_add X.as)
  rightUnitor X := isoOfEq (add_zero X.as)

@[simp] theorem tensorObj_as (X Y : Ln G) : (X ⊗ Y).as = X.as + Y.as := rfl
@[simp] theorem tensorUnit_as : (𝟙_ (Ln G)).as = 0 := rfl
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

omit [AddMonoid G] in
@[simp] theorem L_as (g : G) : (L g).as = g := rfl

/-- The scalars `i^{ab}` (the `ℤ/4` anyon lifted to `ℤ`). -/
def iPow (g h : ℤ) : ℂ := Complex.I ^ (g * h)

theorem iPow_unit (g h : ℤ) : iPow g h * starRingEnd ℂ (iPow g h) = 1 := by
  rw [iPow, map_zpow₀, ← mul_zpow, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg, one_zpow]

/-- The scalars `(-1)^b`, which are additive in `b` only. -/
def negOnePow (_g h : ℤ) : ℂ := (-1) ^ h

theorem negOnePow_unit (g h : ℤ) : negOnePow g h * starRingEnd ℂ (negOnePow g h) = 1 := by
  rw [negOnePow, map_zpow₀, ← mul_zpow, map_neg, map_one, neg_one_mul, neg_neg, one_zpow]

/-- The scalars `exp(i a b)`, a bicharacter of modulus `1` that is no root of unity. -/
def expChi (g h : ℤ) : ℂ := Complex.exp (Complex.I * g * h)

theorem expChi_unit (g h : ℤ) : expChi g h * starRingEnd ℂ (expChi g h) = 1 := by
  rw [expChi, ← Complex.exp_conj, ← Complex.exp_add, map_mul, map_mul, Complex.conj_I,
    map_intCast, map_intCast, show Complex.I * g * h + -Complex.I * g * h = 0 by ring,
    Complex.exp_zero]

/-- The real function `X` on the labels of `ZMod 2`-graded lines, `X_0 = 0`, `X_1 = 1`. -/
def gaugeX (a : SimpleClass (Ln (ZMod 2))) : ℝ := if a.1.out.as = 1 then 1 else 0

theorem gaugeX_zero : gaugeX (simpleClassEquiv (0 : ZMod 2)) = 0 := by
  rw [gaugeX, cls_out_as]; exact if_neg (by decide)

theorem gaugeX_one : gaugeX (simpleClassEquiv (1 : ZMod 2)) = 1 := by
  rw [gaugeX, cls_out_as]; exact if_pos rfl

/-- The degree equation `0 = 1 + 1` behind `V_0^{11} ≠ 0` on `ZMod 2`-graded lines. -/
theorem deg_one_one : (simpleClassEquiv (0 : ZMod 2)).1.out.as =
    ((simpleClassEquiv (1 : ZMod 2)).1.out ⊗ (simpleClassEquiv (1 : ZMod 2)).1.out).as :=
  ((cls_out_as 0).trans (by decide : (0 : ZMod 2) = 1 + 1)).trans
    (by rw [tensorObj_as, cls_out_as])

end CategoryTheory.AnyonModularDagSanity

namespace CategoryTheory.AnyonModularCyclicSanity

open TensorCat (Pointed Bicharacter stdBicharacter)
open TensorCat.Pointed MonoidalCategory RibbonCategory

attribute [local instance] TensorCat.Pointed.ribbonCategory

/-- Characterisation: in the pointed theory of a bicharacter `b` on `G` (labels `g ∈ G`,
antiparticle `ḡ = -g`) the charge conjugation matrix has entries `C_{g,h} = δ_{-g,h}`. -/
theorem chargeConjugationMatrix_label {G : Type} [AddCommGroup G] [DecidableEq G]
    (b : Bicharacter G ℂ) (g h : G) :
    chargeConjugationMatrix (Pointed b) (label b g) (label b h) =
      if -g = h then 1 else 0 := by
  rw [chargeConjugationMatrix, Matrix.of_apply, dualClass_label]
  by_cases hgh : -g = h
  · rw [if_pos hgh, if_pos (by rw [hgh])]
  · rw [if_neg hgh, if_neg]
    intro hq
    exact hgh (label_injective (Subtype.ext hq))

/-- In the `ℤ/3` theory (braiding `e^{2πi gh/3}`, three labels `0, 1, 2`) the
antiparticle of `1` is `2`: `C_{1,2} = 1`. -/
theorem chargeConjugation_three_one_two :
    chargeConjugationMatrix (Pointed (stdBicharacter 3)) (label _ 1) (label _ 2) = 1 := by
  rw [chargeConjugationMatrix_label, if_pos (by decide)]

/-- Non-instance: in the `ℤ/3` theory the label `1` is not its own antiparticle, `C_{1,1} = 0`:
the charge conjugation matrix is not the identity matrix. -/
theorem chargeConjugation_three_one_one :
    chargeConjugationMatrix (Pointed (stdBicharacter 3)) (label _ 1) (label _ 1) = 0 := by
  rw [chargeConjugationMatrix_label, if_neg (by decide)]

/-- The vacuum is its own antiparticle, `C_{0,0} = 1`. -/
theorem chargeConjugation_three_zero_zero :
    chargeConjugationMatrix (Pointed (stdBicharacter 3)) (label _ 0) (label _ 0) = 1 := by
  rw [chargeConjugationMatrix_label, if_pos (by decide)]

/-- `C² = 1` in the pointed theory of a finite group, the antiparticle of the
antiparticle being the particle. -/
theorem chargeConjugationMatrix_mul_self {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (b : Bicharacter G ℂ) :
    chargeConjugationMatrix (Pointed b) * chargeConjugationMatrix (Pointed b) = 1 := by
  ext a c
  obtain ⟨g, rfl⟩ := label_surjective a
  obtain ⟨h, rfl⟩ := label_surjective c
  rw [Matrix.mul_apply, sum_label, Matrix.one_apply]
  simp only [chargeConjugationMatrix_label, label_injective.eq_iff]
  rw [Finset.sum_eq_single (-g) (fun k _ hk => by rw [if_neg (Ne.symm hk), zero_mul])
    (fun hg => (hg (Finset.mem_univ _)).elim), if_pos rfl, one_mul, neg_neg]

/-- `C` is symmetric in the pointed theory of a bicharacter: `b̄ = a` iff `ā = b`. -/
theorem chargeConjugationMatrix_transpose {G : Type} [AddCommGroup G] [DecidableEq G]
    (b : Bicharacter G ℂ) :
    (chargeConjugationMatrix (Pointed b)).transpose =
      chargeConjugationMatrix (Pointed b) := by
  ext a c
  obtain ⟨g, rfl⟩ := label_surjective a
  obtain ⟨h, rfl⟩ := label_surjective c
  rw [Matrix.transpose_apply, chargeConjugationMatrix_label, chargeConjugationMatrix_label]
  exact if_congr (neg_eq_iff_eq_neg.trans eq_comm) rfl rfl

/-- The `ℤ/3` theory has global dimension `D² = 3` (three labels of dimension `1`). -/
theorem globalDim_three : globalDim (Pointed (stdBicharacter 3)) = 3 := by
  rw [globalDim_eq_card, ZMod.card]
  norm_num

/-- In the `ℤ/3` theory `S² = D² C` with `D² = 3`: the charge conjugation matrix is the
square of the normalised `S`-matrix, the rotation of the torus by 180 degrees. -/
theorem sMatrix_three_mul_self :
    sMatrix (Pointed (stdBicharacter 3)) * sMatrix (Pointed (stdBicharacter 3)) =
      (3 : ℂ) • chargeConjugationMatrix (Pointed (stdBicharacter 3)) := by
  ext a c
  obtain ⟨g, rfl⟩ := label_surjective a
  obtain ⟨h, rfl⟩ := label_surjective c
  rw [sMatrix_mul_self_label, Matrix.smul_apply, chargeConjugationMatrix_label]
  have key : ∀ g h : ZMod 3, 2 * (g + h) = 0 ↔ -g = h := by decide
  by_cases hgh : -g = h
  · rw [if_pos ((key g h).2 hgh), if_pos hgh]
    norm_num
  · rw [if_neg (fun e => hgh ((key g h).1 e)), if_neg hgh, smul_zero]

/-- The `ℤ/3` theory is modular: its `S`-matrix is invertible (the braiding is
non-degenerate), so the charge conjugation matrix is computed in a modular theory. -/
theorem isUnit_sMatrix_three : IsUnit (sMatrix (Pointed (stdBicharacter 3))) := by
  refine IsUnit.of_mul_eq_one ((3 : ℂ)⁻¹ • (sMatrix (Pointed (stdBicharacter 3)) *
    chargeConjugationMatrix (Pointed (stdBicharacter 3)))) ?_
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, sMatrix_three_mul_self, Matrix.smul_mul,
    chargeConjugationMatrix_mul_self, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- Non-instance: the charge conjugation matrix of the `ℤ/3` theory is not the identity. -/
theorem chargeConjugation_three_ne_one :
    chargeConjugationMatrix (Pointed (stdBicharacter 3)) ≠ 1 := by
  intro h
  have h1 := congrFun (congrFun h (label _ 1)) (label _ 1)
  rw [chargeConjugation_three_one_one, Matrix.one_apply_eq] at h1
  exact zero_ne_one h1

/-- Characterisation: every entry of the charge conjugation matrix of a ribbon category is
`1` or `0`. -/
theorem chargeConjugationMatrix_eq_one_or_zero {C : Type} [Category.{0} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C] [Preadditive C] [Linear ℂ C]
    (a c : SimpleClass C) :
    chargeConjugationMatrix C a c = 1 ∨ chargeConjugationMatrix C a c = 0 := by
  classical
  rw [chargeConjugationMatrix, Matrix.of_apply]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Characterisation: a label has at most one antiparticle: a row of the charge conjugation
matrix of a ribbon category has at most one entry `1`. -/
theorem chargeConjugationMatrix_unique {C : Type} [Category.{0} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C] [Preadditive C] [Linear ℂ C]
    (a c c' : SimpleClass C) (h : chargeConjugationMatrix C a c = 1)
    (h' : chargeConjugationMatrix C a c' = 1) : c = c' := by
  classical
  rw [chargeConjugationMatrix, Matrix.of_apply] at h h'
  split_ifs at h h' with h₁ h₂
  · exact Subtype.ext (h₁.symm.trans h₂)
  · exact absurd h' zero_ne_one
  · exact absurd h zero_ne_one
  · exact absurd h zero_ne_one

end CategoryTheory.AnyonModularCyclicSanity

/-! ### The Hilbert space of the torus -/

namespace CategoryTheory.AnyonModularTorusSanity

open TensorCat (Pointed Bicharacter stdBicharacter)
open TensorCat.Pointed MonoidalCategory RibbonCategory

attribute [local instance] TensorCat.Pointed.ribbonCategory

universe v u

section General

variable (C : Type u) [Category.{v} C] [Preadditive C] [Fintype (SimpleClass C)]

/-- The torus space is a Hilbert space in which the labels are an orthonormal family: the basis
vectors of two labels have inner product `1` if the labels agree and `0` if they differ. -/
theorem inner_torusSpace_single [DecidableEq (SimpleClass C)] (a b : SimpleClass C) :
    inner ℂ (EuclideanSpace.single a (1 : ℂ) : torusSpace C) (EuclideanSpace.single b (1 : ℂ)) =
      if a = b then 1 else 0 := by
  rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
  split_ifs <;> simp

/-- The labels are an orthonormal basis of the torus space: there is one basis vector for each
label. -/
theorem exists_orthonormalBasis_torusSpace [DecidableEq (SimpleClass C)] :
    ∃ e : OrthonormalBasis (SimpleClass C) ℂ (torusSpace C),
      ∀ a, e a = EuclideanSpace.single a (1 : ℂ) :=
  ⟨EuclideanSpace.basisFun (SimpleClass C) ℂ, fun a => EuclideanSpace.basisFun_apply _ _ a⟩

/-- The norm of a vector of the torus space: the sum of the squares of the absolute values of
its coordinates in the label basis is the square of its norm. -/
theorem norm_sq_torusSpace (x : torusSpace C) : ‖x‖ ^ 2 = ∑ a, ‖x a‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq x

end General

/-- In the `ℤ/3` theory the entries of the `S`-matrix satisfy `∑_k \bar S_{k,g} S_{k,h} = 3 δ_{g,h}`. -/
theorem conjTranspose_sMatrix_three_mul_self :
    (sMatrix (Pointed (stdBicharacter 3))).conjTranspose * sMatrix (Pointed (stdBicharacter 3)) =
      (3 : ℂ) • (1 : Matrix _ _ ℂ) := by
  ext a c
  obtain ⟨g, rfl⟩ := label_surjective a
  obtain ⟨h, rfl⟩ := label_surjective c
  rw [Matrix.mul_apply, sum_label]
  simp only [Matrix.conjTranspose_apply, sMatrix_stdBicharacter, Complex.star_def,
    ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  have key : ∀ k : ZMod 3, - -(2 * k * g) + -(2 * k * h) = k * (2 * (g - h)) := fun k => by ring
  simp only [key]
  rw [TensorCat.sum_stdAddChar_mul, Matrix.smul_apply]
  have key2 : ∀ g h : ZMod 3, 2 * (g - h) = 0 ↔ g = h := by decide
  by_cases hgh : g = h
  · rw [if_pos ((key2 g h).2 hgh), hgh, Matrix.one_apply_eq]
    norm_num
  · rw [if_neg (fun e => hgh ((key2 g h).1 e)),
      Matrix.one_apply_ne (fun e => hgh (label_injective e)), smul_zero]

/-- In the `ℤ/3` theory, which is modular, the `S`-matrix acts on the torus space and multiplies
inner products by `D² = 3`: the normalised `S`-matrix `S / D` is unitary, so it carries the
orthonormal label basis of one circle to another orthonormal basis of the same space. -/
theorem inner_sMatrix_three (x y : torusSpace (Pointed (stdBicharacter 3))) :
    inner ℂ (Matrix.toEuclideanLin (sMatrix (Pointed (stdBicharacter 3))) x)
        (Matrix.toEuclideanLin (sMatrix (Pointed (stdBicharacter 3))) y) =
      3 * inner ℂ x y := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, conjTranspose_sMatrix_three_mul_self]
  simp [inner_smul_right]

end CategoryTheory.AnyonModularTorusSanity
