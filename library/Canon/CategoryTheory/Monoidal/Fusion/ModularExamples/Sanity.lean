import Canon.CategoryTheory.Monoidal.Fusion.ModularExamples
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CategoryTheory.ModularExamplesSanity

open MonoidalCategory RibbonCategory Complex

universe v u

/-- A line of degree `as`, tagged by `n`. -/
structure Ln (G : Type) (n : ℕ) where
  /-- The degree. -/
  as : G

variable {G : Type} {n : ℕ}

/-- The scalars allowed from `X` to `Y`, zero unless the degrees agree. -/
def homSub (X Y : Ln G n) : Submodule ℂ ℂ where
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
def lcomp {X Y Z : Ln G n} (f : homSub X Y) (g : homSub Y Z) : homSub X Z :=
  ⟨f.1 * g.1, show X.as ≠ Z.as → f.1 * g.1 = 0 from fun h => by
    by_cases hXY : X.as = Y.as
    · rw [(g.2 : Y.as ≠ Z.as → g.1 = 0) (fun e => h (hXY.trans e)), mul_zero]
    · rw [(f.2 : X.as ≠ Y.as → f.1 = 0) hXY, zero_mul]⟩

/-- Graded lines form a category. -/
instance category : Category (Ln G n) where
  Hom X Y := homSub X Y
  id X := ⟨1, show X.as ≠ X.as → (1 : ℂ) = 0 from fun h => (h rfl).elim⟩
  comp := lcomp
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)

/-- The scalar of a morphism. -/
def v {X Y : Ln G n} (f : X ⟶ Y) : ℂ := Subtype.val (f : homSub X Y)

theorem hom_ext {X Y : Ln G n} {f g : X ⟶ Y} (h : v f = v g) : f = g := Subtype.ext h

theorem v_eq_zero {X Y : Ln G n} (f : X ⟶ Y) (h : X.as ≠ Y.as) : v f = 0 :=
  ((f : homSub X Y).2 : X.as ≠ Y.as → v f = 0) h

/-- The morphism with scalar `z` between lines of equal degree. -/
def ofEq {X Y : Ln G n} (h : X.as = Y.as) (z : ℂ) : X ⟶ Y :=
  ⟨z, show X.as ≠ Y.as → z = 0 from fun h' => (h' h).elim⟩

/-- The morphism with scalar `z`, given that `z = 0` across degrees. -/
def mk {X Y : Ln G n} (z : ℂ) (hz : X.as ≠ Y.as → z = 0) : X ⟶ Y := ⟨z, hz⟩

@[simp] theorem v_ofEq {X Y : Ln G n} (h : X.as = Y.as) (z : ℂ) : v (ofEq h z) = z := rfl
@[simp] theorem v_mk {X Y : Ln G n} (z : ℂ) (hz : X.as ≠ Y.as → z = 0) : v (mk z hz) = z := rfl
@[simp] theorem v_id (X : Ln G n) : v (𝟙 X) = 1 := rfl
@[simp] theorem v_comp {X Y Z : Ln G n} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl

/-- A morphism is zero or between equal objects. -/
theorem deg_cases {X Y : Ln G n} (f : X ⟶ Y) : X = Y ∨ v f = 0 := by
  by_cases h : X.as = Y.as
  · exact Or.inl (congrArg Ln.mk h)
  · exact Or.inr (v_eq_zero f h)

/-- Graded lines are preadditive. -/
instance preadditive : Preadditive (Ln G n) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSub X Y))
  add_comp _ _ _ f f' g := hom_ext (add_mul (v f) (v f') (v g))
  comp_add _ _ _ f g g' := hom_ext (mul_add (v f) (v g) (v g'))

@[simp] theorem v_add {X Y : Ln G n} (f g : X ⟶ Y) : v (f + g) = v f + v g := rfl
@[simp] theorem v_zero {X Y : Ln G n} : v (0 : X ⟶ Y) = 0 := rfl

/-- The isomorphism with scalar `1` between lines of equal degree. -/
def isoOfEq {X Y : Ln G n} (h : X.as = Y.as) : X ≅ Y :=
  ⟨ofEq h 1, ofEq h.symm 1, hom_ext (mul_one 1), hom_ext (mul_one 1)⟩

/-- The scalar of a morphism, as an additive map. -/
def vHom (X Y : Ln G n) : (X ⟶ Y) →+ ℂ where
  toFun := v
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem vHom_apply {X Y : Ln G n} (f : X ⟶ Y) : vHom X Y f = v f := rfl

variable [AddCommGroup G]

/-- The tensor product adds degrees and multiplies scalars. -/
instance monoidalStruct : MonoidalCategoryStruct (Ln G n) where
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

@[simp] theorem tensorObj_as (X Y : Ln G n) : (X ⊗ Y).as = X.as + Y.as := rfl
@[simp] theorem v_whiskerLeft (X : Ln G n) {Y Z : Ln G n} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl
@[simp] theorem v_whiskerRight {X Y : Ln G n} (f : X ⟶ Y) (Z : Ln G n) : v (f ▷ Z) = v f := rfl
@[simp] theorem v_tensorHom {X₁ Y₁ X₂ Y₂ : Ln G n} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl
@[simp] theorem v_associator_hom (X Y Z : Ln G n) : v (α_ X Y Z).hom = 1 := rfl
@[simp] theorem v_associator_inv (X Y Z : Ln G n) : v (α_ X Y Z).inv = 1 := rfl
@[simp] theorem v_leftUnitor_hom (X : Ln G n) : v (λ_ X).hom = 1 := rfl
@[simp] theorem v_leftUnitor_inv (X : Ln G n) : v (λ_ X).inv = 1 := rfl
@[simp] theorem v_rightUnitor_hom (X : Ln G n) : v (ρ_ X).hom = 1 := rfl
@[simp] theorem v_rightUnitor_inv (X : Ln G n) : v (ρ_ X).inv = 1 := rfl

/-- Graded lines form a monoidal category. -/
instance monoidal : MonoidalCategory (Ln G n) where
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

/-- The tensor product of graded lines is bilinear (whiskering keeps the scalar). -/
instance monoidalPreadditive : MonoidalPreadditive (Ln G n) where
  whiskerLeft_zero := hom_ext rfl
  zero_whiskerRight := hom_ext rfl
  whiskerLeft_add _ _ := hom_ext rfl
  add_whiskerRight _ _ := hom_ext rfl

/-- Lines of opposite degrees are dual, unit and counit of scalar `1`. -/
@[instance_reducible] def pair (X Y : Ln G n) (h : X.as + Y.as = 0) : ExactPairing X Y where
  coevaluation' := ofEq h.symm 1
  evaluation' := ofEq ((add_comm Y.as X.as).trans h) 1
  coevaluation_evaluation' := hom_ext (by simp)
  evaluation_coevaluation' := hom_ext (by simp)

/-- Right duals `⟨a⟩ᘁ = ⟨-a⟩`. -/
instance rightRigid : RightRigidCategory (Ln G n) where
  rightDual X := { rightDual := ⟨-X.as⟩, exact := pair X ⟨-X.as⟩ (add_neg_cancel X.as) }

@[simp] theorem v_coev_right (X : Ln G n) : v (η_ X Xᘁ) = 1 := rfl
@[simp] theorem v_ev_right (X : Ln G n) : v (ε_ X Xᘁ) = 1 := rfl

theorem v_rightAdjointMate {X Y : Ln G n} (f : X ⟶ Y) : v (fᘁ) = v f := by
  simp only [rightAdjointMate, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_inv,
    v_leftUnitor_hom, v_associator_inv, v_coev_right, v_ev_right, one_mul, mul_one]

/-- The braiding of scalar `b(a, c) = ±1` for a bicharacter `b`. -/
@[instance_reducible] noncomputable def braided (b : G → G → ℤ) (h0 : ∀ x y, b x y * b x y = 1)
    (hl : ∀ x y z, b (x + y) z = b x z * b y z) (hr : ∀ x y z, b x (y + z) = b x y * b x z) :
    BraidedCategory (Ln G n) where
  braiding X Y :=
    { hom := ofEq (add_comm X.as Y.as) (b X.as Y.as)
      inv := ofEq (add_comm Y.as X.as) (b X.as Y.as)
      hom_inv_id := hom_ext (by simp only [v_comp, v_ofEq, v_id]; exact_mod_cast h0 _ _)
      inv_hom_id := hom_ext (by simp only [v_comp, v_ofEq, v_id]; exact_mod_cast h0 _ _) }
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

/-- The twist of scalar `t(a) = ±1`, balanced against the braiding. -/
@[instance_reducible] noncomputable def ribbon [BraidedCategory (Ln G n)] (t : G → ℤ)
    (h0 : ∀ x, t x * t x = 1) (hneg : ∀ x, t (-x) = t x)
    (hbal : ∀ X Y : Ln G n, ((t (X.as + Y.as) : ℤ) : ℂ) =
      v (β_ X Y).hom * (v (β_ Y X).hom * ((t X.as : ℂ) * (t Y.as : ℂ)))) :
    RibbonCategory (Ln G n) where
  twist X := ⟨ofEq rfl (t X.as), ofEq rfl (t X.as),
    hom_ext (by simp only [v_comp, v_ofEq, v_id]; exact_mod_cast h0 _),
    hom_ext (by simp only [v_comp, v_ofEq, v_id]; exact_mod_cast h0 _)⟩
  twist_naturality f := hom_ext (by
    rcases deg_cases f with h | h
    · subst h; exact mul_comm _ _
    · simp [h])
  twist_tensor X Y := hom_ext (hbal X Y)
  twist_rightDual X := hom_ext (by
    rw [v_rightAdjointMate]
    show ((t (-X.as) : ℤ) : ℂ) = t X.as
    rw [hneg])

theorem invariantTrace_eq [BraidedCategory (Ln G n)] [RibbonCategory (Ln G n)] {X : Ln G n}
    (f : X ⟶ X) : invariantTrace (vHom _ _) f =
      v f * (v (BalancedCategory.twist X).hom * v (β_ X Xᘁ).hom) := by
  simp only [invariantTrace, vHom_apply, canonicalPivotal, v_comp, v_whiskerLeft, v_whiskerRight,
    v_rightUnitor_inv, v_leftUnitor_hom, v_associator_inv, v_coev_right, v_ev_right, one_mul,
    mul_one]

/-- The super sign, `-1` iff both degrees are odd. -/
def sz (x y : ZMod 2) : ℤ := if x = 1 ∧ y = 1 then -1 else 1

/-- The parity sign `(-1)^x`. -/
def par (x : ZMod 2) : ℤ := if x = 1 then -1 else 1

theorem sz_sq : ∀ x y : ZMod 2, sz x y * sz x y = 1 := by decide
theorem sz_add_left : ∀ x y z : ZMod 2, sz (x + y) z = sz x z * sz y z := by decide
theorem sz_add_right : ∀ x y z : ZMod 2, sz x (y + z) = sz x y * sz x z := by decide
theorem par_sq : ∀ x : ZMod 2, par x * par x = 1 := by decide
theorem par_neg : ∀ x : ZMod 2, par (-x) = par x := by decide

/-- Unitary `sVec`: super braiding. -/
noncomputable instance braided0 : BraidedCategory (Ln (ZMod 2) 0) :=
  braided sz sz_sq sz_add_left sz_add_right

/-- Unitary `sVec`: twist `(-1)^x`. -/
noncomputable instance ribbon0 : RibbonCategory (Ln (ZMod 2) 0) :=
  ribbon par par_sq par_neg fun X Y => by
    show ((par (X.as + Y.as) : ℤ) : ℂ) = (sz X.as Y.as : ℂ) * ((sz Y.as X.as : ℂ) *
      ((par X.as : ℂ) * (par Y.as : ℂ)))
    have h : ∀ a c : ZMod 2, par (a + c) = sz a c * (sz c a * (par a * par c)) := by decide
    exact_mod_cast h X.as Y.as

/-- The odd line of unitary `sVec`. -/
def odd : Ln (ZMod 2) 0 := ⟨1⟩

/-- In unitary `sVec` the fermion has `tr(𝟙_f) = d_f = 1` (canonical pivotal structure:
twist `-1` times the self-braiding `-1`; without the twist it would be `-1`). -/
theorem invariantTrace_odd : invariantTrace (vHom _ _) (𝟙 odd) = 1 := by
  rw [invariantTrace_eq]
  show (1 : ℂ) * (((par 1 : ℤ) : ℂ) * ((sz 1 (-1) : ℤ) : ℂ)) = 1
  have hp : par 1 = -1 := by decide
  have hs : sz 1 (-1) = -1 := by decide
  rw [hp, hs]; norm_num

/-- Non-instance: the identity of the fermion of `sVec` is not negligible (`tr(𝟙 ≫ 𝟙) = 1`). -/
theorem not_isNegligible_id_odd : ¬ IsNegligible (vHom _ _) (𝟙 odd) := fun h => by
  have h1 := h (𝟙 odd)
  rw [Category.comp_id, invariantTrace_odd] at h1
  exact one_ne_zero h1

/-- Characterisation: the relation `f ~ f'` is reflexive, also on non-negligible morphisms. -/
theorem negligibleRel_id_odd : negligibleRel (vHom _ _) (𝟙 odd) (𝟙 odd) := fun g => by
  rw [sub_self, Limits.zero_comp, invariantTrace_eq]
  simp

section Ideal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]

/-- The canonical pivotal structure is natural, `a ≫ p_Y = p_X ≫ a**`. -/
theorem canonicalPivotal_naturality {X Y : C} (a : X ⟶ Y) :
    a ≫ canonicalPivotal Y = canonicalPivotal X ≫ (aᘁ)ᘁ := by
  have ht := BalancedCategory.twist_naturality a
  simp only [canonicalPivotal, Category.assoc, reassoc_of% ht]
  congr 1
  have h1 : ε_ X Xᘁ ▷ (Xᘁ)ᘁ ≫ (λ_ (Xᘁ)ᘁ).hom ≫ (aᘁ)ᘁ =
      (Xᘁ ⊗ X) ◁ (aᘁ)ᘁ ≫ ε_ X Xᘁ ▷ (Yᘁ)ᘁ ≫ (λ_ (Yᘁ)ᘁ).hom := by
    rw [← leftUnitor_naturality, ← whisker_exchange_assoc]
  have h2 : X ◁ η_ Xᘁ (Xᘁ)ᘁ ≫ (α_ X Xᘁ (Xᘁ)ᘁ).inv ≫ (β_ X Xᘁ).hom ▷ (Xᘁ)ᘁ ≫
      (Xᘁ ⊗ X) ◁ (aᘁ)ᘁ =
      X ◁ η_ Yᘁ (Yᘁ)ᘁ ≫ (α_ X Yᘁ (Yᘁ)ᘁ).inv ≫ (X ◁ aᘁ ≫ (β_ X Xᘁ).hom) ▷ (Yᘁ)ᘁ := by
    rw [← whisker_exchange, ← associator_inv_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, coevaluation_comp_rightAdjointMate (aᘁ : Yᘁ ⟶ Xᘁ),
      MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      comp_whiskerRight]
  have h3 : (X ◁ aᘁ ≫ (β_ X Xᘁ).hom) ≫ ε_ X Xᘁ = (a ▷ Yᘁ ≫ (β_ Y Yᘁ).hom) ≫ ε_ Y Yᘁ := by
    rw [BraidedCategory.braiding_naturality_right, Category.assoc,
      rightAdjointMate_comp_evaluation, ← BraidedCategory.braiding_naturality_left_assoc,
      Category.assoc]
  have h4 : (ρ_ X).inv ≫ X ◁ η_ Yᘁ (Yᘁ)ᘁ ≫ (α_ X Yᘁ (Yᘁ)ᘁ).inv ≫ (a ▷ Yᘁ) ▷ (Yᘁ)ᘁ =
      a ≫ (ρ_ Y).inv ≫ Y ◁ η_ Yᘁ (Yᘁ)ᘁ ≫ (α_ Y Yᘁ (Yᘁ)ᘁ).inv := by
    rw [← associator_inv_naturality_left, whisker_exchange_assoc,
      ← rightUnitor_inv_naturality_assoc]
  symm
  calc _ = (ρ_ X).inv ≫ (X ◁ η_ Xᘁ (Xᘁ)ᘁ ≫ (α_ X Xᘁ (Xᘁ)ᘁ).inv ≫ (β_ X Xᘁ).hom ▷ (Xᘁ)ᘁ ≫
        (Xᘁ ⊗ X) ◁ (aᘁ)ᘁ) ≫ ε_ X Xᘁ ▷ (Yᘁ)ᘁ ≫ (λ_ (Yᘁ)ᘁ).hom := by
        rw [h1]; simp only [Category.assoc]
    _ = (ρ_ X).inv ≫ X ◁ η_ Yᘁ (Yᘁ)ᘁ ≫ (α_ X Yᘁ (Yᘁ)ᘁ).inv ≫
        ((X ◁ aᘁ ≫ (β_ X Xᘁ).hom) ≫ ε_ X Xᘁ) ▷ (Yᘁ)ᘁ ≫ (λ_ (Yᘁ)ᘁ).hom := by
        rw [h2]; simp only [Category.assoc, comp_whiskerRight]
    _ = ((ρ_ X).inv ≫ X ◁ η_ Yᘁ (Yᘁ)ᘁ ≫ (α_ X Yᘁ (Yᘁ)ᘁ).inv ≫ (a ▷ Yᘁ) ▷ (Yᘁ)ᘁ) ≫
        (β_ Y Yᘁ).hom ▷ (Yᘁ)ᘁ ≫ ε_ Y Yᘁ ▷ (Yᘁ)ᘁ ≫ (λ_ (Yᘁ)ᘁ).hom := by
        rw [h3]; simp only [Category.assoc, comp_whiskerRight]
    _ = _ := by rw [h4]; simp only [Category.assoc]

variable [Preadditive C] [MonoidalPreadditive C] (G : (𝟙_ C ⟶ 𝟙_ C) →+ ℂ)

/-- The trace is cyclic, `tr_G(a ≫ b) = tr_G(b ≫ a)`. -/
theorem invariantTrace_comm {X Y : C} (a : X ⟶ Y) (b : Y ⟶ X) :
    invariantTrace G (a ≫ b) = invariantTrace G (b ≫ a) := by
  simp only [invariantTrace]
  congr 1
  calc η_ X Xᘁ ≫ ((a ≫ b) ≫ canonicalPivotal X) ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ
      = (η_ X Xᘁ ≫ a ▷ Xᘁ) ≫ (b ≫ canonicalPivotal X) ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ := by
        simp only [Category.assoc, comp_whiskerRight]
    _ = η_ Y Yᘁ ≫ (Y ◁ aᘁ ≫ (b ≫ canonicalPivotal X) ▷ Xᘁ) ≫ ε_ Xᘁ (Xᘁ)ᘁ := by
        rw [← coevaluation_comp_rightAdjointMate a]; simp only [Category.assoc]
    _ = η_ Y Yᘁ ≫ (b ≫ canonicalPivotal X) ▷ Yᘁ ≫ ((Xᘁ)ᘁ ◁ aᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ) := by
        rw [whisker_exchange]; simp only [Category.assoc]
    _ = η_ Y Yᘁ ≫ ((b ≫ a) ≫ canonicalPivotal Y) ▷ Yᘁ ≫ ε_ Yᘁ (Yᘁ)ᘁ := by
        rw [← rightAdjointMate_comp_evaluation (aᘁ : Yᘁ ⟶ Xᘁ), ← comp_whiskerRight_assoc,
          Category.assoc, ← canonicalPivotal_naturality, Category.assoc]

/-- Characterisation: `0` is negligible (`tr_G(0) = 0` needs the bilinear tensor product). -/
theorem isNegligible_zero {X Y : C} : IsNegligible G (0 : X ⟶ Y) := fun _ => by
  simp [invariantTrace]

/-- Characterisation: the sum of two negligible morphisms is negligible. -/
theorem IsNegligible.add {X Y : C} {f f' : X ⟶ Y} (hf : IsNegligible G f)
    (hf' : IsNegligible G f') : IsNegligible G (f + f') := fun g => by
  have h := congrArg₂ (· + ·) (hf g) (hf' g)
  simp only [invariantTrace, add_zero] at h ⊢
  simpa [Preadditive.add_comp, ← map_add] using h

/-- Characterisation: a negligible morphism followed by any morphism is negligible. -/
theorem IsNegligible.comp {X Y Z : C} {f : X ⟶ Y} (hf : IsNegligible G f) (h : Y ⟶ Z) :
    IsNegligible G (f ≫ h) := fun g => by
  rw [Category.assoc]; exact hf (h ≫ g)

/-- Characterisation: any morphism followed by a negligible morphism is negligible (by cyclicity
of `tr_G`). -/
theorem IsNegligible.comp_left {W X Y : C} (h : W ⟶ X) {f : X ⟶ Y} (hf : IsNegligible G f) :
    IsNegligible G (h ≫ f) := fun g => by
  rw [Category.assoc, invariantTrace_comm, Category.assoc]; exact hf (g ≫ h)

end Ideal

/-- Degenerate: for the zero invariant every morphism is negligible, so `T̄` collapses:
`𝟙 = 0` in the quotient. -/
theorem negligibleQuotient_zero_collapse (X : Ln (ZMod 2) 0) :
    (Quotient.functor _ : Ln (ZMod 2) 0 ⥤
        NegligibleQuotient (0 : (𝟙_ (Ln (ZMod 2) 0) ⟶ 𝟙_ _) →+ ℂ)).map (𝟙 X) =
      (Quotient.functor _ : Ln (ZMod 2) 0 ⥤
        NegligibleQuotient (0 : (𝟙_ (Ln (ZMod 2) 0) ⟶ 𝟙_ _) →+ ℂ)).map 0 :=
  Quotient.sound _ fun _ => rfl

/-- `SU(2)_k` has `ℓ = k + 2` (`m = 1` for the single node `A₁`, `ȟ = 2`). -/
theorem levelOrder_sl2 (k : ℕ) : QuantumGroup.levelOrder (CartanMatrix.A 1) 2 k = k + 2 := by
  have h : (CartanMatrix.A 1).dynkinEdgeMultiplicity = 1 := by decide
  rw [QuantumGroup.levelOrder, h]
  simp

/-- `(G₂)_1` has `ℓ = 3 (1 + 4) = 15` (`m = 3`, `ȟ = 4`). -/
theorem levelOrder_G₂ : QuantumGroup.levelOrder CartanMatrix.G₂ 4 1 = 15 := by decide

/-- `V_α` depends only on `α`. -/
theorem typical_congr {r : ℕ} [r.AtLeastTwo] {α β : ℂ} (h : α = β) (hα : α ∈ QuantumSl2.typicalColours r)
    (hβ : β ∈ QuantumSl2.typicalColours r) :
    QuantumSl2.WeightModule.typical r α hα = QuantumSl2.WeightModule.typical r β hβ := by
  subst h; rfl

/-- `t ∉ ℤ` for a real `t` strictly between two consecutive integers. -/
theorem not_mem_range_intCast {t : ℝ} (n : ℤ) (h1 : (n : ℝ) < t) (h2 : t < n + 1) :
    (t : ℂ) ∉ Set.range ((↑) : ℤ → ℂ) := fun ⟨m, hm⟩ => by
  have hm' : (m : ℝ) = t := by exact_mod_cast hm
  have a : n < m := by exact_mod_cast hm' ▸ h1
  have b : m < n + 1 := by exact_mod_cast hm' ▸ h2
  omega

/-- At `r = 2` the modified dimension is `d(t) = -{1}/{t + 1} = -1 / cos(πt/2)`. -/
theorem normalization_two (t : ℝ) (hc : Real.cos (Real.pi * t / 2) ≠ 0) :
    QuantumSl2.normalization 2 t = -1 / Real.cos (Real.pi * t / 2) := by
  have hH : Finset.Icc 1 (2 - 1) = {1} := by decide
  have hw : ∀ x : ℂ, (Real.pi * I * x / (2 : ℕ) : ℂ) = Real.pi * x / 2 * I := fun x => by
    push_cast; ring
  have hp : cexp (Real.pi / 2 * I) = I := exp_pi_div_two_mul_I
  have hn : cexp (-(Real.pi / 2 * I)) = -I := by
    rw [show (-(Real.pi / 2 * I) : ℂ) = -Real.pi / 2 * I by ring]; exact exp_neg_pi_div_two_mul_I
  have e1 : QuantumSl2.qBracket 2 ((1 : ℕ) : ℂ) = 2 * I := by
    rw [QuantumSl2.qBracket, QuantumSl2.qPow, QuantumSl2.qPow, hw, hw,
      show (Real.pi * ((1 : ℕ) : ℂ) / 2 * I : ℂ) = Real.pi / 2 * I by push_cast; ring,
      show (Real.pi * -((1 : ℕ) : ℂ) / 2 * I : ℂ) = -(Real.pi / 2 * I) by push_cast; ring, hp, hn]
    ring
  have ez : ∀ s : ℂ, QuantumSl2.qBracket 2 (s + ((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ)) =
      I * (cexp (Real.pi * s / 2 * I) + cexp (-(Real.pi * s / 2 * I))) := fun s => by
    rw [QuantumSl2.qBracket, QuantumSl2.qPow, QuantumSl2.qPow, hw, hw,
      show (Real.pi * (s + ((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ)) / 2 * I : ℂ) =
        Real.pi * s / 2 * I + Real.pi / 2 * I by push_cast; ring,
      show (Real.pi * -(s + ((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ)) / 2 * I : ℂ) =
        -(Real.pi * s / 2 * I) + -(Real.pi / 2 * I) by push_cast; ring,
      exp_add, exp_add, hp, hn]
    ring
  have hcos : cexp (Real.pi * (t : ℂ) / 2 * I) + cexp (-(Real.pi * (t : ℂ) / 2 * I)) =
      2 * ((Real.cos (Real.pi * t / 2) : ℝ) : ℂ) := by
    rw [← two_cosh,
      show (Real.pi * (t : ℂ) / 2 : ℂ) = ((Real.pi * t / 2 : ℝ) : ℂ) by push_cast; ring,
      cosh_mul_I, ← ofReal_cos]
  have hc' : ((Real.cos (Real.pi * t / 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
  rw [QuantumSl2.normalization, hH, Finset.prod_singleton, e1, ez, hcos]
  field_simp
  ring

/-- For `r = 2`, `H_2 = {-1, 1}` and `d(α) = -1/cos(πα/2)`, so
`Ω_{1/3} = -2 V_{-2/3} + 2 V_{4/3}` (`cos(-π/3) = 1/2`, `cos(2π/3) = -1/2`). -/
theorem kirbyColor_two (hγ : ((1 / 3 : ℝ) : ℂ) ∉ Set.range ((↑) : ℤ → ℂ)) :
    QuantumSl2.kirbyColor 2 ((1 / 3 : ℝ) : ℂ) hγ =
      Finsupp.single (QuantumSl2.WeightModule.typical 2 ((-2 / 3 : ℝ) : ℂ)
          (Or.inl (not_mem_range_intCast (-1) (by norm_num) (by norm_num)))) (-2) +
        Finsupp.single (QuantumSl2.WeightModule.typical 2 ((4 / 3 : ℝ) : ℂ)
          (Or.inl (not_mem_range_intCast 1 (by norm_num) (by norm_num)))) 2 := by
  have hH : QuantumSl2.weightSetH 2 = {-1, 1} := by decide
  have a1 : ((1 / 3 : ℝ) : ℂ) + ((-1 : ℤ) : ℂ) = ((-2 / 3 : ℝ) : ℂ) := by push_cast; ring
  have a2 : ((1 / 3 : ℝ) : ℂ) + ((1 : ℤ) : ℂ) = ((4 / 3 : ℝ) : ℂ) := by push_cast; ring
  have c1 : Real.cos (Real.pi * (-2 / 3) / 2) = 1 / 2 := by
    rw [show Real.pi * (-2 / 3) / 2 = -(Real.pi / 3) by ring, Real.cos_neg, Real.cos_pi_div_three]
  have c2 : Real.cos (Real.pi * (4 / 3) / 2) = -(1 / 2) := by
    rw [show Real.pi * (4 / 3) / 2 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  rw [QuantumSl2.kirbyColor, hH, Finset.sum_pair (by decide)]
  congr 1
  · congr 1
    · exact typical_congr a1 _ _
    · rw [a1, normalization_two _ (by rw [c1]; norm_num), c1]; norm_num
  · congr 1
    · exact typical_congr a2 _ _
    · rw [a2, normalization_two _ (by rw [c2]; norm_num), c2]; norm_num

/-- For `u = ℂ` acting on `P = ℂ²` and `v` the trace, `z ↦ v(ρ(z)) = 2z`. -/
theorem centerToTorusState_trace (c : ℂ) (hc : c ∈ Subalgebra.center ℂ ℂ) :
    QuantumGroup.centerToTorusState (u := ℂ) (LinearMap.trace ℂ (Fin 2 → ℂ)) ⟨c, hc⟩ = 2 * c := by
  have h : Algebra.lsmul ℂ ℂ (Fin 2 → ℂ) c = c • 1 := LinearMap.ext fun _ => rfl
  simp [QuantumGroup.centerToTorusState, h, LinearMap.trace_one]
  ring

/-- Characterisation: the unit of the centre goes to the `P`-coloured solid torus `v(id_P)`. -/
theorem centerToTorusState_one {u P V : Type} [Ring u] [Algebra ℂ u] [AddCommGroup P]
    [Module ℂ P] [Module u P] [IsScalarTower ℂ u P] [AddCommGroup V] [Module ℂ V]
    (v : Module.End ℂ P →ₗ[ℂ] V) : QuantumGroup.centerToTorusState (u := u) v 1 = v 1 := by
  simp [QuantumGroup.centerToTorusState]

end CategoryTheory.ModularExamplesSanity
