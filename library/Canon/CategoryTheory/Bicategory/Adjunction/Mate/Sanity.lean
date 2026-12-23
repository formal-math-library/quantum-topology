import Canon.CategoryTheory.Bicategory.Adjunction.Mate
import Canon.Lemmas.ComplementaryLemmas.SquaringBicategory
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.PEquiv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.CategoryTheory.Category.GaloisConnection

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

section AdjunctionData

variable {f : a ⟶ b}

theorem unit_comp_whiskerLeft_eq (X : RightAdjoint f) {g' : b ⟶ a} (α : X.right ⟶ g') :
    X.adj.unit ≫ f ◁ α = (X.adj.homEquiv₁ (g := 𝟙 a) (h := g')).symm ((ρ_ _).hom ≫ α) := by
  rw [Adjunction.homEquiv₁_symm_apply]
  bicategory

/-- Between two adjunction data on `f` there is at most one unit-compatible 2-morphism. -/
theorem RightAdjoint.hom_subsingleton (X Y : RightAdjoint f) : Subsingleton (X ⟶ Y) := by
  constructor
  intro α β
  apply RightAdjoint.Hom.ext
  have hα := unit_comp_whiskerLeft_eq X (RightAdjoint.Hom.hom α)
  have hβ := unit_comp_whiskerLeft_eq X (RightAdjoint.Hom.hom β)
  rw [RightAdjoint.Hom.unit_comp] at hα hβ
  have h := (X.adj.homEquiv₁ (g := 𝟙 a) (h := Y.right)).symm.injective (hα.symm.trans hβ)
  simpa using h

/-- Between two adjunction data on `f` there is a unit-compatible 2-morphism. -/
theorem RightAdjoint.nonempty_hom (X Y : RightAdjoint f) : Nonempty (X ⟶ Y) :=
  ⟨RightAdjoint.Hom.mk ((ρ_ _).inv ≫ X.adj.homEquiv₁ (g := 𝟙 a) (h := Y.right) Y.adj.unit)
    (by rw [unit_comp_whiskerLeft_eq]; simp)⟩

end AdjunctionData

section Almost

/-- A biadjoint `g ⊣ f ⊣ g` is almost biadjoint, with shift `0`. -/
theorem isAlmostBiadjoint_of_biadjoint (A : Type*) [AddMonoid A] [HasShift (b ⟶ a) A]
    {f : a ⟶ b} {g : b ⟶ a} (h₁ : g ⊣ f) (h₂ : f ⊣ g) : IsAlmostBiadjoint A f :=
  ⟨g, g, h₁, h₂, 0, ⟨((shiftFunctorZero (b ⟶ a) A).app g).symm⟩⟩

/-- For a group of shifts, an almost biadjoint also has `l ≅ r⟨m⟩` (namely `m = -n`). -/
theorem IsAlmostBiadjoint.exists_left_iso_shift_right (A : Type*) [AddGroup A]
    [HasShift (b ⟶ a) A] {f : a ⟶ b} (h : IsAlmostBiadjoint A f) :
    ∃ (l r : b ⟶ a) (_ : l ⊣ f) (_ : f ⊣ r) (m : A),
      Nonempty (l ≅ (shiftFunctor (b ⟶ a) m).obj r) := by
  obtain ⟨l, r, h₁, h₂, n, ⟨e⟩⟩ := h
  exact ⟨l, r, h₁, h₂, -n, ⟨((shiftFunctorCompIsoId (b ⟶ a) n (-n) (add_neg_cancel n)).app l).symm
    ≪≫ (shiftFunctor (b ⟶ a) (-n)).mapIso e.symm⟩⟩

/-- A Frobenius 1-morphism `g ⊣ f ⊣ g` is almost Frobenius, with twist `𝟙 a`. -/
theorem isAlmostFrobenius_of_frobenius {f : a ⟶ b} {g : b ⟶ a} (h₁ : g ⊣ f) (h₂ : f ⊣ g) :
    IsAlmostFrobenius f :=
  ⟨g, g, h₁, h₂, Or.inl ⟨𝟙 a, ⟨𝟙 a, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩, ⟨(ρ_ g).symm⟩⟩⟩

/-- If `r ≅ l ≫ s` (resp. `r ≅ s ≫ l`) with `s` an equivalence, then also `l ≅ r ≫ t`
(resp. `l ≅ t ≫ r`) with `t` an equivalence, twisting on the same side. -/
theorem IsAlmostFrobenius.exists_left_iso_right_comp {f : a ⟶ b} (h : IsAlmostFrobenius f) :
    ∃ (l r : b ⟶ a) (_ : l ⊣ f) (_ : f ⊣ r),
      (∃ t : a ⟶ a, IsEquivalence t ∧ Nonempty (l ≅ r ≫ t)) ∨
        (∃ t : b ⟶ b, IsEquivalence t ∧ Nonempty (l ≅ t ≫ r)) := by
  obtain ⟨l, r, h₁, h₂, ⟨s, ⟨t, ⟨η⟩, ⟨ε⟩⟩, ⟨e⟩⟩ | ⟨s, ⟨t, ⟨η⟩, ⟨ε⟩⟩, ⟨e⟩⟩⟩ := h
  · exact ⟨l, r, h₁, h₂, Or.inl ⟨t, ⟨s, ⟨ε.symm⟩, ⟨η.symm⟩⟩,
      ⟨(ρ_ l).symm ≪≫ whiskerLeftIso l η ≪≫ (α_ l s t).symm ≪≫ whiskerRightIso e.symm t⟩⟩⟩
  · exact ⟨l, r, h₁, h₂, Or.inr ⟨t, ⟨s, ⟨ε.symm⟩, ⟨η.symm⟩⟩,
      ⟨(λ_ l).symm ≪≫ whiskerRightIso ε.symm l ≪≫ α_ t s l ≪≫ whiskerLeftIso t e.symm⟩⟩⟩

end Almost

section Star

theorem dagger_hom_eq_inv [DaggerCategory (a ⟶ b)] {X Y : a ⟶ b} (e : X ≅ Y)
    [IsUnitary e.hom] : e.hom† = e.inv := by
  rw [← cancel_epi e.hom, IsUnitary.hom_dagger_id, Iso.hom_inv_id]

variable {R : Type*} [CommRing R] [StarRing R] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear R (a ⟶ b)] [∀ a b : B, DaggerCategory (a ⟶ b)]

/-- Degenerate case: if every type of 2-morphisms is a subsingleton, the laws of a
`*`-bicategory hold, so the predicate is satisfiable. -/
theorem StarBicategory.of_subsingleton (h : ∀ {a b : B} (f g : a ⟶ b), Subsingleton (f ⟶ g)) :
    StarBicategory B R where
  whiskerLeft_add := by intros; exact (h _ _).elim _ _
  whiskerLeft_smul := by intros; exact (h _ _).elim _ _
  add_whiskerRight := by intros; exact (h _ _).elim _ _
  smul_whiskerRight := by intros; exact (h _ _).elim _ _
  dagger_add := by intros; exact (h _ _).elim _ _
  dagger_smul := by intros; exact (h _ _).elim _ _
  dagger_whiskerLeft := by intros; exact (h _ _).elim _ _
  dagger_whiskerRight := by intros; exact (h _ _).elim _ _
  isUnitary_associator := by intros; exact ⟨(h _ _).elim _ _, (h _ _).elim _ _⟩
  isUnitary_leftUnitor := by intros; exact ⟨(h _ _).elim _ _, (h _ _).elim _ _⟩
  isUnitary_rightUnitor := by intros; exact ⟨(h _ _).elim _ _, (h _ _).elim _ _⟩

/-- The bicategory in which whiskering with a 1-morphism squares complex numbers is not a
`*`-bicategory: horizontal composition does not respect sums of 2-morphisms. -/
theorem not_starBicategory_squaring : ¬ StarBicategory (ComplementaryLemmas.Squaring ℂ) ℂ := fun S =>
  ComplementaryLemmas.Squaring.whiskerLeft_add_ne
    (S.whiskerLeft_add (ComplementaryLemmas.Squaring.square ℂ) (𝟙 _) (𝟙 _))

variable (S : StarBicategory B R)

include S

/-- Horizontal composition of 2-morphisms is linear in the first variable. -/
theorem StarBicategory.hcomp_add_smul_left {c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (r : R)
    (s s' : f ⟶ f') (t : g ⟶ g') :
    (s + r • s') ▷ g ≫ f' ◁ t = s ▷ g ≫ f' ◁ t + r • (s' ▷ g ≫ f' ◁ t) := by
  rw [S.add_whiskerRight, S.smul_whiskerRight, Preadditive.add_comp, Linear.smul_comp]

/-- Horizontal composition of 2-morphisms is linear in the second variable. -/
theorem StarBicategory.hcomp_add_smul_right {c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (r : R)
    (s : f ⟶ f') (t t' : g ⟶ g') :
    s ▷ g ≫ f' ◁ (t + r • t') = s ▷ g ≫ f' ◁ t + r • (s ▷ g ≫ f' ◁ t') := by
  rw [S.whiskerLeft_add, S.whiskerLeft_smul, Preadditive.comp_add, Linear.comp_smul]

/-- The inverse left unitor is unitary too: `((λ_ f).inv)† = (λ_ f).hom`. -/
theorem StarBicategory.dagger_leftUnitor_inv (f : a ⟶ b) : ((λ_ f).inv)† = (λ_ f).hom := by
  have := S.isUnitary_leftUnitor f
  rw [← dagger_hom_eq_inv, DaggerCategory.dagger_dagger]

/-- The dagger is antilinear: `(r • 𝟙 f)† = star r • 𝟙 f`. -/
theorem StarBicategory.dagger_smul_id (r : R) (f : a ⟶ b) : (r • 𝟙 f)† = star r • 𝟙 f := by
  rw [S.dagger_smul, DaggerCategory.dagger_id]

/-- The inverse associator is unitary too: `((α_ f g h).inv)† = (α_ f g h).hom`. -/
theorem StarBicategory.dagger_associator_inv {c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((α_ f g h).inv)† = (α_ f g h).hom := by
  have := S.isUnitary_associator f g h
  rw [← dagger_hom_eq_inv, DaggerCategory.dagger_dagger]

end Star

namespace MonoidalBicategory.DualPair

variable {M : MonoidalBicategory B} (P : M.DualPair)

theorem leftMate₂_id : P.leftMate₂ P (𝟙 (𝟙 P.right)) = 𝟙 _ := by
  unfold leftMate₂
  erw [M.tensor.map₂_id (𝟙 P.right ×ₘ 𝟙 P.left)]
  erw [M.tensor.map₂_id (𝟙 P.left ×ₘ M.tensorHom (𝟙 P.right) (𝟙 P.left))]
  simp only [id_whiskerRight, whiskerLeft_id]
  rfl

/-- The wrinkle dual of the identity 2-morphism is the identity. -/
theorem wrinkleDual_id : P.wrinkleDual (𝟙 _) = 𝟙 _ := by
  simp [wrinkleDual, leftMate₂_id]

theorem leftMate₂_comp (β γ : 𝟙 P.right ⟶ 𝟙 P.right) :
    P.leftMate₂ P (β ≫ γ) = P.leftMate₂ P β ≫ P.leftMate₂ P γ := by
  unfold leftMate₂
  erw [← whiskerLeft_comp, ← whiskerLeft_comp, ← comp_whiskerRight, ← M.tensor.map₂_comp]
  congr 3
  erw [prod_comp, Category.comp_id, ← M.tensor.map₂_comp, prod_comp, Category.comp_id]

/-- The wrinkle dual is multiplicative: `(β ≫ γ)⁺ = β⁺ ≫ γ⁺`. -/
theorem wrinkleDual_comp (β γ : 𝟙 P.right ⟶ 𝟙 P.right) :
    P.wrinkleDual (β ≫ γ) = P.wrinkleDual β ≫ P.wrinkleDual γ := by
  simp [wrinkleDual, leftMate₂_comp]

/-- `γ = β⁺` exactly when the cusp intertwines `#β` (read on the cusp path) with `γ`:
`C ∘ #β = γ ∘ C`. -/
theorem wrinkleDual_eq_iff (β : 𝟙 P.right ⟶ 𝟙 P.right) (γ : 𝟙 P.left ⟶ 𝟙 P.left) :
    P.wrinkleDual β = γ ↔
      P.leftMateIdIso.inv ≫ P.leftMate₂ P β ≫ P.leftMateIdIso.hom ≫ P.cuspLeft.hom =
        P.cuspLeft.hom ≫ γ := by
  rw [wrinkleDual, Iso.inv_comp_eq]

end MonoidalBicategory.DualPair

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory.MatePrep

variable (G : Type)

/-- The 2-morphisms between lines of degrees `g` and `h`: all of `ℂ` if `g = h`, else `0`. -/
def gradedLineHomSubmodule (g h : G) : Submodule ℂ ℂ where
  carrier := {x | g ≠ h → x = 0}
  add_mem' {x y} hx hy := fun hn => by rw [hx hn, hy hn, add_zero]
  zero_mem' := fun _ => rfl
  smul_mem' c x hx := fun hn => by rw [hx hn, smul_zero]

/-- A `G`-graded complex line, recorded by its degree. -/
structure GradedLine where
  /-- The degree of the line. -/
  deg : G

namespace GradedLine

variable {G}

instance : Category (GradedLine G) where
  Hom X Y := gradedLineHomSubmodule G X.deg Y.deg
  id _ := ⟨1, fun h => absurd rfl h⟩
  comp {X Y Z} s t := ⟨s.1 * t.1, fun h => by
    by_cases h₁ : X.deg = Y.deg
    · rw [t.2 (fun e => h (h₁.trans e)), mul_zero]
    · rw [s.2 h₁, zero_mul]⟩
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)

/-- The entry of a 2-morphism of lines. -/
def val {X Y : GradedLine G} (s : X ⟶ Y) : ℂ :=
  Subtype.val (p := (· ∈ gradedLineHomSubmodule G X.deg Y.deg)) s

theorem val_eq_zero {X Y : GradedLine G} (s : X ⟶ Y) (h : X.deg ≠ Y.deg) : val s = 0 :=
  Subtype.property (p := (· ∈ gradedLineHomSubmodule G X.deg Y.deg)) s h

@[ext]
theorem hom_ext {X Y : GradedLine G} {s t : X ⟶ Y} (h : val s = val t) : s = t := Subtype.ext h

@[simp] theorem id_val (X : GradedLine G) : val (𝟙 X : X ⟶ X) = 1 := rfl

@[simp] theorem comp_val {X Y Z : GradedLine G} (s : X ⟶ Y) (t : Y ⟶ Z) :
    val (s ≫ t) = val s * val t :=
  rfl

instance (X Y : GradedLine G) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (gradedLineHomSubmodule G X.deg Y.deg))

instance (X Y : GradedLine G) : Module ℂ (X ⟶ Y) :=
  inferInstanceAs (Module ℂ (gradedLineHomSubmodule G X.deg Y.deg))

@[simp] theorem add_val {X Y : GradedLine G} (s t : X ⟶ Y) : val (s + t) = val s + val t := rfl

@[simp] theorem smul_val {X Y : GradedLine G} (c : ℂ) (s : X ⟶ Y) : val (c • s) = c * val s :=
  rfl

instance : Preadditive (GradedLine G) where
  add_comp _ _ _ _ _ _ := by ext; simp [add_mul]
  comp_add _ _ _ _ _ _ := by ext; simp [mul_add]

instance : Linear ℂ (GradedLine G) where
  smul_comp _ _ _ _ _ _ := by ext; simp [mul_assoc]
  comp_smul _ _ _ _ _ _ := by ext; simp [mul_left_comm]

/-- The Hilbert-space adjoint of a `1 × 1` matrix: complex conjugation. -/
instance : DaggerCategory (GradedLine G) where
  dagger {X Y} s := ⟨star (val s), fun h => by rw [val_eq_zero s (fun e => h e.symm), star_zero]⟩
  dagger_id _ := by ext; exact star_one ℂ
  dagger_comp _ _ := by ext; exact star_mul (R := ℂ) _ _
  dagger_dagger _ := by ext; exact star_star _

@[simp] theorem dagger_val {X Y : GradedLine G} (s : X ⟶ Y) : val (s†) = star (val s) := rfl

/-- The 2-morphism `X ⟶ Y` with entry `x`, which is `0` unless the degrees agree. -/
def homMk {X Y : GradedLine G} (x : ℂ) (h : X.deg ≠ Y.deg → x = 0) : X ⟶ Y := ⟨x, h⟩

@[simp] theorem homMk_val {X Y : GradedLine G} (x : ℂ) (h : X.deg ≠ Y.deg → x = 0) :
    val (homMk x h : X ⟶ Y) = x := rfl

/-- The identity line between two lines of the same degree. -/
def isoOfEq {X Y : GradedLine G} (h : X.deg = Y.deg) : X ≅ Y where
  hom := ⟨1, fun n => absurd h n⟩
  inv := ⟨1, fun n => absurd h.symm n⟩
  hom_inv_id := by ext; exact mul_one _
  inv_hom_id := by ext; exact mul_one _

@[simp] theorem isoOfEq_hom_val {X Y : GradedLine G} (h : X.deg = Y.deg) :
    val (isoOfEq h).hom = 1 :=
  rfl

@[simp] theorem isoOfEq_inv_val {X Y : GradedLine G} (h : X.deg = Y.deg) :
    val (isoOfEq h).inv = 1 :=
  rfl

/-- An isomorphism of lines with entry `1` is unitary. -/
theorem isUnitary_of_val_eq_one {X Y : GradedLine G} (e : X ≅ Y) (h : val e.hom = 1) :
    IsUnitary e.hom :=
  ⟨hom_ext (by show val e.hom * star (val e.hom) = 1; simp [h]),
    hom_ext (by show star (val e.hom) * val e.hom = 1; simp [h])⟩

end GradedLine

/-- The one-object bicategory of `G`-graded complex lines (the delooping of `GradedLine G`). -/
structure GradedLineBicat (G : Type) where
  /-- The single object. -/
  pt ::

namespace GradedLineBicat

variable {G} [Monoid G]

instance : Bicategory (GradedLineBicat G) where
  Hom _ _ := GradedLine G
  id _ := ⟨1⟩
  comp f g := ⟨f.deg * g.deg⟩
  whiskerLeft f _ _ s := GradedLine.homMk (GradedLine.val s) fun hn =>
    GradedLine.val_eq_zero s (fun e => hn (congrArg (f.deg * ·) e))
  whiskerRight s h := GradedLine.homMk (GradedLine.val s) fun hn =>
    GradedLine.val_eq_zero s (fun e => hn (congrArg (· * h.deg) e))
  associator f g h := GradedLine.isoOfEq (mul_assoc f.deg g.deg h.deg)
  leftUnitor f := GradedLine.isoOfEq (one_mul f.deg)
  rightUnitor f := GradedLine.isoOfEq (mul_one f.deg)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft _ := by ext; simp
  comp_whiskerLeft _ _ _ _ _ := by ext; simp
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id _ := by ext; simp
  whiskerRight_comp _ _ _ := by ext; simp
  whisker_assoc _ _ _ _ _ := by ext; simp
  whisker_exchange _ _ := by ext; exact mul_comm _ _
  pentagon _ _ _ _ := by ext; simp
  triangle _ _ := by ext; simp

instance (a b : GradedLineBicat G) : Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive (GradedLine G))

instance (a b : GradedLineBicat G) : Linear ℂ (a ⟶ b) := inferInstanceAs (Linear ℂ (GradedLine G))

instance (a b : GradedLineBicat G) : DaggerCategory (a ⟶ b) :=
  inferInstanceAs (DaggerCategory (GradedLine G))

variable {a b c : GradedLineBicat G}

@[simp] theorem whiskerLeft_val (f : a ⟶ b) {g h : b ⟶ c} (s : g ⟶ h) :
    GradedLine.val (f ◁ s) = GradedLine.val s := rfl

@[simp] theorem whiskerRight_val {f g : a ⟶ b} (s : f ⟶ g) (h : b ⟶ c) :
    GradedLine.val (s ▷ h) = GradedLine.val s := rfl

theorem whiskerLeft_smul (f : a ⟶ b) {g h : b ⟶ c} (r : ℂ) (s : g ⟶ h) :
    f ◁ (r • s) = r • (f ◁ s) := rfl

theorem smul_whiskerRight {f g : a ⟶ b} (r : ℂ) (s : f ⟶ g) (h : b ⟶ c) :
    (r • s) ▷ h = r • (s ▷ h) := rfl

end GradedLineBicat

noncomputable section Adjunction

/-- The group of degrees `ℤ/3` (multiplicatively). -/
abbrev G3 : Type := Multiplicative (ZMod 3)

/-- The invertible 1-morphism of degree `1 ∈ ℤ/3`. -/
def lineOne : (GradedLineBicat.pt : GradedLineBicat G3) ⟶ GradedLineBicat.pt :=
  ⟨Multiplicative.ofAdd 1⟩

/-- Its inverse, of degree `-1 ∈ ℤ/3`. -/
def lineOneInv : (GradedLineBicat.pt : GradedLineBicat G3) ⟶ GradedLineBicat.pt :=
  ⟨(Multiplicative.ofAdd 1)⁻¹⟩

/-- The adjoint equivalence of `lineOne` and `lineOneInv`. -/
def lineOneEquivalence : (GradedLineBicat.pt : GradedLineBicat G3) ≌ GradedLineBicat.pt :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := lineOne) (g := lineOneInv)
    (GradedLine.isoOfEq (mul_inv_cancel _).symm) (GradedLine.isoOfEq (inv_mul_cancel _))

/-- The adjunction `lineOne ⊣ lineOneInv` of the adjoint equivalence. -/
def lineOneAdj : lineOne ⊣ lineOneInv where
  unit := lineOneEquivalence.unit.hom
  counit := lineOneEquivalence.counit.hom
  left_triangle := lineOneEquivalence.left_triangle_hom
  right_triangle := lineOneEquivalence.right_triangle_hom

/-- The adjunction `lineOne ⊣ lineOneInv` with unit `2η` and counit `ε / 2`. -/
def lineOneAdjScaled : lineOne ⊣ lineOneInv where
  unit := (2 : ℂ) • lineOneAdj.unit
  counit := (2 : ℂ)⁻¹ • lineOneAdj.counit
  left_triangle := by
    simp only [leftZigzag, bicategoricalComp, GradedLineBicat.smul_whiskerRight,
      GradedLineBicat.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [inv_mul_cancel₀ two_ne_zero, one_smul]
    exact lineOneAdj.left_triangle
  right_triangle := by
    simp only [rightZigzag, bicategoricalComp, GradedLineBicat.smul_whiskerRight,
      GradedLineBicat.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [inv_mul_cancel₀ two_ne_zero, one_smul]
    exact lineOneAdj.right_triangle

end Adjunction

end CategoryTheory.Bicategory.MatePrep

namespace CategoryTheory.Bicategory

open MatePrep

/-- A non-identity morphism of adjunction data on the invertible 1-morphism `f` of degree
`1 ∈ ℤ/3` in `GradedLineBicat (ℤ/3)`: the 2-morphism `2 • 𝟙 : g⁻¹ ⟶ g⁻¹` from the data `(η, ε)`
of the adjoint equivalence to the rescaled data `(2η, ε / 2)`, with `η ≫ f ◁ (2 • 𝟙) = 2η`.
Catalogue: qt-def-category-of-adjunction-data-on-a-fixed-1-morphism. -/
noncomputable def rightAdjointHom_prepWitness :
    RightAdjoint.Hom (f := lineOne) ⟨lineOneInv, lineOneAdj⟩ ⟨lineOneInv, lineOneAdjScaled⟩ where
  hom := (2 : ℂ) • 𝟙 lineOneInv
  unit_comp := by
    rw [GradedLineBicat.whiskerLeft_smul, whiskerLeft_id, Linear.comp_smul, Category.comp_id]
    rfl

/-- The 2-morphism of `rightAdjointHom_prepWitness` has entry `2`: it is not the identity.
Catalogue: qt-def-category-of-adjunction-data-on-a-fixed-1-morphism. -/
theorem rightAdjointHom_prepWitness_hom_val :
    GradedLine.val (RightAdjoint.Hom.hom rightAdjointHom_prepWitness) = 2 :=
  mul_one (2 : ℂ)

/-- The `*`-bicategory of `ℤ/3`-graded complex lines over `ℂ`: dagger = complex conjugation of
the `1 × 1` matrix (additive, antilinear, compatible with whiskering), with unitary (identity)
associators and unitors. Müger's `*`-bicategory (§1.3).
Catalogue: qt-def-star-bicategory-dagger-bicategory. -/
theorem starBicategory_prepWitness : StarBicategory (GradedLineBicat G3) ℂ where
  whiskerLeft_add := by intros; rfl
  whiskerLeft_smul := by intros; rfl
  add_whiskerRight := by intros; rfl
  smul_whiskerRight := by intros; rfl
  dagger_add _ _ := by apply GradedLine.hom_ext; exact star_add _ _
  dagger_smul _ _ := by apply GradedLine.hom_ext; exact star_mul' _ _
  dagger_whiskerLeft := by intros; rfl
  dagger_whiskerRight := by intros; rfl
  isUnitary_associator _ _ _ := GradedLine.isUnitary_of_val_eq_one _ rfl
  isUnitary_leftUnitor _ := GradedLine.isUnitary_of_val_eq_one _ rfl
  isUnitary_rightUnitor _ := GradedLine.isUnitary_of_val_eq_one _ rfl

/-- In the `*`-bicategory `starBicategory_prepWitness` the dagger is not the identity:
the 2-endomorphism `s` of `lineOne` with entry `i` has `s† = -i ≠ s`, so the instance is not
the trivial (real, self-adjoint) one.
Catalogue: qt-def-star-bicategory-dagger-bicategory. -/
theorem starBicategory_prepWitness_dagger_ne :
    (GradedLine.homMk Complex.I (fun h => absurd rfl h) : lineOne ⟶ lineOne)† ≠
      GradedLine.homMk Complex.I (fun h => absurd rfl h) := by
  intro h
  have h' := congrArg GradedLine.val h
  simp only [GradedLine.dagger_val, GradedLine.homMk_val] at h'
  have h'' := congrArg Complex.im h'
  norm_num [Complex.star_def] at h''

section Agreement

variable {B : Type u} [Bicategory.{w, v} B]

/-- Mate (Schommer-Pries §A.4, Prop. A.30): for adjunctions `l₁ ⊣ r₁`, `l₂ ⊣ r₂`, Mathlib's
`conjugateEquiv` sends `α : l₂ ⟶ l₁` to the source's mate, the pasting
`r₁ ⟶ r₁ ≫ l₂ ≫ r₂ ⟶ r₁ ≫ l₁ ≫ r₂ ⟶ r₂` of the unit of `l₂ ⊣ r₂`, `α` and the counit of
`l₁ ⊣ r₁`, and this mate construction is a bijection `(l₂ ⟶ l₁) ≃ (r₁ ⟶ r₂)`.
Catalogue: qt-def-mate-of-a-2-morphism-under-an-adjunction. -/
theorem conjugateEquiv_mate_agreement {c d : B} {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) :
    (∀ α : l₂ ⟶ l₁, conjugateEquiv adj₁ adj₂ α =
      (ρ_ _).inv ≫ r₁ ◁ adj₂.unit ≫ r₁ ◁ α ▷ r₂ ≫ (α_ _ _ _).inv ≫
        adj₁.counit ▷ r₂ ≫ (λ_ _).hom) ∧
      Function.Bijective (conjugateEquiv adj₁ adj₂) :=
  ⟨fun α => conjugateEquiv_apply' adj₁ adj₂ α, (conjugateEquiv adj₁ adj₂).bijective⟩

/-- Quasinatural transformation (Baez–Dolan p. 32): a `Pseudofunctor.StrongTrans F G` has
components `σ_a : F a ⟶ G a` whose naturality square `F f ≫ σ_b`, `σ_a ≫ G f` commutes up to a
2-isomorphism (not on the nose), natural in 2-morphisms `θ : f ⟶ g`.
Catalogue: qt-def-quasinatural-transformation. -/
theorem strongTrans_quasinatural_agreement {C : Type*} [Bicategory C] {F G : Pseudofunctor B C}
    (σ : Pseudofunctor.StrongTrans F G) :
    (∀ {a b : B} (f : a ⟶ b), Nonempty (F.map f ≫ σ.app b ≅ σ.app a ≫ G.map f)) ∧
      ∀ {a b : B} {f g : a ⟶ b} (θ : f ⟶ g),
        F.map₂ θ ▷ σ.app b ≫ (σ.naturality g).hom = (σ.naturality f).hom ≫ σ.app a ◁ G.map₂ θ :=
  ⟨fun f => ⟨σ.naturality f⟩, fun θ => σ.naturality_naturality θ⟩

/-- Crotch, saddle, birth and death of a circle (Douglas–Reutter p. 51) are the units
`Adjunction.unit` and counits `Adjunction.counit` of the planar-pivotal adjunctions
`PlanarPivotal.adj f : f ⊣ f*` (for the fold 1-morphisms `f = e_A`, `i_{A#}`); their cusp
(zigzag) equations are the triangle laws, written out:
`f ⟶ 𝟙 ≫ f ⟶ (f ≫ f*) ≫ f ⟶ f ≫ (f* ≫ f) ⟶ f ≫ 𝟙 ⟶ f` is `𝟙 f` and likewise for `f*`.
Catalogue: qt-con-graphical-calculus-of-pivotal-2-categories-crotch-saddle-bir. -/
theorem planarPivotal_unit_counit_agreement (P : PlanarPivotal B) {a b : B} (f : a ⟶ b) :
    (λ_ f).inv ≫ Adjunction.unit (P.adj f) ▷ f ≫ (α_ _ _ _).hom ≫
        f ◁ Adjunction.counit (P.adj f) ≫ (ρ_ f).hom = 𝟙 f ∧
      (ρ_ (P.dual f)).inv ≫ P.dual f ◁ Adjunction.unit (P.adj f) ≫ (α_ _ _ _).inv ≫
        Adjunction.counit (P.adj f) ▷ P.dual f ≫ (λ_ (P.dual f)).hom = 𝟙 (P.dual f) := by
  constructor
  · calc _ = (λ_ f).inv ≫ leftZigzag (P.adj f).unit (P.adj f).counit ≫ (ρ_ f).hom := by
          simp only [leftZigzag]; bicategory
      _ = 𝟙 f := by rw [(P.adj f).left_triangle]; simp
  · calc _ = (ρ_ (P.dual f)).inv ≫ rightZigzag (P.adj f).unit (P.adj f).counit ≫
            (λ_ (P.dual f)).hom := by
          simp only [rightZigzag]; bicategory
      _ = 𝟙 (P.dual f) := by rw [(P.adj f).right_triangle]; simp

end Agreement

/-- The identity adjunction `𝟙 ⊣ 𝟙` on the unit of `ModuleCat ℤ`, read in the one-object
bicategory `MonoidalSingleObj (ModuleCat ℤ)`, has a subsingleton of endomorphisms in the category
of adjunction data, although its right adjoint `𝟙_` has the two distinct 2-endomorphisms `𝟙`
and `0` (`End(ℤ) = ℤ`). Catches morphisms that are bare 2-morphisms with no unit compatibility
(every `α : g ⟶ g` would be a morphism, so `𝟙 ≠ 0` gives two).
Catalogue: qt-def-category-of-adjunction-data-on-a-fixed-1-morphism. -/
theorem rightAdjoint_hom_subsingleton_moduleCat :
    Subsingleton ((⟨𝟙 _, Adjunction.id _⟩ : RightAdjoint (𝟙 (MonoidalSingleObj.star
      (ModuleCat.{0} ℤ)))) ⟶ ⟨𝟙 _, Adjunction.id _⟩) :=
  RightAdjoint.hom_subsingleton _ _

/-- With the trivial grading shift by `Unit` (every shift functor the identity), the identity
1-morphism of `MonoidalSingleObj (ModuleCat ℤ)` is almost biadjoint: `𝟙 ⊣ 𝟙 ⊣ 𝟙` with shift `0`.
Catches a definition that excludes genuine biadjoints by demanding a nonzero shift (`Unit`
has no nonzero element).
Catalogue: qt-def-almost-biadjoint-1-morphisms. -/
theorem isAlmostBiadjoint_id_unitShift :
    @IsAlmostBiadjoint (MonoidalSingleObj (ModuleCat.{0} ℤ)) _ (MonoidalSingleObj.star _)
      (MonoidalSingleObj.star _) Unit _
      (hasShiftMk _ Unit { F := fun _ => 𝟭 _, zero := Iso.refl _, add := fun _ _ => Iso.refl _ })
      (𝟙 _) :=
  ⟨𝟙 _, 𝟙 _, Adjunction.id _, Adjunction.id _, 0, ⟨Iso.refl _⟩⟩

/-- Non-instance: doubling `n ↦ 2n`, a functor `ℕ ⥤ ℕ` read as a 1-morphism of `Cat`, has the left
adjoint `⌈m/2⌉` and the right adjoint `⌊m/2⌋`, but it is not almost Frobenius: the two adjoints
differ at `m = 1` (`1` against `0`) and `ℕ` has no autoequivalence to absorb this. Catches a
definition whose twist need not be invertible (e.g. `⌊m/2⌋ = ⌈(m-1)/2⌉`, the twist `m ↦ m - 1`).
Catalogue: qt-def-almost-frobenius-functor. -/
theorem not_isAlmostFrobenius_double :
    ¬ IsAlmostFrobenius (Monotone.functor (f := fun n : ℕ => 2 * n)
      (fun _ _ h => Nat.mul_le_mul_left 2 h)).toCatHom := by
  rintro ⟨l, r, h₁, h₂, ⟨s, ⟨t, ⟨η⟩, -⟩, ⟨e⟩⟩ | ⟨s, ⟨t, ⟨η⟩, -⟩, ⟨e⟩⟩⟩
  all_goals
    set L : ℕ → ℕ := fun m => l.toFunctor.obj m
    set R : ℕ → ℕ := fun m => r.toFunctor.obj m
    set S : ℕ → ℕ := fun m => s.toFunctor.obj m
    set T : ℕ → ℕ := fun m => t.toFunctor.obj m
    have hl : ∀ m, m ≤ 2 * L m := fun m => leOfHom (X := ℕ) (h₁.unit.toNatTrans.app m)
    have hr : ∀ m, 2 * R m ≤ m := fun m => leOfHom (X := ℕ) (h₂.counit.toNatTrans.app m)
    have hη : ∀ n, n = T (S n) := fun n =>
      le_antisymm (leOfHom (X := ℕ) (η.hom.toNatTrans.app n))
        (leOfHom (X := ℕ) (η.inv.toNatTrans.app n))
    have hs : ∀ x y, x ≤ y → S x ≤ S y := fun x y h =>
      leOfHom (X := ℕ) (s.toFunctor.map (homOfLE (X := ℕ) h))
  · have he : R 1 = S (L 1) :=
      le_antisymm (leOfHom (X := ℕ) (e.hom.toNatTrans.app (1 : ℕ)))
        (leOfHom (X := ℕ) (e.inv.toNatTrans.app (1 : ℕ)))
    have h1 := hr 1
    have h2 := hl 1
    have h3 := hs 0 (L 1) (Nat.zero_le _)
    have hs0 : S 0 = 0 := by omega
    have hsl : S (L 1) = 0 := by omega
    have h4 := hη 0
    have h5 := hη (L 1)
    rw [hs0] at h4
    rw [hsl] at h5
    omega
  · have he : R 1 = L (S 1) :=
      le_antisymm (leOfHom (X := ℕ) (e.hom.toNatTrans.app (1 : ℕ)))
        (leOfHom (X := ℕ) (e.inv.toNatTrans.app (1 : ℕ)))
    have h1 := hr 1
    have h2 := hl (S 1)
    have h3 := hs 0 1 (Nat.zero_le _)
    have hs1 : S 1 = 0 := by omega
    have hs0 : S 0 = 0 := by omega
    have h4 := hη 0
    have h5 := hη 1
    rw [hs0] at h4
    rw [hs1] at h5
    omega

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory.MateWrinklePrep

open scoped CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

/-- `Perm Bool` is commutative. -/
theorem permBool_mul_comm (a b : Equiv.Perm Bool) : a * b = b * a := by
  revert a b; decide

/-- The objects of the monoidal 2-group on `ℤ`: the integers. -/
structure IntTwoGroup where
  /-- The integer. -/
  n : ℤ

/-- One 1-cell between any two objects; 2-cells `Perm Bool`; identity structure cells. -/
instance bicategory : Bicategory.{0, 0} IntTwoGroup where
  Hom _ _ := SingleObj (Equiv.Perm Bool)
  id _ := SingleObj.star _
  comp _ _ := SingleObj.star _
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; exact permBool_mul_comm _ _
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- The tensor `(m, n) ↦ m + n` on objects, `(η, θ) ↦ ηθ` on 2-cells. -/
def tensorPF : IntTwoGroup × IntTwoGroup ⥤ᵖ IntTwoGroup where
  obj p := ⟨p.1.n + p.2.n⟩
  map _ := SingleObj.star _
  map₂ η := (show Equiv.Perm Bool from η.1) * (show Equiv.Perm Bool from η.2)
  map₂_id _ := rfl
  map₂_comp η θ := congrArg
    (fun x => (show Equiv.Perm Bool from θ.1) * x * (show Equiv.Perm Bool from η.2))
    (permBool_mul_comm η.1 θ.2)
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

/-- The strong transformation with identity components and cells. -/
def trivTrans {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ IntTwoGroup)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : Equiv.Perm Bool) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : Equiv.Perm Bool) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : Equiv.Perm Bool) = (G.mapComp f g).hom) :
    Pseudofunctor.StrongTrans F G where
  app _ := SingleObj.star _
  naturality _ := Iso.refl _
  naturality_naturality η := h₂ η
  naturality_id a := (hI a).symm
  naturality_comp f g := (hC f g).symm

/-- The adjoint equivalence built from `trivTrans`. -/
def trivEquiv {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ IntTwoGroup)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : Equiv.Perm Bool) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : Equiv.Perm Bool) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : Equiv.Perm Bool) = (G.mapComp f g).hom) :
    Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := trivTrans F G h₂ hI hC)
    (g := trivTrans G F (fun η => (h₂ η).symm) (fun a => (hI a).symm) fun f g => (hC f g).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)

/-- Tensor and associator of the 2-group. -/
def intTensorAssociator : TensorAssociator IntTwoGroup :=
  ⟨tensorPF, trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

/-- Unit `0` and unitors of the 2-group. -/
def intTensorUnit : TensorUnit intTensorAssociator :=
  ⟨⟨0⟩, trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl),
    trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

/-- The monoidal bicategory structure of the 2-group on `ℤ`, identity structure cells. -/
def intMonoidal : MonoidalBicategory IntTwoGroup where
  toTensorAssociator := intTensorAssociator
  pentagonator := ⟨fun _ _ _ _ => Iso.refl _, fun _ _ _ _ => rfl⟩
  associahedron _ _ _ _ _ := rfl
  tensorUnit := intTensorUnit
  twoUnitors := ⟨fun _ _ => Iso.refl _, fun _ _ => rfl, fun _ _ => Iso.refl _, fun _ _ => rfl,
    fun _ _ => Iso.refl _, fun _ _ => rfl⟩
  unitPrism₂ _ _ _ := rfl
  unitPrism₃ _ _ _ := rfl

/-- The dual pair `⟨1, -1⟩`: the unique 1-cells as `e`, `c`, identity cusps. -/
def intDualPair : intMonoidal.DualPair where
  left := ⟨1⟩
  right := ⟨-1⟩
  ev := SingleObj.star _
  coev := SingleObj.star _
  cuspLeft := Iso.refl _
  cuspRight := Iso.refl _

/-- The swap, a non-identity 2-endomorphism of `𝟙 (-1)`. -/
def swapCell : 𝟙 intDualPair.right ⟶ 𝟙 intDualPair.right :=
  (Equiv.swap false true : Equiv.Perm Bool)

end CategoryTheory.Bicategory.MateWrinklePrep

namespace CategoryTheory.Bicategory

open MateWrinklePrep

/-- In the monoidal 2-group on `ℤ` (2-cells `Perm Bool`), the wrinkle dual of the swap
`β : 𝟙 (-1) ⟶ 𝟙 (-1)` for the dual pair `⟨1, -1⟩` is the swap, not the identity: `#β` is `β`
tensored into the middle factor and the cusp conjugation is trivial. Catches a wrinkle dual that
forgets `β` (such as the constant `𝟙`).
Catalogue: qt-def-wrinkle-dual-of-a-2-endomorphism. -/
theorem wrinkleDual_swapCell : intDualPair.wrinkleDual swapCell = swapCell := by
  show @Eq (Equiv.Perm Bool) _ _
  decide

/-- Non-instance: the wrinkle dual is not the identity on every 2-endomorphism of every dual
pair (the swap of `wrinkleDual_swapCell` is a counterexample). Catches a wrinkle dual that forgets
`β` (such as the constant `𝟙`, for which this statement fails in every model).
Catalogue: qt-def-wrinkle-dual-of-a-2-endomorphism. -/
theorem not_forall_wrinkleDual_eq_id :
    ¬ ∀ (B : Type) [Bicategory.{0, 0} B] (M : MonoidalBicategory B) (P : M.DualPair)
      (β : 𝟙 P.right ⟶ 𝟙 P.right), P.wrinkleDual β = 𝟙 _ := by
  intro h
  have h' := h _ intMonoidal intDualPair swapCell
  rw [wrinkleDual_swapCell] at h'
  exact absurd h' (by show @Ne (Equiv.Perm Bool) _ _; decide)

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory.MateMatPrep

open scoped Kronecker

/-- The permutation matrix of a bijection of bases. -/
def pmat {X Y : Type} [DecidableEq Y] (e : X ≃ Y) : Matrix X Y ℂ := e.toPEquiv.toMatrix

/-- Multiplying by a permutation matrix on the left reindexes the rows. -/
theorem pmat_mul {X Y Z : Type} [Fintype Y] [DecidableEq Y] (e : X ≃ Y) (M : Matrix Y Z ℂ) :
    pmat e * M = M.submatrix e id :=
  PEquiv.toMatrix_toPEquiv_mul e M

/-- Multiplying by an inverse permutation matrix on the right reindexes the columns. -/
theorem mul_pmat_symm {X Y Z : Type} [Fintype Y] [DecidableEq Z] (M : Matrix X Y ℂ)
    (e : Z ≃ Y) : M * pmat e.symm = M.submatrix id e := by
  rw [pmat, PEquiv.mul_toMatrix_toPEquiv, Equiv.symm_symm]

/-- A permutation matrix is invertible, with the inverse permutation as inverse. -/
theorem pmat_mul_pmat_symm {X Y : Type} [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) : pmat e * pmat e.symm = 1 := by
  rw [pmat_mul]; ext i j; simp [pmat, PEquiv.toMatrix_apply, Matrix.one_apply]

/-- A permutation matrix is invertible, with the inverse permutation as inverse. -/
theorem pmat_symm_mul_pmat {X Y : Type} [Fintype X] [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) : pmat e.symm * pmat e = 1 := by
  simpa using pmat_mul_pmat_symm e.symm

/-- Left whiskering is multiplicative. -/
theorem one_kron_mul {X Y Y' Z : Type} [Fintype X] [Fintype Y'] [DecidableEq X]
    (s : Matrix Y Y' ℂ) (t : Matrix Y' Z ℂ) :
    (1 : Matrix X X ℂ) ⊗ₖ (s * t) = (1 : Matrix X X ℂ) ⊗ₖ s * (1 : Matrix X X ℂ) ⊗ₖ t := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Right whiskering is multiplicative. -/
theorem mul_kron_one {X X' X'' Y : Type} [Fintype X'] [Fintype Y] [DecidableEq Y]
    (s : Matrix X X' ℂ) (t : Matrix X' X'' ℂ) :
    (s * t) ⊗ₖ (1 : Matrix Y Y ℂ) = s ⊗ₖ (1 : Matrix Y Y ℂ) * t ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Whiskering by the unit `ℂ` on the left is conjugation by the left unitor. -/
theorem punit_kron {Y Y' : Type} [Fintype Y] [Fintype Y'] [DecidableEq Y] [DecidableEq Y']
    (s : Matrix Y Y' ℂ) : (1 : Matrix PUnit PUnit ℂ) ⊗ₖ s =
      pmat (Equiv.punitProd Y) * (s * pmat (Equiv.punitProd Y').symm) := by
  rw [mul_pmat_symm, pmat_mul]; ext ⟨_, i⟩ ⟨_, j⟩; simp

/-- Whiskering by the unit `ℂ` on the right is conjugation by the right unitor. -/
theorem kron_punit {X X' : Type} [Fintype X] [Fintype X'] [DecidableEq X] [DecidableEq X']
    (s : Matrix X X' ℂ) : s ⊗ₖ (1 : Matrix PUnit PUnit ℂ) =
      pmat (Equiv.prodPUnit X) * (s * pmat (Equiv.prodPUnit X').symm) := by
  rw [mul_pmat_symm, pmat_mul]; ext ⟨i, _⟩ ⟨j, _⟩; simp

/-- Whiskering by `X ⊗ Y` on the left is whiskering by `Y`, then by `X`, up to associators. -/
theorem one_prod_kron {X Y Z Z' : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype Z']
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq Z'] (s : Matrix Z Z' ℂ) :
    (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ s = pmat (Equiv.prodAssoc X Y Z) *
      ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ s) * pmat (Equiv.prodAssoc X Y Z').symm) := by
  rw [mul_pmat_symm, pmat_mul]
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp [Matrix.one_apply, Prod.ext_iff, ite_and] <;> split_ifs <;> simp_all

/-- Whiskering by `Y ⊗ Z` on the right is whiskering by `Y`, then by `Z`, up to associators. -/
theorem kron_one_prod {X X' Y Z : Type} [Fintype X] [Fintype X'] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq X'] [DecidableEq Y] [DecidableEq Z] (s : Matrix X X' ℂ) :
    s ⊗ₖ (1 : Matrix (Y × Z) (Y × Z) ℂ) = pmat (Equiv.prodAssoc X Y Z).symm *
      ((s ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix Z Z ℂ) * pmat (Equiv.prodAssoc X' Y Z)) := by
  rw [← Equiv.symm_symm (Equiv.prodAssoc X' Y Z), mul_pmat_symm, pmat_mul]
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp [Matrix.one_apply, Prod.ext_iff, ite_and] <;> split_ifs <;> simp_all

/-- Left and right whiskering commute with the associator. -/
theorem one_kron_kron_one {X Y Y' Z : Type} [Fintype X] [Fintype Y] [Fintype Y'] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Y'] [DecidableEq Z] (s : Matrix Y Y' ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ s) ⊗ₖ (1 : Matrix Z Z ℂ) = pmat (Equiv.prodAssoc X Y Z) *
      ((1 : Matrix X X ℂ) ⊗ₖ (s ⊗ₖ (1 : Matrix Z Z ℂ)) * pmat (Equiv.prodAssoc X Y' Z).symm) := by
  rw [mul_pmat_symm, pmat_mul]
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩; simp [mul_assoc]

/-- The interchange law for the Kronecker product. -/
theorem kron_exchange {X X' Y Y' : Type} [Fintype X] [Fintype X'] [Fintype Y] [Fintype Y']
    [DecidableEq X] [DecidableEq X'] [DecidableEq Y] [DecidableEq Y'] (s : Matrix X X' ℂ)
    (t : Matrix Y Y' ℂ) : (1 : Matrix X X ℂ) ⊗ₖ t * s ⊗ₖ (1 : Matrix Y' Y' ℂ) =
      s ⊗ₖ (1 : Matrix Y Y ℂ) * (1 : Matrix X' X' ℂ) ⊗ₖ t := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; simp

/-- A permutation matrix tensored with an identity is a permutation matrix. -/
theorem pmat_kron_one {X X' Y : Type} [DecidableEq X] [DecidableEq X'] [DecidableEq Y]
    (e : X ≃ X') : pmat e ⊗ₖ (1 : Matrix Y Y ℂ) = pmat (Equiv.prodCongr e (Equiv.refl Y)) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [pmat, PEquiv.toMatrix_apply, Matrix.one_apply, Prod.ext_iff, ite_and] <;> split_ifs <;>
    rfl

/-- An identity tensored with a permutation matrix is a permutation matrix. -/
theorem one_kron_pmat {X Y Y' : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq Y']
    (e : Y ≃ Y') : (1 : Matrix X X ℂ) ⊗ₖ pmat e = pmat (Equiv.prodCongr (Equiv.refl X) e) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [pmat, PEquiv.toMatrix_apply, Matrix.one_apply, Prod.ext_iff, ite_and] <;> split_ifs <;>
    rfl

/-- The product of permutation matrices is the permutation matrix of the composite. -/
theorem pmat_mul_pmat {X Y Z : Type} [Fintype Y] [DecidableEq Y] [DecidableEq Z] (e : X ≃ Y)
    (e' : Y ≃ Z) : pmat e * pmat e' = pmat (e.trans e') := by
  rw [pmat_mul]; ext i j; simp [pmat, PEquiv.toMatrix_apply]

/-- The pentagon for the permutation matrices of `Equiv.prodAssoc`. -/
theorem pentagon_mat {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq W] :
    pmat (Equiv.prodAssoc X Y Z) ⊗ₖ (1 : Matrix W W ℂ) *
        (pmat (Equiv.prodAssoc X (Y × Z) W) *
          (1 : Matrix X X ℂ) ⊗ₖ pmat (Equiv.prodAssoc Y Z W)) =
      pmat (Equiv.prodAssoc (X × Y) Z W) * pmat (Equiv.prodAssoc X Y (Z × W)) := by
  rw [pmat_kron_one, one_kron_pmat, pmat_mul_pmat, pmat_mul_pmat, pmat_mul_pmat]
  rfl

/-- The triangle for the permutation matrices of the associator and unitors. -/
theorem triangle_mat {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] :
    pmat (Equiv.prodAssoc X PUnit Y) * (1 : Matrix X X ℂ) ⊗ₖ pmat (Equiv.punitProd Y) =
      pmat (Equiv.prodPUnit X) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [pmat_kron_one, one_kron_pmat, pmat_mul_pmat]
  rfl

/-- A finite-dimensional complex Hilbert space `ℂ^X`, recorded by its orthonormal basis `X`. -/
structure FinHilb where
  /-- The orthonormal basis. -/
  X : Type
  /-- The basis is finite. -/
  [fintype : Fintype X]
  /-- The basis has decidable equality. -/
  [decEq : DecidableEq X]

instance (V : FinHilb) : Fintype V.X := V.fintype

instance (V : FinHilb) : DecidableEq V.X := V.decEq

/-- Linear maps `ℂ^V → ℂ^W` as `V × W` matrices, composed by `s ≫ t = s * t`. -/
instance : Category FinHilb where
  Hom V W := Matrix V.X W.X ℂ
  id V := (1 : Matrix V.X V.X ℂ)
  comp {V W U} (s : Matrix V.X W.X ℂ) (t : Matrix W.X U.X ℂ) := s * t
  id_comp := Matrix.one_mul
  comp_id := Matrix.mul_one
  assoc := Matrix.mul_assoc

instance (V W : FinHilb) : AddCommGroup (V ⟶ W) := Matrix.addCommGroup

instance (V W : FinHilb) : Module ℂ (V ⟶ W) := Matrix.module

instance : Preadditive FinHilb where
  homGroup _ _ := Matrix.addCommGroup
  add_comp P Q R s s' t := Matrix.add_mul (α := ℂ) (l := P.X) (m := Q.X) (n := R.X) s s' t
  comp_add P Q R s t t' := Matrix.mul_add (α := ℂ) (m := P.X) (n := Q.X) (o := R.X) s t t'

instance : Linear ℂ FinHilb where
  homModule _ _ := Matrix.module
  smul_comp P Q R r s t := Matrix.smul_mul (α := ℂ) (m := P.X) (n := Q.X) (l := R.X) r s t
  comp_smul P Q R s r t := Matrix.mul_smul (α := ℂ) (m := P.X) (n := Q.X) (l := R.X) s r t

/-- The Hilbert-space adjoint: the conjugate transpose. -/
instance : DaggerCategory FinHilb where
  dagger {V W} (s : Matrix V.X W.X ℂ) := s.conjTranspose
  dagger_id _ := Matrix.conjTranspose_one
  dagger_comp s t := Matrix.conjTranspose_mul s t
  dagger_dagger s := Matrix.conjTranspose_conjTranspose s

/-- The unitary of a bijection of bases. -/
def isoOfEquiv {V W : FinHilb} (e : V.X ≃ W.X) : V ≅ W where
  hom := pmat e
  inv := pmat e.symm
  hom_inv_id := pmat_mul_pmat_symm e
  inv_hom_id := pmat_symm_mul_pmat e

/-- The permutation matrix of a bijection of bases is unitary. -/
theorem isUnitary_pmat {V W : FinHilb} (e : V.X ≃ W.X) :
    IsUnitary (C := FinHilb) (X := V) (Y := W) (pmat e) := by
  have h : (pmat e).conjTranspose = pmat e.symm := by
    ext i j; simp [pmat, PEquiv.toMatrix_apply, Matrix.conjTranspose_apply, eq_comm,
      Equiv.eq_symm_apply]
  exact ⟨(congrArg _ h).trans (pmat_mul_pmat_symm e),
    (congrArg (· * pmat e) h).trans (pmat_symm_mul_pmat e)⟩

/-- Two objects; every hom-category is `FinHilb`, composition of 1-morphisms is `⊗`. -/
structure MatBicat where
  /-- Which of the two objects. -/
  b : Bool

instance : Bicategory MatBicat where
  Hom _ _ := FinHilb
  id _ := ⟨PUnit⟩
  comp f g := ⟨f.X × g.X⟩
  homCategory _ _ := inferInstanceAs (Category FinHilb)
  whiskerLeft f g h (s : Matrix g.X h.X ℂ) := (1 : Matrix f.X f.X ℂ) ⊗ₖ s
  whiskerRight {_ _ _ f g} (s : Matrix f.X g.X ℂ) h := s ⊗ₖ (1 : Matrix h.X h.X ℂ)
  associator f g h := isoOfEquiv (V := ⟨(f.X × g.X) × h.X⟩) (W := ⟨f.X × g.X × h.X⟩)
    (Equiv.prodAssoc f.X g.X h.X)
  leftUnitor f := isoOfEquiv (V := ⟨PUnit × f.X⟩) (Equiv.punitProd f.X)
  rightUnitor f := isoOfEquiv (V := ⟨f.X × PUnit⟩) (Equiv.prodPUnit f.X)
  whiskerLeft_id _ _ := Matrix.one_kronecker_one
  whiskerLeft_comp _ _ _ _ s t := one_kron_mul s t
  id_whiskerLeft s := punit_kron s
  comp_whiskerLeft _ _ _ _ s := one_prod_kron s
  id_whiskerRight _ _ := Matrix.one_kronecker_one
  comp_whiskerRight s t _ := mul_kron_one s t
  whiskerRight_id s := kron_punit s
  whiskerRight_comp s _ _ := kron_one_prod s
  whisker_assoc _ _ _ s _ := one_kron_kron_one s
  whisker_exchange s t := kron_exchange s t
  pentagon _ _ _ _ := pentagon_mat
  triangle _ _ := triangle_mat

instance (a b : MatBicat) : Preadditive (a ⟶ b) := inferInstanceAs (Preadditive FinHilb)

instance (a b : MatBicat) : Linear ℂ (a ⟶ b) := inferInstanceAs (Linear ℂ FinHilb)

instance (a b : MatBicat) : DaggerCategory (a ⟶ b) := inferInstanceAs (DaggerCategory FinHilb)

/-- The 1-morphism `ℂ²` from the first object to the second. -/
def twoDim : (⟨true⟩ : MatBicat) ⟶ ⟨false⟩ := ⟨Fin 2⟩

/-- The 1-morphism `ℂ¹` from the first object to the second. -/
def oneDim : (⟨true⟩ : MatBicat) ⟶ ⟨false⟩ := ⟨Fin 1⟩

/-- The 2-morphism `s = (1, i)ᵀ : ℂ² ⟶ ℂ¹` between the two distinct 1-morphisms. -/
def cellS : twoDim ⟶ oneDim := Matrix.of ![![1], ![Complex.I]]

end CategoryTheory.Bicategory.MateMatPrep

namespace CategoryTheory.Bicategory.MateCatPrep

/-- Three points `0, 1, 2` preordered by `i ↦ min i 1`: `1 ≅ 2` are both top, `0` is bottom. -/
structure ThreePt where
  /-- The point. -/
  v : Fin 3

instance : Preorder ThreePt := Preorder.lift fun x => min x.v.val 1

/-- `⌜1⌝ : Unit → ThreePt` is right adjoint to the unique map. -/
theorem gcOne : GaloisConnection (fun _ : ThreePt => ()) (fun _ : Unit => (⟨1⟩ : ThreePt)) :=
  fun a _ => iff_of_true le_rfl (show min a.v.val 1 ≤ min 1 1 by omega)

/-- `⌜2⌝ : Unit → ThreePt` is right adjoint to the unique map. -/
theorem gcTwo : GaloisConnection (fun _ : ThreePt => ()) (fun _ : Unit => (⟨2⟩ : ThreePt)) :=
  fun a _ => iff_of_true le_rfl (show min a.v.val 1 ≤ min 2 1 by omega)

/-- The functor `ThreePt ⥤ Unit`, a 1-morphism of `Cat`. -/
def toPt : Cat.of ThreePt ⟶ Cat.of Unit := gcOne.monotone_l.functor.toCatHom

/-- The adjunction data `(toPt, ⌜1⌝, η, ε)`. -/
def adjOne : RightAdjoint toPt :=
  ⟨gcOne.monotone_u.functor.toCatHom, Adjunction.toCat (GaloisConnection.adjunction gcOne)⟩

/-- The adjunction data `(toPt, ⌜2⌝, η', ε')`. -/
def adjTwo : RightAdjoint toPt :=
  ⟨gcTwo.monotone_u.functor.toCatHom, Adjunction.toCat (GaloisConnection.adjunction gcTwo)⟩

end CategoryTheory.Bicategory.MateCatPrep

namespace CategoryTheory.Bicategory

open MateMatPrep MateCatPrep
open scoped Kronecker

/-- A morphism of adjunction data between two right adjoints that are DIFFERENT 1-cells, on a
1-morphism that is NOT an equivalence (`not_isEquivalence_toPt`). In `Cat`,
`toPt : ThreePt ⥤ Unit` has the right adjoints `⌜1⌝ ≠ ⌜2⌝` (two different terminal objects of
`ThreePt`); the morphism is the natural transformation `⌜1⌝ ⟶ ⌜2⌝` with component `1 ≤ 2`, and
it carries the unit of the first adjunction to the unit of the second, which is the condition
on a morphism of adjunction data (see the source on two-dimensional extended TQFTs, §A.4,
p. 265).
Catalogue: qt-def-category-of-adjunction-data-on-a-fixed-1-morphism. -/
noncomputable def rightAdjointHom_cat : RightAdjoint.Hom adjOne adjTwo where
  hom := NatTrans.toCatHom₂
    { app := fun _ => homOfLE (show min 1 1 ≤ min 2 1 by decide)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }
  unit_comp := by ext; rfl

/-- The 1-morphism `toPt : ThreePt ⥤ Unit` of `rightAdjointHom_cat` is not an equivalence: it is
not full, since `toPt 1 = toPt 0` but `1 ≰ 0`. Catches a model on an invertible 1-cell, where the
category of adjunction data is trivially contractible.
Catalogue: qt-def-category-of-adjunction-data-on-a-fixed-1-morphism. -/
theorem not_isEquivalence_toPt : ¬ toPt.toFunctor.IsEquivalence := by
  intro h
  obtain ⟨g, -⟩ := h.full.map_surjective (X := (⟨1⟩ : ThreePt)) (Y := (⟨0⟩ : ThreePt)) (𝟙 ())
  exact absurd (show min 1 1 ≤ min 0 1 from leOfHom (X := ThreePt) g) (by decide)

/-- Schommer-Pries, Proposition A.29 (p. 265), at `RightAdjoint.Hom`, with the equivalence case
excluded: between two adjunction data on the same 1-morphism there is exactly one morphism.
For `toPt`, which is not an equivalence, and its two adjunction data with DIFFERENT right
adjoints `⌜1⌝ ≠ ⌜2⌝`, there is exactly one `RightAdjoint.Hom` between them.
Catches morphisms with no unit condition (there would be none or several) and a carrier that
only admits equal right adjoints.
Catalogue: qt-def-category-of-adjunction-data-on-a-fixed-1-morphism. -/
theorem rightAdjointHom_cat_propA29 :
    ¬ toPt.toFunctor.IsEquivalence ∧ adjOne.right ≠ adjTwo.right ∧
      Nonempty (RightAdjoint.Hom adjOne adjTwo) ∧ Subsingleton (RightAdjoint.Hom adjOne adjTwo) :=
  ⟨not_isEquivalence_toPt, fun h => absurd (congrArg (fun g => (g.toFunctor.obj ()).v) h)
    (by decide), ⟨rightAdjointHom_cat⟩, RightAdjoint.hom_subsingleton adjOne adjTwo⟩

/-- The `*`-bicategory `MatBicat` over `ℂ`: two objects, hom-categories of finite-dimensional
Hilbert spaces `ℂ^X` with complex matrices as 2-morphisms, tensor product of 1-morphisms, the
dagger the conjugate transpose (antilinear, direction-reversing, compatible with the Kronecker
whiskering), and unitary associators and unitors (permutation matrices). This follows the
bimodule example of a `*`-bicategory in Müger (From subfactors to categories and topology I,
§1.3, p. 4) — `MatBicat` is the bimodule case for `P = Q = ℂ`, with `s∗` the adjoint matrix.
Catalogue: qt-def-star-bicategory-dagger-bicategory. -/
theorem starBicategory_mat : StarBicategory MatBicat ℂ where
  whiskerLeft_add f _ _ s t := Matrix.kronecker_add (1 : Matrix f.X f.X ℂ) s t
  whiskerLeft_smul f _ _ r s := Matrix.kronecker_smul r (1 : Matrix f.X f.X ℂ) s
  add_whiskerRight s t h := Matrix.add_kronecker s t (1 : Matrix h.X h.X ℂ)
  smul_whiskerRight r s h := Matrix.smul_kronecker r s (1 : Matrix h.X h.X ℂ)
  dagger_add {_ _ f g} s t := Matrix.conjTranspose_add (m := f.X) (n := g.X) (α := ℂ) s t
  dagger_smul {_ _ f g} r s := Matrix.conjTranspose_smul (m := f.X) (n := g.X) (α := ℂ) r s
  dagger_whiskerLeft f _ _ s := by
    show ((1 : Matrix f.X f.X ℂ) ⊗ₖ s).conjTranspose = (1 : Matrix f.X f.X ℂ) ⊗ₖ s.conjTranspose
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  dagger_whiskerRight s h := by
    show (s ⊗ₖ (1 : Matrix h.X h.X ℂ)).conjTranspose = s.conjTranspose ⊗ₖ (1 : Matrix h.X h.X ℂ)
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  isUnitary_associator f g h := isUnitary_pmat (V := ⟨(f.X × g.X) × h.X⟩)
    (W := ⟨f.X × g.X × h.X⟩) (Equiv.prodAssoc f.X g.X h.X)
  isUnitary_leftUnitor f := isUnitary_pmat (V := ⟨PUnit × f.X⟩) (Equiv.punitProd f.X)
  isUnitary_rightUnitor f := isUnitary_pmat (V := ⟨f.X × PUnit⟩) (Equiv.prodPUnit f.X)

/-- Müger §1.3, p. 4, in `MatBicat`: the involution on 2-morphisms reverses their direction and is
the adjoint, and it is antilinear. Between the DIFFERENT objects `true ≠ false` and the
DIFFERENT 1-morphisms `ℂ² ≠ ℂ¹`, whose hom-space has rank `2`, the 2-morphism
`s = (1, i)ᵀ : ℂ² ⟶ ℂ¹` has `s† = (1, -i) : ℂ¹ ⟶ ℂ²`, the conjugate transpose, and
`(i • s)† ≠ i • s†`. Catches a dagger that is the identity or the plain transpose, a linear
dagger, and a carrier whose nonzero 2-morphisms are all endomorphisms.
Catalogue: qt-def-star-bicategory-dagger-bicategory. -/
theorem starBicategory_mat_muger :
    StarBicategory MatBicat ℂ ∧ (⟨true⟩ : MatBicat) ≠ ⟨false⟩ ∧ twoDim ≠ oneDim ∧
      Module.finrank ℂ (twoDim ⟶ oneDim) = 2 ∧
      cellS† = (Matrix.of ![![1, -Complex.I]] : oneDim ⟶ twoDim) ∧
      (Complex.I • cellS)† ≠ Complex.I • cellS† := by
  refine ⟨starBicategory_mat, by simp, fun h => ?_, ?_, ?_, fun h => ?_⟩
  · exact absurd (Fin.equiv_iff_eq.mp ⟨Equiv.cast (congrArg FinHilb.X h)⟩) (by decide)
  · exact (Module.finrank_matrix ℂ ℂ (Fin 2) (Fin 1)).trans (by simp)
  · show Matrix.conjTranspose (Matrix.of ![![1], ![Complex.I]] : Matrix (Fin 2) (Fin 1) ℂ) =
      Matrix.of ![![1, -Complex.I]]
    ext i j; fin_cases i; fin_cases j <;> simp [Matrix.conjTranspose_apply] <;> rfl
  · have h' := congrFun (congrFun (show Matrix.conjTranspose (Complex.I •
      (Matrix.of ![![1], ![Complex.I]] : Matrix (Fin 2) (Fin 1) ℂ)) = Complex.I •
        Matrix.conjTranspose (Matrix.of ![![1], ![Complex.I]] : Matrix (Fin 2) (Fin 1) ℂ)
        from h) (0 : Fin 1)) (1 : Fin 2)
    norm_num [Matrix.conjTranspose_apply, Complex.ext_iff] at h'

end CategoryTheory.Bicategory

open CategoryTheory CategoryTheory.Bicategory

namespace QT.Witnesses.CategoryTheory.Bicategory.Adjunction.Mate

variable (G : Type)

/-- The 2-morphisms between lines of degrees `g` and `h`: all of `ℂ` if `g = h`, else `0`. -/
def lineHomSubmodule (g h : G) : Submodule ℂ ℂ where
  carrier := {x | g ≠ h → x = 0}
  add_mem' {x y} hx hy := fun hn => by rw [hx hn, hy hn, add_zero]
  zero_mem' := fun _ => rfl
  smul_mem' c x hx := fun hn => by rw [hx hn, smul_zero]

/-- A `G`-graded complex line, recorded by its degree. -/
structure Line where
  /-- The degree of the line. -/
  deg : G

namespace Line

variable {G}

instance : Category (Line G) where
  Hom X Y := lineHomSubmodule G X.deg Y.deg
  id _ := ⟨1, fun h => absurd rfl h⟩
  comp {X Y Z} s t := ⟨s.1 * t.1, fun h => by
    by_cases h₁ : X.deg = Y.deg
    · rw [t.2 (fun e => h (h₁.trans e)), mul_zero]
    · rw [s.2 h₁, zero_mul]⟩
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)

/-- The entry of a 2-morphism of lines. -/
def val {X Y : Line G} (s : X ⟶ Y) : ℂ := Subtype.val (p := (· ∈ lineHomSubmodule G X.deg Y.deg)) s

theorem val_eq_zero {X Y : Line G} (s : X ⟶ Y) (h : X.deg ≠ Y.deg) : val s = 0 :=
  Subtype.property (p := (· ∈ lineHomSubmodule G X.deg Y.deg)) s h

@[ext]
theorem hom_ext {X Y : Line G} {s t : X ⟶ Y} (h : val s = val t) : s = t := Subtype.ext h

@[simp] theorem id_val (X : Line G) : val (𝟙 X : X ⟶ X) = 1 := rfl

@[simp] theorem comp_val {X Y Z : Line G} (s : X ⟶ Y) (t : Y ⟶ Z) : val (s ≫ t) = val s * val t :=
  rfl

instance (X Y : Line G) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (lineHomSubmodule G X.deg Y.deg))

instance (X Y : Line G) : Module ℂ (X ⟶ Y) :=
  inferInstanceAs (Module ℂ (lineHomSubmodule G X.deg Y.deg))

@[simp] theorem add_val {X Y : Line G} (s t : X ⟶ Y) : val (s + t) = val s + val t := rfl

@[simp] theorem smul_val {X Y : Line G} (c : ℂ) (s : X ⟶ Y) : val (c • s) = c * val s := rfl

instance : Preadditive (Line G) where
  add_comp _ _ _ _ _ _ := by ext; simp [add_mul]
  comp_add _ _ _ _ _ _ := by ext; simp [mul_add]

instance : Linear ℂ (Line G) where
  smul_comp _ _ _ _ _ _ := by ext; simp [mul_assoc]
  comp_smul _ _ _ _ _ _ := by ext; simp [mul_left_comm]

/-- The Hilbert-space adjoint of a `1 × 1` matrix: complex conjugation. -/
instance : DaggerCategory (Line G) where
  dagger {X Y} s := ⟨star (val s), fun h => by rw [val_eq_zero s (fun e => h e.symm), star_zero]⟩
  dagger_id _ := by ext; exact star_one ℂ
  dagger_comp _ _ := by ext; exact star_mul (R := ℂ) _ _
  dagger_dagger _ := by ext; exact star_star _

@[simp] theorem dagger_val {X Y : Line G} (s : X ⟶ Y) : val (s†) = star (val s) := rfl

/-- The 2-morphism `X ⟶ Y` with entry `x`, which is `0` unless the degrees agree. -/
def homMk {X Y : Line G} (x : ℂ) (h : X.deg ≠ Y.deg → x = 0) : X ⟶ Y := ⟨x, h⟩

@[simp] theorem homMk_val {X Y : Line G} (x : ℂ) (h : X.deg ≠ Y.deg → x = 0) :
    val (homMk x h : X ⟶ Y) = x := rfl

/-- The identity line between two lines of the same degree. -/
def isoOfEq {X Y : Line G} (h : X.deg = Y.deg) : X ≅ Y where
  hom := ⟨1, fun n => absurd h n⟩
  inv := ⟨1, fun n => absurd h.symm n⟩
  hom_inv_id := by ext; exact mul_one _
  inv_hom_id := by ext; exact mul_one _

@[simp] theorem isoOfEq_hom_val {X Y : Line G} (h : X.deg = Y.deg) : val (isoOfEq h).hom = 1 :=
  rfl

@[simp] theorem isoOfEq_inv_val {X Y : Line G} (h : X.deg = Y.deg) : val (isoOfEq h).inv = 1 :=
  rfl

/-- An isomorphism of lines with entry `1` is unitary. -/
theorem isUnitary_of_val_eq_one {X Y : Line G} (e : X ≅ Y) (h : val e.hom = 1) :
    IsUnitary e.hom :=
  ⟨hom_ext (by show val e.hom * star (val e.hom) = 1; simp [h]),
    hom_ext (by show star (val e.hom) * val e.hom = 1; simp [h])⟩

end Line

/-- The one-object bicategory of `G`-graded complex lines (the delooping of `Line G`). -/
structure LineBicat (G : Type) where
  /-- The single object. -/
  pt ::

namespace LineBicat

variable {G} [Monoid G]

instance : Bicategory (LineBicat G) where
  Hom _ _ := Line G
  id _ := ⟨1⟩
  comp f g := ⟨f.deg * g.deg⟩
  whiskerLeft f _ _ s :=
    Line.homMk (Line.val s) fun hn => Line.val_eq_zero s (fun e => hn (congrArg (f.deg * ·) e))
  whiskerRight s h :=
    Line.homMk (Line.val s) fun hn => Line.val_eq_zero s (fun e => hn (congrArg (· * h.deg) e))
  associator f g h := Line.isoOfEq (mul_assoc f.deg g.deg h.deg)
  leftUnitor f := Line.isoOfEq (one_mul f.deg)
  rightUnitor f := Line.isoOfEq (mul_one f.deg)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft _ := by ext; simp
  comp_whiskerLeft _ _ _ _ _ := by ext; simp
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id _ := by ext; simp
  whiskerRight_comp _ _ _ := by ext; simp
  whisker_assoc _ _ _ _ _ := by ext; simp
  whisker_exchange _ _ := by ext; exact mul_comm _ _
  pentagon _ _ _ _ := by ext; simp
  triangle _ _ := by ext; simp

instance (a b : LineBicat G) : Preadditive (a ⟶ b) := inferInstanceAs (Preadditive (Line G))

instance (a b : LineBicat G) : Linear ℂ (a ⟶ b) := inferInstanceAs (Linear ℂ (Line G))

instance (a b : LineBicat G) : DaggerCategory (a ⟶ b) :=
  inferInstanceAs (DaggerCategory (Line G))

variable {a b c : LineBicat G}

@[simp] theorem whiskerLeft_val (f : a ⟶ b) {g h : b ⟶ c} (s : g ⟶ h) :
    Line.val (f ◁ s) = Line.val s := rfl

@[simp] theorem whiskerRight_val {f g : a ⟶ b} (s : f ⟶ g) (h : b ⟶ c) :
    Line.val (s ▷ h) = Line.val s := rfl

theorem whiskerLeft_smul (f : a ⟶ b) {g h : b ⟶ c} (r : ℂ) (s : g ⟶ h) :
    f ◁ (r • s) = r • (f ◁ s) := rfl

theorem smul_whiskerRight {f g : a ⟶ b} (r : ℂ) (s : f ⟶ g) (h : b ⟶ c) :
    (r • s) ▷ h = r • (s ▷ h) := rfl

end LineBicat

/-- The `*`-bicategory of `ℤ/3`-graded complex lines: dagger = complex conjugation of the
`1 × 1` matrix, additive, antilinear and compatible with whiskering, with unitary (identity)
associators and unitors. Müger's `*`-bicategory over `ℂ` (§1.3). -/
theorem starBicategoryLines : StarBicategory (LineBicat (Multiplicative (ZMod 3))) ℂ where
  whiskerLeft_add := by intros; rfl
  whiskerLeft_smul := by intros; rfl
  add_whiskerRight := by intros; rfl
  smul_whiskerRight := by intros; rfl
  dagger_add _ _ := by apply Line.hom_ext; exact star_add _ _
  dagger_smul _ _ := by apply Line.hom_ext; exact star_mul' _ _
  dagger_whiskerLeft := by intros; rfl
  dagger_whiskerRight := by intros; rfl
  isUnitary_associator _ _ _ := Line.isUnitary_of_val_eq_one _ rfl
  isUnitary_leftUnitor _ := Line.isUnitary_of_val_eq_one _ rfl
  isUnitary_rightUnitor _ := Line.isUnitary_of_val_eq_one _ rfl

noncomputable section Adjunction

/-- The group of degrees `ℤ/3` (multiplicatively). -/
abbrev G3 : Type := Multiplicative (ZMod 3)

/-- The invertible 1-morphism of degree `1 ∈ ℤ/3`. -/
def lineOne : (LineBicat.pt : LineBicat G3) ⟶ LineBicat.pt := ⟨Multiplicative.ofAdd 1⟩

/-- Its inverse, of degree `-1 ∈ ℤ/3`. -/
def lineOneInv : (LineBicat.pt : LineBicat G3) ⟶ LineBicat.pt := ⟨(Multiplicative.ofAdd 1)⁻¹⟩

/-- The adjoint equivalence of `lineOne` and `lineOneInv`. -/
def lineOneEquivalence : (LineBicat.pt : LineBicat G3) ≌ LineBicat.pt :=
  Equivalence.mkOfAdjointifyCounit (f := lineOne) (g := lineOneInv)
    (Line.isoOfEq (mul_inv_cancel _).symm) (Line.isoOfEq (inv_mul_cancel _))

/-- The adjunction `lineOne ⊣ lineOneInv` of the adjoint equivalence. -/
def lineOneAdj : lineOne ⊣ lineOneInv where
  unit := lineOneEquivalence.unit.hom
  counit := lineOneEquivalence.counit.hom
  left_triangle := lineOneEquivalence.left_triangle_hom
  right_triangle := lineOneEquivalence.right_triangle_hom

/-- The adjunction `lineOne ⊣ lineOneInv` with unit `2η` and counit `ε / 2`. -/
def lineOneAdjScaled : lineOne ⊣ lineOneInv where
  unit := (2 : ℂ) • lineOneAdj.unit
  counit := (2 : ℂ)⁻¹ • lineOneAdj.counit
  left_triangle := by
    simp only [leftZigzag, bicategoricalComp, LineBicat.smul_whiskerRight,
      LineBicat.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [inv_mul_cancel₀ two_ne_zero, one_smul]
    exact lineOneAdj.left_triangle
  right_triangle := by
    simp only [rightZigzag, bicategoricalComp, LineBicat.smul_whiskerRight,
      LineBicat.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [inv_mul_cancel₀ two_ne_zero, one_smul]
    exact lineOneAdj.right_triangle

/-- The morphism `2 • 𝟙 : g⁻¹ ⟶ g⁻¹` of adjunction data on `lineOne`, from `(η, ε)` to the
rescaled data `(2η, ε / 2)`: `η ≫ f ◁ (2 • 𝟙) = 2η`. -/
def rightAdjointHomLines :
    RightAdjoint.Hom (f := lineOne) ⟨lineOneInv, lineOneAdj⟩ ⟨lineOneInv, lineOneAdjScaled⟩ where
  hom := (2 : ℂ) • 𝟙 lineOneInv
  unit_comp := by
    rw [LineBicat.whiskerLeft_smul, whiskerLeft_id, Linear.comp_smul, Category.comp_id]
    rfl

/-- The morphism `rightAdjointHomLines` is not the identity-valued 2-morphism. -/
theorem rightAdjointHomLines_hom_val : Line.val rightAdjointHomLines.hom = 2 :=
  mul_one (2 : ℂ)

end Adjunction

end QT.Witnesses.CategoryTheory.Bicategory.Adjunction.Mate
