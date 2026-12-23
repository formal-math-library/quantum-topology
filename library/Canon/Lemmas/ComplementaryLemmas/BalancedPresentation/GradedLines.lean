/-
Evaluation of the 2-cells of a quasistrict symmetric monoidal 2-computad on graded lines.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Quasistrict
import Mathlib.Algebra.Group.Defs

/-!
# A quasistrict 2-computad on graded lines

Let the generating objects of a quasistrict symmetric monoidal 2-computad stand for the lines graded
by a set `M`. A word in the generating objects then stands for families of degrees, one for each
letter. A 1-morphism carries the degrees of its source to those of its target, and a 2-morphism is a
phase, in an additive group `A`, for each family of degrees of its source. Vertical composition adds
phases, whiskering on the left evaluates at the degrees which the 1-morphism gives, whiskering on
the right and interchangers contribute nothing.

Such an evaluation is given by its values on the generators. It is a way to show that one equation
between composites does not follow from others.

## Main definitions

In the namespace `ComplementaryLemmas.Quasistrict`:

* `Degrees`: the families of degrees of the letters of a word.
* `Grading`, `Grading.hom`: the degrees which the 1-morphisms give.
* `LineModel`, `LineModel.cell`: the phases of the composites of generating 2-morphisms.

## Main results

* `LineModel.hom_eq`: a 2-morphism goes between 1-morphisms that give the same degrees.
* `LineModel.cell_congr`: the phase does not depend on how the ends of a 2-morphism are written.
-/

universe u v w

namespace ComplementaryLemmas.Quasistrict

open CategoryTheory.Bicategory

variable {M : Type v} {A : Type w}

/-- The families of degrees of the letters of the word `a`. -/
abbrev Degrees (M : Type v) {α : Type u} (a : List α) : Type v := Fin a.length → M

namespace Degrees

variable {α : Type u} {a b c d : List α}

/-- The degrees of the letters of the first part of a concatenation. -/
def left (x : Degrees M (a ++ b)) : Degrees M a :=
  fun i => x ((WordPerm.splitEquiv a b).symm (.inl i))

/-- The degrees of the letters of the second part of a concatenation. -/
def right (x : Degrees M (a ++ b)) : Degrees M b :=
  fun i => x ((WordPerm.splitEquiv a b).symm (.inr i))

/-- The degrees of the letters of a concatenation, from those of its two parts. -/
def join (x : Degrees M a) (y : Degrees M b) : Degrees M (a ++ b) :=
  fun i => Sum.elim x y (WordPerm.splitEquiv a b i)

@[simp]
theorem left_join (x : Degrees M a) (y : Degrees M b) : (join x y).left = x := by
  funext i
  simp [left, join]

@[simp]
theorem right_join (x : Degrees M a) (y : Degrees M b) : (join x y).right = y := by
  funext i
  simp [right, join]

@[simp]
theorem join_left_right (x : Degrees M (a ++ b)) : join x.left x.right = x := by
  funext i
  rw [← (WordPerm.splitEquiv a b).symm_apply_apply i]
  generalize WordPerm.splitEquiv a b i = j
  cases j <;> simp [join, left, right]

/-- A concatenation has the degrees of the first part, then those of the second. -/
theorem join_apply (x : Degrees M a) (y : Degrees M b) (i : Fin (a ++ b).length) :
    join x y i = if h : i.val < a.length then x ⟨i, h⟩ else
      y ⟨i.val - a.length, by have := i.isLt.trans_eq List.length_append; omega⟩ := by
  obtain ⟨j, rfl⟩ := (WordPerm.splitEquiv a b).symm.surjective i
  rcases j with j | j <;> simp [join, WordPerm.splitEquiv]

/-- A permutation carries the degree of each letter of its source along. -/
def perm (σ : WordPerm a b) (x : Degrees M a) : Degrees M b := fun i => x (σ.toEquiv i)

@[simp]
theorem perm_id (x : Degrees M a) : perm (.id a) x = x := rfl

@[simp]
theorem perm_comp (σ : WordPerm a b) (τ : WordPerm b c) (x : Degrees M a) :
    perm (σ.comp τ) x = perm τ (perm σ x) := rfl

theorem left_perm_tensor (σ : WordPerm a c) (τ : WordPerm b d) (x : Degrees M (a ++ b)) :
    (perm (σ.tensor τ) x).left = perm σ x.left := by
  funext i
  simp [perm, left, WordPerm.tensor, WordPerm.ofSplit]

theorem right_perm_tensor (σ : WordPerm a c) (τ : WordPerm b d) (x : Degrees M (a ++ b)) :
    (perm (σ.tensor τ) x).right = perm τ x.right := by
  funext i
  simp [perm, right, WordPerm.tensor, WordPerm.ofSplit]

@[simp]
theorem perm_tensor_join (σ : WordPerm a c) (τ : WordPerm b d) (x : Degrees M a)
    (y : Degrees M b) : perm (σ.tensor τ) (join x y) = join (perm σ x) (perm τ y) := by
  rw [← join_left_right (perm (σ.tensor τ) (join x y)), left_perm_tensor, right_perm_tensor,
    left_join, right_join]

theorem perm_ofEq_apply (h : a = b) (x : Degrees M a) (i : Fin b.length) :
    perm (.ofEq h) x i = x (Fin.cast (by rw [h]) i) := by
  subst h
  rfl

/-- The two ways to bracket three words have the same degrees. -/
theorem perm_assoc_join (h : a ++ b ++ c = a ++ (b ++ c)) (x : Degrees M a) (y : Degrees M b)
    (z : Degrees M c) : perm (.ofEq h) (join (join x y) z) = join x (join y z) := by
  funext i
  simp only [perm_ofEq_apply, join_apply, Fin.val_cast, List.length_append]
  split_ifs <;> first | rfl | omega | (congr 2; omega)

/-- The two ways to bracket three words have the same degrees. -/
theorem perm_assoc_symm_join (h : a ++ (b ++ c) = a ++ b ++ c) (x : Degrees M a)
    (y : Degrees M b) (z : Degrees M c) :
    perm (.ofEq h) (join x (join y z)) = join (join x y) z := by
  funext i
  simp only [perm_ofEq_apply, join_apply, Fin.val_cast, List.length_append]
  split_ifs <;> first | rfl | omega | (congr 2; omega)

@[simp]
theorem perm_braid_join (x : Degrees M a) (y : Degrees M b) :
    perm (.braid a b) (join x y) = join y x := by
  rw [← join_left_right (perm (.braid a b) (join x y))]
  congr 1 <;> funext i <;> simp [perm, left, right, join, WordPerm.braid, WordPerm.ofSplit]

theorem perm_reassocBraid_join (x : Degrees M a) (y : Degrees M b) (z : Degrees M c) :
    perm (.reassocBraid a b c) (join (join x y) z) = join (join x z) y := by
  simp only [WordPerm.reassocBraid, perm_comp, perm_assoc_join, perm_tensor_join, perm_id,
    perm_braid_join, perm_assoc_symm_join]

end Degrees

open Degrees

/-- Degrees for a 1-computad: each generating 1-morphism carries the degrees of the letters of its
source to those of its target. -/
structure Grading (P : QuasistrictComputad₁.{u}) (M : Type v) where
  /-- The degrees which a generating 1-morphism gives. -/
  gen₁ {a b : List P.gen₀} : P.gen₁ a b → Degrees M a → Degrees M b

namespace Grading

variable {P : QuasistrictComputad₁.{u}} (G : Grading P M) {a b c : List P.gen₀}

/-- The degrees which a decomposition of a 1-morphism gives. -/
def path : {a b : List P.gen₀} → P.Path a b → Degrees M a → Degrees M b
  | _, _, .nil α, x => perm α x
  | _, _, .cons α f p, x => path p (join (perm α x).left (G.gen₁ f (perm α x).right))

theorem path_precomp (σ : WordPerm a b) (p : P.Path b c) (x : Degrees M a) :
    G.path (p.precomp σ) x = G.path p (perm σ x) := by
  cases p <;> rfl

theorem path_append (p : P.Path a b) (q : P.Path b c) (x : Degrees M a) :
    G.path (p.append q) x = G.path q (G.path p x) := by
  induction p with
  | nil α => exact G.path_precomp α q x
  | cons α f p ih => exact ih q _

theorem path_eq_of_slide {p q : P.Path a b} (h : QuasistrictComputad₁.Slide p q) :
    G.path p = G.path q := by
  induction h with
  | slide α f φ p =>
    funext x
    simp only [path, path_precomp, perm_comp, perm_tensor_join, left_perm_tensor,
      right_perm_tensor, perm_id]
  | cons α f _ ih =>
    funext x
    simp only [path, ih]

/-- The degrees which a 1-morphism gives. -/
def hom (f : P.Hom₁ a b) : Degrees M a → Degrees M b :=
  Quot.lift G.path (fun _ _ h => G.path_eq_of_slide h) f

/-- The degrees which a composite gives. -/
theorem hom_comp (f : P.Hom₁ a b) (g : P.Hom₁ b c) (x : Degrees M a) :
    G.hom (f.comp g) x = G.hom g (G.hom f x) := by
  induction f using Quot.ind
  induction g using Quot.ind
  exact G.path_append _ _ x

/-- The letters of an identity on the left keep their degrees, and the others get the degrees which
the 1-morphism gives. -/
theorem path_tensorLeft (w : List P.gen₀) (p : P.Path a b) (x : Degrees M w) (y : Degrees M a) :
    G.path (p.tensorLeft w) (join x y) = join x (G.path p y) := by
  induction p with
  | nil α => simp [QuasistrictComputad₁.Path.tensorLeft, path]
  | cons α f p ih =>
    simp only [QuasistrictComputad₁.Path.tensorLeft, path, path_precomp, perm_comp,
      perm_tensor_join, perm_id]
    rw [← join_left_right (perm α y), perm_assoc_symm_join, left_join, right_join, left_join,
      right_join, perm_assoc_join, ih]

end Grading

/-- A model of a 2-computad on graded lines: degrees, and for each generating 2-morphism a phase in
`A` for all degrees of its source. -/
structure LineModel (P : QuasistrictComputad₂.{u}) (M : Type v) (A : Type w) extends
    Grading P.toQuasistrictComputad₁ M where
  /-- The phase of a generating 2-morphism. -/
  gen₂ {a b : List P.gen₀} {p q : P.Path a b} : P.gen₂ p q → Degrees M a → A
  /-- The source and the target of a generating 2-morphism give the same degrees. -/
  path_eq {a b : List P.gen₀} {p q : P.Path a b} : P.gen₂ p q →
    toGrading.path p = toGrading.path q

namespace LineModel

variable {P : QuasistrictComputad₂.{u}} (G : LineModel P M A) {a b : List P.gen₀}

/-- Two 1-morphisms between which there is a composite of generating 2-morphisms give the same
degrees. -/
theorem hom_eq {a b : List P.gen₀} {f g : P.Hom₁ a b} (x : P.Cell₂ f g) : G.hom f = G.hom g := by
  induction x with
  | id _ => rfl
  | vcomp _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | whiskerLeft _ _ ih => funext y; rw [G.hom_comp, G.hom_comp, ih]
  | whiskerRight _ _ ih => funext y; rw [G.hom_comp, G.hom_comp, ih]
  | interchanger u f g =>
    funext y
    rw [← join_left_right y, ← join_left_right y.right]
    change G.path (P.interchangerSrc u f g) _ = G.path (P.interchangerTgt u f g) _
    simp only [QuasistrictComputad₁.interchangerSrc, QuasistrictComputad₁.interchangerTgt,
      Grading.path, perm_comp, perm_assoc_symm_join, perm_reassocBraid_join, left_join, right_join,
      perm_assoc_join]
  | gen u α =>
    funext y
    rw [← join_left_right y]
    exact (G.path_tensorLeft u _ _ _).trans
      ((congrArg _ (congrFun (G.path_eq α) _)).trans (G.path_tensorLeft u _ _ _).symm)

variable [AddCommGroup A]

/-- The phase of a composite of generating 2-morphisms. -/
def cell : {a b : List P.gen₀} → {f g : P.Hom₁ a b} → P.Cell₂ f g → Degrees M a → A
  | _, _, _, _, .id _, _ => 0
  | _, _, _, _, .vcomp η θ, x => cell η x + cell θ x
  | _, _, _, _, .whiskerLeft f η, x => cell η (G.hom f x)
  | _, _, _, _, .whiskerRight η _, x => cell η x
  | _, _, _, _, .interchanger _ _ _, _ => 0
  | _, _, _, _, .gen _ α, x => G.gen₂ α x.right

/-- Equal composites have the same phases, also when their sources and targets are equal only by a
proof. -/
theorem cell_congr {f g f' g' : P.Hom₁ a b} {x : P.Cell₂ f g} {y : P.Cell₂ f' g'}
    (h : (⟨f, g, x⟩ : Σ f g, P.Cell₂ f g) = ⟨f', g', y⟩) : G.cell x = G.cell y := by
  cases h
  rfl

/-- The phase of a composite of three steps, each of them equal to a given one. -/
theorem cell_vcomp₃ {f₀ f₁ f₂ f₃ g₁ g₁' g₂ g₂' g₃ g₃' : P.Hom₁ a b} {x₁ : P.Cell₂ f₀ f₁}
    {x₂ : P.Cell₂ f₁ f₂} {x₃ : P.Cell₂ f₂ f₃} {y₁ : P.Cell₂ g₁ g₁'} {y₂ : P.Cell₂ g₂ g₂'}
    {y₃ : P.Cell₂ g₃ g₃'} (h₁ : (⟨_, _, x₁⟩ : Σ f g, P.Cell₂ f g) = ⟨_, _, y₁⟩)
    (h₂ : (⟨_, _, x₂⟩ : Σ f g, P.Cell₂ f g) = ⟨_, _, y₂⟩)
    (h₃ : (⟨_, _, x₃⟩ : Σ f g, P.Cell₂ f g) = ⟨_, _, y₃⟩) (x : Degrees M a) :
    G.cell ((x₁.vcomp x₂).vcomp x₃) x = G.cell y₁ x + G.cell y₂ x + G.cell y₃ x := by
  rw [← G.cell_congr h₁, ← G.cell_congr h₂, ← G.cell_congr h₃]
  rfl

end LineModel

end ComplementaryLemmas.Quasistrict
