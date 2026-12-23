/-
Degrees with scalars, and families of scalars on them.
-/
import Canon.Lemmas.CategoryTheory.HopfMonadModels.Identity
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degrees with scalars, and families of scalars on them

Used by the tests of `Canon.CategoryTheory.Monad.HopfMonad` and by their counter-proofs, so
nothing here imports that module.
-/

namespace CategoryTheory.Monad.HopfMonadSanity

universe v u

open MonoidalCategory

section Degree

/-- Objects are integers, tensored by addition; morphisms are integers, composed and tensored by
multiplication, between equal degrees when `d` holds and between all degrees otherwise. -/
structure Degree (d : Bool) where
  /-- The degree. -/
  deg : ℤ

namespace Degree

variable {d : Bool}

/-- A morphism is a scalar. -/
structure Mor (g h : Degree d) where
  /-- The scalar. -/
  scalar : ℤ
  /-- The degrees agree when `d` holds. -/
  deg_eq : d = true → g.deg = h.deg

instance : Category (Degree d) where
  Hom := Mor
  id g := ⟨1, fun _ => rfl⟩
  comp f g := ⟨f.scalar * g.scalar, fun e => (f.deg_eq e).trans (g.deg_eq e)⟩
  id_comp := fun ⟨a, _⟩ => by simp
  comp_id := fun ⟨a, _⟩ => by simp
  assoc := fun ⟨a, _⟩ ⟨b, _⟩ ⟨c, _⟩ => by simp [mul_assoc]

/-- Morphisms with the same scalar are equal. -/
theorem hom_ext {g h : Degree d} {f f' : g ⟶ h} (e : f.scalar = f'.scalar) : f = f' := by
  cases f; cases f'; cases e; rfl

/-- The scalar of a composite. -/
theorem comp_scalar {g h l : Degree d} (f : g ⟶ h) (f' : h ⟶ l) :
    (f ≫ f').scalar = f.scalar * f'.scalar := rfl

/-- An isomorphism with scalar `1` between two objects of equal degree. -/
def isoOfEq {g h : Degree d} (e : g.deg = h.deg) : g ≅ h where
  hom := ⟨1, fun _ => e⟩
  inv := ⟨1, fun _ => e.symm⟩
  hom_inv_id := hom_ext rfl
  inv_hom_id := hom_ext rfl

instance : MonoidalCategory (Degree d) where
  tensorObj g h := ⟨g.deg + h.deg⟩
  whiskerLeft g _ _ f := ⟨1 * f.scalar, fun e => congrArg (g.deg + ·) (f.deg_eq e)⟩
  whiskerRight f h := ⟨f.scalar * 1, fun e => congrArg (· + h.deg) (f.deg_eq e)⟩
  tensorHom f f' := ⟨f.scalar * f'.scalar, fun e => congrArg₂ (· + ·) (f.deg_eq e) (f'.deg_eq e)⟩
  tensorUnit := ⟨0⟩
  associator g h l := isoOfEq (add_assoc g.deg h.deg l.deg)
  leftUnitor g := isoOfEq (zero_add g.deg)
  rightUnitor g := isoOfEq (add_zero g.deg)
  tensorHom_def f f' := hom_ext (by simp [comp_scalar])
  id_tensorHom_id _ _ := hom_ext (one_mul 1)
  tensorHom_comp_tensorHom f f' g g' := hom_ext (mul_mul_mul_comm _ _ _ _)
  whiskerLeft_id _ _ := hom_ext (one_mul 1)
  id_whiskerRight _ _ := hom_ext (one_mul 1)
  associator_naturality f₁ f₂ f₃ := hom_ext (by simp [comp_scalar, isoOfEq, mul_assoc])
  leftUnitor_naturality f := hom_ext (by simp [comp_scalar, isoOfEq])
  rightUnitor_naturality f := hom_ext (by simp [comp_scalar, isoOfEq])
  pentagon _ _ _ _ := hom_ext rfl
  triangle _ _ := hom_ext rfl

/-- The opposite degree is the right dual, with scalar `1` for evaluation and coevaluation. -/
instance : RightRigidCategory (Degree d) where
  rightDual g :=
    { rightDual := ⟨-g.deg⟩
      exact :=
        { coevaluation' := ⟨1, fun _ => (add_neg_cancel g.deg).symm⟩
          evaluation' := ⟨1, fun _ => neg_add_cancel g.deg⟩
          coevaluation_evaluation' := hom_ext rfl
          evaluation_coevaluation' := hom_ext rfl } }

/-- The sign `(-1) ^ (g h)` of super degrees. -/
def sign (g h : ℤ) : ℤ :=
  ((g * h).negOnePow : ℤ)

/-- The family of scalars `χ g h`, as a candidate R-matrix of the identity monad. -/
def scalarR (χ : ℤ → ℤ → ℤ) (g h : Degree d) :
    g ⊗ h ⟶ (identity (Degree d)).obj h ⊗ (identity (Degree d)).obj g :=
  ⟨χ g.deg h.deg, fun _ => add_comm g.deg h.deg⟩

/-- A sign multiplicative in the second argument alone. -/
def signLeft (g h : ℤ) : ℤ :=
  if g = 0 then 1 else (h.negOnePow : ℤ)

/-- The scalar `1` when a degree is `0` and `0` otherwise. -/
def cut (g h : ℤ) : ℤ :=
  if g = 0 ∨ h = 0 then 1 else 0

/-- `cut` satisfies the cocycle equation. -/
theorem cut_assoc (g h l : ℤ) : cut (g + h) l * cut g h = cut g (h + l) * cut h l := by
  by_cases hg : g = 0 <;> by_cases hh : h = 0 <;> by_cases hl : l = 0 <;>
    simp [cut, hg, hh, hl]

/-- The identity monad, to carry a scaled comultiplication. -/
def twisted : Monad (Degree true) :=
  identity (Degree true)

/-- The comultiplication scaled by `cut`. -/
instance twistedOplax : twisted.toFunctor.OplaxMonoidal where
  η := ⟨1, fun _ => rfl⟩
  δ g h := ⟨cut g.deg h.deg, fun _ => rfl⟩
  δ_natural_left {g g'} f h := hom_ext (by
    obtain ⟨a⟩ := g; obtain ⟨a'⟩ := g'
    obtain rfl : a = a' := f.deg_eq rfl
    change cut a h.deg * (f.scalar * 1) = f.scalar * 1 * cut a h.deg
    ring)
  δ_natural_right {g g'} h f := hom_ext (by
    obtain ⟨a⟩ := g; obtain ⟨a'⟩ := g'
    obtain rfl : a = a' := f.deg_eq rfl
    change cut h.deg a * (1 * f.scalar) = 1 * f.scalar * cut h.deg a
    ring)
  oplax_associativity g h l := hom_ext (by
    change cut (g.deg + h.deg) l.deg * (cut g.deg h.deg * 1 * 1) =
      1 * (cut g.deg (h.deg + l.deg) * (1 * cut h.deg l.deg))
    have := cut_assoc g.deg h.deg l.deg
    linarith)
  oplax_left_unitality g := hom_ext (by
    change 1 = 1 * (cut 0 g.deg * (1 * 1))
    simp [cut])
  oplax_right_unitality g := hom_ext (by
    change 1 = 1 * (cut g.deg 0 * (1 * 1))
    simp [cut])

end Degree

end Degree

end CategoryTheory.Monad.HopfMonadSanity
