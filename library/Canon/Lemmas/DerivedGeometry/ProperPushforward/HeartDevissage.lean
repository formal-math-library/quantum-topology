import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Bounded objects from the objects of one degree

A triangulated property that holds of the objects in a single degree of a class stable under
truncation holds of all bounded objects of the class.  This reduces the coherence of a
pushforward to the cohomology of coherent sheaves.

## Main results

* `ProperPushforward.prop_of_bounded`: the dévissage.
-/

noncomputable section

namespace ProperPushforward

open CategoryTheory Limits Pretriangulated Triangulated

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A triangulated property that holds of the objects of `Q` in a single degree holds of its
bounded objects, if `Q` is stable under truncation. -/
theorem prop_of_bounded [IsTriangulated C] (t : TStructure C) (Q P : ObjectProperty C)
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (hLE : ∀ n X, Q X → Q ((t.truncLE n).obj X)) (hGE : ∀ n X, Q X → Q ((t.truncGE n).obj X))
    (hone : ∀ n X, Q X → t.IsLE X n → t.IsGE X n → P X)
    {X : C} (hX : Q X) {a b : ℤ} (hb : t.IsLE X b) (ha : t.IsGE X a) : P X := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b < a + n := ⟨(b - a).toNat + 1, by omega⟩
  induction n generalizing X a b with
  | zero =>
    exact P.prop_of_isZero (t.isZero X b a (by omega))
  | succ n ih =>
    have := hb; have := ha
    have h₁ : t.IsGE ((t.truncLE a).obj X) a := by
      refine t.isGE₂ _ (inv_rot_of_distTriang _ (t.triangleLEGE_distinguished a (a + 1) rfl X)) a
        ?_ ha
      have := t.isGE_shift ((t.truncGE (a + 1)).obj X) (a + 1) (-1) (a + 2) (by omega)
      exact t.isGE_of_ge (((t.truncGE (a + 1)).obj X)⟦(-1 : ℤ)⟧) a (a + 2) (by omega)
    have h₃ : t.IsLE ((t.truncGE (a + 1)).obj X) b := inferInstance
    refine P.ext_of_isTriangulatedClosed₂ _ (t.triangleLEGE_distinguished a (a + 1) rfl X)
      (hone a _ (hLE a X hX) (inferInstanceAs (t.IsLE ((t.truncLE a).obj X) a)) h₁)
      (ih (hGE (a + 1) X hX) (a := a + 1) (b := b) h₃
        (inferInstanceAs (t.IsGE ((t.truncGE (a + 1)).obj X) (a + 1))) (by omega))

end ProperPushforward
