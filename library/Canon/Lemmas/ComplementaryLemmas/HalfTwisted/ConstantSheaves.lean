import Canon.RepresentationTheory.GeometricLanglands.AffineHecke
import Mathlib.CategoryTheory.Sites.Descent.IsStack

/-!
# Constant sheaves, and the stack with one sheaf

The constant sheaves with values in an abelian tensor category, and the stack condition for
categories in which any two objects have exactly one morphism.
-/

noncomputable section

universe v₁ u₁ v u

open CategoryTheory Limits MonoidalCategory Opposite

namespace ComplementaryLemmas

/-- The constant sheaves with values in `A`, on all spaces. -/
def constantFormalism (S : Type u) [Category.{v} S] (A : Type u₁) [Category.{v₁} A] [Abelian A]
    [MonoidalCategory A] [MonoidalPreadditive A] : AbelianPullbackFormalism.{v₁, u₁} S where
  Mod _ := A
  pull _ := 𝟭 A
  pullId _ := Iso.refl _
  pullComp _ _ := Iso.refl _

/-- Categories in which any two objects have exactly one morphism form a stack. -/
lemma isStack_of_unique {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v₁, u₁}) (s : ∀ X, F.obj X)
    (hom : ∀ {X} (M N : F.obj X), M ⟶ N) (h : ∀ {X} (M N : F.obj X), Subsingleton (M ⟶ N)) :
    F.IsStack J where
  isSheaf M N := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro X R _ x _
    have h' (T) : Subsingleton ((F.presheafHom M N).obj T) := h _ _
    exact ⟨hom _ _, fun _ _ _ => (h' _).elim _ _, fun _ _ => (h' _).elim _ _⟩
  essSurj_of_sieve R _ := ⟨fun D => ⟨s _, ⟨Pseudofunctor.DescentData.isoMk
    (fun _ => ⟨hom _ _, hom _ _, (h _ _).elim _ _, (h _ _).elim _ _⟩)
    (fun _ _ _ _ _ _ _ _ => (h _ _).elim _ _)⟩⟩⟩

end ComplementaryLemmas

end
