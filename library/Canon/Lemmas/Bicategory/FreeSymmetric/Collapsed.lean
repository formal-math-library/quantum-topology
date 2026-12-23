/-
A presentation whose relations identify all parallel paragraphs has a free symmetric monoidal
bicategory with at most one 2-morphism between two parallel 1-morphisms.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Free
import Canon.Lemmas.Bicategory.FreeSymmetric.KernelAdmissible
import Canon.Lemmas.Bicategory.FreeSymmetric.FreeModel

/-!
# Presentations that identify all parallel paragraphs

If the relations of a presentation `P` relate every two parallel paragraphs and `P` has a model,
then the classes of paragraphs under the kernel of this model form a free symmetric monoidal
bicategory on `P`, in which two parallel 2-morphisms are always equal.
-/

universe u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

namespace SymmetricMonoidalPresentation

open SymmetricMonoidalComputad

/-- A presentation with a model whose relations relate every two parallel paragraphs has a free
symmetric monoidal bicategory in which any two parallel 2-morphisms are equal. -/
theorem exists_isFree_of_rel_total (P : SymmetricMonoidalPresentation.{u})
    (hP : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
      (p q : Paragraph P.gen₂ f g), P.rel p q)
    {N : SymMonBicat.{u, u, u}} (φ : P.Model N) :
    ∃ F : SymMonBicat.{u, u, u}, P.IsFree F ∧
      ∀ {a b : F.carrier} {f g : a ⟶ b} (η θ : f ⟶ g), η = θ := by
  refine ⟨quotient φ.ker φ.isAdmissible_ker,
    P.isFree_quotient φ.isAdmissible_ker (fun _ _ _ _ _ _ h => φ.ker_of_rel h)
      fun p q _ _ ψ => ψ.rel_eq p q (hP p q), ?_⟩
  intro a b f g η θ
  induction η using Quot.ind
  induction θ using Quot.ind
  exact Quot.sound (φ.rel_eq _ _ (hP _ _))

end SymmetricMonoidalPresentation

end CategoryTheory.Bicategory
