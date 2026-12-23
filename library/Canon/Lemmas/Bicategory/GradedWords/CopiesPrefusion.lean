import Canon.CategoryTheory.Bicategory.Semistrict.Prefusion
import Canon.Lemmas.Bicategory.GradedWords.CopiesPresemisimple
import Canon.Lemmas.Bicategory.GradedWords.CopiesSemistrict

/-!
# The copies of the 2-category of words form a prefusion 2-category

Let `φ : Q →* R` be a homomorphism from a finite group `Q`, and let the group of degrees be
finite.  The 2-category of copies of the 2-category of words along `φ`, with the semistrict
monoidal structure of a bicharacter, is a prefusion 2-category: its categories of 1-morphisms
are finite semisimple, every 1-morphism has both adjoints, given by the dual word, every object
is simple and has the object of its inverse as a right and as a left dual.

For `φ` the identity and the trivial group of degrees this is the prefusion 2-category of
2-vector spaces graded by the group `Q`, without its direct sums of objects: it has one simple
object for each element of `Q`, and no two of them are joined by a non-zero 1-morphism.

## Main results

* `GradedWords.Copies.isRightDual_inv`: the object of the inverse is a right dual.
* `GradedWords.Copies.isPrefusion`: the copies form a prefusion 2-category.
-/

universe u v w w'

open CategoryTheory Bicategory Limits MonoidalCategory

namespace GradedWords

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

namespace Copies

section Prefusion

variable {Q : Type w} [Group Q] {R : Type w'} [MulOneClass R] (φ : Q →* R) (b : Bichar G k)

/-- In the copies of the 2-category of words along a homomorphism of a group, the object of
the inverse of an element is a right dual of the object of the element: the counit and the unit
are empty words. -/
theorem isRightDual_inv (A : Copies G k φ) : (semistrict φ b).IsRightDual A ⟨A.as⁻¹⟩ := by
  refine ⟨ofEq (congrArg φ (mul_inv_cancel A.as)) Word.nil,
    ofEq (congrArg φ (inv_mul_cancel A.as).symm) Word.nil, ⟨eqToIso (Hom₁.ext ?_)⟩,
    ⟨eqToIso (Hom₁.ext ?_)⟩⟩
  · simp only [comp_obj, eqToHom_obj]
    rfl
  · simp only [comp_obj, eqToHom_obj]
    rfl

/-- The copies of the 2-category of words over a finite group of degrees along a homomorphism
of a finite group, with the semistrict monoidal structure of a bicharacter, form a prefusion
2-category. -/
theorem isPrefusion [Finite G] [Finite Q] : (semistrict φ b).IsPrefusion k where
  locallyLinear := locallyLinear G k φ
  isPresemisimple := isPresemisimple G k φ
  isFiniteSemisimpleCategory := isFiniteSemisimpleCategory
  finite_simple := finite_simple G k φ
  tensorLeft_map_add := fun _ _ _ _ _ _ _ => rfl
  tensorLeft_map_smul := fun _ _ _ _ _ _ _ => rfl
  tensorRight_map_add := fun _ _ _ _ _ _ _ => rfl
  tensorRight_map_smul := fun _ _ _ _ _ _ _ => rfl
  exists_isRightDual := fun A => ⟨⟨A.as⁻¹⟩, isRightDual_inv φ b A⟩
  exists_isLeftDual := fun A => ⟨⟨A.as⁻¹⟩, by
    have h := isRightDual_inv φ b (⟨A.as⁻¹⟩ : Copies G k φ)
    rwa [inv_inv] at h⟩
  isSimple_tensorUnit := isSimple _

end Prefusion

end Copies

end GradedWords
