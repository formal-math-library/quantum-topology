/-
The kernel of a model of a presentation is an admissible congruence.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.KernelAssociator
import Canon.Lemmas.Bicategory.FreeSymmetric.KernelBraided
import Canon.Lemmas.Bicategory.FreeSymmetric.KernelMonoidal
import Canon.Lemmas.Bicategory.FreeSymmetric.KernelUnitors

/-!
# The kernel of a model is admissible

For a model `φ` of a presentation in a symmetric monoidal bicategory `N`, the kernel `φ.ker`
relates two parallel paragraphs with the same value. The five layers of laws of an admissible
congruence hold for it, each because `N` satisfies the corresponding law and the value of a
class determines the class; this file collects them into `Model.isAdmissible_ker`.
-/

universe w v u₁ u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

namespace SymmetricMonoidalPresentation

namespace Model

open SymmetricMonoidalComputad

variable {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w, v, u₁}} (φ : P.Model N)

/-- The kernel of a model is an admissible congruence: the classes of paragraphs with the same
value form a symmetric monoidal bicategory under the formal operations. -/
theorem isAdmissible_ker : IsAdmissible φ.ker :=
  have h₁ := φ.laws₁_ker
  have h₂ := φ.laws₂_ker h₁
  have h₃ : Laws₃ h₂ := ⟨φ.laws₃_ker_assoc h₂, φ.laws₃_ker_leftUnitor h₂,
    φ.laws₃_ker_rightUnitor h₂, φ.laws₃_ker_braid h₂, fun a => φ.laws₃_ker_idTriangle a⟩
  have h₄ : Laws₄ h₃ := ⟨φ.laws₄_ker_pentagonator h₃, φ.laws₄_ker_twoUnitors h₃,
    φ.laws₄_ker_hex h₃, φ.laws₄_ker_syllepsis h₃⟩
  ⟨h₁, h₂, h₃, h₄, φ.laws₅_ker_associahedron h₄, φ.laws₅_ker_unitPrism₂ h₄,
    φ.laws₅_ker_unitPrism₃ h₄, φ.laws₅_ker_shuffleOneThree h₄, φ.laws₅_ker_shuffleThreeOne h₄,
    φ.laws₅_ker_shuffleTwoTwo h₄, φ.laws₅_ker_breen h₄, φ.laws₅_ker_compatR h₄,
    φ.laws₅_ker_compatS h₄, φ.laws₅_ker_symmetric h₄⟩

end Model

end SymmetricMonoidalPresentation

end CategoryTheory.Bicategory
