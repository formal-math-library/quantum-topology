/-
A factorisation of an idempotent as an epimorphism followed by a monomorphism splits it.
-/
import Mathlib.CategoryTheory.EpiMono

/-!
# Images of idempotents

If an idempotent endomorphism `p` of an object `X` is the composite of an epimorphism
`π : X ⟶ U` and a monomorphism `ι : U ⟶ X`, then `ι ≫ π` is the identity of `U`: the image
of an idempotent is a retract, and the factorisation is a splitting of the idempotent.
-/

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

/-- If the composite `π ≫ ι` of an epimorphism and a monomorphism is idempotent, then
`ι ≫ π` is the identity. -/
theorem comp_eq_id_of_epi_of_mono_of_idem {X U : C} (π : X ⟶ U) (ι : U ⟶ X) [Epi π] [Mono ι]
    (h : (π ≫ ι) ≫ π ≫ ι = π ≫ ι) : ι ≫ π = 𝟙 U := by
  have h1 : π ≫ (ι ≫ π) ≫ ι = π ≫ 𝟙 U ≫ ι := by
    rw [Category.id_comp, ← h]
    simp only [Category.assoc]
  exact (cancel_mono ι).1 ((cancel_epi π).1 h1)

end CategoryTheory
