/-
The Karoubi envelope of a linear category is linear: scalars act on the underlying morphisms.
Mathlib has the preadditive structure only.
-/
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Linear.Basic

namespace CategoryTheory.Idempotents.Karoubi

variable (R : Type*) [Semiring R] {C : Type*} [Category C] [Preadditive C] [Linear R C]

/-- The Karoubi envelope of an `R`-linear category is `R`-linear, the scalars acting on the
underlying morphisms. It is a definition and not an instance: a category that needs it
declares the instance for itself. -/
@[instance_reducible]
def linear : Linear R (Karoubi C) :=
  letI (P Q : Karoubi C) : SMul R (P ⟶ Q) :=
    ⟨fun r f => ⟨r • f.f, by rw [Linear.smul_comp, Linear.comp_smul, f.comm]⟩⟩
  { homModule := fun P Q =>
      Function.Injective.module R (inclusionHom P Q) (fun _ _ => Hom.ext) fun _ _ => rfl
    smul_comp := fun _ _ _ _ _ _ => Hom.ext (Linear.smul_comp ..)
    comp_smul := fun _ _ _ _ _ _ => Hom.ext (Linear.comp_smul ..) }

/-- The underlying morphism of a scalar multiple is the scalar multiple of the underlying
morphism. -/
theorem smul_f (r : R) {P Q : Karoubi C} (f : P ⟶ Q) :
    letI := linear R (C := C)
    (r • f).f = r • f.f :=
  rfl

end CategoryTheory.Idempotents.Karoubi
