/-
The comparison maps of a topological quantum field theory in the other direction, and the theory
of a symmetric monoidal functor.
-/
import Canon.Bordism.TQFT

/-!
# The theory of a symmetric monoidal functor

A theory `Z : BordismB.TQFT m D` holds a lax symmetric monoidal functor whose comparison maps `ε`
and `μ` are isomorphisms, and `BordismB.TQFT.toFunctorBraided` makes its functor symmetric
monoidal, with the inverses of `ε` and `μ` as the comparison maps `η` and `δ` in the other
direction.  For the theory `BordismB.TQFT.ofBraided F h` of a symmetric monoidal functor, these
are the maps `η` and `δ` of `F`, and the symmetric monoidal structure is `h` again.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u

namespace BordismB.TQFT

variable {m : ℕ} {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]

/-- The comparison `Z ∅ ⟶ 𝟙` of a theory is the inverse of its unit comparison. -/
theorem η_eq_inv (Z : TQFT m D) : η Z.toFunctor = inv (ε Z.toFunctor) :=
  rfl

/-- The comparison `Z (E ⊔ F) ⟶ Z E ⊗ Z F` of a theory is the inverse of its tensor
comparison. -/
theorem δ_eq_inv (Z : TQFT m D) (E F : ClosedOrientedManifold m) :
    δ Z.toFunctor E F = inv (μ Z.toFunctor E F) :=
  rfl

section OfBraided

variable (F : ClosedOrientedManifold m ⥤ D) (h : F.Braided)

/-- The unit comparison of the theory of a symmetric monoidal functor is that of the functor. -/
theorem ε_ofBraided :
    @ε _ _ _ _ _ _ (ofBraided F h).toFunctor
      (ofBraided F h).toFunctorBraided.toLaxMonoidal = @ε _ _ _ _ _ _ F h.toLaxMonoidal :=
  rfl

/-- The tensor comparisons of the theory of a symmetric monoidal functor are those of the
functor. -/
theorem μ_ofBraided (X Y : ClosedOrientedManifold m) :
    @μ _ _ _ _ _ _ (ofBraided F h).toFunctor
      (ofBraided F h).toFunctorBraided.toLaxMonoidal X Y = @μ _ _ _ _ _ _ F h.toLaxMonoidal X Y :=
  rfl

/-- The comparison `F ∅ ⟶ 𝟙` of the theory of a symmetric monoidal functor is that of the
functor. -/
theorem η_ofBraided :
    @η _ _ _ _ _ _ (ofBraided F h).toFunctor
      (ofBraided F h).toFunctorBraided.toOplaxMonoidal = @η _ _ _ _ _ _ F h.toOplaxMonoidal :=
  IsIso.inv_eq_of_hom_inv_id (Functor.Monoidal.ε_η F)

/-- The comparisons `F (X ⊔ Y) ⟶ F X ⊗ F Y` of the theory of a symmetric monoidal functor are
those of the functor. -/
theorem δ_ofBraided (X Y : ClosedOrientedManifold m) :
    @δ _ _ _ _ _ _ (ofBraided F h).toFunctor
      (ofBraided F h).toFunctorBraided.toOplaxMonoidal X Y =
        @δ _ _ _ _ _ _ F h.toOplaxMonoidal X Y :=
  IsIso.inv_eq_of_hom_inv_id (Functor.Monoidal.μ_δ F X Y)

/-- The symmetric monoidal structure of the functor of the theory of a symmetric monoidal
functor `F` is the structure of `F`. -/
theorem toFunctorBraided_ofBraided : (ofBraided F h).toFunctorBraided = h := by
  ext
  · rfl
  · rfl
  · exact η_ofBraided F h
  · exact δ_ofBraided F h _ _

end OfBraided

end BordismB.TQFT
