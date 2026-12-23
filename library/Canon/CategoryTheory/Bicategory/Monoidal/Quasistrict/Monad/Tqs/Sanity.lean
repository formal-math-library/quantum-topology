import Canon.CategoryTheory.Bicategory.Monoidal.Quasistrict.Monad.Tqs
import Canon.Lemmas.RefinedNotions.MonadsWithEqualAlgebras

universe w v u

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.QuasistrictMonadSanity

section Monad

variable (T : QuasistrictMonad)

/-- Every `T_qs`-algebra is, on underlying 2-globular sets, a quasistrict (not merely symmetric
monoidal) strict 2-category.
Catalogue: qt-con-the-monad-for-quasistrict-symmetric-monoidal-2-categories-an. -/
theorem exists_isQuasistrict (A : T.monad.Algebra) :
    ∃ (X : SymmetricMonoidalBicat.{0, 0, 0}) (s : Bicategory.Strict X.carrier),
      (letI := s; IsQuasistrict X.str) ∧ Nonempty (A.A ≅ toGlobularSet X.carrier) := by
  obtain ⟨X, ⟨i⟩⟩ := T.essSurj A
  exact ⟨X.toSymmetricMonoidalBicat, X.strict, X.isQuasistrict,
    ⟨T.monad.forget.mapIso i ≪≫ eqToIso (T.algebra_A X)⟩⟩

/-- The `0`-cells of the `T_qs`-algebra of `X` are the objects of `X`.
Catalogue: qt-con-the-monad-for-quasistrict-symmetric-monoidal-2-categories-an. -/
theorem algebra_obj_zero (X : QuasistrictSymmetricMonoidalBicat) :
    (T.algebra X).A.obj (op ⟨0, by omega⟩) = X.carrier := by
  rw [T.algebra_A]
  rfl

/-- Every map of `T_qs`-algebras `T(X) ⟶ T(Y)` is, on underlying globular sets, the cell map of a
strict symmetric monoidal homomorphism `X → Y`.
Catalogue: qt-con-the-monad-for-quasistrict-symmetric-monoidal-2-categories-an. -/
theorem exists_isStrict_of_algebraHom {X Y : QuasistrictSymmetricMonoidalBicat}
    (g : T.algebra X ⟶ T.algebra Y) :
    ∃ H : SymmetricMonoidalHomomorphismData X.str Y.str, H.IsStrict ∧
      toGlobularSetMap H.toPseudofunctor =
        eqToHom (T.algebra_A X).symm ≫ g.f ≫ eqToHom (T.algebra_A Y) :=
  (T.exists_hom_iff X Y _).1 ⟨g, by simp⟩

/-- The cell map of every strict symmetric monoidal homomorphism `X → Y` is a map of `T_qs`-algebras
`T(X) ⟶ T(Y)`: an algebra has no structure beyond that of `X`.
Catalogue: qt-con-the-monad-for-quasistrict-symmetric-monoidal-2-categories-an. -/
theorem exists_algebraHom_of_isStrict {X Y : QuasistrictSymmetricMonoidalBicat}
    (H : SymmetricMonoidalHomomorphismData X.str Y.str) (hH : H.IsStrict) :
    ∃ g : T.algebra X ⟶ T.algebra Y, g.f =
      eqToHom (T.algebra_A X) ≫ toGlobularSetMap H.toPseudofunctor ≫
        eqToHom (T.algebra_A Y).symm :=
  (T.exists_hom_iff X Y _).2 ⟨H, hH, rfl⟩

/-- `T_qs` is determined up to isomorphism of monads.
Catalogue: qt-con-the-monad-for-quasistrict-symmetric-monoidal-2-categories-an. -/
theorem nonempty_monad_iso (T' : QuasistrictMonad) : Nonempty (T.monad ≅ T'.monad) := by
  refine RefinedNotions.nonempty_monad_iso T.algebra T'.algebra
    (fun X => eqToIso ((T.algebra_A X).trans (T'.algebra_A X).symm)) T.essSurj T'.essSurj
    fun X Y f => ?_
  have h := T.exists_hom_iff X Y (eqToHom (T.algebra_A X).symm ≫ f ≫ eqToHom (T.algebra_A Y))
  have h' := T'.exists_hom_iff X Y (eqToHom (T.algebra_A X).symm ≫ f ≫ eqToHom (T.algebra_A Y))
  simpa using h.trans h'.symm

end Monad

end CategoryTheory.Bicategory.QuasistrictMonadSanity

