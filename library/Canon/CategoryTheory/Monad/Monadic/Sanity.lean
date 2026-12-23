import Canon.CategoryTheory.Monad.Monadic
import Canon.CategoryTheory.Monad.Monadic.Widening.FurtherChecks
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Monad.Monadicity
import Mathlib.Order.Hom.Basic

/-!
# Tests for monadic adjunctions

The free–forgetful adjunction of a monad and every reflective adjunction are monadic; the notion
agrees with the existence of a monad whose Eilenberg–Moore adjunction is equivalent to the given
one; a monadic right adjoint is faithful and reflects isomorphisms. Two adjunctions between `Bool`
and a point, read as partial orders, give a monadic and a non-monadic case.
-/

namespace CategoryTheory.Adjunction.MonadicSanity

universe v₁ v₂ u₁ u₂

open CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The free–forgetful (Eilenberg–Moore) adjunction of any monad is monadic. -/
theorem monad_adj_isMonadic (T : Monad C) : T.adj.IsMonadic :=
  { }

/-- The adjunction of a reflective subcategory is monadic. -/
theorem reflectorAdjunction_isMonadic (R : D ⥤ C) [Reflective R] :
    (reflectorAdjunction R).IsMonadic :=
  { full := Reflective.comparison_full _ }

/-- An adjunction `L ⊣ R` is monadic exactly when some monad `T` on `C` has an equivalence
`E : D ≌ Alg_T` with `U^T E ≅ R`. -/
theorem isMonadic_iff_exists_equivalence {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    adj.IsMonadic ↔
      ∃ (T : Monad C) (E : D ≌ T.Algebra), Nonempty (E.functor ⋙ T.forget ≅ R) := by
  constructor
  · intro h
    exact ⟨adj.toMonad, (Monad.comparison adj).asEquivalence, ⟨Monad.comparisonForget adj⟩⟩
  · rintro ⟨T, E, ⟨i⟩⟩
    exact Adjunction.isMonadic_of_equivalence_algebra adj T E i

/-- The right adjoint of a monadic adjunction reflects isomorphisms. -/
theorem reflectsIsomorphisms_of_isMonadic {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (h : adj.IsMonadic) : R.ReflectsIsomorphisms := by
  have : (Monad.comparison adj).IsEquivalence := h
  exact reflectsIsomorphisms_of_iso (Monad.comparisonForget adj)

/-- The right adjoint of a monadic adjunction is faithful. -/
theorem faithful_of_isMonadic {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (h : adj.IsMonadic) : R.Faithful := by
  have : (Monad.comparison adj).IsEquivalence := h
  exact Functor.Faithful.of_iso (Monad.comparisonForget adj)

/-- The constant maps `Bool → Unit` and `Unit → Bool`, the latter with value `true`, form a
Galois connection. -/
theorem galoisConnection_const_true :
    GaloisConnection (fun _ : Bool => ()) (fun _ : Unit => true) :=
  fun _ _ => ⟨fun _ => le_top, fun _ => le_rfl⟩

/-- The constant maps `Unit → Bool`, with value `false`, and `Bool → Unit` form a Galois
connection. -/
theorem galoisConnection_const_false :
    GaloisConnection (fun _ : Unit => false) (fun _ : Bool => ()) :=
  fun _ _ => ⟨fun _ => le_rfl, fun _ => bot_le⟩

/-- The inclusion of the top element of `Bool`, with the projection to a point as left adjoint,
is monadic: the algebras of its monad are the fixed point `true` alone. -/
theorem const_true_adjunction_isMonadic
    (gc : GaloisConnection (fun _ : Bool => ()) (fun _ : Unit => true)) :
    gc.adjunction.IsMonadic where
  faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  full := ⟨fun _ => ⟨homOfLE le_rfl, Monad.Algebra.Hom.ext (Subsingleton.elim _ _)⟩⟩
  essSurj := ⟨fun X => ⟨(), ⟨Monad.Algebra.isoMk
    (eqToIso (show true = X.A from (top_le_iff.1 (leOfHom X.a)).symm ▸ rfl))
    (Subsingleton.elim _ _)⟩⟩⟩

/-- The projection of `Bool` to a point has a left adjoint (the bottom element) and is not
monadic: its comparison functor sends `true` and `false` to isomorphic algebras, so it is not
full. -/
theorem const_false_adjunction_not_isMonadic
    (gc : GaloisConnection (fun _ : Unit => false) (fun _ : Bool => ())) :
    ¬ gc.adjunction.IsMonadic := by
  intro h
  have : (Monad.comparison gc.adjunction).IsEquivalence := h
  obtain ⟨g, -⟩ := (Monad.comparison gc.adjunction).map_surjective
    (X := true) (Y := false) ⟨𝟙 (), Subsingleton.elim _ _⟩
  exact absurd (leOfHom g) (by decide)

end CategoryTheory.Adjunction.MonadicSanity
