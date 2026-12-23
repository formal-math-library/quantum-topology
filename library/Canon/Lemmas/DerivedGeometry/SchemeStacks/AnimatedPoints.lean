import Canon.DerivedGeometry.SchemeStack
import Canon.Lemmas.DerivedGeometry.SchemeStacks.OrdinaryPoints

/-!
# The derived stacks of schemes and their points on ordinary algebras

The points of a scheme on ordinary algebras, placed over animated algebras, map to all its points
over animated algebras, universally among maps to derived stacks.

## Main results

* `DerivedGeometry.exists_toSchemeAnimatedPoints`: the natural map.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat

/-- A natural map to the values of a right adjoint has a transpose. -/
theorem CategoryTheory.Adjunction.exists_transpose_symm {C D E : Type*} [Category* C] [Category* D]
    [Category* E] {L : D ⥤ E} {R : E ⥤ D} (adj : L ⊣ R) {P : C ⥤ D} {Q : C ⥤ E}
    (η : P ⟶ Q ⋙ R) :
    ∃ u : P ⋙ L ⟶ Q, ∀ X, u.app X = (adj.homEquiv _ _).symm (η.app X) := by
  refine ⟨{ app X := (adj.homEquiv _ _).symm (η.app X), naturality X Y f := ?_ }, fun _ => rfl⟩
  exact (adj.homEquiv_naturality_left_symm (P.map f) (η.app Y)).symm.trans
    ((congrArg _ (η.naturality f)).trans (adj.homEquiv_naturality_right_symm (η.app X) (Q.map f)))

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- **The points of schemes on ordinary algebras generate their derived stacks**, naturally. -/
theorem exists_toSchemeAnimatedPoints :
    ∃ u : schemeOrdinaryPoints k ⟶ schemeAnimatedPoints k,
      ∀ X, IsUniversalMapTo IsDerivedStack (u.app X) := by
  obtain ⟨η, hη⟩ := Classical.choose_spec (exists_isStackifiedKanExtension_schemePoints k)
  obtain ⟨u, hu⟩ := (Over.mapPullbackAdj
    (animatedAlgebras.ofAlgebraFunctor k)).exists_transpose_symm (Q := schemeAnimatedPoints k) η
  exact ⟨u, fun X => (hu X).symm ▸ (hη X).2⟩

end DerivedGeometry
