/-
The members of a family that an arrow out of it uses.
-/
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SplitActions
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Squares
import Canon.Other.Proofs.HigherCategory.Quasicategory.OverVertex

/-!
# Members used by arrows out of one object

Over pointed finite sets an arrow out of an object has an index, a map of pointed sets.  It uses
only a set of members if it sends the others to the base point, and it is fine if no two members
have the same image off the base point.

## Main definitions

* `FieldTheoryResults.DefectTriple.ArrowLabels.index`: the index of an arrow out of an object.
* `ArrowLabels.UsesOnly`, `ArrowLabels.IsFine`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple.ArrowLabels

variable {D : SSet.{u}} (t : D ⟶ NFin.{u}) {σ : (Δ[0] : SSet.{u}) ⟶ D}

/-- The index of an arrow out of an object, a chain of length one of pointed sets. -/
abbrev chain (c : (Squares.cells (𝟙 D) σ) _⦋0⦌) : ComposableArrows FinPtd.{u} 1 :=
  t.app _ (altSlice.legEdge c (stdSimplex.obj₀Equiv.symm 0))

/-- The index of an arrow out of an object. -/
abbrev index (c : (Squares.cells (𝟙 D) σ) _⦋0⦌) :
    (chain t c).obj 0 ⟶ (chain t c).obj 1 :=
  ComposableArrows.hom (chain t c)

/-- The members outside `S` go to the base point. -/
def UsesOnly (S : Set ℕ) (c : (Squares.cells (𝟙 D) σ) _⦋0⦌) : Prop :=
  ∀ i : Fin ((chain t c).obj 0).card, (i : ℕ) ∉ S → index t c i = none

/-- Two members with one image go to the base point. -/
def IsFine (c : (Squares.cells (𝟙 D) σ) _⦋0⦌) : Prop :=
  ∀ i j : Fin ((chain t c).obj 0).card, index t c i = index t c j → index t c i ≠ none → i = j

variable {t}

/-- Every arrow uses only all members. -/
theorem usesOnly_univ (c : (Squares.cells (𝟙 D) σ) _⦋0⦌) : UsesOnly t Set.univ c :=
  fun _ h => absurd (Set.mem_univ _) h

/-- Fewer members. -/
theorem UsesOnly.mono {c : (Squares.cells (𝟙 D) σ) _⦋0⦌} {S S' : Set ℕ} (h : UsesOnly t S c)
    (hS : S ⊆ S') : UsesOnly t S' c :=
  fun i hi => h i fun hi' => hi (hS hi')

/-- The full part on the fine arrows that use only `S`. -/
abbrev fineUsing (t : D ⟶ NFin.{u}) (σ : (Δ[0] : SSet.{u}) ⟶ D) (S : Set ℕ) :
    (Squares.cells (𝟙 D) σ).Subcomplex :=
  SSet.fullSubcomplex_o (Squares.cells (𝟙 D) σ) fun c => IsFine t c ∧ UsesOnly t S c

end FieldTheoryResults.DefectTriple.ArrowLabels

end
