/-
Generic paths at the vertices: regular discs in both readings.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.ISO.DualPath
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex
import Canon.Lemmas.FloerAnalysis.TR.Proofs.GenericRegularity
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericDiscs

/-!
# Good paths at the vertices

The disc that breaks off at an incoming vertex of a triangle is read reflected, as a disc of the
reversed path for the tori in the other order.  For a generic path both the path and its reversal
have regular discs, the path has positive discs and finitely many are counted.

## Main definitions

* `FloerAnalysis.MultiAnalyticData.IsRegularPath`: regular discs in both readings.
* `FloerAnalysis.MultiAnalyticData.IsGoodPath`: these properties of a path of one pair.

## Main results

* `FloerAnalysis.MultiAnalyticData.holdsForGenericPath_isRegularPath`: regular paths are generic.
* `FloerAnalysis.MultiAnalyticData.holdsForGenericPath_isGoodPath`: they hold for a generic path.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis

open Duality

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

namespace MultiAnalyticData

/-- All non-constant discs of the path `P` of the pair `(i, j)` are regular. -/
def HasRegularDiscs (p : ℝ≥0∞) [Fact (1 ≤ p)] (i j : Fin N) (hij : i ≠ j)
    (P : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) : Prop :=
  ∀ hP : (Δ.pairData i j hij).IsPath P, ∀ x y u,
    TR.IsDisc (Δ.pairData i j hij) ⟨P, hP⟩ x y u → (∃ z z', u z ≠ u z') →
      TR.IsRegularDisc p P (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 y.1 u

/-- A path between the families `i` and `j` whose discs are regular in both readings. -/
structure IsRegularPath (p : ℝ≥0∞) [Fact (1 ≤ p)] (i j : Fin N) (hij : i ≠ j)
    (P : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) : Prop where
  /-- It is a path of nearly symmetric structures. -/
  path : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P
  /-- Its discs are regular. -/
  regular : Δ.HasRegularDiscs p i j hij P
  /-- The discs of the reversed path are regular. -/
  regular_reverse : Δ.HasRegularDiscs p j i hij.symm (reversePath 𝓘(ℝ, Fin D.d → ℂ) P)

/-- A path that is good at a vertex between the families `i` and `j`. -/
structure IsGoodPath (p : ℝ≥0∞) [Fact (1 ≤ p)] (i j : Fin N) (hij : i ≠ j)
    (P : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) : Prop
    extends Δ.IsRegularPath p i j hij P where
  /-- Its non-constant discs have index at least one. -/
  positive : D.HasPositiveDiscs i j P
  /-- Finitely many of its discs are counted. -/
  finite : ∀ x y : D.Generator i j, Finite (D.DiscPoints P x y)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Generic paths of a pair have regular discs. -/
theorem holdsForGenericPath_hasRegularDiscs (hp : 2 < p) (hp' : p ≠ ⊤) {i j : Fin N}
    (hij : i ≠ j) : (Δ.pairData i j hij).HoldsForGenericPath (Δ.HasRegularDiscs p i j hij) :=
  TR.holdsForGenericPath_regularDiscs (Δ.pairData i j hij) hp hp'
    (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs _)) fun _ hJ _ x y u hu hne =>
      hJ x y u hu hne

/-- Paths with regular discs in both readings are generic, whatever the pair. -/
theorem holdsForGenericPath_isRegularPath (hp : 2 < p) (hp' : p ≠ ⊤) {i j : Fin N} (hij : i ≠ j) :
    (Δ.pairData i j hij).HoldsForGenericPath (Δ.IsRegularPath p i j hij) := by
  have hboth := (Δ.pairData i j hij).holdsForGenericPath_forall (ι := Fin 2)
    (P := ![Δ.HasRegularDiscs p i j hij,
      fun P => Δ.HasRegularDiscs p j i hij.symm (reversePath 𝓘(ℝ, Fin D.d → ℂ) P)]) fun k => by
    fin_cases k
    · exact Δ.holdsForGenericPath_hasRegularDiscs hp hp' hij
    · exact Duality.holdsForGenericPath_reverse
        (Δ.holdsForGenericPath_hasRegularDiscs hp hp' hij.symm)
  obtain ⟨G, hGδ, hGd, hG⟩ := hboth
  exact ⟨G, hGδ, hGd, fun P hP => ⟨P.2.1, hG P hP 0, hG P hP 1⟩⟩

/-- **Good paths of an admissible pair are generic.** -/
theorem holdsForGenericPath_isGoodPath (hp : 2 < p) (hp' : p ≠ ⊤) {i j : Fin N} (hij : i ≠ j)
    (hadm : (D.pair i j hij).IsAdmissible) :
    (Δ.pairData i j hij).HoldsForGenericPath (Δ.IsGoodPath p i j hij) := by
  have hboth := (Δ.pairData i j hij).holdsForGenericPath_forall (ι := Fin 2)
    (P := ![fun P => IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P ∧
        D.HasPositiveDiscs i j P ∧ ∀ x y : D.Generator i j, Finite (D.DiscPoints P x y),
      Δ.IsRegularPath p i j hij]) fun k => by
    fin_cases k
    · exact Δ.holdsForGenericPath_pair hij hadm
    · exact Δ.holdsForGenericPath_isRegularPath hp hp' hij
  obtain ⟨G, hGδ, hGd, hG⟩ := hboth
  exact ⟨G, hGδ, hGd, fun P hP => ⟨hG P hP 1, (hG P hP 0).2.1, (hG P hP 0).2.2⟩⟩

end MultiAnalyticData

end FloerAnalysis
