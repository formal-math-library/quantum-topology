/-
A regular joining family gives the facts about continuation that keep the diagonal of the square.
-/
import Canon.Lemmas.FloerAnalysis.LINK.SquareTransfer
import Canon.Lemmas.FloerAnalysis.MINUS.Continuation.Joining

/-!
# The diagonal of the square along a regular joining family

The solutions of a regular joining family on an admissible diagram are finitely many in index
zero, non-negative, evenly broken in index one, and one of those that avoid the basepoints joins
each generator to itself.  So the diagonals of the squares at the two ends agree, for exponents at
any points off the circles that include the basepoints.

## Main results

* `FloerAnalysis.Link.continuationFacts_of_joining`: the facts.
* `FloerAnalysis.Link.squareScalar_eq_of_joining`: the two diagonals.
-/

open Set Function Topology HeegaardFloer
open FloerAnalysis.MinusContinuation (IsRegularJoining Members DiagramPath DiagramClass)
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {D : PointedDiagram} {A : AnalyticData D} {K : ℝ → DiagramPath D}
  {J₀ J₁ : DiagramPath D} {E : Type*} [MetricSpace E]
  {e : SymmetricProductSpace D.Surface D.d → E} (H : IsRegularJoining A K J₀ J₁ e)
include H

/-- **The facts about continuation** of a regular joining family. -/
theorem continuationFacts_of_joining (he : IsEmbedding e) (hD : D.IsAdmissible) :
    ContinuationFacts D J₀ J₁ (Members K) where
  finite := H.finite_mem
  nonneg x y φ h p hp n hn := by
    obtain ⟨f, hf, hf0⟩ := H.exists_nonneg_domain h
    exact (hf p hp n).1 hn ▸ hf0 p hp
  even x v χ hχ := by
    rw [← H.natCard_broken_pairs he x v χ hχ]
    exact congrArg Nat.cast (Nat.card_congr (Equiv.sumComm _ _))
  self x := by
    have h := natCard_continuation_self A.toNearlySymmetricData hD (J := fun s t => K t s)
      H.joins.isAlmostComplexFamily H.isPath H.eq_clamp (fun G p q φ u hu => H.energy_ne_top G hu) x
    rw [Nat.card_congr (β := Σ φ : {φ : DiagramClass x x //
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0}, Members K x x φ.1)
      { toFun := fun t => ⟨⟨t.1.1.1, t.2, t.1.1.2⟩, t.1.2⟩
        invFun := fun t => ⟨⟨⟨t.1.1, t.1.2.2⟩, t.2⟩, t.1.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }]
    rw [h, Nat.cast_one]
    exact one_ne_zero

/-- **The two diagonals agree** at any exponents that include the basepoints. -/
theorem squareScalar_eq_of_joining (he : IsEmbedding e) (hD : D.IsAdmissible)
    (h₀ : SquareFacts D J₀) (h₁ : SquareFacts D J₁) {l : ℕ} {W : Fin l → D.Surface}
    (hW : ∀ i, W i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hWw : ∀ m, ∃ i, W i = D.w m) (x : D.Generator) :
    squareScalar D J₀ W x = squareScalar D J₁ W x :=
  (continuationFacts_of_joining H he hD).squareScalar_eq h₀ h₁ hW hWw x

end FloerAnalysis.Link
