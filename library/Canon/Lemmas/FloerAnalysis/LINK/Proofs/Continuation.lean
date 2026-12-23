/-
The link minus complexes of two good paths of a valid diagram are equivalent up to shifts.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GenericExists
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerAnalysis.LINK.Continuation.Relative
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.GoodPaths
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.MinusSquare
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Continuation

/-!
# Continuation between good paths for any number of pairs

On a valid diagram with numbered pairs of basepoints a good path has finitely many discs of index
one, and two good paths of one choice of data are the ends of a generic regular joining family.  So
the multiples in the squares of their differentials agree, and when the squares vanish their minus
complexes are equivalent up to shifts, for all choices of data.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsGood.scalar_eq`: the multiples in the squares agree.
* `FloerAnalysis.Link.LinkPointed.IsGood.areRelativelyEquivalent`: two good paths.
* `FloerAnalysis.Link.LinkPointed.areEquivalentForGoodPaths_self_of_square`: all data.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

variable {k r : ℕ} {comp : Fin k → Fin r} {P : LinkPointed k} {A : AnalyticData P.D}
  {J₀ J₁ : P.Path}

/-- A relative grading changes by `μ - 2 ∑ n_w` for the basepoints in the order of the diagram. -/
theorem IsRelativeGrading.maslovDifference_eq {M : P.D.Generator → ℤ}
    {L : P.D.Generator → Fin r → ℚ} (h : P.IsRelativeGrading comp M L) (x y : P.D.Generator)
    (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1) (μ : ℤ)
    (nw : Fin P.D.k → ℤ) (hμ : IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ)
    (hn : ∀ i, IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (P.D.w i) φ (nw i)) :
    M x - M y = maslovDifference μ nw := by
  obtain ⟨σ, hσ⟩ :=
    Transport.exists_equiv_of_range_eq P.D.w_injective P.w_injective P.range_w.symm
  rw [h.1 x y φ μ (nw ∘ σ) hμ fun i => (hσ i).symm ▸ hn (σ i), maslovDifference, maslovDifference,
    ← σ.sum_comp nw]
  rfl

private theorem two_lt_three : (2 : ℝ≥0∞) < 3 := by norm_num

private theorem three_ne_top : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num

/-- **Finitely many discs of index one** at a good path of a valid diagram. -/
theorem IsGood.finite_indexOneDiscs (hJ : IsGood P A J₀) (hP : P.IsValid comp)
    (x y : P.D.Generator) :
    Finite (MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ P.D.lower)
      (range ∘ P.D.upper) J₀ x.1 y.1) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨M, L, hM⟩ := hP.gradings
  exact A.finite_indexOneDiscs_of_sum two_lt_three three_ne_top hJ.1 hJ.2 hP.isAdmissible
    hM.maslovDifference_eq x y

/-- The discs of index at most one of a good path of a valid diagram are regular. -/
theorem IsGood.hasRegularLowDiscs [Fact (1 ≤ (3 : ℝ≥0∞))] (hJ : IsGood P A J₀)
    (hP : P.IsValid comp) : MinusContinuation.HasRegularLowDiscs 3 J₀ :=
  ⟨hJ.finite_indexOneDiscs hP, fun x y φ _ _ _ u hu hne =>
    A.isRegularDisc_of_isMinusRegular hJ.1 hJ.2
      (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J₀, hJ.1⟩).1 hu).1 hne⟩

/-- Two paths of one choice of data with regular discs of index at most one are the ends of a
regular joining family. -/
theorem exists_isRegularJoining [Fact (1 ≤ (3 : ℝ≥0∞))] (hP : P.IsValid comp)
    (h₀ : A.IsPath J₀) (h₁ : A.IsPath J₁) (hr₀ : MinusContinuation.HasRegularLowDiscs 3 J₀)
    (hr₁ : MinusContinuation.HasRegularLowDiscs 3 J₁) :
    ∃ (N : ℕ) (e : SymmetricProductSpace P.D.Surface P.D.d → EuclideanSpace ℝ (Fin N))
      (K : ℝ → P.Path), Topology.IsEmbedding e ∧
        MinusContinuation.IsRegularJoining A K J₀ J₁ e := by
  obtain ⟨M, L, hM⟩ := hP.gradings
  obtain ⟨K, hjoin, hK, hreg⟩ :=
    FloerAnalysis.Continuation.exists_genericFamily A two_lt_three three_ne_top h₀ h₁
  obtain ⟨N, e, Tg⟩ := A.exists_isStripTarget
  exact ⟨N, e, K, Tg.isClosedEmbedding.isEmbedding,
    MinusContinuation.isRegularJoining_of_members two_lt_three three_ne_top hP.isAdmissible
      hr₀ hr₁ hM.maslovDifference_eq hjoin hK hreg Tg⟩

/-- Two good paths of one choice of data are the ends of a regular joining family. -/
theorem IsGood.exists_isRegularJoining (h₀ : IsGood P A J₀) (h₁ : IsGood P A J₁)
    (hP : P.IsValid comp) :
    ∃ (N : ℕ) (e : SymmetricProductSpace P.D.Surface P.D.d → EuclideanSpace ℝ (Fin N))
      (K : ℝ → P.Path), Topology.IsEmbedding e ∧
        MinusContinuation.IsRegularJoining A K J₀ J₁ e :=
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  LinkPointed.exists_isRegularJoining hP h₀.1 h₁.1 (h₀.hasRegularLowDiscs hP)
    (h₁.hasRegularLowDiscs hP)

/-- **The multiples in the squares agree** at two good paths of one choice of data. -/
theorem IsGood.scalar_eq (h₀ : IsGood P A J₀) (h₁ : IsGood P A J₁) (hP : P.IsValid comp)
    {u u' : P.D.Generator → MvPolynomial (Fin k) (ZMod 2)}
    (hu : ∀ x, P.differential J₀ (P.differential J₀ (Finsupp.single x 1)) = Finsupp.single x (u x))
    (hu' : ∀ x, P.differential J₁ (P.differential J₁ (Finsupp.single x 1)) =
      Finsupp.single x (u' x))
    (x : P.D.Generator) : u x = u' x := by
  obtain ⟨N, e, K, he, H⟩ := h₀.exists_isRegularJoining h₁ hP
  exact Continuation.scalar_eq_of_joining H he hP.isAdmissible hu hu' x

/-- **Two good paths for one choice of data** give minus complexes equivalent up to shifts, when
the squares of the differentials vanish. -/
theorem IsGood.areRelativelyEquivalent (h₀ : IsGood P A J₀) (h₁ : IsGood P A J₁)
    (hP : P.IsValid comp) (hsq₀ : P.differential J₀ ∘ₗ P.differential J₀ = 0)
    (hsq₁ : P.differential J₁ ∘ₗ P.differential J₁ = 0) :
    AreRelativelyEquivalent comp P J₀ P J₁ := by
  obtain ⟨N, e, K, he, H⟩ := h₀.exists_isRegularJoining h₁ hP
  exact Continuation.areRelativelyEquivalent_of_joining H he hP hsq₀ hsq₁

/-- **Good paths of a valid diagram give one complex up to shifts**, for all data, when the
squares vanish at good paths. -/
theorem areEquivalentForGoodPaths_self_of_square (hP : P.IsValid comp)
    (hsq : ∀ (A : AnalyticData P.D) (J : P.Path), IsGood P A J →
      P.differential J ∘ₗ P.differential J = 0) :
    AreEquivalentForGoodPaths comp IsGood P P :=
  areEquivalentForGoodPaths_self hP fun A J J' h h' =>
    h.areRelativelyEquivalent h' hP (hsq A J h) (hsq A J' h')

end FloerAnalysis.Link.LinkPointed

end
