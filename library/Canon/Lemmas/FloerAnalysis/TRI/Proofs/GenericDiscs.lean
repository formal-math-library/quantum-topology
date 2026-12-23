/-
The holomorphic discs of the pairs of a multi-diagram for generic paths.
-/
import Canon.FloerAnalysis.Transversality.Proofs
import Canon.Lemmas.FloerAnalysis.HAT.FiniteClasses
import Canon.Lemmas.FloerAnalysis.HAT.Proofs.DiagramBounded
import Canon.Lemmas.FloerAnalysis.ISO.PairDomains
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedPoints
import Canon.Lemmas.FloerAnalysis.TRI.TriangleModuliFinite

/-!
# Discs at the vertices

The paths at the vertices of the triangles of a multi-diagram are generic for their pairs: their
non-constant discs have index at least one, and in an admissible pair there are finitely many
discs of index one up to translation (Ozsváth and Szabó, Theorems 3.18 and 4.1).

## Main results

* `FloerAnalysis.MultiDiagram.hasPositiveDiscs_of_transversality`: positivity of the indices.
* `FloerAnalysis.MultiAnalyticData.holdsForGenericPath_pair`: generic paths of one pair.
* `FloerAnalysis.MultiAnalyticData.holdsForGenericPaths_discs`: generic paths of all the pairs.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

variable {N : ℕ} {D : MultiDiagram N}

/-- A path at which the non-constant discs of index at most zero are absent has positive discs. -/
theorem MultiDiagram.hasPositiveDiscs_of_transversality {i j : Fin N}
    {P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (h : ∀ (p q : D.Generator i j) (φ : D.DiscClass p q), ∃ μ : ℤ,
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ μ ∧ (μ ≤ 0 →
        {u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) P (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) p.1 q.1 φ |
            ∃ z z' : closedBall (0 : ℂ) 1, u z ≠ u z'} = ∅)) :
    D.HasPositiveDiscs i j P := fun p q φ w hw hne _ => by
  obtain ⟨μ, hμ, hem⟩ := h p q φ
  refine ⟨μ, not_lt.1 fun hlt => ?_, hμ⟩
  exact (hem (by omega)).subset (show w ∈ _ from ⟨hw, hne⟩)

namespace MultiAnalyticData

variable (Δ : MultiAnalyticData D)

/-- **Generic paths of a pair**: their non-constant discs have index at least one, and finitely
many are counted by the hat differential. -/
theorem holdsForGenericPath_pair {i j : Fin N} (hij : i ≠ j)
    (hadm : (D.pair i j hij).IsAdmissible) :
    (Δ.pairData i j hij).HoldsForGenericPath fun P =>
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P ∧
        D.HasPositiveDiscs i j P ∧
        ∀ p q : D.Generator i j, Finite (D.DiscPoints P p q) := by
  obtain ⟨G, hG, hGd, hT⟩ := transversality_for_discs_proved (D.pair i j hij) (Δ.pairData i j hij)
  refine ⟨G, hG, hGd, fun P hP => ⟨P.2.1, ?_, fun p q => ?_⟩⟩
  · exact MultiDiagram.hasPositiveDiscs_of_transversality fun p q φ => by
      obtain ⟨μ, hμ, hem, -⟩ := hT P hP p q φ
      exact ⟨μ, (hμ μ).2 rfl, hem⟩
  · have hmod : ∀ φ : D.DiscClass p q, IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w φ →
        IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1 →
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) P.1 (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) p.1 q.1 φ).Finite := fun φ hfree hμ =>
      (Δ.pairData i j hij).finite_unparametrizedModuli_of_transversality P.2.1
        (fun x y ψ _ => hT P hP x y ψ) hfree hμ
    have hcls := finite_classes_with_disc (Δ.pairData i j hij).toNearlySymmetricData P.2.1
      hadm (x := p.1) (y := q.1) 1
      (fun M => finite_bounded_classes (Δ.pairData i j hij) P.2.1 p q 1 M)
    let T := {φ : D.DiscClass p q | IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w φ ∧
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1 ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) P.1 (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) p.1 q.1 φ).Nonempty}
    have : Finite T := hcls.to_subtype
    have : ∀ φ : T, Finite ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) P.1
        (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) p.1 q.1 φ.1) :=
      fun φ => (hmod φ.1 φ.2.1 φ.2.2.1).to_subtype
    refine Finite.of_injective (β := Σ φ : T, ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) P.1
        (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) p.1 q.1 φ.1))
      (fun r => ⟨⟨r.1.1, r.1.2.1, r.1.2.2, r.2.1, r.2.2⟩, r.2⟩) ?_
    rintro ⟨⟨φ, hφ⟩, u⟩ ⟨⟨φ', hφ'⟩, u'⟩ h
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl : φ = φ' := congrArg Subtype.val h₁
    exact congrArg _ (eq_of_heq h₂)

/-- **Generic paths of all pairs.** -/
theorem holdsForGenericPaths_discs (hadm : D.IsAdmissible) :
    Δ.HoldsForGenericPaths fun J => ∀ i j, i < j →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J i j) ∧
        D.HasPositiveDiscs i j (J i j) ∧
        ∀ p q : D.Generator i j, Finite (D.DiscPoints (J i j) p q) :=
  ⟨fun i j P => IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P ∧
      D.HasPositiveDiscs i j P ∧ ∀ p q : D.Generator i j, Finite (D.DiscPoints P p q),
    ⟨fun _ _ h => Δ.holdsForGenericPath_pair h.ne (hadm.pair h.ne), fun _ h => h⟩⟩

end MultiAnalyticData

end FloerAnalysis
