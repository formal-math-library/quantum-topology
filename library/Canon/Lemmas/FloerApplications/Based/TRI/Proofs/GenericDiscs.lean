/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.CompactnessIndexOne.Proofs
import Canon.Lemmas.FloerApplications.Based.HAT.FiniteClasses
import Canon.Lemmas.FloerApplications.Based.HAT.Proofs.DiagramBounded
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleModuliFinite
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericDiscs

/-!
# Discs at the vertices, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericDiscs`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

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
  obtain ⟨G, hG, hGd, hT⟩ := transversality_for_discs (D.pair i j hij) (Δ.pairData i j hij)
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

end MultiAnalyticData

end FarFloer.Based
