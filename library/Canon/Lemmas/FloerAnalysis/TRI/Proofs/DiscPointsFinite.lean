/-
The counted holomorphic discs of a pair of a multi-diagram are finitely many.
-/
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FloerAnalysis.HAT.Proofs.DiagramBounded
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedPoints

/-!
# Finitely many counted discs

When the non-negative `w`-free classes of a pair have bounded multiplicities at the marked points
and each class of index one has finitely many discs up to translation, the discs that the hat
differential of the pair counts are finitely many.

## Main results

* `FloerAnalysis.MultiAnalyticData.finite_discPoints`: the finiteness.
-/

noncomputable section

open Set HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)

include Δ in
/-- **The counted discs are finitely many.** -/
theorem finite_discPoints {i j : Fin n} (hij : i ≠ j)
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J)
    (x y : D.Generator i j)
    (hbound : ∃ b : ℕ, ∀ φ : D.DiscClass x y,
      IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w φ →
      (∀ z ∈ Δ.marked, ∀ m,
        IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) z φ m → 0 ≤ m) →
      ∀ z ∈ Δ.marked, ∀ m,
        IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) z φ m → m ≤ (b : ℤ))
    (hfin : ∀ φ : D.DiscClass x y, IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w φ →
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1 →
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) x.1 y.1 φ).Finite) :
    Finite (D.DiscPoints J x y) := by
  obtain ⟨b, hb⟩ := hbound
  obtain ⟨hV, -, hBV, -⟩ := Δ.data_conditions
  have hcls := finite_bounded_classes (Δ.pairData i j hij) hJ x y 1 b
  have hcl : ∀ a k, IsClosed ((range ∘ D.curve a) k) := fun a k =>
    (isCompact_range ((D.isCurveFamily_curve a).continuous k)).isClosed
  have hpos : ∀ φ : D.DiscClass x y, (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 y.1 φ).Nonempty →
      ∀ z ∈ Δ.marked, ∀ m,
        IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) z φ m → 0 ≤ m := by
    rintro φ ⟨O, u, hu, rfl⟩ z hz m hm
    refine hasClassMultiplicity_nonneg (hcl i) (hcl j) (Δ.pairData i j hij).meetsEveryRegion hV
      hBV hJ.2.1 hu ?_ hm
    simp only [mem_iUnion, mem_union, not_exists, not_or]
    exact fun k => ⟨D.notMem_circle (Δ.marked_finite_and_off.2 z hz) i k,
      D.notMem_circle (Δ.marked_finite_and_off.2 z hz) j k⟩
  have hsub : {φ : D.DiscClass x y | IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w φ ∧
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1 ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) x.1 y.1 φ).Nonempty}.Finite :=
    hcls.subset fun φ h => ⟨h.1, h.2.1, h.2.2, hb φ h.1 (hpos φ h.2.2)⟩
  have := hsub.to_subtype
  have (φ : ↥{φ : D.DiscClass x y | IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w φ ∧
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1 ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) x.1 y.1 φ).Nonempty}) :=
    (hfin φ.1 φ.2.1 φ.2.2.1).to_subtype
  refine Finite.of_injective (β := Σ φ : ↥{φ : D.DiscClass x y |
      IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w φ ∧
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1 ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) x.1 y.1 φ).Nonempty},
      ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) x.1 y.1 φ.1))
    (fun t => ⟨⟨t.1.1, t.1.2.1, t.1.2.2, _, t.2.2⟩, t.2⟩) ?_
  rintro ⟨⟨φ, hφ⟩, u⟩ ⟨⟨φ', hφ'⟩, u'⟩ h
  cases h
  rfl

end FloerAnalysis.MultiAnalyticData
