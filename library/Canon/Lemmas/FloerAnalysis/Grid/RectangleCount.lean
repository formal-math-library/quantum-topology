/-
The hat differential of the diagram of a grid diagram counts empty rectangles without an O.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.Grid.RectangleDiskCount
import Canon.Lemmas.GridConcordance.Mirror.TildeComplex

/-!
# The hat differential of a grid is the tilde differential

On the torus of a grid diagram a class of discs of index one that avoids the `O`s and carries a
disc has as domain the chain of an empty rectangle without an `O`, and every such rectangle is
the domain of classes that carry, together, an odd number of discs up to translation.  So the hat
differential is the differential of the complex with all variables set to zero (Manolescu,
Ozsváth and Sarkar, proof of Theorem 1.1).  The index formula and the counts in nice diagrams
are hypotheses here.

## Main results

* `FloerAnalysis.Grid.hatDifferential_single_apply`: the differential.
-/

noncomputable section

namespace FloerAnalysis.Grid

open Set HeegaardFloer
open _root_.Grid (EmptyRectB State)
open scoped Manifold ContDiff

variable {n : ℕ}

/-- **The hat differential of a grid diagram is its tilde differential**, for a path for which the
index formula and the counts in nice diagrams hold. -/
theorem hatDifferential_single_apply (G : _root_.Grid.Diagram n) (hn : n ≠ 0)
    {J : ℝ → ∀ p : SymmetricProductSpace AngleTorus n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) p}
    (hindex : ∀ (x y : ↥(torus (range ∘ horizontal n) ∩ torus (range ∘ vertical n)))
      (φ : WhitneyClass (torus (range ∘ horizontal n)) (torus (range ∘ vertical n)) x.1 y.1),
      (∃! μ : ℤ, IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ μ) ∧
        (∃ f : AngleTorus → ℤ, IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f) ∧
        ∀ (μ : ℤ) (f : AngleTorus → ℤ),
          IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ μ →
          IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f →
            (μ : ℚ) = eulerMeasure (range ∘ horizontal n) (range ∘ vertical n) f +
              pointMeasure (range ∘ horizontal n) (range ∘ vertical n) f x.1 +
              pointMeasure (range ∘ horizontal n) (range ∘ vertical n) f y.1)
    (hcount : ∀ (x y : ↥(torus (range ∘ horizontal n) ∩ torus (range ∘ vertical n)))
      (φ : WhitneyClass (torus (range ∘ horizontal n)) (torus (range ∘ vertical n)) x.1 y.1),
      IsWFree (range ∘ horizontal n) (range ∘ vertical n) (whitePoint G) φ →
      IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ 1 →
        (∀ f, IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f →
            (IsPolygonDomain (range ∘ horizontal n) (range ∘ vertical n) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ horizontal n) (range ∘ vertical n) 2 x.1 y.1 f) →
          (¬ ((torusDiagram G hn).genus = 2 ∧ (torusDiagram G hn).k = 1) →
            Odd (unparametrizedModuli 𝓘(ℝ, Fin n → ℂ) J (torus (range ∘ horizontal n))
              (torus (range ∘ vertical n)) x.1 y.1 φ).ncard) ∧
          Odd (⋃ (ψ : WhitneyClass (torus (range ∘ horizontal n)) (torus (range ∘ vertical n))
              x.1 y.1) (_ : IsDomain (range ∘ horizontal n) (range ∘ vertical n) ψ f),
            unparametrizedModuli 𝓘(ℝ, Fin n → ℂ) J (torus (range ∘ horizontal n))
              (torus (range ∘ vertical n)) x.1 y.1 ψ).ncard) ∧
        ((¬ ∃ f, IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f ∧
            (IsPolygonDomain (range ∘ horizontal n) (range ∘ vertical n) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ horizontal n) (range ∘ vertical n) 2 x.1 y.1 f)) →
          moduliSpace 𝓘(ℝ, Fin n → ℂ) J (torus (range ∘ horizontal n))
            (torus (range ∘ vertical n)) x.1 y.1 φ = ∅))
    (x y : State n) :
    (torusDiagram G hn).hatDifferential J (Finsupp.single (gridGenerators n x) 1)
        (gridGenerators n y) =
      GridConcordance.tildeDifferential G (Finsupp.single x 1) y := by
  classical
  have hn2 : 2 ≤ n := by
    by_contra h
    obtain rfl : n = 1 := by omega
    exact G.O_ne_X 0 (Subsingleton.elim _ _)
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ horizontal n) ∩
      torus.model SymmetricProductSpace.mk (range ∘ vertical n)) :=
    Finite.of_equiv _ (gridGenerators n)
  refine (HatDifferential.single_apply (gridGenerators n x) (gridGenerators n y)).trans ?_
  rw [GridConcordance.tildeDifferential_single_apply]
  refine (diskCount_eq_card hn2
    (fun x y φ => ⟨(hindex (gridGenerators n x) (gridGenerators n y) φ).1,
      (hindex (gridGenerators n x) (gridGenerators n y) φ).2.2⟩)
    (C := fun D => ∀ i, D (i, G.O i) = 0) ?_ ?_ ?_).trans rfl
  · intro φ f h1 hf
    refine ⟨fun h => (isWFree_whitePoint_iff G hf).1 h.2, fun h => ⟨fun μ hμ => ?_,
      (isWFree_whitePoint_iff G hf).2 h⟩⟩
    exact (hindex (gridGenerators n x) (gridGenerators n y) φ).1.unique hμ h1
  · rintro φ h1 hw hne f hf p
    obtain ⟨g, hg, hpoly⟩ : ∃ g, IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ g ∧
        (IsPolygonDomain (range ∘ horizontal n) (range ∘ vertical n) 1
            (gridGenerators n x).1 (gridGenerators n y).1 g ∨
          IsPolygonDomain (range ∘ horizontal n) (range ∘ vertical n) 2
            (gridGenerators n x).1 (gridGenerators n y).1 g) := by
      by_contra h
      exact hne.ne_empty ((hcount (gridGenerators n x) (gridGenerators n y) φ hw.2 h1).2 h)
    have hoff := squareCentre_notMem (n := n) p.1 p.2
    refine le_of_le_of_eq ?_ (hf.eqOn hg hoff).symm
    rcases hpoly.elim (fun h => h.2.1 _ hoff) (fun h => h.2.1 _ hoff) with h | h <;>
      exact le_of_le_of_eq (by norm_num) h.symm
  · intro r hs ht hc φ f hf hD h1
    subst hs ht
    have hw : IsWFree (range ∘ horizontal n) (range ∘ vertical n) (whitePoint G) φ :=
      (isWFree_whitePoint_iff G hf).2 fun i => by rw [hD]; exact hc i
    exact ((hcount (gridGenerators n r.src) (gridGenerators n r.tgt) φ hw h1).1 f hf
      (Or.inr (isEmptyPolygon_of_cellValue_eq_chain r hf hD))).2

end FloerAnalysis.Grid
