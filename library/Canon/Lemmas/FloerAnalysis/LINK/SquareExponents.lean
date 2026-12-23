/-
The diagonal of the square at fewer points.
-/
import Canon.Lemmas.FloerAnalysis.LINK.SquareTransfer

/-!
# Forgetting points in the exponents

With the multiplicities of the discs non-negative, the ring map that keeps the variables of some
points and sets those of the others to one carries the differential with exponents at all points to
that with exponents at these.  So the diagonal of the square at these points is the image of that
at all.

## Main results

* `FloerAnalysis.Link.squareScalar_subfamily`: the image.
-/

open Set Function HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {D : PointedDiagram}
  {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {k l : ℕ}

/-- **Forgetting points.**  The diagonal of the square at the points `W ∘ σ` is the image of that
at `W` under the map that sets the other variables to one. -/
theorem squareScalar_subfamily (h : SquareFacts D J) {W : Fin l → D.Surface}
    (hW : ∀ a, W a ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {σ : Fin k → Fin l}
    (hσ : Injective σ) (x : D.Generator) :
    squareScalar D J (W ∘ σ) x =
      MvPolynomial.aeval (Function.extend σ MvPolynomial.X fun _ => 1)
        (squareScalar D J W x) := by
  classical
  have := D.finite_generator
  have := Fintype.ofFinite D.Generator
  have := fun a b => @Fintype.ofFinite (Degeneration.Disc D.lower D.upper J a b) (h.finite a b)
  have hmon : ∀ e : Fin l →₀ ℕ, MvPolynomial.aeval (Function.extend σ MvPolynomial.X fun _ => 1)
      (MvPolynomial.monomial e (1 : ZMod 2)) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => e (σ i)) (1 : ZMod 2) := by
    intro e
    rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
      MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
      Finsupp.prod_fintype _ _ fun _ => pow_zero _,
      ← Finset.prod_subset (Finset.subset_univ (Finset.univ.image σ)) fun a _ ha => by
        rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ =>
          ha (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩), one_pow],
      Finset.prod_image fun i _ j _ hij => hσ hij]
    exact Finset.prod_congr rfl fun i _ => by
      rw [hσ.extend_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
  rw [squareScalar, squareScalar, comp_apply_single, comp_apply_single, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have key : ∀ a b : D.Generator,
      minusDifferential (range ∘ D.lower) (range ∘ D.upper) (W ∘ σ) J (Finsupp.single a 1) b =
        MvPolynomial.aeval (Function.extend σ MvPolynomial.X fun _ => 1)
          (minusDifferential (range ∘ D.lower) (range ∘ D.upper) W J (Finsupp.single a 1) b) := by
    intro a b
    rw [h.single_apply (W := W ∘ σ) (fun i => hW _), h.single_apply hW, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hmon]
    refine congrArg (MvPolynomial.monomial · 1) (Finsupp.ext fun i => ?_)
    obtain ⟨n, hn, -⟩ := Degeneration.existsUnique_mult t.1.1 (hW (σ i))
    rw [Finsupp.equivFunOnFinite_symm_apply_apply, Degeneration.exponent_apply hW hn,
      Degeneration.exponent_apply (w := W ∘ σ) (fun i => hW _) hn]
  rw [map_mul, key, key]

end FloerAnalysis.Link

end
