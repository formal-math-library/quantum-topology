/-
A cycle of top degree of the hat complex is a cycle of the minus complex.
-/
import Canon.Lemmas.FloerAnalysis.LINK.HatEntries

/-!
# Cycles of top degree

With one basepoint the power of `U` of an entry of the minus differential is fixed by the Maslov
grading.  From a generator of top degree only the power zero is possible, so if it is a cycle of
the hat complex it is one of the minus complex: this is how the top generators of the quadruples
of handleslides and short steps become cycles with all multiplicities counted.

## Main results

* `FloerAnalysis.MinusTriangle.minusDifferential_eq_zero_of_top`: the cycle.
-/

open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.MinusTriangle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {w : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  [Finite ↥(torus a ∩ torus b)]

/-- **A cycle of top degree.**  A generator of greatest Maslov degree that is a cycle of the hat
complex is a cycle of the minus complex. -/
theorem minusDifferential_eq_zero_of_top {M : ↥(torus a ∩ torus b) → ℤ}
    (hM : ∀ (x y : ↥(torus a ∩ torus b))
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (μ : ℤ)
      (nw : Fin 1 → ℤ),
      HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ →
      (∀ i, HasClassMultiplicity SymmetricProductSpace.mk a b ((fun _ : Fin 1 => w) i) φ (nw i)) →
        M x - M y = maslovDifference μ nw)
    {θ : ↥(torus a ∩ torus b)} (htop : ∀ y, M y ≤ M θ)
    (hθ : hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => w)
      (fun _ : Fin 1 => w) J (Finsupp.single θ 1) = 0) :
    minusDifferential a b (fun _ : Fin 1 => w) J (Finsupp.single θ 1) = 0 :=
  Link.minusDifferential_eq_zero_of_top hM htop hθ

end FloerAnalysis.MinusTriangle
