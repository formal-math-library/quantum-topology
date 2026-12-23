/-
Tamed structures along the punctured strip and their families in the charts.
-/
import Canon.Lemmas.FloerAnalysis.TR.TamedFamilyIndex
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedCoeff
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedModel

/-!
# Framed structures on the punctured strip

A framed strip is a tamed family `K (τ, x)` of complex structures on the punctured strip that
starts at `i`, with a term `B` of order zero, such that in each end, in its strip coordinate, the
family converges with its derivative to a static family and the term to `i φ`, the static family
being tamed after turning by `φ`.  Cut off near the punctures, resp. away from one of them, the
family becomes a tamed family on the strip in each chart.

## Main definitions

* `FloerAnalysis.Punctured.IsTurnedEnd`: the condition in one end.
* `FloerAnalysis.Punctured.IsFramedStrip`: the condition on the punctured strip.
* `FloerAnalysis.Punctured.mainFamily`, `FloerAnalysis.Punctured.cornerFamily`,
  `FloerAnalysis.Punctured.mainTerm`, `FloerAnalysis.Punctured.cornerTerm`: the charts.
-/

open Complex Set Filter HeegaardFloer
open scoped Real ContDiff Topology

noncomputable section

namespace FloerAnalysis.Punctured

open Gauge TR

variable {d : ℕ}

/-- In the coordinates of an end, at which time runs along `l`: the family `F` tends with its
derivative to the static family `Jl`, tamed also after turning by `φ`, and the term `A` to
`i φ`. -/
structure IsTurnedEnd (l : Filter ℝ) (φ : Fin d → ℝ)
    (F : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (Jl : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  tamed : IsTamedFamily fun q => Jl (q.1, q.2.1)
  smooth : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Jl (q.1, q.2.1))
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ)
  turned : ∀ τ ∈ Icc (0 : ℝ) 1, IsTurnedTame φ Jl τ
  tendsto : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
    Tendsto F (endFilter τ s l) (𝓝 (Jl (τ, s)))
  tendsto_fderiv : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
    Tendsto (fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ)) (endFilter τ s l)
      (𝓝 (fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => Jl (q.1, q.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (τ, s, 0)))
  tendsto_term : ∀ s ∈ Icc (0 : ℝ) 1,
    Tendsto A ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 (CR.diagTerm (fun k _ => φ k) (0, 0)))

/-- A family read in the coordinate at a puncture. -/
def cornerPull (c : ℝ) (K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  K (q.1, holoMap (cornerInv c) q.2)

/-- A term of order zero read in the coordinate at a puncture. -/
def cornerPullTerm (c : ℝ) (K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (w : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (cornerFactor (K (1, holoMap (cornerInv c) w))
    (cornerDeriv c (equivRealProdCLM.symm (holoMap (cornerInv c) w)))⁻¹).comp
    (B (holoMap (cornerInv c) w))

/-- A tamed family of structures on the punctured strip with a term of order zero, with turned
ends at `∞`, `-∞` and at each puncture. -/
structure IsFramedStrip (C : Finset ℝ) (K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (φp φm : Fin d → ℝ)
    (ψ : C → Fin d → ℝ) : Prop where
  sq : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ puncturedStrip C, ∀ v, K (τ, x) (K (τ, x) v) = -v
  start : ∀ x, K (0, x) = mulI d
  tamed : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ puncturedStrip C,
    ∃ b : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ,
      (∀ v, v ≠ 0 → 0 < b v (Complex.I • v) ∧ 0 < b v (K (τ, x) v)) ∧
      (x.1 = 0 ∨ x.1 = 1 → ∀ u w : Fin d → ℂ, (∀ k, (u k).im = 0) → (∀ k, (w k).im = 0) →
        b u w = 0)
  contDiffOn : ContDiffOn ℝ ∞ K (Icc (0 : ℝ) 1 ×ˢ puncturedStrip C)
  continuousOn_term : ContinuousOn B (puncturedStrip C)
  top : ∃ Jl, IsTurnedEnd atTop φp K B Jl
  bot : ∃ Jl, IsTurnedEnd atBot φm K B Jl
  corner : ∀ c : C, ∃ Jl, IsTurnedEnd atBot (ψ c) (cornerPull c K) (cornerPullTerm c K B) Jl

/-- The profile of the coordinate at a puncture. -/
def keep : ℝ → ℝ := profile (5 / 64) (81 / 1000)

/-- The height in the coordinate at a puncture, folded below zero. -/
def foldHeight (w : ℝ × ℝ) : ℝ :=
  endCut (profile (81 / 1000) (41 / 500)) w * w.2 -
    (1 - endCut (profile (81 / 1000) (41 / 500)) w)

/-- The point of the strip of a folded coordinate at a puncture. -/
def cornerPoint (c : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  holoMap (cornerInv c) (w.1, foldHeight w)

/-- The family of the chart of the strip. -/
def mainFamily (C : Finset ℝ) (K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (q : ℝ × ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  K (q.1 * mainCut core₀ C q.2, q.2)

/-- The family of the chart at a puncture. -/
def cornerFamily (c : ℝ) (K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  K (q.1 * endCut keep q.2, cornerPoint c q.2)

/-- The term of the chart of the strip. -/
def mainTerm (C : Finset ℝ) (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  mainCut core₀ C x • B x

/-- The term of the chart at a puncture, `i χ` for large heights. -/
def cornerTerm (c : ℝ) (K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (χ : Fin d → ℝ) (w : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  endCut keep w • cornerPullTerm c K B (w.1, foldHeight w) +
    (1 - endCut keep w) • CR.diagTerm (fun k _ => χ k) (0, 0)

end FloerAnalysis.Punctured
