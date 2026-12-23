/-
Sums of motions of circles near their crossings, and families of diffeomorphisms of symmetric
products that move the tori in the same way.
-/
import Canon.Lemmas.FloerApplications.Based.TR.DiagramSetting
import Canon.Lemmas.FloerAnalysis.GenericCurves.Basic
import Canon.Lemmas.HeegaardFloer.ModuliTransport
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Families of motions of a diagram

The motions of the circles of one family near their crossings with those of another, with square
summable coefficients, come with diffeomorphisms of the symmetric product that move the lower
torus of a diagram in the same way and fix its upper torus.  They carry nearly symmetric paths to
the complex structure, so discs for the moved circles are discs for these paths.

The circles of the diagram may be some of the circles of the two families only: all discs of all
subfamilies are made regular at the same time.

## Main definitions

* `FloerAnalysis.GenericCurves.Parameters a b`: the coefficients.
* `FloerAnalysis.GenericCurves.IsMotionSum a b φ w Λ`: the sums of motions.
* `FloerAnalysis.GenericCurves.IsMovingFamily A φ Λ U Θ G`: the families.
-/

open Set Metric HeegaardFloer HeegaardFloer.ModuliTransport HeegaardFloer.PathCoefficients
open FarFloer FarFloer.Based.TR
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- The coefficients of the motions near the crossings of two families of circles. -/
abbrev Parameters {S : Type*} {n : ℕ} (a b : Fin n → Circle → S) : Type _ :=
  lp (fun _ : crossings a b × ℤˣ × ℕ => ℝ) 2

/-- `Λ z c` is the sum at the point `z` of the motions near the crossings with the coefficients
`c` and positive weights, and it is small with its first derivative. -/
structure IsMotionSum {S : Type*} [TopologicalSpace S] {n : ℕ} (a b : Fin n → Circle → S)
    (φ : OpenPartialHomeomorph S ℂ) (w : crossings a b × ℤˣ × ℕ → ℝ)
    (Λ : ℂ → Parameters a b →L[ℝ] ℂ) : Prop where
  weight_pos : ∀ i, 0 < w i
  contDiff : ContDiff ℝ ∞ Λ
  hasSum : ∀ z c, HasSum (fun i => (w i * c i) • motion (φ i.1) i.2.1 i.2.2 z) (Λ z c)
  norm_fderiv_le : ∀ z, ‖fderiv ℝ Λ z‖ ≤ 1 / 2

/-- Bookkeeping: for parameters `c` in the open set `U` about `0`, the diffeomorphism `Θ c` of
the symmetric product moves the lower torus of the diagram as the motion `Λ · c` of the surface
does, fixes the upper torus, moves the points of every other tuple by a part of this motion, and
carries the nearly symmetric path `G c` to the complex structure. -/
structure IsMovingFamily {D : Based.BasedDiagram} (A : Based.AnalyticData D) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] (φ : OpenPartialHomeomorph D.Surface ℂ)
    (Λ : ℂ → P →L[ℝ] ℂ) (U : Set P)
    (Θ : P → SymmetricProductSpace D.Surface D.d
      ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d)
    (G : P → A.PathsOf) : Prop where
  isOpen : IsOpen U
  zero_mem : 0 ∈ U
  subset_ball : U ⊆ ball 0 1
  lower : ∀ c ∈ U, ∀ s ∈ lowerTorus D,
    Θ c s = SymmetricProductSpace.map (shift φ fun z => Λ z c) s
  upper : ∀ c ∈ U, ∀ s ∈ upperTorus D, Θ c s = s
  exists_eq_map : ∀ c ∈ U, ∀ s, ∃ k ∈ Icc (0 : ℝ) 1,
    Θ c s = SymmetricProductSpace.map (shift φ fun z => k * Λ z c) s
  contMDiffOn : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin D.d → ℂ)) 𝓘(ℝ, Fin D.d → ℂ) ∞
    (fun a : P × SymmetricProductSpace D.Surface D.d => Θ a.1 a.2) (U ×ˢ univ)
  intertwines : ∀ c ∈ U, Intertwines (Θ c) (G c).1 (complexStructurePath _)
  contDiffOn_coefficients : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
    (fun b : P × (ℝ × (Fin D.d → ℂ)) => coefficients (G b.1).1 x₀ b.2)
    (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target))

end FloerAnalysis.GenericCurves
