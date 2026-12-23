import Canon.GPPV.Proofs.RadialLimit
import Canon.Lemmas.FurtherNotions.PlumbingWRT.Presentation
import Canon.Lemmas.FurtherNotions.PlumbingWRT.Proofs.Value
import Canon.FurtherNotions.PlumbedRadialLimit.Statements

/-!
# Radial limits of the q-series of a plumbed manifold: proof

Murakami's theorem, for the quantum invariants of the plumbed manifold.

## Main statements

* `Plumbing.Graph.exists_tendsto_sum_zhatFunction_wrtValue_proved`: the theorem.
-/

open AlgebraicTopology Filter Metric FurtherNotions.PlumbingWRT
open scoped Manifold Topology

namespace Plumbing.Graph

/-- **Radial limits of `Ẑ_b` recover the `SU(2)` quantum invariant** (Murakami).

Route: Murakami's steps, with his tools replaced by shorter ones. From Gukov, Pei, Putrov and Vafa
(equation A.12) he takes the invariant of the plumbed manifold as a sum over residues. Here this
is proved: surgery diagrams give the sum over colours, the coloured link of the tree being built
by one meridian at a time (`FurtherNotions.PlumbingWRT.isValue_wittenRoot_iff`), and
`Plumbing.colourSum_div_pow_eq` turns it into the sum over residues. The reciprocity of Gauss sums
of Deloup and Turaev is `Plumbing.sum_exp_reciprocity`; the closed form of the coefficients after
Andersen and Mistegård is `Plumbing.vertexCoeff_eq_half_expansionCoeff`. Departures: his earlier
asymptotic formula by Euler–Maclaurin summation is replaced by a Gaussian integral over shifted
real spaces (`Plumbing.integral_gauss_mul_exp`). His induction on pruned trees with rational
weights, with its block matrices and the determinants of Eisenbud and Neumann, is replaced by an
induction on leaves with integral weights (`Plumbing.poleOrderGE_treeSum_sub`). Both enter through
`Plumbing.tendsto_gaussianTreeSum`. He takes for granted that the tree has a plumbed manifold, and
its first homology: here `FurtherNotions.PlumbingWRT.exists_isPlumbingPresentation` and
`FurtherNotions.PlumbingWRT.nonempty_homology_linearEquiv`. -/
theorem exists_tendsto_sum_zhatFunction_wrtValue_proved {s : ℕ} (Γ : Graph s)
    (htree : Γ.graph.IsTree) (hneg : Γ.IsNegativeDefinite) :
    (∀ b, Γ.IsSpinCLabel b → ∀ τ : ℂ, 0 < τ.im → Summable fun e : ℚ =>
      (Γ.zhatCoeff (-b) e : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (e : ℂ) * τ)) ∧
    (∃ (Y : BordismB.ClosedOrientedManifold 3)
      (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s) (T : Knot.Tube L)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Y.carrier),
      Γ.IsPlumbingPresentation T Y.orientation φ) ∧
    (∀ (Y : BordismB.ClosedOrientedManifold 3)
      (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s) (T : Knot.Tube L)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Y.carrier),
      Γ.IsPlumbingPresentation T Y.orientation φ →
        Manifold3.IsRationalHomologySphere (𝓡 3) Y.carrier ∧
        Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
          (TopCat.of Y.carrier) ≃ₗ[ℤ] (Fin s → ℤ) ⧸ LinearMap.range Γ.linkingMatrix.mulVecLin) ∧
        ∀ (k : ℕ) (u : ℂˣ), 2 ≤ k → (u : ℂ) = -Complex.exp (Real.pi * Complex.I / (2 * k)) →
          ∀ t : ℂ, WRT.IsValue k u Y.carrier Y.orientation t ↔ t = Γ.wrtValue k) ∧
    (∃ A B : Finset (Fin s → ℤ),
      (∀ x, ∃! a, a ∈ A ∧ ∃ n, x - a = Γ.linkingMatrix.mulVec n) ∧
      (∀ b ∈ B, Γ.IsSpinCLabel b) ∧
      ∀ x, Γ.IsSpinCLabel x → ∃! b, b ∈ B ∧ Γ.SameSpinCLabel b x) ∧
    ∀ A B : Finset (Fin s → ℤ),
      (∀ x, ∃! a, a ∈ A ∧ ∃ n, x - a = Γ.linkingMatrix.mulVec n) →
      (∀ b ∈ B, Γ.IsSpinCLabel b) →
      (∀ x, Γ.IsSpinCLabel x → ∃! b, b ∈ B ∧ Γ.SameSpinCLabel b x) →
      ∀ k : ℕ, 2 ≤ k → ∃ S : ℂ,
        Tendsto (fun y : ℝ => ∑ a ∈ A, ∑ b ∈ B,
          Complex.exp (-(2 * Real.pi * Complex.I *
              (((k : ℚ) * dotProduct (fun v => (a v : ℚ))
                  ((Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹.mulVec fun v => (a v : ℚ)) +
                dotProduct (fun v => (a v : ℚ))
                  ((Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹.mulVec fun v => (b v : ℚ)) :
                ℚ) : ℂ))) *
            Γ.zhatFunction (-b) (1 / (k : ℂ) + y * Complex.I))
          (𝓝[>] 0) (𝓝 S) ∧
        Γ.wrtValue k = S /
          (2 * (Complex.exp (Real.pi * Complex.I / k) - Complex.exp (-(Real.pi * Complex.I / k))) *
            (√|(Γ.linkingMatrix.det : ℝ)| : ℝ)) := by
  obtain ⟨h1, h2, h3⟩ := exists_tendsto_sum_zhatFunction Γ htree hneg
  have hdet : Γ.linkingMatrix.det ≠ 0 := fun h0 => by
    have h := hneg.isUnit_det.ne_zero
    rw [show Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) =
      (Int.castRingHom ℚ).mapMatrix Γ.linkingMatrix from rfl, ← RingHom.map_det, h0, map_zero] at h
    exact h rfl
  refine ⟨h1, exists_isPlumbingPresentation htree, fun Y L T φ h =>
    ⟨isRationalHomologySphere h hdet, nonempty_homology_linearEquiv h, fun k u hk hu t => ?_⟩,
    h2, h3⟩
  obtain rfl : u = WRT.wittenRoot k := Units.ext hu
  exact isValue_wittenRoot_iff h hk

end Plumbing.Graph
