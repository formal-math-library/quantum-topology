import Canon.Bordism.Basic
import Canon.GPPV.QFunction
import Canon.GPPV.SurgerySum
import Canon.GukovManolescu.PlumbedKnot
import Canon.Manifold3.RationalHomologySphere
import Canon.WRT.Invariant

/-!
# Radial limits of the q-series of a plumbed manifold: statement

Murakami's theorem: the series `Ẑ_b` of Gukov, Pei, Putrov and Vafa of a negative definite plumbing
tree recover the quantum invariants of the plumbed manifold.

The series of the label `b`, whose lattice vector `ℓ` in the class of `b` comes with the coefficient
of `z^{-ℓ}`, is `Plumbing.Graph.zhatCoeff` at `-b`, which pairs the vector `-ℓ` with the coefficient
of `z^{-ℓ}`; the exponent is even in `ℓ`.
-/

open AlgebraicTopology Filter Metric
open scoped Manifold Topology

namespace Plumbing.Graph

/-- **Radial limits of `Ẑ_b` recover the `SU(2)` quantum invariant** (Murakami).  Let `Γ` be a
negative definite plumbing tree with linking matrix `M`.

* The series `Ẑ_b` converge for `|q| < 1`.
* The surgery on the link of unknots of `Γ` gives a closed oriented 3-manifold `Y`.  Every such `Y`
  is a rational homology sphere with `H₁(Y) ≅ ℤ^V / M ℤ^V`, and for `k ≥ 2` its
  Witten–Reshetikhin–Turaev invariant `τ_k` is the quotient of the sums over the colourings of `Γ`.
* For `k ≥ 2`, with `a` running over representatives of `ℤ^V / M ℤ^V` and `b` over representatives
  of the classes of labels, the sum of `exp (-2πi k aᵀM⁻¹a - 2πi aᵀM⁻¹b) Ẑ_b` at `τ = 1/k + iy` has
  a limit as `y → 0⁺`, and `τ_k` is that limit divided by `2 (ζ^{1/2} - ζ^{-1/2}) √|det M|`,
  `ζ = exp (2πi/k)`.

Catalogue: qt-thm-w-radial-limits-of-the-plumbed-q-series-z-b-recove
Convention: the finite quotients are given by sets of representatives, which exist, and the formula holds for every choice of them; `ζ^{1/2}` is `exp (πi/k)`; `τ_k` is taken at `ζ`, the variable of the Kauffman bracket being its fourth root `-exp (πi/(2k))`.
First proved or stated (we believe): Murakami (2023), A proof of a conjecture of Gukov-Pei-Putrov-Vafa. -/
theorem exists_tendsto_sum_zhatFunction_wrtValue {s : ℕ} (Γ : Graph s)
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
            (√|(Γ.linkingMatrix.det : ℝ)| : ℝ)) :=
  sorry

end Plumbing.Graph
