import Canon.GPPV.Conjecture.Proofs.PlumbedSolution
import Canon.GPPV.Conjecture.Proofs.RadialSeries
import Canon.GPPV.Conjecture.Statements

/-!
# Proof of the statement about GPPV series

The statement asks for integral series with radial limits that satisfy one linear relation for each
`k`.  For the plumbed manifold of a negative definite tree with first homology of odd order the
series of the tree do it, by Murakami's theorem. Bijections `ι` as in the statement exist for every
`M`: see `Canon.GPPV.Conjecture.Proofs.AffineBijection`.

## Main result

* `Manifold3.exists_series_sum_radialLimit_eq_wrt_proved`
-/

open AlgebraicTopology Filter Metric
open scoped Manifold ContDiff Topology

namespace Manifold3

open Classical ConjectureProofs.GPPV Supplements.GPPV in
/-- **The GPPV statement.**

Route: the source conjectures the series and gives no proof.  The linking form is
`ConjectureProofs.GPPV.exists_linkingForm`, and `τ_k` exists and is unique
(`ConjectureProofs.GPPV.existsUnique_value`).  For a plumbing tree and odd order the limits of its
series exist if `k` is `2` modulo `4` (`Plumbing.Graph.exists_tendsto_zhatFunction_of_odd_det`), and
Murakami's theorem on their sum is the formula (`Plumbing.Graph.wrt_eq_sum_radialLimit`) for the
labels of `Plumbing.Graph.exists_labels_of_odd_det`.  That `ι` is affine is not used. -/
theorem exists_series_sum_radialLimit_eq_wrt_proved (M : BordismB.ClosedOrientedManifold 3)
    (hM : IsRationalHomologySphere (𝓡 3) M.carrier) :
    haveI := Manifold.metrizableSpace (𝓡 3) M.carrier
    let H := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)
    let S := SmoothEulerStructure (𝓡 3) M.carrier
    ∃ lk : H → H → ℚ,
      (∀ (y z : H) (x : AddCircle (1 : ℚ)),
        Manifold.IsLinkingValue M.orientation y z x ↔ x = (lk y z : AddCircle (1 : ℚ))) ∧
      ∀ ι : S ≃ H,
        (∃ L : H →+ H, ∀ (h : H) (σ σ' : S),
          SmoothEulerStructure.IsTranslate h σ σ' → ι σ' = ι σ + L h) →
        (∀ σ, ι σ.conj = -ι σ) →
        let IsSolution : ℕ → (S → ℚ) → (S → ℕ → ℤ) → Prop := fun c Δ a =>
          (∀ σ, Δ σ.conj = Δ σ ∧ a σ.conj = a σ) ∧
          (∀ σ (q : ℂ), ‖q‖ < 1 → Summable fun n => (a σ n : ℂ) * q ^ n) ∧
          let Z : S → ℂ → ℂ := fun σ z =>
            Complex.exp (2 * Real.pi * Complex.I * (Δ σ : ℂ) * z) / 2 ^ c *
              ∑' n, (a σ n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z) ^ n
          {k : ℕ | 2 ≤ k ∧ ∀ σ, ∃ r : ℂ,
            Tendsto (fun t : ℝ => Z σ (1 / (k : ℂ) + t * Complex.I)) (𝓝[>] 0) (𝓝 r)}.Infinite ∧
          ∀ (k : ℕ) (R : S → ℂ), 2 ≤ k →
            (∀ σ, Tendsto (fun t : ℝ => Z σ (1 / (k : ℂ) + t * Complex.I)) (𝓝[>] 0) (𝓝 (R σ))) →
            ∀ u : ℂˣ, (u : ℂ) = -Complex.exp (Real.pi * Complex.I / (2 * k)) →
              ∃ τ : ℂ, (∀ x, WRT.IsValue k u M.carrier M.orientation x ↔ x = τ) ∧
                ∀ w : H → S → ℂ,
                  (∀ x σ, w x σ = Complex.exp (2 * Real.pi * Complex.I * k * (lk x x : ℂ)) *
                    ((∑ y ∈ {x, -x}, Complex.exp (2 * Real.pi * Complex.I * (lk y (ι σ) : ℂ))) /
                      (√(firstHomologyOrder M.carrier : ℝ) : ℝ)) /
                    (if σ = σ.conj then 2 else 1) * R σ) →
                  (∀ x σ, w (-x) σ = w x σ ∧ w x σ.conj = w x σ) ∧
                  (∃ (A : Finset H) (B : Finset S),
                    (∀ x, ∃! y, y ∈ A ∧ (x = y ∨ x = -y)) ∧
                    ∀ σ, ∃! b, b ∈ B ∧ (σ = b ∨ σ = b.conj)) ∧
                  ∀ (A : Finset H) (B : Finset S),
                    (∀ x, ∃! y, y ∈ A ∧ (x = y ∨ x = -y)) →
                    (∀ σ, ∃! b, b ∈ B ∧ (σ = b ∨ σ = b.conj)) →
                    ((√(2 / k) * Real.sin (Real.pi / k) : ℝ) : ℂ) * τ =
                      (Complex.I * (√(2 * k) : ℝ))⁻¹ * ∑ x ∈ A, ∑ σ ∈ B, w x σ
        ∀ (s : ℕ) (Γ : Plumbing.Graph s)
          (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s) (T : Knot.Tube L)
          (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M.carrier), Γ.IsNegativeDefinite →
          Γ.IsPlumbingPresentation T M.orientation φ → Odd (firstHomologyOrder M.carrier) →
          ∃ (b : S → Fin s → ℤ) (c : ℕ) (Δ : S → ℚ) (a : S → ℕ → ℤ),
            (∀ σ, Γ.IsSpinCLabel (b σ)) ∧
            (∀ x, Γ.IsSpinCLabel x → ∃! σ, Γ.SameSpinCLabel (b σ) x) ∧
            (∀ σ, (∀ n : ℕ, Γ.zhatCoeff (b σ) (Δ σ + n) = (a σ n : ℚ) / 2 ^ c) ∧
              ∀ e : ℚ, (∀ n : ℕ, e ≠ Δ σ + n) → Γ.zhatCoeff (b σ) e = 0) ∧
            IsSolution c Δ a := by
  have := Manifold.metrizableSpace (𝓡 3) M.carrier
  have : Finite (H1 M.carrier) := hM.2.2.2.2.2
  obtain ⟨lk, hlk, hadd, hsymm, -⟩ := exists_linkingForm hM M.orientation
  refine ⟨lk, hlk, fun ι _ hι s Γ L T φ hneg h hodd => ?_⟩
  obtain ⟨b, Δ, a, h⟩ := exists_labels_forall_formula hM hlk hadd hsymm hι hneg h hodd
  exact ⟨b, s, Δ, a, h⟩

end Manifold3
