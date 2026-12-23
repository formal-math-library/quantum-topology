/-
The conjecture of Andersen and Kashaev, as we read and formalise it, fails in Lean for the knot `5₂`.
-/
import Canon.Lemmas.Kirby.ExoticTrace.Existence
import Canon.Lemmas.FurtherProofs.Refutations.Proofs.AndersenKashaev
import Canon.FurtherTheorems.AndersenKashaev.Statements

/-!
# Our formal reading of the conjecture of Andersen and Kashaev has a counterexample for the knot `5₂`

The second property of the conjecture speaks of every one-vertex H-triangulation of the 3-sphere
with the knot: multiplied by `Φ_b((π - ω(K))/(2πi√ℏ))` and a phase, its partition functions `Z` tend
to `exp (-iπ/12) J(ℏ, 0)` as the weights `ω` tend to `0` on the knot and to `2π` on the other edges.
This fails for the knot `5₂`, whatever the function `J` and the orientation of the sphere.

**The witness** is a one-vertex H-triangulation by 15 tetrahedra.  Two of its tetrahedra have
opposite signs and angles `α` and `β` at the knot, and the delta factors of the integral for `Z`
force the variables of their quantum dilogarithms to be equal.  As `α` and `β` tend to `0`, the
poles of the two dilogarithms pinch the line of integration, and `Z` grows like `1/(α + β)`.  The
factor `Φ_b` vanishes only as fast as `ω(K)`, which is the sum of `α`, `β` and further angles.  So
the product is unbounded near the limit, for every real `b > 0`
(`FurtherProofs.AndersenKashaev.exists_unbounded`).

For the two triangulations from which the source computes `χ` the three properties hold.

## Main results

* `FurtherTheorems.AndersenKashaev.exists_eq_chiFiveTwo_refuted`: **the printed claim, as we read and formalise it, fails in Lean.**
-/

open Filter MeasureTheory QuantumTeichmuller
open scoped ContDiff Manifold Real Topology

namespace FurtherTheorems.AndersenKashaev

open Classical in
/-- **Lean contradicts our formal reading of the conjecture of Andersen and Kashaev with `J(ℏ, x) = χ(x)` for the knot `5₂`**, as
printed.  This is the negation of `FurtherTheorems.AndersenKashaev.exists_eq_chiFiveTwo`. -/
theorem exists_eq_chiFiveTwo_refuted :
    ¬ ∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsFiveTwo K →
      ∃ (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (J : ℝ → ℝ → ℂ),
        let ħ : ℂ → ℝ := fun b => ((b + b⁻¹).re ^ 2)⁻¹
        ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => J q.1 q.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
        (∀ b : ℂ, 0 < b.re → (b + b⁻¹).im = 0 → ∀ x, J (ħ b) x = chiFiveTwo b x) ∧
        (∀ (X : OrderedTriangulation) (S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
          (T : TuraevViro.GluedTetrahedra ↥S) (φ : X.Tet ≃ T.Tet),
          K.IsCompactComplement S → T.IsIdeal → X.IsTriangulationOf o T φ →
            ∃ (l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ) (p : MvPolynomial (X.Tet × Fin 3) ℝ),
              X.IsGaugeInvariant l ∧ p.totalDegree ≤ 2 ∧
              ∀ b : ℂ, 0 < b.re → (b + b⁻¹).im = 0 → ∀ α : X.Shape, α.IsFullyBalanced →
                Integrable (fun x : ℝ => J (ħ b) x * Real.exp (-(x * l α.angle) / √(ħ b))) ∧
                α.HasPartitionValue b
                  (Complex.exp (Complex.I *
                      (MvPolynomial.eval (fun s => α.angle s.1 s.2) p : ℝ) / ħ b) *
                    ∫ x : ℝ, J (ħ b) x * Real.exp (-(x * l α.angle) / √(ħ b)))) ∧
        (∀ (Y : OrderedTriangulation) (e : Y.Edge), Y.IsOneVertexHTriangulation o K e →
          let L : Filter Y.Shape := comap OrderedTriangulation.Shape.weight
            (𝓝 (Function.update (fun _ : Y.Edge => 2 * π) e 0))
          ∃ p : MvPolynomial (Y.Tet × Fin 3) ℝ, p.totalDegree ≤ 2 ∧
            ∀ b : ℂ, 0 < b.re → (b + b⁻¹).im = 0 →
              ∃ Z : Y.Shape → ℂ, (∀ᶠ α in L, α.HasPartitionValue b (Z α)) ∧
                Tendsto (fun α => Complex.faddeevPhiC b
                      (((π - α.weight e : ℝ) : ℂ) / (2 * π * Complex.I * √(ħ b))) * Z α *
                    Complex.exp (-(Complex.I *
                      (MvPolynomial.eval (fun s => α.angle s.1 s.2) p : ℝ)) / ħ b))
                  L (𝓝 (Complex.exp (-(π * Complex.I) / 12) * J (ħ b) 0))) ∧
        Tendsto (fun h : ℝ => 2 * π * h * Real.log ‖J h 0‖) (𝓝[>] 0)
          (𝓝 (-(Hyperbolic.volume ↥K.complement).toReal)) := by
  intro h
  obtain ⟨K, hK⟩ := Kirby.ExoticTrace.exists_isDoubleTwist_two_neg_three
  obtain ⟨o, J, -, -, -, hJ, -⟩ := h K (Or.inl hK)
  exact FurtherProofs.AndersenKashaev.not_isHTriangulationLimit (o := o) (Or.inr (Or.inl hK)) J hJ

end FurtherTheorems.AndersenKashaev
