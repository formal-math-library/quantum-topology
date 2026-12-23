/-
The fibre integral of the glued state of abelian BF theory.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.SeamPushforward
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Existence
import Canon.Lemmas.FieldTheory.BVBFV.Glued.SeamResidual

/-!
# The fibre integral of the glued state

The exponent of the glued state has degree zero and restricts to residual fields as `i/ħ` times
the form of the seam, so the glued state has exactly one fibre integral over each Lagrangian of
the redundant residual fields on which this form is nondegenerate.

## Main results

* `BVBFV.BoundaryGluing.gluedExponent_residual`: the exponent on residual fields.
* `BVBFV.BoundaryGluing.hasDegree_gluedExponent`: the exponent has degree zero.
* `BVBFV.BoundaryGluing.existsUnique_isPushforward_glued`: the fibre integral of the glued state.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) {ħ : ℝ} (hħ : ħ ≠ 0)

/-- **The glued exponent on residual fields** is `i/ħ` times the form of the seam. -/
theorem gluedExponent_residual {g h : ℤ} (v : PairResidual P₁ P₂ g) (w : PairResidual P₁ P₂ h) :
    G.gluedExponent G₁ G₂ hħ [leftPoint _ v, leftPoint _ w] =
      Complex.I / ħ * (seamForm G G₁ G₂ g h v w : ℂ) := by
  rw [← G.seamData_glued_residual G₁ G₂ hħ v w, gluedExponent]
  simp only [comap_cons, comap_nil, restrictionMap_apply, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  show _ + _ + (_ + _) = _ + _ + _ + _
  rw [← add_assoc]
  rfl

/-- **The glued exponent has degree zero.** -/
theorem hasDegree_gluedExponent : HasDegree 0 (G.gluedExponent G₁ G₂ hħ) := by
  set d := G.seamData G₁ G₂ ħ hħ with hd
  have hS : ∀ {P : PolarisedManifold n} (G : GaugeFixing P) (x y : (stateFields P).Point),
      (stateFields P).degree x.1 + (stateFields P).degree y.1 ≠ 0 →
        effectiveAction G [x, y] = 0 := fun G x y hne =>
    hasDegree_effectiveAction G [x, y] (by simpa [GradedSpace.listDegree] using hne)
  have hcross : ∀ (x : (stateFields P₁).Point) (y : (stateFields P₂).Point),
      (stateFields P₁).degree x.1 + (stateFields P₂).degree y.1 ≠ 0 → d.cross x y = 0 := by
    intro x y hne
    refine Finset.sum_eq_zero fun q _ => mul_eq_zero_of_right _ ?_
    by_cases hx : ((n : ℤ) - 1 - ((q : ℕ) : ℤ)) + (stateFields P₁).degree x.1 = 0
    · show Complex.I / ħ * (effectiveAction G₂ _ : ℂ) = 0
      rw [hS G₂ _ y ?_, Complex.ofReal_zero, mul_zero]
      show (1 : ℤ) - ((n - (q : ℕ) : ℕ) : ℤ) + _ ≠ 0
      have := q.2
      omega
    · have h0 : d.partner x q = 0 := d.nondegenerate q _ fun β => by
        have h1 := d.partner_spec x q β
        have hz : d.S₁ [d.first q β, x] = 0 := by
          show Complex.I / ħ * (effectiveAction G₁ [seamFieldB G β, x] : ℂ) = 0
          rw [hS G₁ (seamFieldB G β) x hx, Complex.ofReal_zero, mul_zero]
        rw [hz] at h1
        exact Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left d.lam_ne_zero)
      rw [h0]
      exact d.apply_second_zero d.quadratic₂.1 q _
  intro l hl
  by_cases hlen : l.length = 2
  swap
  · exact (G.isQuadratic_gluedExponent G₁ G₂ hħ).2.2 l hlen
  match l, hlen with
  | [x, y], _ =>
    have hne : (gluedFields G).degree x.1 + (gluedFields G).degree y.1 ≠ 0 := by
      simpa [GradedSpace.listDegree] using hl
    rw [gluedExponent]
    simp only [comap_cons, comap_nil, restrictionMap_apply, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    show d.glued [leftEntry _ _, leftEntry _ _] + d.glued [leftEntry _ _, rightEntry _ _] +
      (d.glued [rightEntry _ _, leftEntry _ _] + d.glued [rightEntry _ _, rightEntry _ _]) = 0
    rw [SeamData.glued_left_left, SeamData.glued_left_right, SeamData.glued_right_left,
      SeamData.glued_right_right, hcross _ _ ?_, hcross _ _ ?_]
    · show Complex.I / ħ * (effectiveAction G₁ _ : ℂ) + 0 +
        (_ * 0 + Complex.I / ħ * (effectiveAction G₂ _ : ℂ)) = 0
      rw [hS G₁ _ _ ?_, hS G₂ _ _ ?_]
      · simp
      · rwa [G.degree_rightRestriction x, G.degree_rightRestriction y]
      · rwa [G.degree_leftRestriction x, G.degree_leftRestriction y]
    · rwa [G.degree_leftRestriction y, G.degree_rightRestriction x, add_comm]
    · rwa [G.degree_leftRestriction x, G.degree_rightRestriction y]

include hħ in
/-- **The fibre integral of the glued state exists and is unique.** -/
theorem existsUnique_isPushforward_glued
    {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
    {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
    {b₀ : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    (hb : IsOddSymplectic (pairForm b₁ b₂)) (hb₀ : IsOddSymplectic b₀)
    {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
    (hΦ : ∀ g h x y, pairForm b₁ b₂ g h (Φ g x) (Φ h y) = b₀ g h x y)
    {L : ∀ g, Submodule ℝ (PairResidual P₁ P₂ g)}
    (hL : IsLagrangianIn (pairForm b₁ b₂) L
      (orthogonal (pairForm b₁ b₂) fun g => LinearMap.range (Φ g)))
    (hnd : ∀ g, ∀ v ∈ L g, (∀ h, ∀ w ∈ L h, seamForm G G₁ G₂ g h v w = 0) → v = 0)
    {T₁ : GradedBasis (ResidualFields P₁) → ℂ} {T₂ : GradedBasis (ResidualFields P₂) → ℂ}
    {Ψ : GradedBasis (PairResidual P₁ P₂) → List (gluedFields G).Point → ℂ}
    (hΨ : IsGluedState G ħ (perturbativeState G₁ ħ T₁) (perturbativeState G₂ ħ T₂) Ψ) :
    ∃! Ψ₀, IsPushforward (pairForm b₁ b₂) Φ L (seamForm G G₁ G₂) ħ Ψ Ψ₀ := by
  obtain ⟨c, hc⟩ := G.exists_gluedState_eq_exp G₁ G₂ hħ hΨ
  have hS := G.isQuadratic_gluedExponent G₁ G₂ hħ
  exact G.existsUnique_isPushforward G₁ G₂ hb hb₀ hΦ hL hΨ.1 hc hS.1 hħ
    (G.hasDegree_gluedExponent G₁ G₂ hħ) hS.2.2
    (fun g h x y => G.gluedExponent_residual G₁ G₂ hħ x y) hnd

end BVBFV.BoundaryGluing
