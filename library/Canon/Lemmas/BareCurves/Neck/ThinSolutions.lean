/-
Solutions over the thin parts of curves with a band or a hole.
-/
import Canon.Lemmas.BareCurves.Neck.Commute

/-!
# Solutions over thin parts

Over the thin part of a curve with a band or a hole the linearised equation is the Cauchy-Riemann
equation of the model.

## Main results

* `BareCurves.IsTurnModel.exists_antiDeriv_eq`: the equation for the coordinates of a field.
* `BareCurves.IsTurnModel.exists_real_add`: the boundary values.
-/

open ComplexConjugate Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {Ω : Set ℂ} {τ e : ℂ → Fin 3 → ℂ} {N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {J' : ℝ → EndoField E X} {i : M → X}
  {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)} {t : ℝ} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {u : S → X}
  {I : S → E →L[ℝ] E} {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}

/-- The coordinates of a solution over the thin part solve **the equation of the model**. -/
theorem IsTurnModel.exists_antiDeriv_eq (hN : IsTurnModel Ω τ N W e)
    (hφ : IsFlatChart J' i φ U) (hu : IsBorderedCurve (J' t) i u) {α : ℂ → S} {a b : ℂ} {ε : ℝ}
    (hα : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 2) α a) (hp : (t, u (α a)) ∈ U) (hb : b ∈ Ω)
    {l : (Fin 3 → ℂ) →L[ℂ] ℂ} (hl : l (φ t (u (α a))) = a)
    (hαl : ∀ᶠ q in 𝓝 (α a), α (l (φ t (u q))) = q)
    (hI : ∀ v, chartVector (φ t) (u (α a)) (I (α a) v) = N b (chartVector (φ t) (u (α a)) v))
    (hA : ∀ v d, chartVector (φ t) (u (α a)) (A (α a) v d) =
      (conj (l (chartVector (φ t) (u (α a)) (curveDeriv (E := E) u (α a) d))) / ε) •
        W b (chartVector (φ t) (u (α a)) v)) {w : S → E} (hw : IsSmoothAlong u w) {s : ℝ}
    (h0 : bundleOperator (J' t) u (fun p => -(I p).comp (I p)) (fun p => s • A p) w (α a) = 0) :
    let z : ℂ → Fin 3 → ℂ := fun c => chartVector (φ t) (u (α c)) (w (α c))
    DifferentiableAt ℝ z a ∧ ∃ c : ℂ, antiDeriv z a + (s / ε : ℂ) • W b (z a) = c • τ b := by
  intro z
  let C (q : S) : E →L[ℝ] (Fin 3 → ℂ) := chartVector (φ t) (u q)
  let κ' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    (l.restrictScalars ℝ).comp ((C (α a)).comp (curveDeriv u (α a)))
  obtain ⟨hκ, hκt⟩ : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun q => l (φ t (u q))) (α a) κ' ∧
    ∀ d, κ' (turn d) = Complex.I * κ' d := hφ.hasMFDerivAt_comp hu hp l
  have hCw : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun q => C q (w q)) (α a) :=
    (hφ.contMDiffAt_chartVector hp (hw _)).mdifferentiableAt (by simp)
  have hz : DifferentiableAt ℝ z a := (hCw.comp a hα).differentiableAt
  refine ⟨hz, ?_⟩
  -- there is a tangent vector with nonzero coordinate
  obtain ⟨d, hd⟩ : ∃ d, κ' d ≠ 0 := by
    have hα' : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 2) α (l (φ t (u (α a)))) := by rwa [hl]
    have h1 := hasMFDerivAt_unique ((hasMFDerivAt_id (I := 𝓡∂ 2) (α a)).congr_of_eventuallyEq hαl)
      (hα'.hasMFDerivAt.comp (α a) hκ)
    let D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) α (l (φ t (u (α a))))
    by_contra! h2
    have h3 : EuclideanSpace.single 0 1 = D (κ' (EuclideanSpace.single 0 1)) :=
      DFunLike.congr_fun h1 _
    rw [h2, map_zero] at h3
    simp at h3
  have h1 : C (α a) (linearisedEquation (J' t) u w (α a) d) = conj (κ' d) • antiDeriv z a := by
    refine (hφ.chartVector_linearisedEquation hu.isAlmostComplexStructure hu.isHolomorphic hw hp
      d).trans ?_
    have h2 := dbar_of_eventually_eq_comp hκ hκt (F := fun q => C q (w q)) (G := z)
      (by rwa [hl]) (hαl.mono fun q hq => by simp only [z, hq]; rfl) d
    rwa [hl] at h2
  have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => C (α a) (L d)) h0
  have hI' (v : E) : C (α a) (I (α a) v) = N b (C (α a) v) := hI v
  have hA' (v : E) : C (α a) (A (α a) v d) = (conj (κ' d) / ε) • W b (C (α a) v) := hA v d
  simp only [bundleOperator, add_apply, ContinuousLinearMap.comp_apply, neg_apply, map_add, map_neg,
    hI', h1, smul_apply, map_smul, hA', zero_apply, map_zero, ← Complex.coe_smul] at h2
  have h3 : N b (N b (antiDeriv z a)) = (s / ε : ℂ) • W b (z a) := by
    have h4 : conj (κ' d) • (N b (N b (antiDeriv z a)) - (s / ε : ℂ) • W b (z a)) = 0 := by
      rw [← neg_eq_zero, ← h2]
      module
    exact sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_left ((map_ne_zero _).2 hd))
  refine (hN.turn_eq_zero_iff b hb _).1 ?_
  rw [map_add, ← h3, hN.turn_cube b hb, add_neg_cancel]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- At the boundary of the thin part the coordinates of normal sections are **real**, up to tangent
vectors of the curve. -/
theorem IsTurnModel.exists_real_add (hN : IsTurnModel Ω τ N W e) (hφ : IsFlatChart J' i φ U)
    (hi : MDifferentiable (𝓡 3) 𝓘(ℝ, E) i) {p : S} (hp : (t, u p) ∈ U) {b : ℂ} (hb : b ∈ Ω)
    (hI : ∀ v, chartVector (φ t) (u p) (I p v) = N b (chartVector (φ t) (u p) v)) {w : S → E}
    (hw : w ∈ normalSections u i I) (hpb : p ∈ (𝓡∂ 2).boundary S) :
    ∃ (x : Fin 3 → ℂ) (c : ℂ), (∀ k, (x k).im = 0) ∧
      chartVector (φ t) (u p) (w p) = x + c • τ b := by
  obtain ⟨m, hm, v, hv⟩ := hw.2.2 p hpb
  rw [← hm] at hp hI ⊢
  let x : Fin 3 → ℂ := chartVector (E := E) (φ t) (i m) (threefoldDeriv i m v)
  have hx (k) : (x k).im = 0 :=
    hφ.im_apply_mfderiv hp ((hφ.contMDiffAt hp).mdifferentiableAt (by simp)).hasMFDerivAt (hi m) v k
  obtain ⟨c, hc⟩ := (hN.turn_eq_zero_iff b hb (x + N b (N b x))).1 (by
    rw [map_add, hN.turn_cube b hb, add_neg_cancel])
  refine ⟨x, -c, hx, ?_⟩
  rw [hv, map_neg, hI, hI, neg_smul, ← hc]
  change -N b (N b x) = _
  abel

end BareCurves
