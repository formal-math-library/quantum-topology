/-
The linearised equation with the parameter at a solution on a segment, as bounded paths.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentPiece
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.TimeMap

/-!
# The linearised equation with the parameter at a solution on a segment

The fields of an order along a segment of two coefficients have, at the fields of a solution, a
derivative in the position and one in the parameter which are bounded paths, the second zero far
out.  Where the solution is transversely cut out with the parameter and has one line of kernel
with it, the linearised equation with this column is onto bounded paths and has one line of
solutions: the fields of a kernel pair.  This is what the weighted bordered inverse and the curve
of solutions with a parameter take.

## Main results

* `FarTopology.InstantonClosed.exists_timeMap_border`: the two bounded paths.
* `FarTopology.InstantonClosed.exists_twoSegmentPieceBorder`: onto, with one line of solutions.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- **The linearised terms along a bounded path**: the derivative of a time map of the parameter
and the position in the position less a bounded bilinear term, and that in the parameter. -/
theorem exists_timeMap_border {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ : ℝ × (ℝ × X) → X} (hΦ : IsTimeMap Φ) {Λ : ℝ → X →L[ℝ] X →L[ℝ] X}
    (hΛ : ∀ j, IsBddSmooth j Λ) (r₀ : ℝ) (p : ℝ →ᵇ X) :
    ∃ (B : ℝ →ᵇ (X →L[ℝ] X)) (col : ℝ →ᵇ X),
      (∀ t, B t = (fderiv ℝ (fun y => -Φ (t, y)) (r₀, p t)).comp
        (ContinuousLinearMap.inr ℝ ℝ X) + -Λ t (p t)) ∧
      (∀ t, col t = fderiv ℝ (fun y => -Φ (t, y)) (r₀, p t) (1, 0)) ∧
      (∀ t v, B t v = -(fderiv ℝ (fun x => Φ (t, (r₀, x))) (p t) v + Λ t (p t) v)) ∧
      ∀ t, col t = -fderiv ℝ Φ (t, (r₀, p t)) (0, (1, 0)) := by
  have hd : ∀ z, HasFDerivAt Φ (fderiv ℝ Φ z) z := fun z =>
    ((hΦ.contDiff.differentiable (by simp)) z).hasFDerivAt
  have hneg : ∀ t y, fderiv ℝ (fun w => -Φ (t, w)) y =
      -(fderiv ℝ Φ (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × X)) := fun t y =>
    ((hd (t, y)).comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))).neg.fderiv
  have hslice : ∀ t, fderiv ℝ (fun x => Φ (t, (r₀, x))) (p t) = (fderiv ℝ Φ (t, (r₀, p t))).comp
      ((ContinuousLinearMap.inr ℝ ℝ (ℝ × X)).comp (ContinuousLinearMap.inr ℝ ℝ X)) := fun t =>
    ((hd (t, (r₀, p t))).comp (p t) ((hasFDerivAt_const t (p t)).prodMk
      ((hasFDerivAt_const r₀ (p t)).prodMk (hasFDerivAt_id (p t))))).fderiv.trans (by ext; simp)
  obtain ⟨C, hC⟩ := hΦ.fderiv.bound 0 (max |r₀| ‖p‖)
  let D : ℝ →ᵇ ((ℝ × (ℝ × X)) →L[ℝ] X) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => fderiv ℝ Φ (t, (r₀, p t)))
    (hΦ.fderiv.contDiff.continuous.comp
      (continuous_id.prodMk (continuous_const.prodMk p.continuous))) C fun t => by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ Φ) (x := (t, (r₀, p t)))]
      exact hC _ (max_le_max le_rfl (p.norm_coe_le_norm t))
  obtain ⟨hΛc, C', hC'⟩ := hΛ 0
  let L : ℝ →ᵇ (X →L[ℝ] X) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => Λ t (p t)) (hΛc.clm_apply p.continuous) (max C' 0 * ‖p‖) fun t =>
      ((Λ t).le_opNorm _).trans (mul_le_mul ((hC' t).trans (le_max_left _ _))
        (p.norm_coe_le_norm t) (norm_nonneg _) (le_max_right _ _))
  refine ⟨-(((ContinuousLinearMap.compL ℝ X (ℝ × (ℝ × X)) X).flip
      ((ContinuousLinearMap.inr ℝ ℝ (ℝ × X)).comp
        (ContinuousLinearMap.inr ℝ ℝ X))).compLeftContinuousBounded ℝ D + L),
    -((ContinuousLinearMap.apply ℝ X ((0, (1, 0)) : ℝ × (ℝ × X))).compLeftContinuousBounded ℝ D),
    fun t => ?_, fun t => ?_, fun t v => ?_, fun t => rfl⟩
  · rw [hneg]
    ext v
    simp [D, L]
    abel
  · rw [hneg]
    rfl
  · rw [hslice]
    rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {e' : OrientedFrame o} {P' : PerturbationFamily e'}
  {F : ℝ → OrientedFrame o}
  (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ}
  {σ : ℝ × ℝ → P.Element} (hσ : ContDiff ℝ ∞ σ) (hσa : ∀ r t, a ≤ |t| → σ (r, t) = π)
  {σ' : ℝ × ℝ → P'.Element} (hσ' : ContDiff ℝ ∞ σ') (hσ'a : ∀ r t, a ≤ |t| → σ' (r, t) = 0)
  {G : ℝ → ℝ → Form M → Form M}
  (hG : ∀ r t X, IsConnection X → G r t X = P.gradient (σ (r, t)) X +
    matForm (cofactorField e' e) (P'.gradient (σ' (r, t)) (matForm (e.transition e') X)))
  (ha : 0 ≤ a) (hFe : ∀ t, a ≤ |t| → F t = e) {δ : ℝ}
  (hδ : IsShift P π δ) {α β : Form M} (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
  (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β)
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {r₀ : ℝ} {A : ℝ → Form M}
  (hA : IsPathSolution e F (G r₀) α β A)

include hF hσ hσa hσ' hσ'a hG ha hFe hδ hα hβ hM hA

/-- **The linearised equation with the parameter at a solution on a segment** in an order: two
bounded paths, the column zero far out, onto, with the line of solutions of a kernel pair. -/
theorem exists_twoSegmentPieceBorder
    (hreg : ∀ w ∈ sections e, ∃ τ : ℝ, ∃ u ∈ sections e, ∀ t,
      (parametrisedLinearization e (fun _ => F) G r₀ A τ u t).2 = (w t).2)
    (hline : ∃ (τ₀ : ℝ) (v : PairPath M), v ∈ sections e ∧ (τ₀ ≠ 0 ∨ v ≠ 0) ∧
      parametrisedLinearization e (fun _ => F) G r₀ A τ₀ v = 0 ∧
      ∀ τ, ∀ u ∈ sections e, parametrisedLinearization e (fun _ => F) G r₀ A τ u = 0 →
        ∃ r : ℝ, τ = r * τ₀ ∧ u = r • v)
    {n : ℕ} {Φ : ℝ × (ℝ × Completion (PairFields e)) → Completion (PairFields e)}
    (hΦ : IsTimeMap Φ)
    {Λ : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hΛ : ∀ j, IsBddSmooth j Λ) {p : ℝ →ᵇ Completion (PairFields e)}
    (hp : ∀ t, p t = (trivialScale e).embed n
      (frameFields e (F t) (formField (F t) (A t) (hA.1 t))))
    (hlin : ∀ t (v : PairFields e),
      fderiv ℝ (fun x => Φ (t, (r₀, x)))
          ((trivialScale e).embed n (frameFields e (F t) (formField (F t) (A t) (hA.1 t))))
          ((trivialScale e).embed n v) +
        Λ t ((trivialScale e).embed n (frameFields e (F t) (formField (F t) (A t) (hA.1 t))))
          ((trivialScale e).embed n v) =
        (trivialScale e).embed n (-movingPathTerm P P' F hF (fun s => σ (r₀, s))
          (fun s => σ' (r₀, s)) t (hA.1 t) v))
    (hcol : ∀ t, ∃ hY : IsConnection fun i x =>
        deriv (fun q => pathField e F (G q) t (A t) i x) r₀,
      fderiv ℝ Φ
          (t, (r₀, (trivialScale e).embed n
            (frameFields e (F t) (formField (F t) (A t) (hA.1 t))))) (0, (1, 0)) =
        (trivialScale e).embed n (frameFields e (F t) (formField (F t) _ hY)))
    (hfar : ∀ t y, a < |t| → fderiv ℝ Φ (t, y) (0, (1, 0)) = 0) :
    ∃ (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (col : ℝ →ᵇ Completion (PairFields e)) (τ₀ : ℝ) (u : smoothPaths M)
      (k : ℝ →ᵇ Completion (PairFields e)),
      (∀ t, B t = (fderiv ℝ (fun y => -Φ (t, y)) (r₀, p t)).comp
        (ContinuousLinearMap.inr ℝ ℝ (Completion (PairFields e))) + -Λ t (p t)) ∧
      (∀ t, col t = fderiv ℝ (fun y => -Φ (t, y)) (r₀, p t) (1, 0)) ∧
      (∀ t, a + 1 ≤ |t| → col t = 0) ∧
      (∀ f : ℝ →ᵇ Completion (PairFields e), ∃ z : ℝ × (ℝ →ᵇ Completion (PairFields e)),
        IsWeakPath toCompletion (movingOrderHessian e F n) B ⇑(f - z.1 • col) z.2) ∧
      (u : PairPath M) ∈ sections e ∧ (τ₀ ≠ 0 ∨ u ≠ 0) ∧
      parametrisedLinearization e (fun _ => F) G r₀ A τ₀ u = 0 ∧
      (∀ t, k t = (trivialScale e).embed n (pathPairFields e F u t)) ∧
      IsWeakPath toCompletion (movingOrderHessian e F n) B ⇑(-(τ₀ • col)) k ∧
      ∀ z : ℝ × (ℝ →ᵇ Completion (PairFields e)),
        IsWeakPath toCompletion (movingOrderHessian e F n) B ⇑(-(z.1 • col)) z.2 →
          ∃ c : ℝ, z = c • (τ₀, k) := by
  obtain ⟨B, col, hB, hc, hBv, hcv⟩ := exists_timeMap_border hΦ hΛ r₀ p
  have hbd : IsBddPairPath e fun t => (0, A t) := by
    simpa using isBddPairPath_sub_of_ends hA.1 hA.2.1 hA.2.2.2.1 hA.2.2.2.2 hα.1.1 hβ.1.1
      isConnection_trivial
  have hs := parameterColumn_twoSegment_mem_sections hF hσ hσa hσ' hσ'a hG ha hFe r₀ hA.1 hbd
  let cc : smoothPaths M :=
    ⟨parameterColumn e (fun _ => F) G r₀ A, ⟨⟨hs.1, hs.2.1⟩, hs.2.2.1⟩⟩
  obtain ⟨honto, τ₀, u, k, hu, hne, hker, hk, hkw, huniq⟩ :=
    exists_twoSegmentPiece hF hσ hσa hσ' hσ'a hG ha hFe hδ hα hβ hM hA hreg hline (c := cc) rfl
      (n := n) (B' := B) (fun t v => by
        rw [hBv, hp, hlin, map_neg, neg_neg])
      (col := col) fun t => by
        obtain ⟨hY, hd⟩ := hcol t
        rw [hcv, hp, hd, ← map_neg, ← map_neg]
        refine congrArg _ (congrArg (frameFields e (F t)) (toPair_injective ?_))
        rw [map_neg, toPair_formField, toPair_smoothField]
        rfl
  refine ⟨B, col, τ₀, u, k, hB, hc, fun t ht => ?_, fun f => ?_, hu, hne, hker, hk, hkw,
    fun z hz => ?_⟩
  · rw [hcv, hfar t _ (lt_of_lt_of_le (lt_add_one a) ht), neg_zero]
  · obtain ⟨τ, v, hv⟩ := honto f
    exact ⟨(τ, v), hv⟩
  · obtain ⟨r, h1, h2⟩ := huniq z.1 z.2 hz
    exact ⟨r, Prod.ext h1 h2⟩

end FarTopology.InstantonClosed

end
