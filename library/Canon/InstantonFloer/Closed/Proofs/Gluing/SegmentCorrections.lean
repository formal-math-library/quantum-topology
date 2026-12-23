/-
Weighted corrections with a parameter at a solution along a segment of gradients.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexOneCorrections
import Canon.InstantonFloer.Closed.Proofs.Gluing.SectionPoint
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.TimeMap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.NearParameterLine

/-!
# Weighted corrections with a parameter

Along fixed frames, resting outside an interval, let the gradients depend on a parameter inside
that interval of times alone and let a path solve the equation at one parameter.  The small pairs
of a parameter and a path which, after a weight growing at both ends, solve the equation at that
parameter with gauge fixing at the solution are fields of decaying sections which solve the
equation near the solution, of the size of the pair and Lipschitz in it.  Where the solutions near
the given one have one line of kernel with the parameter, the small pairs have one as well.

## Main results

* `FarTopology.InstantonClosed.isWeightedCorrection_segment_zero`: zero is a correction.
* `FarTopology.InstantonClosed.exists_segmentSections`: corrections are decaying sections.
* `FarTopology.InstantonClosed.exists_segmentCorrections`: with their bounds and lines of kernel.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F : ℝ → OrientedFrame o} (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  {G : ℝ → ℝ → Form M → Form M} (hG : ∀ r t b, IsConnection b → IsConnection (G r t b))
  {R r₀ : ℝ} (hFe : ∀ t, R ≤ |t| → F t = e) (hout : ∀ r t, R ≤ |t| → G r t = G r₀ t)
  {Φ : ℕ → ℝ × (ℝ × Completion (PairFields e)) → Completion (PairFields e)}
  {Λ : ℕ → ℝ → Completion (PairFields e) →L[ℝ]
    Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
  (hΦ : ∀ k, 2 ≤ k → IsTimeMap (Φ k))
  (hΦv : ∀ k, 2 ≤ k → ∀ t r u, Φ k (t, (r, (trivialScale e).embed k u)) =
    (trivialScale e).embed k (movingTerm e F hF (hG r) t u))
  (hΦR : ∀ k, 2 ≤ k → ∀ t r x, (trivialScale e).inclusion (Φ (k + 1) (t, (r, x))) =
    Φ k (t, (r, (trivialScale e).inclusion x)))
  (hΛs : ∀ k, 2 ≤ k → ∀ j, IsBddSmooth j (Λ k))
  (hΛ : ∀ k, 2 ≤ k → ∀ t u v,
    Λ k t ((trivialScale e).embed k u) ((trivialScale e).embed k v) =
      (trivialScale e).embed k
        (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
          (bracketMap u v - formPart (bracketMap u v))))
  (hΛR : ∀ k, 2 ≤ k → ∀ t x y, (trivialScale e).inclusion (Λ (k + 1) t x y) =
    Λ k t ((trivialScale e).inclusion x) ((trivialScale e).inclusion y))
  {α β : Form M} {A : ℝ → Form M} (hA : IsPathSolution e F (G r₀) α β A)
  {n : ℕ} (hn : 3 ≤ n) {φ d : ℝ → ℝ} {δ c₀ : ℝ} (hφ : ∀ t, HasDerivAt φ (d t) t)
  (hd : ∀ j, IsBddSmooth j d) (hδ : 0 < δ) (hφδ : ∀ t, δ * |t| - c₀ ≤ φ t)
  {g : ℝ → Completion (PairFields e)} {p : ℝ →ᵇ Completion (PairFields e)}
  (hg : ∀ t, g t = (trivialScale e).embed n
    (formPart (frameHessian e (F t) (frameFields e (F t) (formField (F t) (A t) (hA.1 t)))) -
      frameHessian e (F t) (frameFields e (F t) (formField (F t) (A t) (hA.1 t)))))
  (hp : ∀ t, p t = (trivialScale e).embed n
    (frameFields e (F t) (formField (F t) (A t) (hA.1 t))))

include hΦv hn hg hp in
omit [ConnectedSpace M] in
/-- The fields of the solution solve the forced equation, so zero is a correction. -/
theorem isWeightedCorrection_segment_zero :
    IsWeakPath toCompletion (movingOrderHessian e F n) 0
        (fun t => g t - -Φ n (t, (r₀, p t))) p ∧
      IsWeightedCorrection toCompletion (movingOrderHessian e F n)
        (fun t x => -Φ n (t, (r₀ + (0 : ℝ), x))) (fun t => -Λ n t (p t)) g p φ
        (0 : ℝ →ᵇ Completion (PairFields e)) := by
  have h : IsWeakPath toCompletion (movingOrderHessian e F n) 0
      (fun t => g t - -Φ n (t, (r₀, p t))) p := by
    have hw := isWeakPath_movingPiece hF (hG r₀) hA.1 hA.2.1 hA.2.2.1 n
      (Φ := fun t x => Φ n (t, (r₀, x))) (hΦv n (by omega) · r₀ ·)
    simp only [← hg, ← hp] at hw
    exact hw
  refine ⟨h, ?_⟩
  simpa [IsWeightedCorrection] using h

include hout hFe hΦ hΦv hΦR hΛs hΛ hΛR hn hφ hd hδ hφδ hg hp in
/-- **The sections of the corrections with a parameter.** -/
theorem exists_segmentSections (hα : IsConnection α) (hβ : IsConnection β) :
    ∃ v : ℝ × (ℝ →ᵇ Completion (PairFields e)) → smoothPaths M,
      ∀ z : ℝ × (ℝ →ᵇ Completion (PairFields e)),
      IsWeightedCorrection toCompletion (movingOrderHessian e F n)
        (fun t x => -Φ n (t, (r₀ + z.1, x))) (fun t => -Λ n t (p t)) g p φ z.2 →
      (v z : PairPath M) ∈ sections e ∧
      (∀ t, (trivialScale e).embed n (pathPairFields e F (v z) t) =
        Real.exp (-φ t) • z.2 t) ∧
      ∀ t a x, deriv (fun s => A s a x) t - pathField e F (G (r₀ + z.1)) t (A t) a x +
        (pathLinearization e F (G (r₀ + z.1)) A (v z : PairPath M) t).2 a x -
          (pathRemainder e F (G (r₀ + z.1)) t (A t) ((v z : PairPath M) t)).2 a x = 0 := by
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt
  refine Classical.axiomOfChoice (r := fun (z : ℝ × (ℝ →ᵇ Completion (PairFields e)))
    (u : smoothPaths M) => IsWeightedCorrection toCompletion (movingOrderHessian e F n)
        (fun t x => -Φ n (t, (r₀ + z.1, x))) (fun t => -Λ n t (p t)) g p φ z.2 →
      (u : PairPath M) ∈ sections e ∧
      (∀ t, (trivialScale e).embed n (pathPairFields e F u t) = Real.exp (-φ t) • z.2 t) ∧
      ∀ t a x, deriv (fun s => A s a x) t - pathField e F (G (r₀ + z.1)) t (A t) a x +
        (pathLinearization e F (G (r₀ + z.1)) A (u : PairPath M) t).2 a x -
          (pathRemainder e F (G (r₀ + z.1)) t (A t) ((u : PairPath M) t)).2 a x = 0) fun z => ?_
  by_cases hw : IsWeightedCorrection toCompletion (movingOrderHessian e F n)
    (fun t x => -Φ n (t, (r₀ + z.1, x))) (fun t => -Λ n t (p t)) g p φ z.2
  swap
  · exact ⟨0, fun h => absurd h hw⟩
  let q : ℝ →ᵇ Completion (PairFields e) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => Real.exp (-φ t) • z.2 t) ((Real.continuous_exp.comp hφc.neg).smul z.2.continuous)
    (Real.exp c₀ * ‖z.2‖) fun t => by
      rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
      exact mul_le_mul (Real.exp_le_exp.2 (by linarith [hφδ t, mul_nonneg hδ.le (abs_nonneg t)]))
        (z.2.norm_coe_le_norm t) (norm_nonneg _) (Real.exp_pos _).le
  have hΦr : ∀ k, 2 ≤ k →
      IsTimeMap fun w : ℝ × Completion (PairFields e) => Φ k (w.1, (r₀ + z.1, w.2)) :=
    fun k hk => (hΦ k hk).comp ((IsTimeMap.const (r₀ + z.1)).prod IsTimeMap.position)
  obtain ⟨u, hus, huv, hue⟩ := exists_correctionSection hF (hG (r₀ + z.1)) (R := R)
    (fun t ht => hFe t (by linarith [neg_le_abs t])) (fun t ht => hFe t (ht.trans (le_abs_self t)))
    (Φ := fun k w => Φ k (w.1, (r₀ + z.1, w.2)))
    (fun k hk => (hΦr k hk).contDiff) (fun k hk => (hΦr k hk).bound)
    (fun k hk t u => hΦv k hk t _ u) (fun k hk t x => hΦR k hk t _ x) hΛs hΛ hΛR
    (⟨hA.1, hA.2.1, hA.2.2.2.1, hA.2.2.2.2⟩ : IsEndPath e α β A) hα hβ (r := R)
    (fun t ht a x => by
      rw [hA.2.2.1 t a x, pathField, pathField, pathGradient, pathGradient,
        hout (r₀ + z.1) t ht])
    hn hφ hd hδ hφδ (u₀ := p + q) (Pn := p) (gn := g)
    (v := fun t => Real.exp (-φ t) • z.2 t) hp hg (fun t => rfl)
    ⟨‖z.2‖, fun t => by
      rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, ← mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul]
      exact z.2.norm_coe_le_norm t⟩ hw
  exact ⟨u, fun _ => ⟨hus, huv, hue⟩⟩

include hF hout hFe hΦ hΦv hΦR hΛs hΛ hΛR hn hφ hd hδ hφδ hg hp in
/-- **The corrections with a parameter**: they are sections of the size of the pair of the
parameter and the weighted path, Lipschitz in it, which solve the equation at their parameter,
with one line of kernel with the parameter where the solutions near the path have one. -/
theorem exists_segmentCorrections (hα : IsConnection α) (hβ : IsConnection β)
    (hGe : ∀ u ∈ gaugeGroup M, ∀ r t B, IsConnection B →
      G r t (gaugeTransform e u B) = fun a x => star (u x) * G r t B a x * u x)
    {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    (hline : ∀ r, |r - r₀| ≤ ρ₁ → ∀ u ∈ gaugeGroup M, ∀ B,
      IsPathSolution e F (G r) α (gaugeTransform e u β) B →
      (∀ t i x, ‖B t i x - A t i x‖ ≤ ρ₁) →
      ∃ (τ₀ : ℝ) (k : PairPath M), k ∈ sections e ∧ (τ₀ ≠ 0 ∨ k ≠ 0) ∧
        parametrisedLinearization e (fun _ => F) G r B τ₀ k = 0 ∧
        ∀ τ, ∀ l ∈ sections e, parametrisedLinearization e (fun _ => F) G r B τ l = 0 →
          ∃ s : ℝ, τ = s * τ₀ ∧ l = s • k) :
    ∃ (v : ℝ × (ℝ →ᵇ Completion (PairFields e)) → smoothPaths M) (C ρ₀ Ha : ℝ),
      0 ≤ C ∧ 0 < ρ₀ ∧ (∀ t i x, ‖A t i x‖ ≤ Ha) ∧
      (∀ z : ℝ × (ℝ →ᵇ Completion (PairFields e)),
        IsWeightedCorrection toCompletion (movingOrderHessian e F n)
          (fun t x => -Φ n (t, (r₀ + z.1, x))) (fun t => -Λ n t (p t)) g p φ z.2 →
        (v z : PairPath M) ∈ sections e ∧
        (∀ t, (trivialScale e).embed n (pathPairFields e F (v z) t) =
          Real.exp (-φ t) • z.2 t) ∧
        (∀ t a x, deriv (fun s => A s a x) t - pathField e F (G (r₀ + z.1)) t (A t) a x +
          (pathLinearization e F (G (r₀ + z.1)) A (v z : PairPath M) t).2 a x -
            (pathRemainder e F (G (r₀ + z.1)) t (A t) ((v z : PairPath M) t)).2 a x = 0) ∧
        (∀ t x, ‖((v z : PairPath M) t).1 x‖ ≤ C * ‖z‖ * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i ((v z : PairPath M) t).1 x‖ ≤ C * ‖z‖ * Real.exp (-δ * |t|) ∧
            ‖((v z : PairPath M) t).2 i x‖ ≤ C * ‖z‖) ∧
        (‖z‖ ≤ ρ₀ → ∃ (τ₀ : ℝ) (k : PairPath M), k ∈ sections e ∧ (τ₀ ≠ 0 ∨ k ≠ 0) ∧
          pathLinearization e F (G (r₀ + z.1)) (fun t => A t + ((v z : PairPath M) t).2) k +
              timeBracket (fun t => ((v z : PairPath M) t).1) k +
            τ₀ • parameterColumn e (fun _ => F) G (r₀ + z.1)
              (fun t => A t + ((v z : PairPath M) t).2) = 0 ∧
          ∀ τ, ∀ l ∈ sections e,
            pathLinearization e F (G (r₀ + z.1)) (fun t => A t + ((v z : PairPath M) t).2) l +
                timeBracket (fun t => ((v z : PairPath M) t).1) l +
              τ • parameterColumn e (fun _ => F) G (r₀ + z.1)
                (fun t => A t + ((v z : PairPath M) t).2) = 0 →
            ∃ s : ℝ, τ = s * τ₀ ∧ l = s • k)) ∧
      ∀ z z' : ℝ × (ℝ →ᵇ Completion (PairFields e)),
        IsWeightedCorrection toCompletion (movingOrderHessian e F n)
          (fun t x => -Φ n (t, (r₀ + z.1, x))) (fun t => -Λ n t (p t)) g p φ z.2 →
        IsWeightedCorrection toCompletion (movingOrderHessian e F n)
          (fun t x => -Φ n (t, (r₀ + z'.1, x))) (fun t => -Λ n t (p t)) g p φ z'.2 →
        ∀ t x, ‖((v z : PairPath M) t).1 x - ((v z' : PairPath M) t).1 x‖ ≤
            C * ‖z - z'‖ * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i ((v z : PairPath M) t).1 x - e.deriv i ((v z' : PairPath M) t).1 x‖ ≤
              C * ‖z - z'‖ * Real.exp (-δ * |t|) ∧
            ‖((v z : PairPath M) t).2 i x - ((v z' : PairPath M) t).2 i x‖ ≤
              C * ‖z - z'‖ := by
  obtain ⟨v, hv⟩ := exists_segmentSections hF hG hFe hout hΦ hΦv hΦR hΛs hΛ hΛR hA hn hφ hd hδ
    hφδ hg hp hα hβ
  have hfix : ∀ t, R ≤ |t| → ∀ s, R ≤ |s| → F t = F s := fun t ht s hs =>
    (hFe t ht).trans (hFe s hs).symm
  obtain ⟨C, hC, hb⟩ := exists_norm_le_weighted_pathPairFields hF
    (R₀ := R) (fun t ht => hfix t (by linarith [neg_le_abs t]) _ (by simpa using le_abs_self R))
    (fun t ht => hfix t (ht.trans (le_abs_self t)) _ (le_abs_self R)) hn hδ.le hφδ
  obtain ⟨Ha, -, hHa⟩ := exists_bound_isEndPath
    (⟨hA.1, hA.2.1, hA.2.2.2.1, hA.2.2.2.2⟩ : IsEndPath e α β A) hα hβ
  obtain ⟨ρk, hρk, hker⟩ := exists_radius_parameterLine hGe hF hFe hα hβ hδ hρ₁ Ha
  refine ⟨v, C, min ρ₁ (ρk / (C + 1)), Ha, hC, by positivity, fun t i x => (hHa t i x).1,
    fun z hz => ?_, fun z z' hz hz' t x => ?_⟩
  · obtain ⟨hs, hm, he⟩ := hv z hz
    have hsize : ∀ t x, ‖((v z : PairPath M) t).1 x‖ ≤ C * ‖z‖ * Real.exp (-δ * |t|) ∧
        ∀ i, ‖e.deriv i ((v z : PairPath M) t).1 x‖ ≤ C * ‖z‖ * Real.exp (-δ * |t|) ∧
          ‖((v z : PairPath M) t).2 i x‖ ≤ C * ‖z‖ := fun t x => by
      have hz2 := norm_snd_le z
      obtain ⟨h1, h2⟩ := (hb (v z) (v z) z.2 z.2 hm hm t x).1
      exact ⟨h1.trans (by gcongr), fun i =>
        ⟨(h2 i).1.trans (by gcongr), (h2 i).2.1.trans (by gcongr)⟩⟩
    refine ⟨hs, hm, he, hsize, fun hρ => hker A hA.1 hA.2.1 hA.2.2.2.1 hA.2.2.2.2
      (fun t i x => (hHa t i x).1) _ _ hs (C * ‖z‖) ?_ hsize he fun u hu B hB hnear =>
        hline _ ?_ u hu B hB hnear⟩
    · refine (mul_le_mul_of_nonneg_left (hρ.trans (min_le_right _ _)) hC).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [hρk.le]
    · rw [add_sub_cancel_left, ← Real.norm_eq_abs]
      exact (norm_fst_le z).trans (hρ.trans (min_le_left _ _))
  · have hz2 : ‖z.2 - z'.2‖ ≤ ‖z - z'‖ := norm_snd_le (z - z')
    obtain ⟨h1, h2⟩ := (hb (v z) (v z') z.2 z'.2 (hv z hz).2.1 (hv z' hz').2.1 t x).2
    exact ⟨h1.trans (by gcongr), fun i =>
      ⟨(h2 i).1.trans (by gcongr), (h2 i).2.1.trans (by gcongr)⟩⟩

end FarTopology.InstantonClosed

end
