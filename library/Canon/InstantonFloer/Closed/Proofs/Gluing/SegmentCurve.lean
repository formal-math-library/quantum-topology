/-
The curve of solutions through a point of the moduli space of a contraction at fixed frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexOneCurve
import Canon.InstantonFloer.Closed.Proofs.Gluing.ParameterPointMap
import Canon.InstantonFloer.Closed.Proofs.Gluing.PathCurveReadings
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentCorrections
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentGluedSolutions
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentNearLine
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentNeighbourhood
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentPieceBorder
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentPointRegular
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentReadingFunctional
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedOrders
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityOperator
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParameterCurve
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.WeightedBorder

/-!
# The curve through a point of the moduli space of a contraction at fixed frames

At a point of the moduli space let a kernel pair of a parameter and a path be given and a reading,
a multiple of the parameter plus a pairing with forms orthogonal to the orbits, which is positive
on the pair and injective near the point.  The small weighted corrections with a parameter form a
curve through the point which fills its neighbourhood.  The parameter is differentiable along it,
the readings by forms orthogonal to the orbit and the phases are, against every frame, and at the
point the derivatives are a positive multiple of the pair.

## Main results

* `FarTopology.InstantonClosed.exists_segmentCurve`: the curve with its derivatives.
-/

open Set Filter Topology UniformSpace MeasureTheory InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The pairing with a continuous path of forms of compact support is continuous for compact
convergence. -/
theorem continuous_integral_l2Inner_pathForm {h : ℝ → Form M}
    (hh : ∀ a, Continuous fun q : ℝ × M => h q.1 a q.2) {L : ℝ} (hhs : ∀ t, L < |t| → h t = 0) :
    Continuous fun F : C(ℝ × M, Fin 3 → ℍ[ℝ]) => ∫ t, l2Inner e (pathForm F t) (h t) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  have heq : ∀ F : C(ℝ × M, Fin 3 → ℍ[ℝ]), ∫ t, l2Inner e (pathForm F t) (h t) =
      ∫ t in -|L|..|L|, l2Inner e (pathForm F t) (h t) := fun F => by
    rw [intervalIntegral.integral_of_le (neg_le_self (abs_nonneg L)),
      ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
    have : L < |t| := by
      by_contra hle
      exact ht (abs_le.1 ((not_lt.1 hle).trans (le_abs_self L)))
    simp [hhs t this, l2Inner]
  simp only [heq]
  have hint : Continuous fun f : C(M, ℝ) => ∫ x, f x ∂Manifold.frameVolume e.toFun := by
    refine (LipschitzWith.of_dist_le_mul (K := ((Manifold.frameVolume e.toFun).real univ).toNNReal)
      fun f g => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, ← integral_sub
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      Real.coe_toNNReal _ measureReal_nonneg, mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall (f - g).norm_coe_le_norm)
  have hev : Continuous fun z : (C(ℝ × M, Fin 3 → ℍ[ℝ]) × ℝ) × M => z.1.1 (z.1.2, z.2) :=
    ContinuousEval.continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hg : Continuous fun z : (C(ℝ × M, Fin 3 → ℍ[ℝ]) × ℝ) × M =>
      ∑ a, ⟪z.1.1 (z.1.2, z.2) a, h z.1.2 a z.2⟫ :=
    continuous_finsetSum _ fun a _ => ((continuous_apply a).comp hev).inner
      ((hh a).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  set g : C((C(ℝ × M, Fin 3 → ℍ[ℝ]) × ℝ) × M, ℝ) := ⟨_, hg⟩ with hgdef
  have hu : Continuous fun p : C(ℝ × M, Fin 3 → ℍ[ℝ]) × ℝ =>
      ∫ x, g.curry p x ∂Manifold.frameVolume e.toFun := hint.comp g.curry.continuous
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (F : C(ℝ × M, Fin 3 → ℍ[ℝ])) t => l2Inner e (pathForm F t) (h t))
    (hu.congr fun p => rfl) _ _

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] in
/-- A continuous path of forms of compact support is bounded. -/
theorem exists_norm_le_of_support {h : ℝ → Form M}
    (hh : ∀ a, Continuous fun q : ℝ × M => h q.1 a q.2) {L : ℝ} (hhs : ∀ t, L < |t| → h t = 0) :
    ∃ C, ∀ t a y, ‖h t a y‖ ≤ C := by
  choose C hC using fun a => ((isCompact_Icc (a := -|L|) (b := |L|)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn (hh a).continuousOn
  refine ⟨∑ a, |C a|, fun t a y => le_trans ?_ (Finset.single_le_sum (f := fun a => |C a|)
    (fun a _ => abs_nonneg _) (Finset.mem_univ a))⟩
  by_cases ht : |t| ≤ |L|
  · exact (hC a (t, y) ⟨abs_le.1 ht, mem_univ y⟩).trans (le_abs_self _)
  · simp [hhs t ((le_abs_self L).trans_lt (not_le.1 ht))]

omit [T2Space M] in
/-- Paths whose products with a path of forms of compact support differ at each time by those of
a third up to `ε` have pairings which differ by that of the third up to twice the support times
`ε`. -/
theorem abs_integral_l2Inner_sub_sub_le {h V V' D : ℝ → Form M}
    (hh : ∀ a, Continuous fun q : ℝ × M => h q.1 a q.2) {L : ℝ} (hhs : ∀ t, L < |t| → h t = 0)
    (hV : ∀ a, Continuous fun q : ℝ × M => V q.1 a q.2)
    (hV' : ∀ a, Continuous fun q : ℝ × M => V' q.1 a q.2)
    (hD : ∀ a, Continuous fun q : ℝ × M => D q.1 a q.2) {ε : ℝ}
    (hε : ∀ t, |l2Inner e (V t) (h t) - l2Inner e (V' t) (h t) - l2Inner e (D t) (h t)| ≤ ε) :
    |(∫ t, l2Inner e (V t) (h t)) - (∫ t, l2Inner e (V' t) (h t)) -
      ∫ t, l2Inner e (D t) (h t)| ≤ 2 * |L| * ε := by
  have hout : ∀ {W : ℝ → Form M} {t : ℝ}, t ∉ Icc (-|L|) |L| → l2Inner e (W t) (h t) = 0 :=
    fun ht => by
      simp [hhs _ (lt_of_not_ge fun hle => ht (abs_le.1 (hle.trans (le_abs_self L)))), l2Inner]
  have hint : ∀ {W : ℝ → Form M}, (∀ a, Continuous fun q : ℝ × M => W q.1 a q.2) →
      Integrable fun t => l2Inner e (W t) (h t) := fun hW =>
    (continuous_l2Inner_family (f := e) hW hh).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := -|L|) (b := |L|)) fun t ht => hout ht)
  have h12 : Integrable fun t => l2Inner e (V t) (h t) - l2Inner e (V' t) (h t) :=
    (hint hV).sub (hint hV')
  rw [← integral_sub (hint hV) (hint hV'), ← integral_sub h12 (hint hD),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-|L|) |L|) fun t ht => by
      rw [hout ht, hout ht, hout ht, sub_self, sub_self], ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun t _ => hε t).trans ?_
  rw [Real.volume_real_Icc_of_le (neg_le_self (abs_nonneg L))]
  exact le_of_eq (by ring)

variable [ConnectedSpace M] {e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {F : ℝ → OrientedFrame o} (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
  {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  (hT : 1 ≤ T) {ρ : ℝ × ℝ → P.Element} (hρ : ContDiff ℝ ∞ ρ)
  (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i) (hρout : ∀ r t, T + 1 ≤ |t| → ρ (r, t) = 0)
  (hFe : ∀ t, T + 1 ≤ |t| → F t = e)
  {δ : ℝ} (hδ : IsShift P π δ) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
  (hπ : IsSmall P π) {f : Form M → ℝ}
  (hadd : ∀ A A' D (n : ℤ), IsPath A A' D →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (D t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hreg : IsRegularContraction H K T c fun _ => F)
  (hrest : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
    ∀ t, deriv (fun s => ρ (s, t)) r = 0)
  {d : OrientationData P π} {a z : IrreducibleCriticalClass P π}
  (hgood : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) → ∀ g ∈ gaugeGroup M, ∀ B,
    IsPathSolution e F (contractionGradient H K T c r) (d.rep a) (gaugeTransform e g (d.rep z))
        B →
      pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0 →
        pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) = 0 ∧ ∀ u ∈ sections e,
          pathLinearization e F (contractionGradient H K T c r) B u = 0 → u = 0)

include hF hT hρ hc hρout hFe hδ hM hπ hadd hinv hreg hrest hgood

set_option maxHeartbeats 800000 in
-- the fields on the completions unfold slowly
/-- **The sections of the curve through a point**: decaying sections along a parameter which give
an injective curve of points onto a neighbourhood, with differentiable parameters and with forms
differentiable in the supremum, near a positive multiple of the kernel pair. -/
theorem exists_segmentCurveSections (x : parametrisedModuli H K T c (fun _ => F) d a z) {τ : ℝ}
    {k : PairPath M} (hk : k ∈ sections e)
    (hker : parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) x.1.1
      (pathForm x.1.2) τ k = 0)
    {b : ℝ} {h : ℝ → Form M} (hhc : ∀ i, Continuous fun q : ℝ × M => h q.1 i q.2)
    (hh : ∀ t, IsConnection (h t)) {L : ℝ} (hhs : ∀ t, L < |t| → h t = 0)
    (horth : ∀ t (ψ : M → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
      l2Inner e (covDeriv (F t) (pathForm x.1.2 t) ψ) (h t) = 0)
    (hpos : 0 < b * τ + ∫ t, l2Inner e (k t).2 (h t))
    {U : Set (parametrisedModuli H K T c (fun _ => F) d a z)} (hU : U ∈ 𝓝 x)
    (hinj : InjOn (fun y : parametrisedModuli H K T c (fun _ => F) d a z =>
      b * y.1.1 + ∫ t, l2Inner e (pathForm y.1.2 t) (h t)) U) :
    ∃ (G : ℝ → parametrisedModuli H K T c (fun _ => F) d a z) (v : ℝ → PairPath M) (q δ₁ C : ℝ)
      (ν ζ : ℝ → ℝ) (β : ℝ → ℝ × M →ᵇ (Fin 3 → ℍ[ℝ])) (βk : ℝ × M →ᵇ (Fin 3 → ℍ[ℝ])),
      0 < q ∧ 0 < δ₁ ∧ 0 ≤ C ∧ Tendsto ζ (𝓝 0) (𝓝 0) ∧ ζ 0 = 0 ∧
      ContinuousOn G (Icc (-1) 1) ∧ InjOn G (Icc (-1) 1) ∧ G 0 = x ∧
      (∀ ε > 0, G '' Ioo (-ε) ε ∈ 𝓝 x) ∧ (∀ t y i, βk (t, y) i = q • (k t).2 i y) ∧
      (∀ r ∈ Icc (-1 : ℝ) 1, v r ∈ sections e ∧ (∀ t y i, β r (t, y) i = (v r t).2 i y) ∧
        (∃ u : ℝ → M → ℍ[ℝ], IsSmoothFamily u ∧ (∀ t, u t ∈ gaugeGroup M) ∧
          (∀ t y, HasDerivAt (fun s => u s y) (-(v r t).1 y * u t y) t) ∧
          (∀ y, Tendsto (fun t => u t y) atBot (𝓝 1)) ∧
          ∀ t y i, (G r).1.2 (t, y) i =
            gaugeTransform (F t) (u t) (pathForm x.1.2 t + (v r t).2) i y) ∧
        0 ≤ ζ r ∧ ∀ t y, ‖(v r t).1 y‖ ≤ ζ r * Real.exp (-δ₁ * |t|) ∧
          ∀ i, ‖e.deriv i (v r t).1 y‖ ≤ ζ r * Real.exp (-δ₁ * |t|)) ∧
      ∀ r ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun s => (G s).1.1) (ν r) r ∧
        |ν r - q * τ| ≤ C * |r| ∧
        (∃ L', HasDerivAt β L' r ∧ ‖L' - βk‖ ≤ C * |r|) ∧
        ∃ C', ∀ᶠ s in 𝓝 r, ∀ t y,
          ‖(v s t).1 y - (v r t).1 y‖ ≤ C' * |s - r| * Real.exp (-δ₁ * |t|) ∧
          ∀ i, ‖e.deriv i (v s t).1 y - e.deriv i (v r t).1 y‖ ≤
              C' * |s - r| * Real.exp (-δ₁ * |t|) ∧
            ‖(v s t).2 i y - (v r t).2 i y‖ ≤ C' * |s - r| := by
  obtain ⟨g₀, hg₀, hsol⟩ := exists_isPathSolution_pathForm x
  set A := pathForm x.1.2
  set r₀ := x.1.1
  set G := contractionGradient H K T c
  have hα : d.rep a ∈ criticalSet P π ∧ IsIrreducible e (d.rep a) :=
    ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩
  have hβ : gaugeTransform e g₀ (d.rep z) ∈ criticalSet P π ∧
      IsIrreducible e (gaugeTransform e g₀ (d.rep z)) :=
    ⟨gaugeTransform_mem_criticalSet P π hg₀ (rep_mem_criticalSet d z),
      isIrreducible_gaugeTransform (isIrreducible_rep d z) hg₀⟩
  obtain ⟨hr₀, A', -, -, -, hline, hA'⟩ := x.2
  obtain rfl : A' = A := funext fun t => funext fun i => funext fun y => (hA' t y i).symm
  -- the fields of the segment
  obtain ⟨σ, σ', hσ, hσ', hGσ, hfar, -⟩ := exists_twoGradient_contraction H K hT hρ hc hρout
  have hGc : ∀ r t X, IsConnection X → IsConnection (G r t X) := fun r t X hX => by
    rw [show G r t X = _ from hGσ r t X hX]
    exact isConnection_twoGradient P P' _ _ hX
  have hR : (0 : ℝ) ≤ T + 2 := by linarith
  have hFe' : ∀ t, T + 2 ≤ |t| → F t = e := fun t ht => hFe t (by linarith)
  have hσR : ∀ r t, T + 2 ≤ |t| → σ (r, t) = π := fun r t ht => (hfar r t (by linarith)).1
  have hσ'R : ∀ r t, T + 2 ≤ |t| → σ' (r, t) = 0 := fun r t ht => (hfar r t (by linarith)).2
  have hout : ∀ r t, T + 2 ≤ |t| → G r t = G r₀ t := fun r t ht => by
    have hc0 : ∀ s, c s t = 0 := fun s => funext fun i => by
      rw [hc, hρout s t (by linarith)]; rfl
    simp only [G, contractionGradient_of_lt (H := H) (K := K) (by linarith) _
      (by linarith : T + 1 < |t|) (hc0 _)]
  obtain ⟨Φ, Λ, hd⟩ := exists_twoSegmentFieldData hF hσ hσ' hGσ hGc hFe' hσR hσ'R
  obtain ⟨hΦ, -, hΛs, -, -, -, -, hfar3, hlin, hcolΦ⟩ := hd 3 (by norm_num)
  obtain ⟨hΦd, hΦD, hLip⟩ := exists_lipschitz_segmentMaps hΦ (hΛs 0)
  -- the piece
  have hFl : ∀ t, t ≤ -(T + 2) → F t = e := fun t ht => hFe' t ((le_neg.2 ht).trans (neg_le_abs t))
  have hFr : ∀ t, T + 2 ≤ t → F t = e := fun t ht => hFe' t (ht.trans (le_abs_self t))
  obtain ⟨hpc, Cp, hCp⟩ := isBddFieldPath_endPath hF hFl hFr
    (⟨hsol.1, hsol.2.1, hsol.2.2.2.1, hsol.2.2.2.2⟩ :
      IsEndPath e (d.rep a) (gaugeTransform e g₀ (d.rep z)) A) hα.1.1 hβ.1.1 3 0
  obtain ⟨p, hp⟩ : ∃ p : ℝ →ᵇ Completion (PairFields e), ∀ t, p t = (trivialScale e).embed 3
      (frameFields e (F t) (formField (F t) (A t) (hsol.1 t))) :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hpc Cp hCp, fun t => rfl⟩
  have hrp := isRegularPair_of_line_segment hF hT hρ hc hρout hFe hδ hM hπ hadd hreg hrest hr₀ hα
    hβ hsol (fun hmid hle => hgood r₀ hr₀ hmid g₀ hg₀ A hsol hle) hline
  obtain ⟨B, col, τ₀, u, kf, hB, hcol, hcol0, honto, hu, hne, hu0, hkf, hkw, huniq⟩ :=
    exists_twoSegmentPieceBorder hF hσ hσR hσ' hσ'R hGσ hR hFe' hδ hα hβ hM hsol hrp hline hΦ hΛs
      hp (fun t v => hlin t r₀ (hsol.1 t) v) (fun t => hcolΦ t r₀ (hsol.1 t))
      (fun t y ht => hfar3 t y ht)
  -- the reading
  obtain ⟨Q, hQ⟩ := exists_formPairing hF hhc hh hhs 3
  obtain ⟨m, hτm, hkm⟩ : ∃ m : ℝ, τ = m * τ₀ ∧ k = m • (u : PairPath M) := by
    obtain ⟨τ₁, v₁, -, -, -, hone⟩ := hline
    obtain ⟨s, hs1, hs2⟩ := hone τ k hk hker
    obtain ⟨s', hs1', hs2'⟩ := hone τ₀ _ hu hu0
    have hs' : s' ≠ 0 := fun h0 => by
      rcases hne with h | h
      · exact h (by rw [hs1', h0, zero_mul])
      · exact h (Subtype.ext (by rw [hs2', h0, zero_smul]; rfl))
    exact ⟨s / s', by rw [hs1, hs1']; field_simp,
      by rw [hs2, hs2', smul_smul, div_mul_cancel₀ _ hs']⟩
  let q₀ := b * τ + ∫ t, l2Inner e (k t).2 (h t)
  have hq₀ : q₀ = m * (Q kf + b * τ₀) := by
    have hi : (∫ t, l2Inner e (k t).2 (h t)) = m * Q kf := by
      rw [hQ kf u hkf, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [hkm, Pi.smul_apply, Prod.smul_snd]
      simp only [l2Inner, Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum, integral_const_mul]
    simp only [q₀, hi, hτm]
    ring
  have hm : m ≠ 0 := fun h0 => hpos.ne' (hq₀.trans (by rw [h0, zero_mul]))
  have hQ0 : Q kf + b * τ₀ ≠ 0 := fun h0 => hpos.ne' (hq₀.trans (by rw [h0, mul_zero]))
  obtain ⟨δ₀, hδ₀, hweight⟩ := exists_weightedBorder
    (continuous_movingOrderHessian e F hF 3) B col hcol0 honto (z₀ := (τ₀, kf)) hkw huniq Q b hQ0
  obtain ⟨δ₁, hδ₁, hδ₁', hδ₁₁⟩ : ∃ δ₁ > 0, δ₁ < δ₀ ∧ δ₁ < 1 :=
    ⟨min δ₀ 1 / 2, by positivity, by linarith [min_le_left δ₀ 1], by linarith [min_le_right δ₀ 1]⟩
  obtain ⟨Bw, colw, W, R, hBw, hcolw, hW, hR', hR01⟩ := hweight δ₁ hδ₁.le hδ₁'
  -- the corrections
  let φ : ℝ → ℝ := fun t => δ₁ * Real.log (Real.cosh t)
  have hφ : ∀ t, HasDerivAt φ (δ₁ * Real.tanh t) t := fun t =>
    (hasDerivAt_log_cosh t).const_mul δ₁
  have hdφ : ∀ j, IsBddSmooth j fun t => δ₁ * Real.tanh t := fun j =>
    (isBddSmooth_tanh j).map (δ₁ • ContinuousLinearMap.id ℝ ℝ)
  have hφδ : ∀ t, δ₁ * |t| - δ₁ * Real.log 2 ≤ φ t := fun t => by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (log_cosh_mem_Icc t).1 hδ₁.le
  obtain ⟨g, hg⟩ : ∃ g : ℝ → Completion (PairFields e), ∀ t, g t = (trivialScale e).embed 3
      (formPart (frameHessian e (F t) (frameFields e (F t) (formField (F t) (A t) (hsol.1 t)))) -
        frameHessian e (F t) (frameFields e (F t) (formField (F t) (A t) (hsol.1 t)))) :=
    ⟨_, fun t => rfl⟩
  have hΦv := fun k hk => (hd k hk).2.1
  obtain ⟨hwp, hSol0⟩ := isWeightedCorrection_segment_zero hF hGc hΦv (Λ := Λ) hsol le_rfl
    (φ := φ) hg hp
  obtain ⟨ρl, hρl, hlinel⟩ := exists_radius_line_near hF hT hρ hc hρout hFe hδ hM hπ hadd hreg
    hrest (α := d.rep a) (β := gaugeTransform e g₀ (d.rep z))
    (fun r hr hmid g hg B hB hle => by
      rw [← gaugeTransform_mul e hg₀ hg] at hB hle ⊢
      exact hgood r hr hmid _ (mul_mem_gaugeGroup hg₀ hg) B hB hle) hinv hr₀ hα hβ hsol hline
  obtain ⟨v, Cv, ρ₀, Ha, hCv, hρ₀, hHa, hv, hvd⟩ := exists_segmentCorrections hF hGc hFe' hout
    (fun k hk => (hd k hk).1) hΦv (fun k hk => (hd k hk).2.2.2.2.1) (fun k hk => (hd k hk).2.2.1)
    (fun k hk => (hd k hk).2.2.2.1) (fun k hk => (hd k hk).2.2.2.2.2.1) hsol le_rfl hφ hdφ hδ₁ hφδ
    hg hp hα.1.1 hβ.1.1
    (fun u hu r t X hX => contractionGradient_gaugeTransform H K T c hu r t hX) hρl hlinel
  let Sol : ℝ × (ℝ →ᵇ Completion (PairFields e)) → Prop := fun w =>
    IsWeightedCorrection toCompletion (movingOrderHessian e F 3)
      (fun t y => -Φ 3 (t, (r₀ + w.1, y))) (fun t => -Λ 3 t (p t)) g p φ w.2
  obtain ⟨ρ₁, hρ₁, hρ₁₀, hρ₁r⟩ : ∃ ρ₁ > 0, ρ₁ ≤ ρ₀ ∧ ρ₁ < min r₀ (1 - r₀) := by
    have h1 : 0 < min r₀ (1 - r₀) := lt_min hr₀.1 (by linarith [hr₀.2])
    exact ⟨min ρ₀ (min r₀ (1 - r₀) / 2), lt_min hρ₀ (half_pos h1), min_le_left _ _,
      (min_le_right _ _).trans_lt (half_lt_self h1)⟩
  let Wd : Set (ℝ × (ℝ →ᵇ Completion (PairFields e))) := {w | ‖w‖ ≤ ρ₁ ∧ Sol w}
  obtain ⟨Θ, hΘu, -, hΘc, hΘ0, hΘr⟩ := exists_parameterPointMap hF (R₀ := T + 2) hFe' x hg₀
    (⟨hsol.1, hsol.2.1, hsol.2.2.2.1, hsol.2.2.2.2⟩ :
      IsEndPath e (d.rep a) (gaugeTransform e g₀ (d.rep z)) A) hHa (W := Wd)
    (r := fun w => r₀ + w.1) (fun w hw => by
      have h1 := abs_le.1 (((Real.norm_eq_abs _).symm.trans_le (norm_fst_le w)).trans hw.1)
      exact ⟨by linarith [min_le_left r₀ (1 - r₀)], by linarith [min_le_right r₀ (1 - r₀)]⟩)
    ((continuous_const.add continuous_fst).continuousOn) (fun w => (v w : PairPath M)) hδ₁ hCv
    (fun w hw => (hv w hw.2).1) (fun w hw => (hv w hw.2).2.2.1)
    (fun w hw => (hv w hw.2).2.2.2.2 (hw.1.trans hρ₁₀)) (fun w hw => (hv w hw.2).2.2.2.1)
    (fun w hw w' hw' => hvd w w' hw.2 hw'.2)
  have h0 : (0 : ℝ × (ℝ →ᵇ Completion (PairFields e))) ∈ Wd :=
    ⟨by simpa using hρ₁.le, by simpa [Sol] using hSol0⟩
  have hΘx : Θ 0 = x := Subtype.ext (Prod.ext (by simpa using (hΘu 0 h0).1)
    (ContinuousMap.ext fun ⟨t, y⟩ => funext fun i => hΘ0 h0 t y i))
  obtain ⟨ρ₂, hρ₂, hρ₂₁, hρ₂U⟩ : ∃ ρ₂ > 0, ρ₂ ≤ ρ₁ ∧ ∀ w, ‖w‖ ≤ ρ₂ → Sol w → Θ w ∈ U := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hΘc 0 h0 (hΘx.symm ▸ hU))
    refine ⟨min ρ₁ (ε / 2), lt_min hρ₁ (half_pos hε), min_le_left _ _, fun w hw hs => hball
      ⟨?_, hw.trans (min_le_left _ _), hs⟩⟩
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hw.trans (min_le_right ρ₁ (ε / 2))]
  -- the curve of parameters and paths
  let rd : parametrisedModuli H K T c (fun _ => F) d a z → ℝ := fun y =>
    b * y.1.1 + ∫ t, l2Inner e (pathForm y.1.2 t) (h t)
  have hread : ∀ η > 0, ∃ ρ > 0, ∀ w w', ‖w‖ ≤ ρ → ‖w'‖ ≤ ρ → Sol w → Sol w' →
      |rd (Θ w) - rd (Θ w') - (Q.comp W (w.2 - w'.2) + b * (w.1 - w'.1))| ≤ η * ‖w - w'‖ := by
    obtain ⟨Hh, hHh⟩ := exists_norm_le_of_support hhc hhs
    obtain ⟨C', ρr, hρr, hr'⟩ := hΘr Hh
    intro η hη
    obtain ⟨ρ, hρ, hρr', hρ1, hρη⟩ : ∃ ρ > 0, ρ ≤ ρr ∧ ρ ≤ ρ₁ ∧ 2 * |L| * (|C'| * ρ) ≤ η := by
      refine ⟨min (min ρr ρ₁) (η / (2 * |L| * |C'| + 1)), by positivity,
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith [mul_comm η (2 * |L| * |C'|)]
    refine ⟨ρ, hρ, fun w w' hw hw' hs hs' => ?_⟩
    have hwd : w ∈ Wd := ⟨hw.trans hρ1, hs⟩
    have hwd' : w' ∈ Wd := ⟨hw'.trans hρ1, hs'⟩
    have hQ' : Q.comp W (w.2 - w'.2) =
        ∫ t, l2Inner e (((v w - v w' : smoothPaths M) : PairPath M) t).2 (h t) := by
      refine hQ _ _ fun t => ?_
      refine (hW _ _).trans ?_
      rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, smul_sub]
      have h1 := (hv w hs).2.1 t
      have h2 := (hv w' hs').2.1 t
      simp only [φ] at h1 h2
      rw [← h1, ← h2]
      simp [map_sub]
    simp only [rd, (hΘu w hwd).1, (hΘu w' hwd').1, hQ']
    rw [show ∀ I I' J : ℝ, b * (r₀ + w.1) + I - (b * (r₀ + w'.1) + I') - (J + b * (w.1 - w'.1)) =
      I - I' - J from fun I I' J => by ring]
    refine (abs_integral_l2Inner_sub_sub_le (ε := |C'| * ρ * ‖w - w'‖) hhc hhs
      (continuous_pathForm_apply (Θ w).1.2) (continuous_pathForm_apply (Θ w').1.2)
      (fun i => ((v w - v w' : smoothPaths M).2.1.2 i).continuous) fun t => ?_).trans ?_
    · refine (hr' t (h t) (hh t) (hHh t) (horth t) w hwd w' hwd' (hw.trans hρr')
        (hw'.trans hρr')).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C') (max_le hw hw')
        (by positivity) (abs_nonneg C')) (norm_nonneg _)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hρη (norm_nonneg _)
  have hGL : ∀ t, T + 3 ≤ |t| → ∀ r y, -Φ 3 (t, (r, y)) = -Φ 3 (t, (r₀, y)) := fun t ht r y => by
    have hd' : ∀ q, HasDerivAt (fun q => Φ 3 (t, (q, y))) 0 q := fun q => by
      have h1 := ((hΦ.contDiff.differentiable (by simp)) (t, (q, y))).hasFDerivAt.comp_hasDerivAt q
        ((hasDerivAt_const q t).prodMk ((hasDerivAt_id q).prodMk (hasDerivAt_const q y)))
      rwa [hfar3 t _ (by linarith)] at h1
    rw [is_const_of_deriv_eq_zero (fun q => (hd' q).differentiableAt) (fun q => (hd' q).deriv) r r₀]
  have hneg : ∀ t (y : ℝ × Completion (PairFields e)),
      fderiv ℝ (fun w => -Φ 3 (t, w)) y = -fderiv ℝ (fun w => Φ 3 (t, w)) y := fun t y =>
    fderiv_fun_neg
  obtain ⟨w, s₁, C, hs₁, hC, hGc', hGi, hw0, hGn, -, hwm, hwd⟩ := exists_parameterCurve p
    (G := fun t y => -Φ 3 (t, y)) (E := fun t => -Λ 3 t (p t)) (g := g) (L := T + 3) (δ := δ₁)
    ((contDiff_of_forall_isBddSmooth hΛs).continuous.clm_apply p.continuous).neg hδ₁.le hδ₁₁ r₀
    (fun t => (hΦd t).neg) hΦ.contDiff.continuous.neg
    (hΦD.neg.congr fun q => (hneg q.1 q.2).symm)
    (fun r => (hLip r).imp fun kk hkk => ⟨hkk.1, fun t y y' hy hy' => by
      rw [hneg, hneg, neg_sub_neg, norm_sub_rev]
      exact (hkk.2 t y y' hy hy').2.1⟩)
    hGL hwp Bw (fun t => by rw [hBw, hB]) colw (fun t => by rw [hcolw, hcol]) (Q.comp W) b hR'
    (Sol := Sol) (fun w => Iff.rfl) hρ₂ Θ (hΘc.mono fun w hw => ⟨hw.1.trans hρ₂₁, hw.2⟩) rd
    (((continuous_const.mul (continuous_fst.comp continuous_subtype_val)).add
      ((continuous_integral_l2Inner_pathForm hhc hhs).comp
        (continuous_snd.comp continuous_subtype_val))).continuousAt) hread
    (by
      rw [hΘx]
      filter_upwards [hU] with y hy w hw hs heq
      exact hinj hy (hρ₂U w hw hs) heq)
  rw [hΘx] at hGn
  -- the forms along the curve
  obtain ⟨Wg, CW, hCW, hWg, hWb⟩ := exists_pathFormGraph hF (R₀ := T + 2)
    (fun t ht => by rw [hFl t ht, hFl _ le_rfl]) (fun t ht => by rw [hFr t ht, hFr _ le_rfl])
    (n := 3) le_rfl hδ₁.le hφδ
  have hIcc : ∀ r ∈ Icc (-1 : ℝ) 1, |s₁ * r| ≤ s₁ := fun r hr => by
    rw [abs_mul, abs_of_pos hs₁]
    exact mul_le_of_le_one_right hs₁.le (abs_le.2 hr)
  have hmem : ∀ r ∈ Icc (-1 : ℝ) 1, w (s₁ * r) ∈ Wd := fun r hr =>
    ⟨(hwm _ (hIcc r hr)).1.trans hρ₂₁, (hwm _ (hIcc r hr)).2.1⟩
  choose β hβb using fun r : ℝ => show ∃ β : ℝ × M →ᵇ (Fin 3 → ℍ[ℝ]), r ∈ Icc (-1 : ℝ) 1 →
      ((w (s₁ * r)).2, β) ∈ Wg ∧
        ∀ t y i, β (t, y) i = ((v (w (s₁ * r)) : PairPath M) t).2 i y from by
    by_cases hr : r ∈ Icc (-1 : ℝ) 1
    · obtain ⟨β, hβ⟩ := hWb _ _ (hv _ (hmem r hr).2).2.1
      exact ⟨β, fun _ => hβ⟩
    · exact ⟨0, fun h => absurd h hr⟩
  have hqk : Q kf + b * τ₀ = q₀ / m := by rw [hq₀]; field_simp
  obtain ⟨hR1, hR2⟩ : (R (0, 1)).1 = τ / q₀ ∧
      ∀ t, Real.exp (-φ t) • (R (0, 1)).2 t = (m / q₀) • kf t := by
    rw [hqk] at hR01
    have h1 := congrArg Prod.fst hR01
    have h2 := congrArg (fun z : ℝ × (ℝ →ᵇ Completion (PairFields e)) => z.2) hR01
    simp only [Prod.smul_fst, smul_eq_mul] at h1
    refine ⟨?_, fun t => ?_⟩
    · rw [hτm, ← h1, ← mul_assoc, mul_div_cancel₀ _ hm, mul_div_cancel_left₀ _ hpos.ne']
    · have h3 := DFunLike.congr_fun h2 t
      simp only [Prod.smul_snd, BoundedContinuousFunction.coe_smul, hW] at h3
      rw [← h3, smul_smul, div_mul_div_cancel₀ hpos.ne', div_self hm, one_smul]
  obtain ⟨βk, hβk, hβkv⟩ := hWb ((s₁ * (m / q₀)) • u) (s₁ • (R (0, 1)).2) fun t => by
    show _ = Real.exp (-φ t) • s₁ • (R (0, 1)).2 t
    rw [smul_comm, hR2, hkf, smul_smul]
    simp [map_smul]
  have hder : ∀ r ∈ Ioo (-1 : ℝ) 1, ∃ dz : ℝ × (ℝ →ᵇ Completion (PairFields e)),
      HasDerivAt (fun s => w (s₁ * s)) dz r ∧ ‖dz - s₁ • R (0, 1)‖ ≤ s₁ * C * s₁ * |r| := by
    intro r hr
    obtain ⟨dz, -, -, -, hdz, hnear, -⟩ := hwd (s₁ * r) (by
      rw [abs_mul, abs_of_pos hs₁]
      exact mul_lt_of_lt_one_right hs₁ (abs_lt.2 hr))
    refine ⟨s₁ • dz, hdz.scomp r (by simpa using (hasDerivAt_id r).const_mul s₁), ?_⟩
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs₁.le]
    refine (mul_le_mul_of_nonneg_left hnear hs₁.le).trans_eq ?_
    rw [abs_mul, abs_of_pos hs₁]
    ring
  choose! dz hdz hdzC using hder
  let C₁ := max (s₁ * C * s₁) (CW * (s₁ * C * s₁))
  have hC₁ : 0 ≤ C₁ := le_max_of_le_left (by positivity)
  refine ⟨fun r => Θ (w (s₁ * r)), fun r => (v (w (s₁ * r)) : PairPath M), s₁ / q₀, δ₁, C₁,
    fun r => (dz r).1, fun r => Cv * ‖w (s₁ * r)‖, β, βk, div_pos hs₁ hpos, hδ₁, hC₁, ?_,
    by simp [hw0], hGc', hGi, by simp [hw0, hΘx], hGn, fun t y i => ?_, fun r hr => ?_,
    fun r hr => ?_⟩
  · have h1 := hdz 0 (by norm_num)
    simpa [hw0] using (h1.continuousAt.tendsto.norm).const_mul Cv
  · rw [hβkv, hkm]
    simp only [Submodule.coe_smul, Pi.smul_apply, Prod.smul_snd, smul_smul]
    congr 1
    ring
  · obtain ⟨hvs, -, -, hsize, -⟩ := hv _ (hmem r hr).2
    exact ⟨hvs, (hβb r hr).2, (hΘu _ (hmem r hr)).2, by positivity,
      fun t y => ⟨(hsize t y).1, fun i => ((hsize t y).2 i).1⟩⟩
  · have hev : ∀ᶠ s in 𝓝 r, s ∈ Icc (-1 : ℝ) 1 := Icc_mem_nhds hr.1 hr.2
    have hr' := Ioo_subset_Icc_self hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine HasDerivAt.congr_of_eventuallyEq (((ContinuousLinearMap.fst ℝ ℝ
        (ℝ →ᵇ Completion (PairFields e))).hasFDerivAt.comp_hasDerivAt r (hdz r hr)).const_add r₀) ?_
      filter_upwards [hev] with s hs
      exact (hΘu _ (hmem s hs)).1
    · refine le_trans ?_ ((hdzC r hr).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg r)))
      refine le_of_eq_of_le ?_ (norm_fst_le _)
      simp only [Prod.fst_sub, Prod.smul_fst, hR1, smul_eq_mul, Real.norm_eq_abs]
      congr 1
      ring
    · obtain ⟨L', hL', hLb⟩ := exists_hasDerivAt_of_bounded_graph hWg (b := β)
        (w := fun s => (w (s₁ * s)).2) (hev.mono fun s hs => (hβb s hs).1) (hdz r hr).snd
      refine ⟨L', hL', (hLb _ hβk).trans ((mul_le_mul_of_nonneg_left ((norm_snd_le _).trans
        (hdzC r hr)) hCW).trans ?_)⟩
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg r)
    · obtain ⟨C', hC'⟩ := Asymptotics.isBigO_iff.1 (hdz r hr).isBigO_sub
      refine ⟨Cv * C', ?_⟩
      filter_upwards [hC', hev] with s hs hs' t y
      have hle : Cv * ‖w (s₁ * s) - w (s₁ * r)‖ ≤ Cv * C' * |s - r| := by
        rw [mul_assoc, ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hs hCv
      obtain ⟨h1, h2⟩ := hvd _ _ (hmem s hs').2 (hmem r hr').2 t y
      have hE := (Real.exp_pos (-δ₁ * |t|)).le
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right hle hE), fun i =>
        ⟨(h2 i).1.trans (mul_le_mul_of_nonneg_right hle hE), (h2 i).2.trans hle⟩⟩

/-- **The curve through a point of the moduli space**: a continuous injective curve onto a
neighbourhood, whose parameter moves differentiably and along which the readings by forms
orthogonal to the orbit and the phases have as derivatives the products with a continuous form;
at the point both are a positive multiple of the kernel pair. -/
theorem exists_segmentCurve (x : parametrisedModuli H K T c (fun _ => F) d a z) {τ : ℝ}
    {k : PairPath M} (hk : k ∈ sections e)
    (hker : parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) x.1.1
      (pathForm x.1.2) τ k = 0)
    {b : ℝ} {h : ℝ → Form M} (hhc : ∀ i, Continuous fun q : ℝ × M => h q.1 i q.2)
    (hh : ∀ t, IsConnection (h t)) {L : ℝ} (hhs : ∀ t, L < |t| → h t = 0)
    (horth : ∀ t (ψ : M → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
      l2Inner e (covDeriv (F t) (pathForm x.1.2 t) ψ) (h t) = 0)
    (hpos : 0 < b * τ + ∫ t, l2Inner e (k t).2 (h t))
    {U : Set (parametrisedModuli H K T c (fun _ => F) d a z)} (hU : U ∈ 𝓝 x)
    (hinj : InjOn (fun y : parametrisedModuli H K T c (fun _ => F) d a z =>
      b * y.1.1 + ∫ t, l2Inner e (pathForm y.1.2 t) (h t)) U) :
    ∃ (G : ℝ → parametrisedModuli H K T c (fun _ => F) d a z) (q : ℝ) (ν : ℝ → ℝ)
      (β : ℝ → ℝ → Form M),
      0 < q ∧ ContinuousOn G (Icc (-1) 1) ∧ InjOn G (Icc (-1) 1) ∧ G 0 = x ∧
      (∀ ε > 0, G '' Ioo (-ε) ε ∈ 𝓝 x) ∧ ν 0 = q * τ ∧ Tendsto ν (𝓝 0) (𝓝 (q * τ)) ∧
      (β 0 = fun t => q • (k t).2) ∧
      (∀ ε > 0, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t i y, ‖β r t i y - q • (k t).2 i y‖ ≤ ε) ∧
      ∀ r ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt (fun s => (G s).1.1) (ν r) r ∧
        (∀ i, Continuous fun p : ℝ × M => β r p.1 i p.2) ∧
        (∀ (g : OrientedFrame o) t (w : Form M), IsConnection w →
          (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
            l2Inner g (fun i y => covDeriv (F t) (pathForm (G r).1.2 t) ψ i y) w = 0) →
          HasDerivAt (fun s => l2Inner g (pathForm (G s).1.2 t) w) (l2Inner g (β r t) w) r) ∧
        ∀ (g : OrientedFrame o) (χ : ℝ → ℝ) (R κ : ℝ) (V : ℝ → ℝ → Form M) (S : ℝ),
          Continuous χ → (∀ s, R < |s| → χ s = 0) →
          (∀ i, Continuous fun p : ℝ × M => V S p.1 i p.2) →
          (∀ s, |s| ≤ R → IsConnection (V S (κ * S + s)) ∧
            ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → l2Inner g (fun i y =>
              covDeriv (F (κ * S + s)) (pathForm (G r).1.2 (κ * S + s)) ψ i y)
                (V S (κ * S + s)) = 0) →
          HasDerivAt (fun s => neckPhase g χ κ V S (G s).1.2)
            (-κ * ∫ s, χ s * l2Inner g (β r (κ * S + s)) (V S (κ * S + s))) r := by
  obtain ⟨G, v, q, δ₁, C, ν, ζ, b', bk, hq, hδ₁, hC, hζ, hζ0, hGc, hGi, hG0, hGn, hbk, hv, hd⟩ :=
    exists_segmentCurveSections hF hT hρ hc hρout hFe hδ hM hπ hadd hinv hreg hrest hgood x hk
      hker hhc hh hhs horth hpos hU hinj
  choose u hu using fun r : ℝ => show ∃ u : ℝ → M → ℍ[ℝ], r ∈ Icc (-1 : ℝ) 1 →
      IsSmoothFamily u ∧ (∀ t, u t ∈ gaugeGroup M) ∧
      (∀ t y, HasDerivAt (fun s => u s y) (-(v r t).1 y * u t y) t) ∧
      (∀ y, Tendsto (fun t => u t y) atBot (𝓝 1)) ∧
      ∀ t y i, (G r).1.2 (t, y) i =
        gaugeTransform (F t) (u t) (pathForm x.1.2 t + (v r t).2) i y from by
    by_cases hr : r ∈ Icc (-1 : ℝ) 1
    · obtain ⟨u, hu⟩ := (hv r hr).2.2.1
      exact ⟨u, fun _ => hu⟩
    · exact ⟨fun _ _ => 1, fun h => absurd h hr⟩
  choose! L' hL' using fun (r : ℝ) (hr : r ∈ Ioo (-1 : ℝ) 1) => (hd r hr).2.2.1
  have hbound : ∀ r ∈ Ioo (-1 : ℝ) 1, ∀ t i y,
      ‖star (u r t y) * L' r (t, y) i * u r t y - q • (k t).2 i y‖ ≤
        C * |r| + 2 * (4 * (ζ r / δ₁)) * ‖bk‖ := fun r hr t i y => by
    have hr' := Ioo_subset_Icc_self hr
    obtain ⟨hus, hug, hud, hlim, -⟩ := hu r hr'
    have h1 := norm_temporal_sub_one_le (hv r hr').1 hδ₁ (hv r hr').2.2.2.2 hus hug hud hlim t y
    refine (norm_star_mul_mul_sub_le ((hug t).2 y)).trans ?_
    rw [← hbk t y i]
    exact add_le_add (((norm_le_pi_norm (L' r (t, y) - bk (t, y)) i).trans
      ((L' r - bk).norm_coe_le_norm (t, y))).trans (hL' r hr).2)
      (mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two)
        ((norm_le_pi_norm (bk (t, y)) i).trans (bk.norm_coe_le_norm (t, y))) (norm_nonneg _)
        (mul_nonneg zero_le_two ((norm_nonneg _).trans h1)))
  have hν0 : ν 0 = q * τ := by
    simpa [sub_eq_zero] using (hd 0 (by norm_num)).2.1
  have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), r ∈ Ioo (-1 : ℝ) 1 :=
    isOpen_Ioo.mem_nhds (by norm_num)
  refine ⟨G, q, ν, fun r t i y => star (u r t y) * L' r (t, y) i * u r t y, hq, hGc, hGi, hG0, hGn,
    hν0, ?_, ?_, fun ε hε => ?_, fun r hr => ⟨(hd r hr).1, fun i => ?_, ?_⟩⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) (hnear.mono fun r hr => (hd r hr).2.1) ?_)
    simpa using (continuous_abs.tendsto (0 : ℝ)).const_mul C
  · funext t i y
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa [hζ0] using hbound 0 (by norm_num) t i y))
  · have hlim : Tendsto (fun r => C * |r| + 2 * (4 * (ζ r / δ₁)) * ‖bk‖) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_abs.tendsto (0 : ℝ)).const_mul C).add
        ((((hζ.div_const δ₁).const_mul 4).const_mul 2).mul_const ‖bk‖)
    filter_upwards [hnear, hlim.eventually (eventually_le_nhds hε)] with r hr hsmall t i y
    exact (hbound r hr t i y).trans hsmall
  · have huc : Continuous fun p : ℝ × M => u r p.1 p.2 :=
      (hu r (Ioo_subset_Icc_self hr)).1.continuous
    exact ((continuous_star.comp huc).mul ((continuous_apply i).comp (L' r).continuous)).mul huc
  · have hr' := Ioo_subset_Icc_self hr
    obtain ⟨-, -, -, C', hC'⟩ := hd r hr
    obtain ⟨g₀, -, hsol⟩ := exists_isPathSolution_pathForm x
    have hR : ∀ t, T + 1 ≤ |t| → F t = e := hFe
    exact hasDerivAt_readings_of_pathSections hF (R₀ := T + 1)
      (fun t ht => by rw [hR t ((le_neg.2 ht).trans (neg_le_abs t)),
        hR _ (by rw [abs_neg]; exact le_abs_self _)])
      (fun t ht => by rw [hR t (ht.trans (le_abs_self t)), hR _ (le_abs_self _)]) hsol.1
      (G := fun s => (G s).1.2) (v := v) (u := u) (b := b') (L' := L' r) (r := r)
      (K := max (ζ r) C') hδ₁ (le_max_of_le_left (hv r hr').2.2.2.1)
      (Eventually.mono (isOpen_Ioo.mem_nhds hr) fun s hs => by
        have hs' := Ioo_subset_Icc_self hs
        obtain ⟨h1, h2, h3, h4, h5⟩ := hu s hs'
        exact ⟨(hv s hs').1, h1, h2, h3, h4, h5, (hv s hs').2.1⟩)
      (fun t y => ⟨((hv r hr').2.2.2.2 t y).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.exp_pos _).le),
        fun i => (((hv r hr').2.2.2.2 t y).2 i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.exp_pos _).le)⟩)
      (hC'.mono fun s hs t y => ⟨(hs t y).1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)) (Real.exp_pos _).le),
        fun i => ⟨((hs t y).2 i).1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)) (Real.exp_pos _).le),
          ((hs t y).2 i).2.trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩⟩)
      (hL' r hr).1

end FarTopology.InstantonClosed

end
