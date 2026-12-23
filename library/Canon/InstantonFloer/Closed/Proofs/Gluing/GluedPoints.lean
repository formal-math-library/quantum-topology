/-
The glued points at a broken solution.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedFamily
import Canon.InstantonFloer.Closed.Proofs.Gluing.WeightedHalfLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BrokenHalfLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BrokenPairs
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CorrectedHalfLine

/-!
# The glued points at a broken solution

Let small decaying sections correct the spliced paths of a broken solution to solutions with one
line of kernel, with bounds and speeds at most `ρ T` tending to zero.  Their transforms to the
temporal gauge are then glued points with all the properties asked for in
`exists_halfLine_before_of_points` and `exists_halfLine_after_of_points`, up to those of the
phase.

* `FarTopology.InstantonClosed.exists_gluedPoints_before`,
  `FarTopology.InstantonClosed.exists_gluedPoints_after`: the points.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {d : OrientationData P π} {d' : OrientationData P' π'}
  {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'}

/-- **The glued points before.** -/
theorem exists_gluedPoints_before (p : brokenBefore H d d' a c) {A : ℝ → Form M}
    {h : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d a p.1.1) {δ T₁ : ℝ} (hδ : 0 < δ)
    (v : ℝ → PairPath M) {ρ : ℝ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hρK : ∃ K, ∀ T, T₁ ≤ T → ρ T ≤ K)
    (hsol : ∀ T, T₁ ≤ T → v T ∈ sections e ∧ ∀ t i x,
      deriv (fun s => preglue (gaugeTransform e h (d.rep p.1.1)) A
          (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (s + T) i x) t -
        pathField e H.frame H.baseGradient t (preglue (gaugeTransform e h (d.rep p.1.1)) A
          (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T)) i x +
        (H.linearizedOperator (fun t => preglue (gaugeTransform e h (d.rep p.1.1)) A
          (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T)) (v T) t).2 i x -
        (pathRemainder e H.frame H.baseGradient t (preglue (gaugeTransform e h (d.rep p.1.1)) A
          (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T)) (v T t)).2 i x = 0)
    (hker : ∀ T, T₁ ≤ T → ∃ k ∈ sections e, k ≠ 0 ∧
      H.linearizedOperator (fun t => preglue (gaugeTransform e h (d.rep p.1.1)) A
          (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T) + (v T t).2) k +
        timeBracket (fun t => (v T t).1) k = 0 ∧
      ∀ w ∈ sections e, H.linearizedOperator
          (fun t => preglue (gaugeTransform e h (d.rep p.1.1)) A
            (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T) + (v T t).2) w +
        timeBracket (fun t => (v T t).1) w = 0 → ∃ r : ℝ, w = r • k)
    (hv : ∀ T, T₁ ≤ T → ∀ t x, ‖(v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧ ‖(v T t).2 i x‖ ≤ ρ T ∧
        ∀ k, ‖e.deriv k ((v T t).2 i) x‖ ≤ ρ T)
    (hd : ∀ T, T₁ ≤ T → ∀ T' ∈ Icc T (T + 1), ∀ t x,
      ‖(v T t).1 x - (v T' t).1 x‖ ≤ ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v T t).1 x - e.deriv i (v T' t).1 x‖ ≤
          ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
        ‖(v T t).2 i x - (v T' t).2 i x‖ ≤ ρ T * |T - T'| ∧
        ∀ k, ‖e.deriv k ((v T t).2 i) x - e.deriv k ((v T' t).2 i) x‖ ≤ ρ T * |T - T'|) :
    ∃ (E : ℝ → moduliSpace H d d' a c) (u : ℝ → ℝ → M → ℍ[ℝ])
      (P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])) (B : ℝ → ℝ → Form M) (L₀ : ℝ),
      ContinuousOn E (Ici T₁) ∧
      (∀ T t, B T t = preglue (gaugeTransform e h (d.rep p.1.1)) A
        (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T) + (v T t).2) ∧
      (∀ T t i x, P₀ T (t, x) i = preglue (gaugeTransform e h (d.rep p.1.1)) A
        (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T) i x) ∧
      (∀ T Δ z, ‖P₀ (T + Δ) z - P₀ T z‖ ≤ L₀ * |Δ|) ∧
      (∀ T, T₁ ≤ T → ∀ t x i,
        (E T).1 (t, x) i = gaugeTransform (H.frame t) (u T t) (B T t) i x) ∧
      (∀ T, T₁ ≤ T → IsSmoothFamily (fun t => (v T t).1) ∧ (∀ t x, ((v T t).1 x).re = 0) ∧
        IsSmoothFamily (u T) ∧ (∀ t, u T t ∈ gaugeGroup M) ∧
        (∀ t x, HasDerivAt (fun r => u T r x) (-(v T t).1 x * u T t x) t) ∧
        (∀ x, Tendsto (fun t => u T t x) atBot (𝓝 1)) ∧
        ∀ i x, Tendsto (fun t => e.deriv i (u T t) x) atBot (𝓝 0)) ∧
      (∀ᶠ T in atTop, ∀ t x, ‖(v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
        ∀ i, ‖e.deriv i (v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|)) ∧
      (∀ T ∈ Ici T₁, ∀ ε > 0, ∀ᶠ T' in 𝓝[Ici T₁] T, ∀ t x,
        ‖(v T' t).1 x - (v T t).1 x‖ ≤ ε * Real.exp (-δ * |t|) ∧
        ∀ i, ‖e.deriv i (v T' t).1 x - e.deriv i (v T t).1 x‖ ≤ ε * Real.exp (-δ * |t|)) ∧
      (∀ T, T₁ ≤ T → IsSmoothPath (B T) ∧ ∀ t, IsConnection (B T t)) ∧
      (∀ T ∈ Ici T₁, ∀ t, ∀ ε > 0, ∀ᶠ T' in 𝓝[Ici T₁] T, ∀ i x,
        ‖B T' t i x - B T t i x‖ ≤ ε ∧
        ∀ k, ‖e.deriv k (B T' t i) x - e.deriv k (B T t i) x‖ ≤ ε) ∧
      (∀ R, ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ i x,
        ‖B T (-2 * T + s) i x - A s i x‖ ≤ ε ∧
        ∀ k, ‖e.deriv k (B T (-2 * T + s) i) x - e.deriv k (A s i) x‖ ≤ ε) ∧
      (∀ ε > 0, ∀ᶠ T in atTop, ∀ t i x, ‖B T t i x - P₀ T (t, x) i‖ ≤ ε) ∧
      (∀ ε > 0, ∀ᶠ T in atTop, ∀ z, ‖(E T).1 z - P₀ T z‖ ≤ ε) ∧
      ∀ R, ∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-R) R, ∀ x,
        ‖((E (T + Δ)).1 (-2 * T + s, x) - P₀ (T + Δ) (-2 * T + s, x)) -
          ((E T).1 (-2 * T + s, x) - P₀ T (-2 * T + s, x))‖ ≤ ε * Δ := by
  obtain ⟨g₀, P₀, L₀, hg₀, -, hP, hend, hsz, hlip, hP'⟩ := exists_splicedFamily_before p hA
  let S : ℝ → ℝ → Form M := fun T t => preglue (gaugeTransform e h (d.rep p.1.1)) A
    (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T)
  have hA' : ∀ T T', T₁ ≤ T → T₁ ≤ T' → ∀ t i x,
      ‖S T t i x‖ ≤ L₀ ∧ ‖S T t i x - S T' t i x‖ ≤ L₀ * |T - T'| := fun T T' _ _ t i x => by
    simp only [S, ← hP]
    exact ⟨hsz T t i x, hlip T T' t i x⟩
  obtain ⟨E, u, hEc, hall⟩ := exists_temporalHalfLine H (isConnection_rep d a)
    (isConnection_rep d' c) hδ S v (fun _ => g₀) (fun T _ => ⟨hg₀, hend T⟩) hsol hker
    fun T₂ hT₂ => exists_halfLine_speed hδ.le hρK hA'
      (fun T hT t x => ⟨(hv T hT t x).1, fun i =>
        ⟨((hv T hT t x).2 i).1, ((hv T hT t x).2 i).2.1⟩⟩)
      (fun T hT T' hT' t x => ⟨(hd T hT T' hT' t x).1, fun i =>
        ⟨((hd T hT T' hT' t x).2 i).1, ((hd T hT T' hT' t x).2 i).2.1⟩⟩) hT₂
  have hu : ∀ T, T₁ ≤ T → IsSmoothFamily (fun t => (v T t).1) ∧
      (∀ t x, ((v T t).1 x).re = 0) ∧ IsSmoothFamily (u T) ∧ (∀ t, u T t ∈ gaugeGroup M) ∧
      (∀ t x, HasDerivAt (fun r => u T r x) (-(v T t).1 x * u T t x) t) ∧
      (∀ x, Tendsto (fun t => u T t x) atBot (𝓝 1)) ∧
      ∀ i x, Tendsto (fun t => e.deriv i (u T t) x) atBot (𝓝 0) := fun T hT =>
    ⟨(hall T hT).1, (hall T hT).2.1, (hall T hT).2.2.1, (hall T hT).2.2.2.1,
      (hall T hT).2.2.2.2.1, (hall T hT).2.2.2.2.2.1, (hall T hT).2.2.2.2.2.2.1⟩
  have hE := fun T hT => (hall T hT).2.2.2.2.2.2.2
  have hP₀ : ∀ T, T₁ ≤ T → ∀ t x i, P₀ T (t, x) i = S T t i x := fun T _ t x i => hP T t i x
  have hvc : ∀ T, T₁ ≤ T → ∀ t, IsConnection (v T t).2 := fun T hT t =>
    (isSmoothPair_of_mem_sections (hsol T hT).1 t).2.2
  obtain ⟨Λ, hΛ⟩ := exists_abs_transition_frame_le (H := H)
  refine ⟨E, u, P₀, fun T t => S T t + (v T t).2, L₀, hEc, fun _ _ => rfl, hP, hP', hE, hu,
    eventually_timeComponent_le hv,
    fun T hT ε hε => eventually_timeComponent_sub_le hd hρK hT hε,
    fun T hT => ⟨fun i => ((hend T).2.1 i).add ((hsol T hT).1.2.1 i),
      fun t => ((hend T).1 t).add (hvc T hT t)⟩,
    fun T hT t ε hε => eventually_corrected_sub_le (A := S) (f := e) hd hρK (fun t => ?_)
      hvc hT t hε,
    fun R ε hε => eventually_corrected_window_sub_le (A := S) (f := e) hv hρ
      (L := A) ((eventually_ge_atTop (R + 1)).mono fun T hT s hs => ?_)
      (fun s => ?_) hvc hε,
    fun ε hε => eventually_norm_corrected_sub_le hv hρ hP₀ hε,
    fun ε hε => eventually_norm_point_sub_le hv hρ hA' hu hΛ hE hP₀ hδ hε,
    fun R ε hε => (eventually_norm_point_correction_sub_le hv hd hρ hA' hu hΛ hE hP₀ hδ le_rfl
      hε).mono fun T hT Δ hΔ s _ x => hT Δ hΔ _⟩
  · obtain ⟨-, ⟨⟨A', k₁⟩, hk, hA₁⟩⟩ := p.2
    have hq : H.IsFlowLine (d.rep p.1.1) (gaugeTransform e' k₁ (d'.rep c)) p.1.2.2 := by
      rw [← hA₁]; exact hk.2.1
    simpa only [one_mul] using isSmoothPath_preglue_length
      (isConnection_gaugeTransform e hA.1 (isConnection_rep d p.1.1)) hA.2.1.2.1
      (homotopy_isFlowLine_gaugeTransform H hA.1 (isConnection_rep d p.1.1)
        (isConnection_gaugeTransform e' hk.1 (isConnection_rep d' c)) hq).2.1 t 1
  · simp only [S]
    rw [preglue_of_le _ _ _ _ (by linarith [hs.2])]
    exact congrArg A (by ring)
  · exact hA.2.1.1 s

/-- **The glued points after.** -/
theorem exists_gluedPoints_after (p : brokenAfter H d d' a c) {A : ℝ → Form M}
    {h k₀ : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d' p.1.1 c)
    (hk₀ : (p.1.2.1, k₀) ∈ H.indexZeroSolutions d d' a p.1.1) {δ T₁ : ℝ} (hδ : 0 < δ)
    (v : ℝ → PairPath M) {ρ : ℝ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hρK : ∃ K, ∀ T, T₁ ≤ T → ρ T ≤ K)
    (hsol : ∀ T, T₁ ≤ T → v T ∈ sections e ∧ ∀ t i x,
      deriv (fun s => preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
          (fun s => gaugeTransform e' k₀ (A s)) T (s - T) i x) t -
        pathField e H.frame H.baseGradient t (preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
          (fun s => gaugeTransform e' k₀ (A s)) T (t - T)) i x +
        (H.linearizedOperator (fun t => preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
          (fun s => gaugeTransform e' k₀ (A s)) T (t - T)) (v T) t).2 i x -
        (pathRemainder e H.frame H.baseGradient t
          (preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
          (fun s => gaugeTransform e' k₀ (A s)) T (t - T)) (v T t)).2 i x = 0)
    (hker : ∀ T, T₁ ≤ T → ∃ k ∈ sections e, k ≠ 0 ∧
      H.linearizedOperator (fun t => preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
          (fun s => gaugeTransform e' k₀ (A s)) T (t - T) + (v T t).2) k +
        timeBracket (fun t => (v T t).1) k = 0 ∧
      ∀ w ∈ sections e, H.linearizedOperator
          (fun t => preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
            (fun s => gaugeTransform e' k₀ (A s)) T (t - T) + (v T t).2) w +
        timeBracket (fun t => (v T t).1) w = 0 → ∃ r : ℝ, w = r • k)
    (hv : ∀ T, T₁ ≤ T → ∀ t x, ‖(v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧ ‖(v T t).2 i x‖ ≤ ρ T ∧
        ∀ k, ‖e.deriv k ((v T t).2 i) x‖ ≤ ρ T)
    (hd : ∀ T, T₁ ≤ T → ∀ T' ∈ Icc T (T + 1), ∀ t x,
      ‖(v T t).1 x - (v T' t).1 x‖ ≤ ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v T t).1 x - e.deriv i (v T' t).1 x‖ ≤
          ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
        ‖(v T t).2 i x - (v T' t).2 i x‖ ≤ ρ T * |T - T'| ∧
        ∀ k, ‖e.deriv k ((v T t).2 i) x - e.deriv k ((v T' t).2 i) x‖ ≤ ρ T * |T - T'|) :
    ∃ (E : ℝ → moduliSpace H d d' a c) (u : ℝ → ℝ → M → ℍ[ℝ])
      (P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])) (B : ℝ → ℝ → Form M) (L₀ : ℝ),
      ContinuousOn E (Ici T₁) ∧
      (∀ T t, B T t = preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
        (fun s => gaugeTransform e' k₀ (A s)) T (t - T) + (v T t).2) ∧
      (∀ T t i x, P₀ T (t, x) i = preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
        (fun s => gaugeTransform e' k₀ (A s)) T (t - T) i x) ∧
      (∀ T Δ z, ‖P₀ (T + Δ) z - P₀ T z‖ ≤ L₀ * |Δ|) ∧
      (∀ T, T₁ ≤ T → ∀ t x i,
        (E T).1 (t, x) i = gaugeTransform (H.frame t) (u T t) (B T t) i x) ∧
      (∀ T, T₁ ≤ T → IsSmoothFamily (fun t => (v T t).1) ∧ (∀ t x, ((v T t).1 x).re = 0) ∧
        IsSmoothFamily (u T) ∧ (∀ t, u T t ∈ gaugeGroup M) ∧
        (∀ t x, HasDerivAt (fun r => u T r x) (-(v T t).1 x * u T t x) t) ∧
        (∀ x, Tendsto (fun t => u T t x) atBot (𝓝 1)) ∧
        ∀ i x, Tendsto (fun t => e.deriv i (u T t) x) atBot (𝓝 0)) ∧
      (∀ᶠ T in atTop, ∀ t x, ‖(v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
        ∀ i, ‖e.deriv i (v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|)) ∧
      (∀ T ∈ Ici T₁, ∀ ε > 0, ∀ᶠ T' in 𝓝[Ici T₁] T, ∀ t x,
        ‖(v T' t).1 x - (v T t).1 x‖ ≤ ε * Real.exp (-δ * |t|) ∧
        ∀ i, ‖e.deriv i (v T' t).1 x - e.deriv i (v T t).1 x‖ ≤ ε * Real.exp (-δ * |t|)) ∧
      (∀ T, T₁ ≤ T → IsSmoothPath (B T) ∧ ∀ t, IsConnection (B T t)) ∧
      (∀ T ∈ Ici T₁, ∀ t, ∀ ε > 0, ∀ᶠ T' in 𝓝[Ici T₁] T, ∀ i x,
        ‖B T' t i x - B T t i x‖ ≤ ε ∧
        ∀ k, ‖e'.deriv k (B T' t i) x - e'.deriv k (B T t i) x‖ ≤ ε) ∧
      (∀ R, ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ i x,
        ‖B T (2 * T + s) i x - gaugeTransform e' k₀ (A s) i x‖ ≤ ε ∧
        ∀ k, ‖e'.deriv k (B T (2 * T + s) i) x -
          e'.deriv k (gaugeTransform e' k₀ (A s) i) x‖ ≤ ε) ∧
      (∀ ε > 0, ∀ᶠ T in atTop, ∀ t i x, ‖B T t i x - P₀ T (t, x) i‖ ≤ ε) ∧
      (∀ ε > 0, ∀ᶠ T in atTop, ∀ z, ‖(E T).1 z - P₀ T z‖ ≤ ε) ∧
      ∀ R, ∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-R) R, ∀ x,
        ‖((E (T + Δ)).1 (2 * T + s, x) - P₀ (T + Δ) (2 * T + s, x)) -
          ((E T).1 (2 * T + s, x) - P₀ T (2 * T + s, x))‖ ≤ ε * Δ := by
  obtain ⟨g₀, P₀, L₀, hg₀, -, hP, hend, hsz, hlip, hP'⟩ :=
    exists_splicedFamily_after p hA hk₀
  let S : ℝ → ℝ → Form M := fun T t => preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
    (fun s => gaugeTransform e' k₀ (A s)) T (t - T)
  have hA' : ∀ T T', T₁ ≤ T → T₁ ≤ T' → ∀ t i x,
      ‖S T t i x‖ ≤ L₀ ∧ ‖S T t i x - S T' t i x‖ ≤ L₀ * |T - T'| := fun T T' _ _ t i x => by
    simp only [S, ← hP]
    exact ⟨hsz T t i x, hlip T T' t i x⟩
  obtain ⟨E, u, hEc, hall⟩ := exists_temporalHalfLine H (isConnection_rep d a)
    (isConnection_rep d' c) hδ S v (fun _ => g₀) (fun T _ => ⟨hg₀, hend T⟩) hsol hker
    fun T₂ hT₂ => exists_halfLine_speed hδ.le hρK hA'
      (fun T hT t x => ⟨(hv T hT t x).1, fun i =>
        ⟨((hv T hT t x).2 i).1, ((hv T hT t x).2 i).2.1⟩⟩)
      (fun T hT T' hT' t x => ⟨(hd T hT T' hT' t x).1, fun i =>
        ⟨((hd T hT T' hT' t x).2 i).1, ((hd T hT T' hT' t x).2 i).2.1⟩⟩) hT₂
  have hu : ∀ T, T₁ ≤ T → IsSmoothFamily (fun t => (v T t).1) ∧
      (∀ t x, ((v T t).1 x).re = 0) ∧ IsSmoothFamily (u T) ∧ (∀ t, u T t ∈ gaugeGroup M) ∧
      (∀ t x, HasDerivAt (fun r => u T r x) (-(v T t).1 x * u T t x) t) ∧
      (∀ x, Tendsto (fun t => u T t x) atBot (𝓝 1)) ∧
      ∀ i x, Tendsto (fun t => e.deriv i (u T t) x) atBot (𝓝 0) := fun T hT =>
    ⟨(hall T hT).1, (hall T hT).2.1, (hall T hT).2.2.1, (hall T hT).2.2.2.1,
      (hall T hT).2.2.2.2.1, (hall T hT).2.2.2.2.2.1, (hall T hT).2.2.2.2.2.2.1⟩
  have hE := fun T hT => (hall T hT).2.2.2.2.2.2.2
  have hP₀ : ∀ T, T₁ ≤ T → ∀ t x i, P₀ T (t, x) i = S T t i x := fun T _ t x i => hP T t i x
  have hvc : ∀ T, T₁ ≤ T → ∀ t, IsConnection (v T t).2 := fun T hT t =>
    (isSmoothPair_of_mem_sections (hsol T hT).1 t).2.2
  obtain ⟨Λ, hΛ⟩ := exists_abs_transition_frame_le (H := H)
  refine ⟨E, u, P₀, fun T t => S T t + (v T t).2, L₀, hEc, fun _ _ => rfl, hP, hP', hE, hu,
    eventually_timeComponent_le hv,
    fun T hT ε hε => eventually_timeComponent_sub_le hd hρK hT hε,
    fun T hT => ⟨fun i => ((hend T).2.1 i).add ((hsol T hT).1.2.1 i),
      fun t => ((hend T).1 t).add (hvc T hT t)⟩,
    fun T hT t ε hε => eventually_corrected_sub_le (A := S) (f := e') hd hρK (fun t => ?_)
      hvc hT t hε,
    fun R ε hε => eventually_corrected_window_sub_le (A := S) (f := e') hv hρ
      (L := fun s => gaugeTransform e' k₀ (A s))
      ((eventually_ge_atTop (R + 1)).mono fun T hT s hs => ?_)
      (fun s => ?_) hvc hε,
    fun ε hε => eventually_norm_corrected_sub_le hv hρ hP₀ hε,
    fun ε hε => eventually_norm_point_sub_le hv hρ hA' hu hΛ hE hP₀ hδ hε,
    fun R ε hε => (eventually_norm_point_correction_sub_le hv hd hρ hA' hu hΛ hE hP₀ hδ le_rfl
      hε).mono fun T hT Δ hΔ s _ x => hT Δ hΔ _⟩
  · have hb := isConnection_rep d' p.1.1
    simpa only [neg_one_mul, ← sub_eq_add_neg] using isSmoothPath_preglue_length
      (isConnection_gaugeTransform e' hk₀.1 hb) hk₀.2.1.2.1
      (isFlowLine_gaugeTransform hk₀.1 hb
        (isConnection_gaugeTransform e' hA.1 (isConnection_rep d' c)) hA.2.1).2.1 t (-1)
  · simp only [S]
    rw [preglue_of_ge _ _ _ _ (by linarith [hs.1])]
    exact congrArg (fun r => gaugeTransform e' k₀ (A r)) (by ring)
  · exact isConnection_gaugeTransform e' hk₀.1 (hA.2.1.1 s)

end FarTopology.InstantonClosed

end
