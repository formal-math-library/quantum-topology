/-
A chart family over a part of the strip in the coordinate of an end.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEndFields

/-!
# Chart families in the coordinate of an end of a part of the strip

Let `Dom` be relatively open in the strip without the origin.  In a coordinate `W` of an end of
`Dom` in which the structures are read from a path at an angle that tends to the abscissa, a chart
family that depends on the abscissa alone has its leading coefficient and its transformed term of
order zero static.  So along a section that tends to zero with its derivative the term of order zero
of the linearisation in a static frame tends to what the derivatives at the base point give.

## Main definitions

* `FloerAnalysis.IsStripEnd`: the coordinate of an end.
* `FloerAnalysis.IsStaticChart`: a chart family static in that coordinate.

## Main results

* `FloerAnalysis.IsStripEnd.tendsto_sectionFrame`: the frame along the section.
* `FloerAnalysis.IsStripEnd.tendsto_frameTerm`: the limit of the term.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients
open ContinuousLinearMap (inr inl)

noncomputable section

namespace FloerAnalysis

open GLUB IndexBridge

/-- `W` is the coordinate on `[0, 1] × U` of an end of the part `Dom` of the strip, of derivative
`κ`, in which the family `J` is the path `Je` at the angle `θ`, which tends to the abscissa. -/
structure IsStripEnd {α : Type*} (Dom : Set (ℝ × ℝ)) (J : ℝ × ℝ → α) (Je : ℝ → α)
    (l : Filter ℝ) (U : Set ℝ) (W : ℝ × ℝ → ℝ × ℝ) (κ : ℝ × ℝ → ℂ) (θ : ℝ × ℝ → ℝ) : Prop where
  subset_strip : Dom ⊆ triangleStrip
  mem_nhdsWithin : ∀ p ∈ Dom, Dom ∈ 𝓝[triangleStrip] p
  isOpen : IsOpen U
  mem : U ∈ l
  point : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U,
    W w ∈ Dom ∧ (w.1 = 0 ∨ w.1 = 1 → (W w).1 = 0 ∨ (W w).1 = 1)
  hasFDerivAt : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, HasFDerivAt W (planeMul (κ w)) w ∧ κ w ≠ 0
  contDiffOn : ContDiffOn ℝ ∞ W (Icc (0 : ℝ) 1 ×ˢ U) ∧ ContDiffOn ℝ ∞ κ (Icc (0 : ℝ) 1 ×ˢ U)
  family : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, J (W w) = Je (θ w) ∧ θ w ∈ Icc (0 : ℝ) 1
  differentiable : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U,
    DifferentiableWithinAt ℝ (fun w => θ w - w.1) strip w
  tendsto : ∀ s ∈ Icc (0 : ℝ) 1,
    Tendsto (fun w => θ w - w.1) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0) ∧
      Tendsto (fderivWithin ℝ (fun w => θ w - w.1) strip) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- A chart family over `Dom` that in the coordinate `W` of an end depends on the abscissa
alone. -/
structure IsStaticChart (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (ρ : ℝ)
    (Dom : Set (ℝ × ℝ)) (U : Set ℝ) (W : ℝ × ℝ → ℝ × ℝ) : Prop where
  radius_pos : 0 < ρ
  isOpen_source : IsOpen V
  subset_source : Dom ×ˢ ball 0 ρ ⊆ V
  contMDiffOn : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V
  isInvertible : ∀ q ∈ V, (fibreDeriv Φ q).IsInvertible
  static : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ U, ∀ t' ∈ U, ∀ v ∈ ball (0 : Fin d → ℂ) ρ,
    Φ (W (s, t), v) = Φ (W (s, t'), v) ∧
      fibreDeriv Φ (W (s, t), v) = fibreDeriv Φ (W (s, t'), v)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

namespace IsStripEnd

variable {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {ρ : ℝ}
  {Dom : Set (ℝ × ℝ)}
  {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {Je : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {l : Filter ℝ} {U : Set ℝ} {W : ℝ × ℝ → ℝ × ℝ}
  {κ : ℝ × ℝ → ℂ} {θ : ℝ × ℝ → ℝ}
  (he : IsStripEnd Dom J Je l U W κ θ) (h : IsStaticChart Φ V ρ Dom U W) {t₀ : ℝ} (ht₀ : t₀ ∈ U)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
include he in
/-- The derivatives along the two coordinate lines of the end. -/
theorem hasDerivAt_lines {s t : ℝ} (hw : (s, t) ∈ Icc (0 : ℝ) 1 ×ˢ U) :
    HasDerivAt (fun a => W (a, t)) ((κ (s, t)).re, (κ (s, t)).im) s ∧
      HasDerivAt (fun b => W (s, b)) (-(κ (s, t)).im, (κ (s, t)).re) t := by
  have e1 : planeMul (κ (s, t)) (1, 0) = ((κ (s, t)).re, (κ (s, t)).im) := by simp
  have e2 : planeMul (κ (s, t)) (0, 1) = (-(κ (s, t)).im, (κ (s, t)).re) := by simp
  exact ⟨e1 ▸ (he.hasFDerivAt _ hw).1.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)),
    e2 ▸ (he.hasFDerivAt _ hw).1.comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
include he in
/-- The base curve of the end lies in the part and is smooth. -/
theorem contDiffOn_base (ht₀ : t₀ ∈ U) :
    ContDiffOn ℝ ∞ (fun s => W (s, t₀)) (Icc 0 1) ∧
      ContDiffOn ℝ ∞ (fun s => κ (s, t₀)) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, W (s, t₀) ∈ Dom :=
  ⟨he.contDiffOn.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hs => ⟨hs, ht₀⟩,
    he.contDiffOn.2.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hs => ⟨hs, ht₀⟩,
    fun s hs => (he.point (s, t₀) ⟨hs, ht₀⟩).1⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
include he in
/-- Deep in the end the point of the coordinate is in `[0, 1] × U`. -/
theorem eventually_mem (s : ℝ) :
    ∀ᶠ w : ℝ × ℝ in (𝓝[Icc (0 : ℝ) 1] s) ×ˢ l, w ∈ Icc (0 : ℝ) 1 ×ˢ U := by
  filter_upwards [(eventually_mem_nhdsWithin (a := s) (s := Icc (0 : ℝ) 1)).prod_inl l,
    (Filter.Eventually.prod_inr (p := (· ∈ U)) he.mem (𝓝[Icc (0 : ℝ) 1] s))] with w h1 h2
  exact ⟨h1, h2⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
include he in
/-- A derivative on the punctured strip read in the coordinate of the end. -/
theorem fderivWithin_comp_end {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℝ × ℝ → G} {w : ℝ × ℝ} (hw : w ∈ Icc (0 : ℝ) 1 ×ˢ U)
    (hg : DifferentiableWithinAt ℝ g triangleStrip (W w)) :
    DifferentiableWithinAt ℝ (fun w => g (W w)) strip w ∧
      fderivWithin ℝ (fun w => g (W w)) strip w =
        (fderivWithin ℝ g triangleStrip (W w)).comp (planeMul (κ w)) := by
  have hN : Icc (0 : ℝ) 1 ×ˢ U ∈ 𝓝[strip] w := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((he.isOpen.preimage continuous_snd).mem_nhds hw.2)] with y hy hy'
    exact ⟨hy.1, hy'⟩
  have h1 := (hg.hasFDerivWithinAt.comp w (he.hasFDerivAt w hw).1.hasFDerivWithinAt
    fun y hy => he.subset_strip (he.point y hy).1).mono_of_mem_nhdsWithin hN
  exact ⟨h1.differentiableWithinAt, h1.fderivWithin
    (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) w ⟨hw.1, trivial⟩)⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
include he in
/-- A smooth function on the part is differentiable within the punctured strip. -/
theorem differentiableWithinAt_strip {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℝ × ℝ → G} (hg : ContDiffOn ℝ ∞ g Dom) {p : ℝ × ℝ} (hp : p ∈ Dom) :
    DifferentiableWithinAt ℝ g triangleStrip p :=
  ((hg p hp).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin (he.mem_nhdsWithin p hp)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
include h ht₀ in
/-- In the end the leading coefficient of a structure depends only on the abscissa. -/
theorem _root_.FloerAnalysis.IsStaticChart.chartA_static {w : ℝ × ℝ}
    (hw : w ∈ Icc (0 : ℝ) 1 ×ˢ U) {v : Fin d → ℂ} (hv : v ∈ ball (0 : Fin d → ℂ) ρ)
    (j : ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    chartA Φ (fun _ => j) (W w, v) = chartA Φ (fun _ => j) (W (w.1, t₀), v) := by
  obtain ⟨h1, h2⟩ := h.static w.1 hw.1 w.2 hw.2 t₀ ht₀ v hv
  simp only [Prod.mk.eta] at h1 h2
  simp only [chartA, flatPath, h2]
  rw [h1]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
include he h ht₀ in
/-- **The transformed term of order zero is static.** -/
theorem zero_static {w : ℝ × ℝ} (hw : w ∈ Icc (0 : ℝ) 1 ×ˢ U) {v : Fin d → ℂ}
    (hv : v ∈ ball (0 : Fin d → ℂ) ρ)
    {j j₀ : ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hj : ∀ q u, j q (j q u) = -u) (hj₀ : ∀ q u, j₀ q (j₀ q u) = -u) :
    Punctured.cornerFactor (chartA Φ (fun _ => j) (W w, v)) (κ w)
        (chartB Φ (fun _ => j) (W w, v)) =
      Punctured.cornerFactor (chartA Φ (fun _ => j₀) (W (w.1, t₀), v)) (κ (w.1, t₀))
        (chartB Φ (fun _ => j₀) (W (w.1, t₀), v)) := by
  obtain ⟨s, t⟩ := w
  simp only at *
  have hV : ∀ t ∈ U, (W (s, t), v) ∈ V := fun t ht =>
    h.subset_source ⟨(he.point (s, t) ⟨hw.1, ht⟩).1, hv⟩
  have hmd : ∀ t ∈ U, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ
      (W (s, t), v) := fun t ht =>
    mdifferentiableAt_of_contMDiffOn h.isOpen_source h.contMDiffOn (hV t ht)
  have hstat : ∀ t ∈ U, baseDeriv Φ (W (s, t), v) (-(κ (s, t)).im, (κ (s, t)).re) = 0 := by
    intro t ht
    refine (baseDeriv_curve_congr (c₁ := fun b => W (s, b)) (c₂ := fun _ => W (s, t))
      (he.isOpen.uniqueDiffWithinAt ht) ht
      (he.hasDerivAt_lines (s := s) (t := t) ⟨hw.1, ht⟩).2.hasDerivWithinAt
      (hasDerivWithinAt_const t U (W (s, t))) (hmd t ht) (hmd t ht) ?_).trans (map_zero _)
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact (h.static s hw.1 b hb t ht v hv).1
  have hline : baseDeriv Φ (W (s, t), v) ((κ (s, t)).re, (κ (s, t)).im) =
      baseDeriv Φ (W (s, t₀), v) ((κ (s, t₀)).re, (κ (s, t₀)).im) := by
    refine baseDeriv_curve_congr (c₁ := fun a => W (a, t)) (c₂ := fun a => W (a, t₀))
      (uniqueDiffOn_Icc zero_lt_one s hw.1) hw.1
      (he.hasDerivAt_lines hw).1.hasDerivWithinAt
      (he.hasDerivAt_lines (s := s) (t := t₀) ⟨hw.1, ht₀⟩).1.hasDerivWithinAt (hmd t hw.2)
      (hmd t₀ ht₀) ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (h.static a ha t hw.2 t₀ ht₀ v hv).1
  rw [Punctured.cornerFactor_chartB (J := fun _ => j) (h.isInvertible _ (hV t hw.2))
      (fun u => hj _ u) (hstat t hw.2),
    Punctured.cornerFactor_chartB (J := fun _ => j₀) (h.isInvertible _ (hV t₀ ht₀))
      (fun u => hj₀ _ u) (hstat t₀ ht₀), hline, (h.static s hw.1 t hw.2 t₀ ht₀ v hv).2]

section Limits

variable {f : ℝ × ℝ → Fin d → ℂ} {Q : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d} {r r' : ℝ}
  (hf : ContDiffOn ℝ ∞ f Dom) (hfr : ∀ x, ‖f x‖ ≤ r') (hrr : r' < r) (hr : 0 < r)
  (hQs : ContDiffOn ℝ ∞ Q (Dom ×ˢ closedBall 0 r))
  (hQT : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ U, ∀ t' ∈ U, ∀ v, Q (W (s, t), v) = Q (W (s, t'), v))
  {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
  (hf₀ : Tendsto (fun w => f (W w)) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0))
  (hf₁ : Tendsto (fderivWithin ℝ (fun w => f (W w)) strip) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0))

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
include he hQT hQs hf hfr hrr hr hs hf₀ hf₁ in
/-- **The frame along the section** tends with its derivative to the frame at the zero section
along the base curve. -/
theorem tendsto_sectionFrame (ht₀ : t₀ ∈ U) {Q' : RealLinearMaps d}
    (hQ' : HasDerivWithinAt (fun a => Q (W (a, t₀), 0)) Q' (Icc 0 1) s) :
    Tendsto (fun w => Q (W w, f (W w))) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 (Q (W (s, t₀), 0))) ∧
      Tendsto (fun w => fderivWithin ℝ (fun w => Q (W w, f (W w))) strip w (1, 0))
        ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 Q') ∧
      Tendsto (fun w => fderivWithin ℝ (fun w => Q (W w, f (W w))) strip w (0, 1))
        ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0) := by
  obtain ⟨hc, -, hcm⟩ := he.contDiffOn_base ht₀
  set F : ℝ × (Fin d → ℂ) → RealLinearMaps d := fun q => Q (W (q.1, t₀), q.2)
  have hF : ContDiffOn ℝ ∞ F (Icc (0 : ℝ) 1 ×ˢ closedBall 0 r) :=
    hQs.comp ((hc.comp contDiffOn_fst fun q hq => hq.1).prodMk contDiffOn_snd)
      fun q hq => ⟨hcm _ hq.1, hq.2⟩
  have hball : ∀ x, f x ∈ closedBall (0 : Fin d → ℂ) r := fun x =>
    mem_closedBall_zero_iff.2 ((hfr x).trans hrr.le)
  have hS : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Fin d → ℂ) r) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ hr.ne']; exact ⟨0, mem_ball_self hr⟩))
  have hfst : Tendsto (fun w : ℝ × ℝ => w.1) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 s) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hz : ((s, 0) : ℝ × ℝ) ∈ strip := ⟨hs, trivial⟩
  have hL : HasFDerivWithinAt (fun w : ℝ × ℝ => Q (W (w.1, t₀), 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ Q').comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) strip
      (s, 0) :=
    HasFDerivWithinAt.comp (f := fun w : ℝ × ℝ => w.1) (g := fun a => Q (W (a, t₀), 0))
      (t := Icc (0 : ℝ) 1) ((s, 0) : ℝ × ℝ) hQ'.hasFDerivWithinAt hasFDerivWithinAt_fst
      fun w hw => hw.1
  obtain ⟨h1, h2⟩ := Punctured.tendsto_comp_end (K := fun w => Q (W w, f (W w))) (F := F)
    (Dom := strip) (z := ((s, 0) : ℝ × ℝ))
    ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ)
    (he.isOpen.preimage continuous_snd) hS hF
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0) 0 (inr ℝ ℝ (Fin d → ℂ))
    (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (mapsTo_id _)
    (fun w hw => by simpa using ⟨hw.1, hr.le⟩) (δ := fun w => f (W w))
    (fun w hw => (he.fderivWithin_comp_end ⟨hw.1.1, hw.2⟩
      (he.differentiableWithinAt_strip hf (he.point w ⟨hw.1.1, hw.2⟩).1)).1)
    (fun w hw => by
      refine ⟨?_, by simpa using ⟨hw.1.1, mem_closedBall_zero_iff.1 (hball (W w))⟩⟩
      simpa [F] using hQT w.1 hw.1.1 w.2 hw.2 t₀ ht₀ (f (W w)))
    ((he.eventually_mem s).mono fun w hw => ⟨⟨hw.1, trivial⟩, hw.2⟩) hz
    (show Tendsto (fun w : ℝ × ℝ => ((w.1, 0) : ℝ × (Fin d → ℂ))) _ (𝓝 (s, 0)) from
      hfst.prodMk_nhds tendsto_const_nhds) hf₀ hf₁
  have e : fderivWithin ℝ (fun w => F (0 + (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (0 : ℝ × ℝ →L[ℝ] (Fin d → ℂ)) w)) strip (s, 0) =
      (ContinuousLinearMap.toSpanSingleton ℝ Q').comp (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    (hL.congr (fun w _ => by simp [F]) (by simp [F])).fderivWithin
      (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) _ hz)
  rw [e] at h2
  refine ⟨by simpa [F] using h1, ?_, ?_⟩
  · simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ (RealLinearMaps d) ((1 : ℝ), (0 : ℝ))).continuous.tendsto
        _).comp h2
  · simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ (RealLinearMaps d) ((0 : ℝ), (1 : ℝ))).continuous.tendsto
        _).comp h2

end Limits

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Where the family is constant along the end at a value its base derivative is zero there. -/
theorem baseDeriv_eq_zero_of_const (he : IsStripEnd Dom J Je l U W κ θ)
    {v : Fin d → ℂ} {w : ℝ × ℝ} (hw : w ∈ Icc (0 : ℝ) 1 ×ˢ U)
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (W w, v)) {q : X}
    (hq : ∀ w' ∈ Icc (0 : ℝ) 1 ×ˢ U, Φ (W w', v) = q) : baseDeriv Φ (W w, v) = 0 := by
  obtain ⟨s, t⟩ := w
  have hs : s ∈ Icc (0 : ℝ) 1 := hw.1
  have ht : t ∈ U := hw.2
  have h1 : baseDeriv Φ (W (s, t), v) ((κ (s, t)).re, (κ (s, t)).im) = 0 := by
    refine (baseDeriv_curve_congr (c₁ := fun a => W (a, t)) (c₂ := fun _ => W (s, t))
      (uniqueDiffOn_Icc zero_lt_one s hs) hs
      (he.hasDerivAt_lines hw).1.hasDerivWithinAt (hasDerivWithinAt_const s _ (W (s, t))) hΦ hΦ
      ?_).trans (map_zero _)
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [hq (a, t) ⟨ha, ht⟩, hq (s, t) hw]
  have h2 : baseDeriv Φ (W (s, t), v) (-(κ (s, t)).im, (κ (s, t)).re) = 0 := by
    refine (baseDeriv_curve_congr (c₁ := fun b => W (s, b)) (c₂ := fun _ => W (s, t))
      (he.isOpen.uniqueDiffWithinAt ht) ht
      (he.hasDerivAt_lines hw).2.hasDerivWithinAt (hasDerivWithinAt_const t U (W (s, t))) hΦ hΦ
      ?_).trans (map_zero _)
    filter_upwards [self_mem_nhdsWithin] with b hb
    rw [hq (s, b) ⟨hs, hb⟩, hq (s, t) hw]
  refine ContinuousLinearMap.ext fun e => ?_
  set k := κ (s, t)
  set u := planeMul k⁻¹ e
  have he' : e = u.1 • (k.re, k.im) + u.2 • (-k.im, k.re) := by
    have hk : k ≠ 0 := (he.hasFDerivAt _ hw).2
    have h3 : planeMul k u = e := by
      simp only [u, planeMul, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      rw [mul_assoc, inv_mul_cancel₀ hk, mul_one]
      simp
    refine h3.symm.trans ?_
    generalize u = u'
    simp [planeMul, Complex.equivRealProdCLM_symm_apply, Complex.equivRealProdCLM_apply]
    ring
  rw [he', map_add, map_smul, map_smul, h1, h2]
  simp

section TermLimit

variable {f : ℝ × ℝ → Fin d → ℂ} {Q : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d} {r r' : ℝ}
  {φ : Fin d → ℝ}
  (hf : ContDiffOn ℝ ∞ f Dom) (hfρ : ∀ x, f x ∈ ball (0 : Fin d → ℂ) ρ)
  (hfr : ∀ x, ‖f x‖ ≤ r') (hrr : r' < r) (hr : 0 < r)
  (hQs : ContDiffOn ℝ ∞ Q (Dom ×ˢ closedBall 0 r))
  (hQu : ∀ q ∈ Dom ×ˢ closedBall (0 : Fin d → ℂ) r, IsUnit (Q q))
  (hQT : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ U, ∀ t' ∈ U, ∀ v, Q (W (s, t), v) = Q (W (s, t'), v))
  (hJc : ∀ x₀ : X, ContDiffOn ℝ ∞
    (fun q : (ℝ × ℝ) × (Fin d → ℂ) => coefficients (fun _ => J q.1) x₀ (0, q.2))
    (Dom ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))
  (hJec : ∀ x₀ : X, ContDiffOn ℝ ∞
    (fun q : ℝ × (Fin d → ℂ) => coefficients (fun _ => Je q.1) x₀ (0, q.2))
    (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))
  (hsq : ∀ c ∈ Dom, ∀ (q : X) (u : TangentSpace 𝓘(ℝ, Fin d → ℂ) q), J c q (J c q u) = -u)
  {q₀ : X} (hq₀ : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, Φ (W w, 0) = q₀)
  {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
  (hf₀ : Tendsto (fun w => f (W w)) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0))
  (hf₁ : Tendsto (fderivWithin ℝ (fun w => f (W w)) strip) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0))

include he h ht₀ hfρ hJec hs hf₀ in
/-- The leading coefficient along the section and its fibre derivative have limits. -/
theorem exists_lead_limit :
    ∃ (A : RealLinearMaps d) (DA : (Fin d → ℂ) →L[ℝ] RealLinearMaps d),
      Tendsto (fun w => chartA Φ (fun _ => J (W w)) (W w, f (W w)))
        ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 A) ∧
      Tendsto (fun w => fderiv ℝ (fun v => chartA Φ (fun _ => J (W w)) (W w, v))
        (f (W w))) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 DA) := by
  obtain ⟨hγ, -, hγm⟩ := he.contDiffOn_base ht₀
  set S : Set ((ℝ × ℝ) × (Fin d → ℂ)) := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ ball 0 ρ
  set Fa : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d :=
    fun q => chartA Φ (fun _ => Je q.1.1) (W (q.1.2, t₀), q.2) with hFa
  have hFas : ContDiffOn ℝ ∞ Fa S :=
    (contDiffOn_chartA_chartB_family
      (π := fun q : (ℝ × ℝ) × (Fin d → ℂ) => (W (q.1.2, t₀), q.2))
      h.isOpen_source h.contMDiffOn h.isInvertible
      ((hγ.comp (f := fun q : (ℝ × ℝ) × (Fin d → ℂ) => q.1.2)
        (contDiff_snd.comp contDiff_fst).contDiffOn fun q hq => hq.1.2).prodMk contDiffOn_snd)
      (fun q hq => h.subset_source ⟨hγm _ hq.1.2, hq.2⟩) (fun q => Je q.1.1) fun x₀ =>
      (hJec x₀).comp (((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).contDiffOn).prodMk
        contDiffOn_snd) fun q hq => ⟨hq.1.1.1, hq.2⟩).1
  have hAw : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, ∀ v ∈ ball (0 : Fin d → ℂ) ρ,
      chartA Φ (fun _ => J (W w)) (W w, v) = Fa ((θ w, w.1), v) :=
    fun w hw v hv => by
      simp only [hFa, (he.family w hw).1]
      exact h.chartA_static ht₀ hw hv _
  have hfst : Tendsto (fun w : ℝ × ℝ => w.1) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 s) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hθ : Tendsto θ ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 s) := by
    simpa using ((he.tendsto s hs).1.add hfst)
  have hpa : Tendsto (fun w => ((θ w, w.1), f (W w))) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l)
      (𝓝[S] ((s, s), 0)) := tendsto_nhdsWithin_iff.2
    ⟨(hθ.prodMk_nhds hfst).prodMk_nhds hf₀,
      (he.eventually_mem s).mono fun w hw => ⟨⟨(he.family w hw).2, hw.1⟩, hfρ _⟩⟩
  have hss : (((s, s), 0) : (ℝ × ℝ) × (Fin d → ℂ)) ∈ S := ⟨⟨hs, hs⟩, mem_ball_self h.radius_pos⟩
  refine ⟨Fa ((s, s), 0), fderiv ℝ (fun v => Fa ((s, s), v)) 0,
    ((hFas.continuousOn _ hss).tendsto.comp hpa).congr'
      ((he.eventually_mem s).mono fun w hw => (hAw w hw _ (hfρ _)).symm), ?_⟩
  refine ((continuousOn_fderiv_section ((uniqueDiffOn_Icc zero_lt_one).prod
    (uniqueDiffOn_Icc zero_lt_one)) isOpen_ball hFas _ hss).tendsto.comp hpa).congr'
    ((he.eventually_mem s).mono fun w hw => ?_)
  exact (Filter.EventuallyEq.fderiv_eq (eventually_of_mem (isOpen_ball.mem_nhds (hfρ _))
    fun v hv => hAw w hw v hv)).symm

include he h ht₀ hfρ hJc hsq hq₀ hs hf₀ in
/-- The transformed term of order zero along the section tends to zero and its fibre derivative to
that at the base point. -/
theorem tendsto_zero_term {B : RealLinearMaps d}
    (hB : HasFDerivAt (fun v => Punctured.cornerFactor
      (chartA Φ (fun _ => J (W (s, t₀))) (W (s, t₀), v)) (κ (s, t₀))
      (chartB Φ (fun _ => J (W (s, t₀))) (W (s, t₀), v))) B 0) :
    Tendsto (fun w => Punctured.cornerFactor
        (chartA Φ (fun _ => J (W w)) (W w, f (W w))) (κ w)
        (chartB Φ (fun _ => J (W w)) (W w, f (W w))))
        ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0) ∧
      Tendsto (fun w => fderiv ℝ (fun v => Punctured.cornerFactor
        (chartA Φ (fun _ => J (W w)) (W w, v)) (κ w)
        (chartB Φ (fun _ => J (W w)) (W w, v))) (f (W w)))
        ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 B) := by
  obtain ⟨hγ, hκγ, hγm⟩ := he.contDiffOn_base ht₀
  set S : Set (ℝ × (Fin d → ℂ)) := Icc (0 : ℝ) 1 ×ˢ ball 0 ρ
  set Fz : ℝ × (Fin d → ℂ) → Fin d → ℂ := fun q => Punctured.cornerFactor
    (chartA Φ (fun _ => J (W (q.1, t₀))) (W (q.1, t₀), q.2)) (κ (q.1, t₀))
    (chartB Φ (fun _ => J (W (q.1, t₀))) (W (q.1, t₀), q.2)) with hFz
  obtain ⟨hAs, hBs⟩ := contDiffOn_chartA_chartB_family
      (π := fun q : ℝ × (Fin d → ℂ) => (W (q.1, t₀), q.2)) (S := S)
      h.isOpen_source h.contMDiffOn h.isInvertible
      ((hγ.comp contDiffOn_fst fun q hq => hq.1).prodMk contDiffOn_snd)
      (fun q hq => h.subset_source ⟨hγm _ hq.1, hq.2⟩)
      (fun q => J (W (q.1, t₀))) fun x₀ => (hJc x₀).comp
        ((hγ.comp (f := fun q : (ℝ × (Fin d → ℂ)) × (Fin d → ℂ) => q.1.1)
          (contDiff_fst.comp contDiff_fst).contDiffOn fun q hq => hq.1.1).prodMk contDiffOn_snd)
        fun q hq => ⟨hγm _ hq.1.1, hq.2⟩
  have hFzs : ContDiffOn ℝ ∞ Fz S := by
    have hk := hκγ.comp (f := fun q : ℝ × (Fin d → ℂ) => q.1) contDiffOn_fst
      (s := S) fun q hq => hq.1
    simp only [hFz, Punctured.cornerFactor_apply]
    exact ((Complex.reCLM.contDiff.comp_contDiffOn hk).smul hBs).sub
      ((Complex.imCLM.contDiff.comp_contDiffOn hk).smul (hAs.clm_apply hBs))
  have hZw : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, ∀ v ∈ ball (0 : Fin d → ℂ) ρ,
      Punctured.cornerFactor (chartA Φ (fun _ => J (W w)) (W w, v)) (κ w)
        (chartB Φ (fun _ => J (W w)) (W w, v)) = Fz (w.1, v) := fun w hw v hv =>
    he.zero_static h ht₀ hw hv (hsq _ (he.point w hw).1) (hsq _ (hγm _ hw.1))
  have hpz : Tendsto (fun w => (w.1, f (W w))) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝[S] (s, 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨(tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk_nhds hf₀,
      (he.eventually_mem s).mono fun w hw => ⟨hw.1, hfρ _⟩⟩
  have hs0 : ((s, 0) : ℝ × (Fin d → ℂ)) ∈ S := ⟨hs, mem_ball_self h.radius_pos⟩
  have hm := mdifferentiableAt_of_contMDiffOn h.isOpen_source h.contMDiffOn
    (h.subset_source (mk_mem_prod (hγm s hs) (mem_ball_self h.radius_pos)))
  have hz0 : Fz (s, 0) = 0 := by
    simp [hFz, chartB, he.baseDeriv_eq_zero_of_const (w := (s, t₀)) ⟨hs, ht₀⟩ hm hq₀]
  refine ⟨(hz0 ▸ (hFzs.continuousOn _ hs0).tendsto.comp hpz).congr'
    ((he.eventually_mem s).mono fun w hw => (hZw w hw _ (hfρ _)).symm), ?_⟩
  rw [← hB.fderiv]
  refine ((continuousOn_fderiv_section (uniqueDiffOn_Icc zero_lt_one) isOpen_ball hFzs _
    hs0).tendsto.comp hpz).congr' ((he.eventually_mem s).mono fun w hw => ?_)
  exact (Filter.EventuallyEq.fderiv_eq (eventually_of_mem (isOpen_ball.mem_nhds (hfρ _))
    fun v hv => hZw w hw v hv)).symm

include he h ht₀ hf hfρ hfr hrr hr hQs hQu hQT hJc hJec hsq hq₀ hs hf₀ hf₁ in
/-- **The limit of the term of order zero.**  If at the base point the frame and the fibre
derivative of the transformed term satisfy `Q' + B Q = Q i φ`, the term in the frame, transformed
to the coordinate of the end, tends to `i φ`. -/
theorem tendsto_frameTerm {Q' B : RealLinearMaps d}
    (hQ' : HasDerivWithinAt (fun a => Q (W (a, t₀), 0)) Q' (Icc 0 1) s)
    (hB : HasFDerivAt (fun v => Punctured.cornerFactor
      (chartA Φ (fun _ => J (W (s, t₀))) (W (s, t₀), v)) (κ (s, t₀))
      (chartB Φ (fun _ => J (W (s, t₀))) (W (s, t₀), v))) B 0)
    (hQB : ∀ u, Q' u + B (Q (W (s, t₀), 0) u) =
      Q (W (s, t₀), 0) fun k => (φ k * Complex.I) * u k) :
    Tendsto (fun w => Punctured.cornerFactor
        (Ring.inverse (Q (W w, f (W w))) * chartA Φ (fun _ => J (W w)) (W w, f (W w)) *
          Q (W w, f (W w))) (κ w) *
        frameTerm (fun x v => chartA Φ (fun _ => J x) (x, v))
          (fun x v => chartB Φ (fun _ => J x) (x, v)) f (fun x => Q (x, f x)) (W w))
      ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 (CR.diagTerm (fun k _ => φ k) (0, 0))) := by
  set lw := (𝓝[Icc (0 : ℝ) 1] s) ×ˢ l
  set a : ℝ × ℝ → (Fin d → ℂ) → RealLinearMaps d := fun x v => chartA Φ (fun _ => J x) (x, v)
  set b : ℝ × ℝ → (Fin d → ℂ) → Fin d → ℂ := fun x v => chartB Φ (fun _ => J x) (x, v)
  obtain ⟨A₀, DA, hA, hDA⟩ := he.exists_lead_limit h ht₀ hfρ hJec hs hf₀
  obtain ⟨hZ, hDZ⟩ := he.tendsto_zero_term h ht₀ hfρ hJc hsq hq₀ hs hf₀ hB
  have hsqw : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, ∀ v ∈ ball (0 : Fin d → ℂ) ρ, ∀ u,
      a (W w) v (a (W w) v u) = -u := fun w hw v hv =>
    chartA_chartA (fun _ _ => hsq _ (he.point w hw).1) (he.subset_strip (he.point w hw).1).1.1
      (h.isInvertible _ (h.subset_source ⟨(he.point w hw).1, hv⟩))
  have hfd : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, DifferentiableWithinAt ℝ f triangleStrip (W w) :=
    fun w hw => he.differentiableWithinAt_strip hf (he.point w hw).1
  -- the small vector
  set e : ℝ × ℝ → Fin d → ℂ := fun w =>
    (κ w).re • fderivWithin ℝ f triangleStrip (W w) (0, 1) +
      (κ w).im • a (W w) (f (W w)) (fderivWithin ℝ f triangleStrip (W w) (0, 1)) +
      (κ w).im • b (W w) (f (W w)) with he_def
  have he0 : Tendsto e lw (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun w =>
      (1 + ‖a (W w) (f (W w))‖) * (2 * ‖fderivWithin ℝ (fun w => f (W w)) strip w‖) +
        (1 + ‖a (W w) (f (W w))‖) *
          ‖Punctured.cornerFactor (a (W w) (f (W w))) (κ w) (b (W w) (f (W w)))‖)
      ((he.eventually_mem s).mono fun w hw => ?_) ?_
    · rw [(he.fderivWithin_comp_end hw (hfd w hw)).2]
      exact norm_sectionVector_le (hsqw w hw _ (hfρ _)) _ (he.hasFDerivAt w hw).2 _
    · simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add hA.norm).mul
        (hf₁.norm.const_mul 2)).add
        (((tendsto_const_nhds (x := (1 : ℝ))).add hA.norm).mul hZ.norm)
  obtain ⟨hG, hG₁, hG₂⟩ := he.tendsto_sectionFrame hf hfr hrr hr hQs hQT hs hf₀ hf₁ ht₀ hQ'
  obtain ⟨-, -, hγm⟩ := he.contDiffOn_base ht₀
  have hu : IsUnit (Q (W (s, t₀), 0)) := hQu _ ⟨hγm s hs, mem_closedBall_self hr.le⟩
  have hGinv : Tendsto (fun w => Ring.inverse (Q (W w, f (W w)))) lw
      (𝓝 (Ring.inverse (Q (W (s, t₀), 0)))) := by
    have hc := hu.unit.continuousAt_ringInverse
    rw [IsUnit.unit_spec] at hc
    exact hc.tendsto.comp hG
  have hap : Tendsto (fun w => (ContinuousLinearMap.apply ℝ (Fin d → ℂ) (e w)).comp
      (fderiv ℝ (a (W w)) (f (W w)))) lw (𝓝 0) := by
    have hc : Continuous fun q : (Fin d → ℂ) × ((Fin d → ℂ) →L[ℝ] RealLinearMaps d) =>
        (ContinuousLinearMap.apply ℝ (Fin d → ℂ) q.1).comp q.2 :=
      ((ContinuousLinearMap.apply ℝ (Fin d → ℂ)).continuous.comp continuous_fst).clm_comp
        continuous_snd
    simpa [Function.comp_def] using (hc.tendsto (0, DA)).comp (he0.prodMk_nhds hDA)
  have hlim := hGinv.mul ((hG₁.add (hA.mul hG₂)).add ((hDZ.add hap).mul hG))
  have hval : Ring.inverse (Q (W (s, t₀), 0)) * (Q' + A₀ * 0 +
      (B + 0) * Q (W (s, t₀), 0)) = CR.diagTerm (fun k _ => φ k) (0, 0) := by
    have h1 : Q' + A₀ * 0 + (B + 0) * Q (W (s, t₀), 0) =
        Q (W (s, t₀), 0) * CR.diagTerm (fun k _ => φ k) (0, 0) :=
      ContinuousLinearMap.ext fun u => by simpa using hQB u
    rw [h1, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  rw [hval] at hlim
  refine hlim.congr' ((he.eventually_mem s).mono fun w hw => ?_)
  have hxm : W w ∈ Dom := (he.point w hw).1
  have hin : ∀ y, f y ∈ closedBall (0 : Fin d → ℂ) r := fun y =>
    mem_closedBall_zero_iff.2 ((hfr y).trans hrr.le)
  obtain ⟨had, hbd⟩ : DifferentiableAt ℝ (a (W w)) (f (W w)) ∧
      DifferentiableAt ℝ (b (W w)) (f (W w)) := by
    obtain ⟨ha, hb⟩ := contDiffOn_chartA_chartB_family
      (π := fun v : Fin d → ℂ => (W w, v)) h.isOpen_source h.contMDiffOn h.isInvertible
      (S := ball 0 ρ) (contDiffOn_const.prodMk contDiffOn_id)
      (fun v hv => h.subset_source ⟨hxm, hv⟩) (fun _ => J (W w))
      fun x₀ => (hJc x₀).comp (contDiffOn_const.prodMk contDiffOn_snd) fun q hq => ⟨hxm, hq.2⟩
    exact ⟨(ha.contDiffAt (isOpen_ball.mem_nhds (hfρ _))).differentiableAt (by simp),
      (hb.contDiffAt (isOpen_ball.mem_nhds (hfρ _))).differentiableAt (by simp)⟩
  exact (cornerFactor_frameTerm (a := a) (b := b) (f := f) (G := fun x => Q (x, f x)) had hbd
    (eventually_of_mem (isOpen_ball.mem_nhds (hfρ (W w))) (hsqw w hw)) (hQu _ ⟨hxm, hin _⟩)
    (he.fderivWithin_comp_end (g := fun x => Q (x, f x)) hw
      (he.differentiableWithinAt_strip (hQs.comp (contDiffOn_id.prodMk hf)
        fun y hy => ⟨hy, hin y⟩) hxm)).2).symm

end TermLimit

end IsStripEnd

end FloerAnalysis
