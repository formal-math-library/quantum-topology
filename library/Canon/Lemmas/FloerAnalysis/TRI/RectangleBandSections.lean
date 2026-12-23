/-
Rectangles of nearby heights as zeros of the band equation.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandChange
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCornerPaths
import Canon.Lemmas.FloerAnalysis.TRI.RectangleReading
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSetting

/-!
# Rectangles of nearby heights as sections

A holomorphic rectangle of height `h + δ`, moved back by the translation in the band, is a map of
the strip without the punctures of heights `0` and `h` with the same germs at the four ends.  In
the tube of a chart family along that strip it is therefore a section of the family, and this
section solves the band equation at the translation `δ`.

## Main results

* `FloerAnalysis.IsRectangleChart.exists_bandSection_of_bounds`,
  `FloerAnalysis.IsRectangleChart.exists_bandSection`: the rectangle is a band section.
* `FloerAnalysis.IsRectangleChart.rectangleEquation_eq_zero`: it solves the band equation.
-/

open Complex Set Metric Filter MeasureTheory Topology HeegaardFloer
open scoped Manifold ContDiff Real ENNReal

noncomputable section

namespace FloerAnalysis

/-- Deep at the punctures the translation is none at the origin and by `δ` at the height `h`. -/
theorem exists_bandPoint_cornerInv {h : ℝ} (hh : 0 < h) :
    ∃ R₀ : ℝ, h + 1 ≤ R₀ ∧ ∀ δ : ℝ, ∀ p ∈ strip, p.2 ≤ -R₀ →
      bandPoint h δ (holoMap (cornerInv 0) p) = holoMap (cornerInv 0) p ∧
        bandPoint h δ (holoMap (cornerInv h) p) = holoMap (cornerInv (h + δ)) p := by
  obtain ⟨R₁, hR₁, hinv⟩ := exists_cornerInv_rectangle hh
  obtain ⟨R₂, -, hsep⟩ := exists_end_separation hh one_pos
  refine ⟨max R₁ R₂, hR₁.trans (le_max_left _ _), fun δ ⟨s, t⟩ hp ht => ?_⟩
  obtain ⟨⟨m₀, e₀, -⟩, m₁, e₁, -⟩ := hinv s hp.1 t (ht.trans (neg_le_neg (le_max_left _ _)))
  have hle : t ≤ -R₂ := ht.trans (neg_le_neg (le_max_right _ _))
  have k₀ := ((hsep _ m₀).1 (by rw [e₀]; exact hle)).2.1
  have k₁ := ((hsep _ m₁).2 (by rw [e₁]; exact hle)).2.1
  rw [abs_lt] at k₀ k₁
  refine ⟨bandPoint_eq_self hh (Or.inl k₀.2.le), ?_⟩
  rw [bandPoint_eq_add hh ⟨by linarith, by linarith⟩, holoMap_cornerInv_eq h,
    holoMap_cornerInv_eq (h + δ)]
  ext <;> simp [add_assoc]

namespace IsRectangleChart

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X} {h δ : ℝ} {x y z v : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) {u : C(closedBall (0 : ℂ) 1, X)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {T₀ T₁ : Set X}
  {e : X → E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A rectangle moved back by the translation is smooth on the strip without the punctures. -/
theorem _root_.FloerAnalysis.IsHolomorphicRectangle.contMDiffOn_stripForm_bandPoint
    {J : ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
    (hh : 0 < h) (hδ : |δ| < bandRadius h)
    (hf : IsHolomorphicRectangle Ta Tb Tc Td (h + δ) J (diskExtension u)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun q => stripForm u (bandPoint h δ q))
      (rectangleStrip h) :=
  hf.contMDiffOn_stripForm.comp
    ((contDiff_bandPoint h).comp (contDiff_prodMk_right δ)).contMDiff.contMDiffOn
    fun _ hq => bandPoint_mem_rectangleStrip hh hδ hq

include H in
/-- A rectangle of a nearby height in the tube of a chart family that tends exponentially with its
differential to the four vertices, in the coordinates of the ends, is a band section of it. -/
theorem exists_bandSection_of_bounds (hp' : p ≠ ⊤) (T : IsStripTarget (E := Fin d → ℂ) T₀ T₁ e)
    {hC : IsSpaced ({0, h} : Finset ℝ)}
    {J : ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
    (hδ : |δ| < bandRadius h)
    (hf : IsHolomorphicRectangle Ta Tb Tc Td (h + δ) J (diskExtension u))
    (hx : ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, p.2 ≤ -R₀ →
      dist (e (stripForm u p)) (e x) ≤ C₀ * Real.exp (η * p.2) ∧
      ‖fderivWithin ℝ (e ∘ stripForm u) strip p‖ ≤ C₀ * Real.exp (η * p.2))
    (hv : ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, R₀ ≤ p.2 →
      dist (e (stripForm u p)) (e v) ≤ C₀ * Real.exp (-η * p.2) ∧
      ‖fderivWithin ℝ (e ∘ stripForm u) strip p‖ ≤ C₀ * Real.exp (-η * p.2))
    (hy : ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, R₀ ≤ (-1) * p.2 →
      ContinuousWithinAt (fun q => stripForm u (holoMap (cornerInv 0) q)) strip p ∧
      DifferentiableWithinAt ℝ (e ∘ fun q => stripForm u (holoMap (cornerInv 0) q)) strip p ∧
      dist (e (stripForm u (holoMap (cornerInv 0) p))) (e y) ≤
        C₀ * Real.exp (-η * ((-1) * p.2)) ∧
      ‖fderivWithin ℝ (e ∘ fun q => stripForm u (holoMap (cornerInv 0) q)) strip p‖ ≤
        C₀ * Real.exp (-η * ((-1) * p.2)))
    (hz : ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, R₀ ≤ (-1) * p.2 →
      ContinuousWithinAt (fun q => stripForm u (holoMap (cornerInv (h + δ)) q)) strip p ∧
      DifferentiableWithinAt ℝ (e ∘ fun q => stripForm u (holoMap (cornerInv (h + δ)) q)) strip p ∧
      dist (e (stripForm u (holoMap (cornerInv (h + δ)) p))) (e z) ≤
        C₀ * Real.exp (-η * ((-1) * p.2)) ∧
      ‖fderivWithin ℝ (e ∘ fun q => stripForm u (holoMap (cornerInv (h + δ)) q)) strip p‖ ≤
        C₀ * Real.exp (-η * ((-1) * p.2)))
    {r : ℝ} (hr : r < ρ)
    (hread : ∀ q ∈ rectangleStrip h,
      (q, stripForm u (bandPoint h δ q)) ∈ W ∧ ‖Ψ (q, stripForm u (bandPoint h δ q))‖ ≤ r) :
    ∃ ξ : Punctured.PuncturedSections d hC p,
      EqOn (Punctured.rep ξ) (fun q => Ψ (q, stripForm u (bandPoint h δ q))) (rectangleStrip h) ∧
        IsBandSection h Φ ρ δ (Punctured.rep ξ) u := by
  have hh := H.height_pos
  have hk : 0 < h + δ := by linarith [(add_mem_Icc_of_abs_lt_bandRadius hδ).1]
  set g : ℝ × ℝ → X := fun q => stripForm u (bandPoint h δ q) with hg
  by_contra hG
  obtain ⟨R₁, hR₁, hband⟩ := exists_bandPoint_cornerInv hh
  have hzero : rectangleBandWeight h 0 = 0 := bandWeight_eq_zero hh (Or.inl
      (div_nonneg hh.le (by norm_num)))
  have hone : rectangleBandWeight h h = 1 := bandWeight_eq_one hh ⟨half_le_self hh.le,
      le_mul_of_one_le_left hh.le one_le_two⟩
  have hmono := strictMono_bandPoint_snd hh hδ
  -- an end read through the translation is one of the rectangle
  have hend : ∀ (O : Set (ℝ × ℝ)), IsOpen O → ∀ (F G : ℝ × ℝ → X),
      EqOn F G (strip ∩ O) → ∀ q ∈ strip ∩ O,
      fderivWithin ℝ (e ∘ F) strip q = fderivWithin ℝ (e ∘ G) strip q ∧
        e ∘ F =ᶠ[𝓝[strip] q] e ∘ G := fun O hO F G hFG q hq => by
    have hev : e ∘ F =ᶠ[𝓝[strip] q] e ∘ G :=
      mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (hO.mem_nhds hq.2))) fun a ha => congrArg e (hFG ha)
    exact ⟨hev.fderivWithin_eq (congrArg e (hFG hq)), hev⟩
  obtain ⟨η₀, hη₀, C₀, R₀, hb₀⟩ := hx
  obtain ⟨η₃, hη₃, C₃, R₃, hb₃⟩ := hv
  have hcorner : ∀ (c c' : ℝ) (w : X), (∀ q ∈ strip, q.2 ≤ -R₁ →
        bandPoint h δ (holoMap (cornerInv c) q) = holoMap (cornerInv c') q) →
      (∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, R₀ ≤ (-1) * p.2 →
        ContinuousWithinAt (fun q => stripForm u (holoMap (cornerInv c') q)) strip p ∧
        DifferentiableWithinAt ℝ (e ∘ fun q => stripForm u (holoMap (cornerInv c') q)) strip p ∧
        dist (e (stripForm u (holoMap (cornerInv c') p))) (e w) ≤
          C₀ * Real.exp (-η * ((-1) * p.2)) ∧
        ‖fderivWithin ℝ (e ∘ fun q => stripForm u (holoMap (cornerInv c') q)) strip p‖ ≤
          C₀ * Real.exp (-η * ((-1) * p.2))) →
      ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, R₀ ≤ (-1) * p.2 →
        ContinuousWithinAt (fun q => g (holoMap (cornerInv c) q)) strip p ∧
        DifferentiableWithinAt ℝ (e ∘ fun q => g (holoMap (cornerInv c) q)) strip p ∧
        dist (e (g (holoMap (cornerInv c) p))) (e w) ≤ C₀ * Real.exp (-η * ((-1) * p.2)) ∧
        ‖fderivWithin ℝ (e ∘ fun q => g (holoMap (cornerInv c) q)) strip p‖ ≤
          C₀ * Real.exp (-η * ((-1) * p.2)) := by
    intro c c' w heq hw
    obtain ⟨η, hη, C, R', hb⟩ := hw
    refine ⟨η, hη, C, max R' (R₁ + 1), fun q hq hqR => ?_⟩
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hb q hq (le_of_max_le_left hqR)
    have hqR₁ : q.2 < -R₁ := by linarith [le_max_right R' (R₁ + 1)]
    have hFG : EqOn (fun a => g (holoMap (cornerInv c) a))
        (fun a => stripForm u (holoMap (cornerInv c') a))
        (strip ∩ {a | a.2 < -R₁}) := fun a ha => by
      simp only [hg, heq a ha.1 (le_of_lt ha.2)]
    have hO : IsOpen {a : ℝ × ℝ | a.2 < -R₁} := isOpen_lt continuous_snd continuous_const
    obtain ⟨h₁, h₂⟩ := hend _ hO _ _ hFG q ⟨hq, hqR₁⟩
    refine ⟨b₁.congr_of_eventuallyEq (mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hqR₁))) fun a ha => hFG ha) (hFG ⟨hq, hqR₁⟩),
      b₂.congr_of_eventuallyEq h₂ (congrArg e (hFG ⟨hq, hqR₁⟩)), ?_, h₁ ▸ b₄⟩
    exact (congrArg (fun a => dist (e a) (e w)) (hFG ⟨hq, hqR₁⟩)).trans_le b₃
  obtain ⟨K, k, hK, hk', hdec⟩ := H.exists_decay_of_form T hC
    (hf.contMDiffOn_stripForm_bandPoint hh hδ)
    (fun t => hf.edge_right _ (norm_stripMap_of_re_eq_one (by simp [bandPoint]))
      (re_stripMap_pos_of_re_eq_one (by simp [bandPoint])).le)
    (fun t ht => by
      simpa [stripForm, bandPoint] using hf.edge_lower (t + δ * rectangleBandWeight h t)
        (by simpa [hzero] using (hmono ht).le))
    (fun t ht ht' => by
      simpa [stripForm, bandPoint] using hf.edge_middle (t + δ * rectangleBandWeight h t)
        (by simpa [hzero] using (hmono ht).le) (by simpa [hone] using (hmono ht').le))
    (fun t ht => by
      simpa [stripForm, bandPoint] using hf.edge_upper (t + δ * rectangleBandWeight h t)
        (by simpa [hone] using (hmono ht).le))
    ⟨η₀, hη₀, C₀, max R₀ 1, fun q hq hqR => by
      have hFG : EqOn g (stripForm u) (strip ∩ {a | a.2 < 0}) := fun a ha => by
        have ha' : a.2 < 0 := ha.2
        simp only [hg, bandPoint_eq_self hh (x := a) (Or.inl
            (ha'.le.trans (div_nonneg hh.le (by norm_num))))]
      have hq0 : q.2 < 0 := hqR.trans_lt (neg_lt_zero.2 (zero_lt_one.trans_le (le_max_right R₀ 1)))
      obtain ⟨b₁, b₂⟩ := hb₀ q hq (show q.2 ≤ -R₀ from hqR.trans (neg_le_neg (le_max_left R₀ 1)))
      obtain ⟨h₁, -⟩ := hend _ (isOpen_lt continuous_snd continuous_const) _ _ hFG q ⟨hq, hq0⟩
      exact ⟨(congrArg (fun a => dist (e a) (e _)) (hFG ⟨hq, hq0⟩)).trans_le b₁, h₁ ▸ b₂⟩⟩
    ⟨η₃, hη₃, C₃, max R₃ (3 * h + 1), fun q hq hqR => by
      have hFG : EqOn g (stripForm u) (strip ∩ {a | 3 * h < a.2}) :=
        fun a ha => by simp only [hg, bandPoint_eq_self hh (x := a) (Or.inr (le_of_lt ha.2))]
      have hq0 : 3 * h < q.2 := by linarith [le_max_right R₃ (3 * h + 1)]
      obtain ⟨b₁, b₂⟩ := hb₃ q hq (show R₃ ≤ q.2 from (le_max_left R₃ (3 * h + 1)).trans hqR)
      obtain ⟨h₁, -⟩ := hend _ (isOpen_lt continuous_const continuous_snd) _ _ hFG q ⟨hq, hq0⟩
      exact ⟨(congrArg (fun a => dist (e a) (e _)) (hFG ⟨hq, hq0⟩)).trans_le b₁, h₁ ▸ b₂⟩⟩
    (hcorner 0 0 y (fun q hq hqR => (hband δ q hq hqR).1) hy)
    (hcorner h (h + δ) z (fun q hq hqR => (hband δ q hq hqR).2) hz) hr hread
  obtain ⟨ξ, hξ⟩ := Punctured.exists_section_of_decay (hC := hC) hp' hK hk' hdec
  rw [← rectangleStrip_eq] at hξ
  exact hG ⟨ξ, hξ, ⟨r, hr, fun q hq => (hξ hq).symm ▸ (hread q hq).2⟩, fun q hq => by
    rw [hξ hq]
    exact (H.right_inv _ (hread q hq).1).2.symm⟩

include H in
/-- **A rectangle of a nearby height in the tube of a chart family is a band section of it.** -/
theorem exists_bandSection (hp' : p ≠ ⊤) (T : IsStripTarget (E := Fin d → ℂ) T₀ T₁ e)
    {hC : IsSpaced ({0, h} : Finset ℝ)}
    {J : ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
    (hδ : |δ| < bandRadius h)
    (hf : IsHolomorphicRectangle Ta Tb Tc Td (h + δ) J (diskExtension u)) {δ₀ δ₁ : ℝ}
    (hx : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ)
      (fun p => cornerForm 1 (diskExtension u) (p.1, -p.2)) x)
    (hy : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ)
      (fun p => vertexForm 0 δ₀ (diskExtension u) (p.1, -p.2)) y)
    (hz : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ)
      (fun p => vertexForm (h + δ) δ₁ (diskExtension u) (p.1, -p.2)) z)
    (hv : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ) (cornerForm 1 (diskExtension u)) v) {r : ℝ}
    (hr : r < ρ)
    (hread : ∀ q ∈ rectangleStrip h,
      (q, stripForm u (bandPoint h δ q)) ∈ W ∧ ‖Ψ (q, stripForm u (bandPoint h δ q))‖ ≤ r) :
    ∃ ξ : Punctured.PuncturedSections d hC p,
      EqOn (Punctured.rep ξ) (fun q => Ψ (q, stripForm u (bandPoint h δ q))) (rectangleStrip h) ∧
        IsBandSection h Φ ρ δ (Punctured.rep ξ) u := by
  have hk : 0 < h + δ := by linarith [(add_mem_Icc_of_abs_lt_bandRadius hδ).1, H.height_pos]
  have hgc : stripForm u = cornerForm 1 (diskExtension u) := stripForm_eq_cornerForm u
  by_contra hG
  obtain ⟨η₀, hη₀, C₀, R₀, -, -, hb₀⟩ := exists_end_bound_neg T.contMDiff hx
  obtain ⟨η₃, hη₃, C₃, R₃, -, -, hb₃⟩ := exists_end_bound T.contMDiff hv
  obtain ⟨τ₀, -, hτ₀⟩ := exists_vertexTime hk |δ₀|
  obtain ⟨τ₁, -, hτ₁⟩ := exists_vertexTime hk |δ₁|
  refine hG ?_
  refine H.exists_bandSection_of_bounds hp' T hδ hf
    ⟨η₀, hη₀, C₀, R₀, fun q hq hqR => hgc ▸ hb₀ q ⟨hq.1, hqR⟩⟩
    ⟨η₃, hη₃, C₃, R₃, fun q hq hqR => hgc ▸ hb₃ q ⟨hq.1, hqR⟩⟩ ?_ ?_ hr hread
  · rw [hgc]
    exact exists_corner_end_bound T.contMDiff
      (hf.isStripSolution_vertex_first hk (hτ₀ _ le_rfl δ₀ le_rfl)).contMDiffOn hy
  · rw [hgc]
    exact exists_corner_end_bound T.contMDiff
      (hf.isStripSolution_vertex_second hk (hτ₁ _ le_rfl δ₁ le_rfl)).contMDiffOn hz

include H in
omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The band section of a holomorphic rectangle solves the band equation.** -/
theorem rectangleEquation_eq_zero {P : Type*} {hC : IsSpaced ({0, h} : Finset ℝ)}
    {J : P → ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
    {c : P}
    (hf : IsHolomorphicRectangle Ta Tb Tc Td (h + δ) (fun ζ => J c (h + δ, ζ)) (diskExtension u))
    {ξ : Punctured.PuncturedSections d hC p} (hξ : IsBandSection h Φ ρ δ (Punctured.rep ξ) u) :
    rectangleEquation h Φ J ((c, δ), ξ) = 0 := by
  have hh := H.height_pos
  set Jets : ℝ × ℝ → TR.Jet d :=
    ⇑(ξ : Lp (TR.Jet d) p (puncturedMeasure ({0, h} : Finset ℝ))) with hJets
  have hball : ball (0 : ℂ) 1 ⊆ closedBall 0 1 \ rectangleCorners (h + δ) := fun w hw =>
    ⟨ball_subset_closedBall hw, disjoint_left.1 (disjoint_ball_rectangleCorners _) hw⟩
  have hsm := contMDiffOn_stripForm_openStrip (u := u) (hf.smooth.mono hball)
  have hξs : ContDiffOn ℝ ∞ (Punctured.rep ξ) openStrip := H.contDiffOn_rep_band hξ hsm
  obtain ⟨B, -, hB⟩ := exists_bound_deriv_bandWeight hh
  have hw : Continuous (deriv (rectangleBandWeight h)) :=
    (contDiff_bandWeight (h := h)).continuous_deriv (by simp)
  have hexpr : (fun q => TR.jetExpr (rectangleLead h Φ J)
      (Punctured.scaledZero ({0, h} : Finset ℝ) (rectangleZero h Φ J)) q ((c, δ), Jets q))
      =ᵐ[puncturedMeasure ({0, h} : Finset ℝ)]
      fun q => -δ • bandTerm (deriv (rectangleBandWeight h)) ξ q := by
    filter_upwards [Punctured.jet_ae_eq_fderiv ξ (hξs.of_le (by simp)),
      coeFn_bandTerm hw hB ξ, Punctured.ae_mem_interior ({0, h} : Finset ℝ)] with q hq hqw hqi
    have hqo : q ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ hqi
    have hqS := openStrip_subset_rectangleStrip h hqo
    have hqV : (q, Punctured.rep ξ q) ∈ V := by
      obtain ⟨r, hr, hle⟩ := hξ.1
      exact H.subset_source ⟨hqS, mem_ball_zero_iff.2 ((hle q hqS).trans_lt hr)⟩
    have hev : (fun a => stripForm u (bandPoint h δ a)) =ᶠ[𝓝 q]
        fun a => Φ (a, Punctured.rep ξ a) :=
      mem_of_superset (isOpen_openStrip.mem_nhds hqo) fun a ha =>
        hξ.2 a (openStrip_subset_rectangleStrip h ha)
    have key : (GLUB.flatDeriv (stripForm u) (bandPoint h δ q) (1, 0) : Fin d → ℂ) +
        GLUB.flatPath (fun _ : ℝ => J c (rectanglePoint h δ q)) 0
          (Φ (q, Punctured.rep ξ q)) (GLUB.flatDeriv (stripForm u) (bandPoint h δ q) (0, 1)) =
            0 := by
      have h₀ := mfderiv_cornerForm_equation norm_one hf.sq (hf.smooth.mono hball) hf.holomorphic
        (p := bandPoint h δ q) hqo.1
      rw [← stripForm_eq_cornerForm, hξ.2 q hqS] at h₀
      simp only [discChart, one_mul] at h₀
      exact h₀
    have hP : HasFDerivAt (bandPoint h δ) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (bandSpeed h δ q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
      have hd : HasDerivAt (fun t => t + δ * rectangleBandWeight h t) (bandSpeed h δ q.2) q.2 :=
        (hasDerivAt_id _).add (((contDiff_bandWeight (h := h)).differentiable (by simp)
          q.2).hasDerivAt.const_mul δ)
      exact hasFDerivAt_fst.prodMk (hd.comp_hasFDerivAt q hasFDerivAt_snd)
    have hdu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (stripForm u) (bandPoint h δ q) :=
      (hsm.contMDiffAt (isOpen_openStrip.mem_nhds
        (show bandPoint h δ q ∈ openStrip from ⟨hqo.1, mem_univ _⟩))).mdifferentiableAt
        (by simp)
    have hchain : ∀ a : ℝ × ℝ, (GLUB.flatDeriv (fun b => Φ (b, Punctured.rep ξ b)) q a :
        Fin d → ℂ) = GLUB.flatDeriv (stripForm u) (bandPoint h δ q)
          (a.1, bandSpeed h δ q.2 • a.2) := fun a => by
      show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (fun b => Φ (b, Punctured.rep ξ b)) q a = _
      rw [← hev.mfderiv_eq]
      have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) q hdu
        hP.differentiableAt.mdifferentiableAt
      rw [mfderiv_eq_fderiv, hP.fderiv] at hc
      exact ContinuousLinearMap.ext_iff.1 hc a
    have hΦ := (H.contMDiffOn.contMDiffAt (H.isOpen_source.mem_nhds hqV)).mdifferentiableAt
      (by simp)
    have hd := (hξs.contDiffAt (isOpen_openStrip.mem_nhds hqo)).differentiableAt (by simp)
    have hs := (GLUB.mfderiv_chart_section hΦ hd (1, 0)).symm.trans (hchain (1, 0))
    have ht := (GLUB.mfderiv_chart_section hΦ hd (0, 1)).symm.trans (hchain (0, 1))
    simp only [smul_eq_mul, mul_zero, mul_one] at hs ht
    rw [show ((0 : ℝ), bandSpeed h δ q.2) = bandSpeed h δ q.2 • ((0 : ℝ), (1 : ℝ)) by simp,
      map_smul] at ht
    have hinv := H.isInvertible _ hqV
    set Jq : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
      GLUB.flatPath (fun _ : ℝ => J c (rectanglePoint h δ q)) q.1 (Φ (q, Punctured.rep ξ q))
    have key' : GLUB.flatDeriv (stripForm u) (bandPoint h δ q) (1, 0) +
        Jq (GLUB.flatDeriv (stripForm u) (bandPoint h δ q) (0, 1)) = 0 := key
    have h₂ : Jq (GLUB.baseDeriv Φ (q, Punctured.rep ξ q) (0, 1)) +
        Jq (GLUB.fibreDeriv Φ (q, Punctured.rep ξ q) (fderiv ℝ (Punctured.rep ξ) q (0, 1))) =
          bandSpeed h δ q.2 • Jq (GLUB.flatDeriv (stripForm u) (bandPoint h δ q) (0, 1)) := by
      rw [← map_add, ht, map_smul]
    have hzero : GLUB.flatPath (fun _ : ℝ => fun x : X =>
        (0 : TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x))
        q.1 (Φ (q, Punctured.rep ξ q)) = 0 := rfl
    have hall : bandSpeed h δ q.2 • fderiv ℝ (Punctured.rep ξ) q (1, 0) +
        rectangleLead h Φ J q ((c, δ), Punctured.rep ξ q)
          (fderiv ℝ (Punctured.rep ξ) q (0, 1)) +
          rectangleZero h Φ J q ((c, δ), Punctured.rep ξ q) = 0 := by
      refine hinv.bijective.1 (Eq.trans ?_ (map_zero _).symm)
      simp only [rectangleLead, rectangleZero, GLUB.chartA, GLUB.chartB, hzero,
        ContinuousLinearMap.comp_apply, map_add, map_smul, hinv.self_apply_inverse,
        _root_.zero_apply, add_zero]
      simp only [bandSpeed] at hs h₂ ⊢
      linear_combination (norm := module) (1 + δ * deriv (rectangleBandWeight h) q.2) • hs + h₂ +
        (1 + δ * deriv (rectangleBandWeight h) q.2) • key'
    simp only [TR.jetExpr, Punctured.scaledZero, hJets, hq, map_smul, ← smul_add]
    rw [hqw, hq]
    rw [bandSpeed, add_smul, one_smul] at hall
    linear_combination (norm := module) Punctured.scale ({0, h} : Finset ℝ) q • hall
  have hm : MemLp (fun q => TR.jetExpr (rectangleLead h Φ J)
      (Punctured.scaledZero ({0, h} : Finset ℝ) (rectangleZero h Φ J)) q ((c, δ), Jets q)) p
      (puncturedMeasure ({0, h} : Finset ℝ)) :=
    (memLp_congr_ae hexpr).2 ((Lp.memLp (bandTerm (deriv (rectangleBandWeight h)) ξ)).const_smul (-δ))
  rw [rectangleEquation, Punctured.puncturedMap, dif_pos hm]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (hm.toLp _) (δ • bandTerm (deriv (rectangleBandWeight h)) ξ),
    hm.coeFn_toLp, Lp.coeFn_smul δ (bandTerm (deriv (rectangleBandWeight h)) ξ), hexpr,
    Lp.coeFn_zero (Fin d → ℂ) p (puncturedMeasure ({0, h} : Finset ℝ))] with q h₁ h₂ h₃ h₄ h₅
  rw [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, h₄, h₅, neg_smul, neg_add_cancel]
  rfl

end IsRectangleChart

end FloerAnalysis
