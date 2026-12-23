/-
The triangle of a section in a chart family along a triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.TriangleRepEnds
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSections
import Canon.Lemmas.FloerAnalysis.TRI.TriangleZeroSection
import Canon.Lemmas.FloerAnalysis.TRI.ZeroTriangle

/-!
# Triangles of sections

A section of class `W^{1,p}` with small values of the strip without the origin is, in a chart
family along a triangle, the section of a Whitney triangle.  All triangles with sections in one
chart family have the class of the zero section, hence one class.  So the representative of a
small good section lies over that class.

## Main results

* `FarFloer.Signs.exists_whitneyTriangle_of_section`: the triangle of a section.
* `FarFloer.Signs.mk_eq_of_isTriangleSection`: one class in one chart family.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FloerAnalysis

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ Tγ : Set X}
  {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The triangle of a section.** -/
theorem exists_whitneyTriangle_of_section (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tβ ∩ Tγ)
    (hv : v ∈ Tα ∩ Tγ) {ξ : Punctured.PuncturedSections d isSpaced_zero p} {r : ℝ} (hr : r < ρ)
    (hξ : ∀ q, ‖Punctured.rep ξ q‖ ≤ r) :
    ∃ u : C(closedBall (0 : ℂ) 1, X), IsWhitneyTriangle Tα Tβ Tγ x y v u ∧
      IsTriangleSection Φ ρ (Punctured.rep ξ) u := by
  set g : ℂ → ℝ × ℝ := fun w => (w.re, w.im)
  have hgc : Continuous g := Complex.continuous_re.prodMk Complex.continuous_im
  have hg : ∀ w ∈ {w : ℂ | w.re ∈ Icc (0 : ℝ) 1} \ {0}, g w ∈ FloerAnalysis.triangleStrip :=
    fun w hw => ⟨⟨hw.1, mem_univ _⟩, fun h =>
      hw.2 (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))⟩
  have hball : ∀ q, Punctured.rep ξ q ∈ ball (0 : Fin d → ℂ) ρ := fun q =>
    mem_ball_zero_iff.2 ((hξ q).trans_lt hr)
  have hend : ∀ (z : X) (l : Filter ℂ),
      (∀ᶠ w in l, w ∈ {w : ℂ | w.re ∈ Icc (0 : ℝ) 1} \ {0}) →
      (∀ᶠ w in l, Φ (g w, 0) = z) →
      (∀ T : ℝ, ∀ᶠ w in l, T ≤ |w.im| ∨ cornerSize 0 w ≤ Real.exp (-(2 * Real.pi * T))) →
      Tendsto (fun w => Φ (g w, Punctured.rep ξ (g w))) l (𝓝 z) := fun z l hl hz hfar => by
    refine hc.tendsto_chart_of_small (hl.mono hg) hz
      (NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_)
    obtain ⟨T, hT⟩ := Punctured.exists_norm_rep_le_of_end hp hp' ξ (half_pos hε)
    filter_upwards [hl, hfar T] with w hw hwT
    refine (hT (g w) (puncturedStrip_zero ▸ hg w hw) ?_).trans_lt (half_lt_self hε)
    refine hwT.imp id fun h => ⟨0, Finset.mem_singleton_self 0, ?_⟩
    simpa [g, Complex.equivRealProdCLM_symm_apply, Complex.re_add_im] using h
  set S := {w : ℂ | w.re ∈ Icc (0 : ℝ) 1}
  have him : ∀ {F : Filter ℝ} {P : ℝ → Prop}, (∀ᶠ t in F, P t) →
      ∀ᶠ w in comap Complex.im F ⊓ 𝓟 S, P w.im ∧ w ∈ S := fun h =>
    ((tendsto_comap.mono_left inf_le_left).eventually h).and
      (mem_inf_of_right (mem_principal_self _))
  obtain ⟨u, hux, huy, huv, hu⟩ := exists_continuousMap_of_ends
    (f := fun w => Φ (g w, Punctured.rep ξ (g w)))
    (hc.contMDiffOn.continuousOn.comp
      (hgc.continuousOn.prodMk ((Punctured.continuousOn_rep ξ).comp hgc.continuousOn
        fun w hw => puncturedStrip_zero ▸ hg w hw))
      fun w hw => hc.subset_source ⟨hg w hw, hball _⟩)
    (hend x _ ((him (eventually_ne_atBot 0)).mono fun w hw =>
      ⟨hw.2, fun h => hw.1 (by rw [mem_singleton_iff.1 h]; rfl)⟩)
      ((him (eventually_lt_atBot (min (-R) 0))).mono fun w hw => hc.zero_neg _
        (hc.zero_mem (hg w ⟨hw.2, fun h => (hw.1.trans_le (min_le_right _ _)).ne
          (by rw [mem_singleton_iff.1 h]; rfl)⟩)) (hw.1.trans_le (min_le_left _ _)))
      fun T => (him (eventually_le_atBot (-|T|))).mono fun w hw =>
        Or.inl (by linarith [hw.1, le_abs_self T, neg_le_abs w.im]))
    (hend v _ ((him (eventually_ne_atTop 0)).mono fun w hw =>
      ⟨hw.2, fun h => hw.1 (by rw [mem_singleton_iff.1 h]; rfl)⟩)
      ((him (eventually_gt_atTop (max R 0))).mono fun w hw => hc.zero_pos _
        (hc.zero_mem (hg w ⟨hw.2, fun h => ((le_max_right _ _).trans_lt hw.1).ne'
          (by rw [mem_singleton_iff.1 h]; rfl)⟩)) ((le_max_left _ _).trans_lt hw.1))
      fun T => (him (eventually_ge_atTop |T|)).mono fun w hw =>
        Or.inl (by linarith [hw.1, le_abs_self T, le_abs_self w.im]))
    (hend y _ self_mem_nhdsWithin (by
      obtain ⟨δ, hδ, -, hdeep⟩ := exists_cornerCoord_lt R
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((hgc.norm.tendsto' 0 0 (by simp [g, Prod.norm_def])).eventually (eventually_le_nhds hδ))]
        with w hw hwδ
      exact hc.zero_corner _ (hg w hw) (hdeep _ (hg w hw) hwδ))
      fun T => nhdsWithin_le_nhds <| by
        have hcont : Continuous fun w : ℂ => cornerSize 0 w := by
          simp only [cornerSize, cornerExp]; fun_prop
        exact ((hcont.tendsto' 0 0 (by simp [cornerSize, cornerExp])).eventually
          (eventually_le_nhds (Real.exp_pos _))).mono fun w hw => Or.inr hw)
  have hform : ∀ q ∈ FloerAnalysis.triangleStrip,
      stripForm u q = Φ (q, Punctured.rep ξ q) := fun q hq => by
    obtain ⟨hb, hne⟩ := trianglePoint_mem hq
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    rw [show stripForm u q = u ⟨trianglePoint q, hb⟩ from dif_pos hb,
      hu _ hne.1 hne.2.1 hne.2.2]
    simp [g, trianglePoint, stripInv_stripMap (w := q.1 + q.2 * Complex.I)
      (by simpa using hq.1.1)]
  refine ⟨u, ⟨hux, huy, huv, fun z hz hre => ?_, fun z hz hre him' => ?_, fun z hz hre him' => ?_⟩,
    ⟨r, hr, fun q _ => hξ q⟩, hform⟩
  all_goals
    by_cases hI : (z : ℂ) = -Complex.I
    · first
      | exact hux z hI ▸ hx.1
      | exact hux z hI ▸ hx.2
      | exact absurd (show (0 : ℝ) ≤ -1 by simpa [hI] using him') (by norm_num)
    by_cases hI' : (z : ℂ) = Complex.I
    · first
      | exact huv z hI' ▸ hv.1
      | exact huv z hI' ▸ hv.2
      | exact absurd (show (1 : ℝ) ≤ 0 by simpa [hI'] using him') (by norm_num)
    by_cases h1 : (z : ℂ) = -1
    · first
      | exact huy z h1 ▸ hy.1
      | exact huy z h1 ▸ hy.2
      | exact absurd (show (0 : ℝ) ≤ -1 by simpa [h1] using hre) (by norm_num)
    have hre0 : (z : ℂ).re ≠ 0 := fun h => (eq_neg_I_or_eq_I hz h).elim (fun e => hI e.1)
      fun e => hI' e.1
    rw [hu z hI h1 hI']
    have hm := re_stripInv_mem (mem_closedBall_zero_iff.1 z.2) hI hI'
    have hback := stripMap_stripInv_of_ne (mem_closedBall_zero_iff.1 z.2) hI hI'
  · simp only [g, re_stripInv_eq_one hz (lt_of_le_of_ne hre hre0.symm)]
    exact (hc.edge_one _ _ (hball _)).2 (Punctured.rep_mem_edge ξ (Or.inr rfl))
  · have him0 : (z : ℂ).im ≠ 0 := fun h => h1 (eq_neg_one_of_im_eq_zero hz h hre)
    simp only [g, re_stripInv_eq_zero hz (lt_of_le_of_ne hre hre0)]
    refine (hc.edge_lower _ ?_ _ (hball _)).2 (Punctured.rep_mem_edge ξ (Or.inl rfl))
    rw [← im_stripMap_neg_iff hm, hback]
    exact lt_of_le_of_ne him' him0
  · have him0 : (z : ℂ).im ≠ 0 := fun h => h1 (eq_neg_one_of_im_eq_zero hz h hre)
    simp only [g, re_stripInv_eq_zero hz (lt_of_le_of_ne hre hre0)]
    refine (hc.edge_upper _ ?_ _ (hball _)).2 (Punctured.rep_mem_edge ξ (Or.inl rfl))
    rw [← im_stripMap_pos_iff hm, hback]
    exact lt_of_le_of_ne him' him0.symm

omit [Fact (1 ≤ p)] in
/-- **One class in one chart family.**  Triangles with sections in one chart family have one
class. -/
theorem mk_eq_of_isTriangleSection (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    {u w : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
    (hw : IsWhitneyTriangle Tα Tβ Tγ x y v w) {ξ ζ : ℝ × ℝ → Fin d → ℂ}
    (hξ : IsTriangleSection Φ ρ ξ u) (hζ : IsTriangleSection Φ ρ ζ w) :
    (Quot.mk _ ⟨u, hu⟩ : TriangleClass Tα Tβ Tγ x y v) = Quot.mk _ ⟨w, hw⟩ := by
  obtain ⟨u₀, hu₀, hu₀f, hhu⟩ := hc.exists_zero_triangle hu hξ
  obtain ⟨w₀, hw₀, hw₀f, hhw⟩ := hc.exists_zero_triangle hw hζ
  have h0 : ∀ {a : C(closedBall (0 : ℂ) 1, X)},
      (∀ q ∈ FloerAnalysis.triangleStrip, stripForm a q = Φ (q, 0)) →
      IsTriangleSection Φ ρ (fun _ => 0) a := fun ha =>
    ⟨⟨0, hc.radius_pos, fun _ _ => norm_zero.le⟩, ha⟩
  obtain rfl := eq_of_isTriangleSection_triangle hu₀ hw₀ (h0 hu₀f) (h0 hw₀f)
  exact (Quot.sound (r := fun a b : {u // IsWhitneyTriangle Tα Tβ Tγ x y v u} =>
    ContinuousMap.HomotopicWith a.1 b.1 (IsWhitneyTriangle Tα Tβ Tγ x y v))
    (a := ⟨w₀, hw₀⟩) (b := ⟨u, hu⟩) hhu).symm.trans (Quot.sound hhw)

end FarFloer.Signs
