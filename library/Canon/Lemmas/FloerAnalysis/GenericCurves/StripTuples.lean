/-
Discs of a complex manifold and holomorphic families of tuples in the coordinate of the strip.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.Basic
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting
import Canon.Lemmas.HeegaardFloer.StandardDisk
import Mathlib.Analysis.Complex.Hadamard

/-!
# Holomorphic discs as families of tuples over the strip

In the coordinate of the strip a disc for the complex structure of a complex manifold is a
holomorphic map.  In a holomorphic family of unordered tuples over a connected set a point that is
in all tuples over an open part is in all tuples.

## Main results

* `FloerAnalysis.GenericCurves.contMDiffAt_stripForm`
* `FloerAnalysis.GenericCurves.isClosed_setOf_mem_points`
* `FloerAnalysis.GenericCurves.isClosed_setOf_snd_mem_points`
* `FloerAnalysis.GenericCurves.forall_mem_points`
-/

open Set Metric Filter HeegaardFloer Complex FloerAnalysis.TR SymmetricProductSpace
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {d : ℕ}

section General

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {u : C(closedBall (0 : ℂ) 1, X)}

/-- In the coordinate of the strip a disc for the complex structure is holomorphic. -/
theorem contMDiffAt_stripForm
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath X) u) {ζ : ℂ}
    (hζ : ζ ∈ verticalStrip 0 1) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) ω (fun ζ : ℂ => stripForm u (ζ.re, ζ.im)) ζ := by
  have he : ∀ ζ : ℂ, stripForm u (ζ.re, ζ.im) = diskExtension u (stripMap ζ) := fun ζ => by
    rw [stripForm, re_add_im]
  have hopen : IsOpen (verticalStrip 0 1) := isOpen_Ioo.preimage continuous_re
  have hball : ∀ ζ ∈ verticalStrip 0 1, stripMap ζ ∈ ball (0 : ℂ) 1 := fun ζ hζ =>
    mem_ball_zero_iff.2 (norm_stripMap_lt hζ.1 hζ.2)
  have hmap : ∀ ζ ∈ verticalStrip 0 1, DifferentiableAt ℂ stripMap ζ := fun ζ hζ =>
    (hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero hζ.1.le hζ.2.le)).differentiableAt
  have hcont : ContinuousAt (fun ζ : ℂ => stripForm u (ζ.re, ζ.im)) ζ := by
    simp only [he]
    exact ((hhol.1 _ (hball ζ hζ)).contMDiffAt
      (isOpen_ball.mem_nhds (hball ζ hζ))).continuousAt.comp (hmap ζ hζ).continuousAt
  rw [contMDiffAt_iff_target]
  refine ⟨hcont, ContDiffAt.contMDiffAt ?_⟩
  have hev := hcont.eventually
    ((chartAt (Fin d → ℂ) (stripForm u (ζ.re, ζ.im))).open_source.mem_nhds (mem_chart_source _ _))
  obtain ⟨s, hs, hso, hzs⟩ := _root_.eventually_nhds_iff.1 (hev.and (hopen.mem_nhds hζ))
  have ha : AnalyticAt ℂ (fun ζ' : ℂ => chartAt (Fin d → ℂ) (stripForm u (ζ.re, ζ.im))
      (stripForm u (ζ'.re, ζ'.im))) ζ := by
    refine (show DifferentiableOn ℂ _ s from fun w hw => ?_).analyticAt (hso.mem_nhds hzs)
    have h1 := (hs w hw).1
    rw [he w] at h1
    have h2 := (StandardDisk.differentiableAt_chartAt_comp hhol (hball w (hs w hw).2) h1).comp w
      (hmap w (hs w hw).2)
    exact (h2.congr_of_eventuallyEq (.of_forall fun z => congrArg
      (chartAt (Fin d → ℂ) (stripForm u (ζ.re, ζ.im))) (he z))).differentiableWithinAt
  simpa [extChartAt, Function.comp_def] using ha.contDiffAt (n := ω)

end General

variable {S : Type*} [TopologicalSpace S]

/-- The tuples with a given point are closed. -/
theorem isClosed_setOf_mem_points [T1Space S] (p : S) :
    IsClosed {s : SymmetricProductSpace S d | p ∈ points s} := by
  rw [← isQuotientMap_mk.isClosed_preimage]
  have : SymmetricProductSpace.mk ⁻¹' {s : SymmetricProductSpace S d | p ∈ points s} =
      ⋃ k, {q : Fin d → S | q k = p} := by
    ext q
    simp [mem_points_mk]
  rw [this]
  exact isClosed_iUnion_of_finite fun k => isClosed_singleton.preimage (continuous_apply k)

/-- The pairs of a tuple and one of its points are closed. -/
theorem isClosed_setOf_snd_mem_points [T2Space S] :
    IsClosed {a : SymmetricProductSpace S d × S | a.2 ∈ points a.1} := by
  rw [← ((isOpenQuotientMap_mk (S := S) (d := d)).prodMap .id).isQuotientMap.isClosed_preimage]
  have : Prod.map SymmetricProductSpace.mk id ⁻¹'
      {a : SymmetricProductSpace S d × S | a.2 ∈ points a.1} =
        ⋃ k, {a : (Fin d → S) × S | a.1 k = a.2} := by
    ext a
    simp [mem_points_mk]
  rw [this]
  exact isClosed_iUnion_of_finite fun k => isClosed_eq (by fun_prop) (by fun_prop)

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- A point that is in the tuples of a holomorphic family at parameters that accumulate is in all
tuples over a connected open set. -/
theorem forall_mem_points {O : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O)
    {v : ℂ → SymmetricProductSpace S d}
    (hv : ∀ ζ ∈ O, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v ζ) {p : S} {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ O)
    (h : ∃ᶠ ζ in 𝓝[≠] ζ₀, p ∈ points (v ζ)) : ∀ ζ ∈ O, p ∈ points (v ζ) := by
  have hcl := isClosed_setOf_mem_points (d := d) p
  -- near each parameter the point is in all tuples or only in that at the parameter
  have hdich : ∀ ζ ∈ O, (∀ᶠ w in 𝓝 ζ, p ∈ points (v w)) ∨ ∀ᶠ w in 𝓝[≠] ζ, p ∉ points (v w) := by
    intro ζ hζ
    by_cases hp : p ∈ points (v ζ)
    swap
    · exact .inr (nhdsWithin_le_nhds ((hv ζ hζ).continuousAt.eventually
        (hcl.isOpen_compl.mem_nhds hp)))
    obtain ⟨hφ, hsrc⟩ := Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source (v ζ))
    set φ := Classical.choose (exists_mem_maximalAtlas_forall_mem_source (v ζ)) with hφdef
    have hpsrc : p ∈ φ.source := hsrc p hp
    have hev : ∀ᶠ w in 𝓝 ζ, w ∈ O ∧ ∀ x ∈ points (v w), x ∈ φ.source :=
      (hO.eventually_mem hζ).and ((hv ζ hζ).continuousAt.eventually_mem
        ((isOpen_setOf_forall_mem φ.open_source).mem_nhds hsrc))
    obtain ⟨N, hN, hNo, hzN⟩ := _root_.eventually_nhds_iff.1 hev
    have hd : DifferentiableOn ℂ (fun w => coefficients φ (v w)) N := fun w hw =>
      (mdifferentiableAt_iff_differentiableAt.1
        ((mdifferentiableAt_atlas (chart_mem_atlas (Fin d → ℂ) (v ζ)) (hN w hw).2).comp w
          (hv w (hN w hw).1))).differentiableWithinAt
    set G : ℂ → ℂ := fun w => (monicPolynomial (coefficients φ (v w))).eval (φ p) with hG
    have hGd : DifferentiableOn ℂ G N := by
      simp only [hG, eval_monicPolynomial]
      exact (differentiableOn_const _).add (DifferentiableOn.fun_sum fun i _ =>
        ((differentiableOn_pi.1 hd) i).mul (differentiableOn_const _))
    have hG0 : ∀ w ∈ N, (G w = 0 ↔ p ∈ points (v w)) := by
      intro w hw
      simp only [hG]
      rw [← mem_roots_monicPolynomial, roots_monicPolynomial_coefficients, Multiset.mem_map]
      exact ⟨fun ⟨y, hy, he⟩ => φ.injOn ((hN w hw).2 y hy) hpsrc he ▸ hy, fun h => ⟨p, h, rfl⟩⟩
    rcases (hGd.analyticAt (hNo.mem_nhds hzN)).eventually_eq_zero_or_eventually_ne_zero
      with h0 | h0
    · left
      filter_upwards [h0, hNo.mem_nhds hzN] with w hw hwN using (hG0 w hwN).1 hw
    · right
      filter_upwards [h0, nhdsWithin_le_nhds (hNo.mem_nhds hzN)] with w hw hwN hwp
      exact hw ((hG0 w hwN).2 hwp)
  set Z : Set ℂ := {ζ | ∀ᶠ w in 𝓝 ζ, p ∈ points (v w)} with hZ
  have hZo : IsOpen Z := isOpen_setOfPred_eventually_nhds
  have hsub := hc.subset_of_closure_inter_subset hZo
    ⟨ζ₀, hζ₀, (hdich ζ₀ hζ₀).resolve_right fun h' => h h'⟩ ?_
  · exact fun ζ hζ => (hsub hζ).self_of_nhds
  rintro ζ ⟨hζc, hζO⟩
  refine (hdich ζ hζO).resolve_right fun h' => ?_
  obtain ⟨w, ⟨hw, hwZ⟩⟩ := mem_closure_iff_nhds.1 hζc _ (eventually_nhdsWithin_iff.1 h')
  by_cases hwζ : w = ζ
  · subst hwζ
    obtain ⟨w', hw', hne⟩ := ((Eventually.filter_mono nhdsWithin_le_nhds hwZ).and h').exists
    exact hne hw'
  · exact hw hwζ hwZ.self_of_nhds

end FloerAnalysis.GenericCurves
