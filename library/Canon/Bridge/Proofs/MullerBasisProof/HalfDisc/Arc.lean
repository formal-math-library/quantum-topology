/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.MullerBasisProof.HalfDisc.Loop
import Canon.Lemmas.Skein.MullerBasisProof.HalfDisc.Cap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscNeighbourhood
import Canon.Skein.MullerBasis

/-!
# An arc homotopic into the boundary cuts off a half-disc

Let `γ` be a simple arc of a surface with boundary, compact or not, that meets the boundary exactly
at its ends, and suppose that it is homotopic, the ends staying fixed, to a path in an embedded
line of the boundary.  Then `γ` is a trivial arc.  Indeed the arc and the segment of the line
between its ends form a simple closed curve that bounds a disc.  In the surface with an open
collar attached outside, this disc and a strip of the collar under the segment lie in an open set
homeomorphic to the plane, where a continuous injection of the plane puts them in standard form;
a small margin around the disc then gives the chart.

## Main results

* `Skein.isTrivialArc_of_homotopic_boundary`: the criterion for a trivial arc.
-/

open Set Metric Topology
open scoped Manifold unitInterval

noncomputable section

namespace Skein

variable {M : Type*} [TopologicalSpace M]

/-- A homotopy between two paths with the same ends gives a singular disc whose upper and lower
half circles run along the two paths. -/
theorem exists_disc_of_pathHomotopy {x y : M} {γ ρ : Path x y} (H : Path.Homotopy γ ρ) :
    ∃ F : ℂ → M, ContinuousOn F (closedBall 0 1) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ z.im → F z = γ (projIcc 0 1 zero_le_one ((z.re + 1) / 2))) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, z.im ≤ 0 → F z = ρ (projIcc 0 1 zero_le_one ((z.re + 1) / 2)) := by
  set u : ℂ → I := fun z => projIcc 0 1 zero_le_one ((z.re + 1) / 2) with hu
  set s : ℂ → I := fun z =>
    projIcc 0 1 zero_le_one ((1 - z.im / Real.sqrt (1 - z.re ^ 2)) / 2) with hs
  have huc : Continuous u := continuous_projIcc.comp (by fun_prop)
  -- the vertical line through an end of the diameter goes to one point
  have hend : ∀ z ∈ closedBall (0 : ℂ) 1, z.re ^ 2 = 1 → (z.re = -1 ∧ u z = 0) ∨
      (z.re = 1 ∧ u z = 1) := by
    intro z _ hz
    rcases sq_eq_one_iff.1 hz with h | h
    · refine Or.inr ⟨h, ?_⟩
      simp [hu, h]
    · refine Or.inl ⟨h, ?_⟩
      simp [hu, h]
  refine ⟨fun z => H (s z, u z), fun z hz => ?_, fun z hz him => ?_, fun z hz him => ?_⟩
  · have hsq : z.re ^ 2 ≤ 1 := by
      have := (Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz)
      nlinarith [sq_abs z.re, abs_nonneg z.re]
    refine ContinuousAt.continuousWithinAt ?_
    rcases hsq.lt_or_eq with hlt | heq
    · have hsc : ContinuousAt s z := by
        refine continuous_projIcc.continuousAt.comp ?_
        refine (continuousAt_const.sub (Complex.continuous_im.continuousAt.div ?_ ?_)).div_const 2
        · fun_prop
        · exact (Real.sqrt_pos.2 (by linarith)).ne'
      exact H.continuous.continuousAt.comp (hsc.prodMk huc.continuousAt)
    · intro U hU
      have htube : ∀ᶠ v in 𝓝 (u z), ∀ t ∈ (univ : Set I), H (t, v) ∈ U := by
        refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
        have hc : ContinuousAt (fun p : I × I => H (p.2, p.1)) (u z, t) :=
          (H.continuous.comp continuous_swap).continuousAt
        refine hc.eventually_mem ?_
        have hconst : H (t, u z) = H (s z, u z) := by
          rcases hend z hz heq with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
        rw [hconst]
        exact hU
      exact (huc.continuousAt.eventually htube).mono fun v hv => hv (s v) (mem_univ _)
  all_goals
    have hn : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply, mem_sphere_zero_iff_norm.1 hz] at this
      linarith
    have hsqrt : Real.sqrt (1 - z.re ^ 2) = |z.im| := by
      rw [show 1 - z.re ^ 2 = z.im ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    show H (s z, u z) = _
    rcases eq_or_ne z.im 0 with h0 | h0
  · rcases hend z (sphere_subset_closedBall hz) (by simpa [h0] using hn) with ⟨-, h⟩ | ⟨-, h⟩ <;>
      simp [h, show projIcc 0 1 zero_le_one ((z.re + 1) / 2) = u z from rfl]
  · have : s z = 0 := by
      have hpos : 0 < z.im := him.lt_of_ne (Ne.symm h0)
      simp [hs, hsqrt, abs_of_pos hpos, h0]
    rw [this, H.apply_zero]
    rfl
  · rcases hend z (sphere_subset_closedBall hz) (by simpa [h0] using hn) with ⟨-, h⟩ | ⟨-, h⟩ <;>
      simp [h, show projIcc 0 1 zero_le_one ((z.re + 1) / 2) = u z from rfl]
  · have : s z = 1 := by
      have hneg : z.im < 0 := him.lt_of_ne h0
      simp [hs, hsqrt, abs_of_neg hneg, h0]
    rw [this, H.apply_one]
    rfl

/-- A number at most `d` outside an interval is at most `d` away from its projection to it. -/
theorem abs_sub_max_min_le {lo hi r d : ℝ} (hlh : lo ≤ hi) (hd : 0 ≤ d) (h₁ : lo - d ≤ r)
    (h₂ : r ≤ hi + d) : |r - max lo (min r hi)| ≤ d := by
  rw [abs_le]
  rcases le_total r lo with h | h
  · rw [min_eq_left (h.trans hlh), max_eq_left h]
    constructor <;> linarith
  · rcases le_total r hi with h' | h'
    · rw [min_eq_left h', max_eq_right h]
      constructor <;> linarith
    · rw [min_eq_right h', max_eq_right hlh]
      constructor <;> linarith

variable [ChartedSpace (EuclideanHalfSpace 2) M] [T2Space M] [SecondCountableTopology M]

omit [T2Space M] [SecondCountableTopology M] in
/-- An embedded line in the boundary of a surface is open in the boundary. -/
theorem exists_isOpen_inter_boundary_eq {β : ℝ → M} (hβ : Continuous β)
    (hβi : Function.Injective β) (hβb : ∀ t, β t ∈ (𝓡∂ 2).boundary M) (a b : ℝ) :
    ∃ O : Set M, IsOpen O ∧ O ∩ (𝓡∂ 2).boundary M = β '' Ioo a b := by
  refine ⟨interior (β '' Ioo a b ∪ ((𝓡∂ 2).boundary M)ᶜ), isOpen_interior,
    Subset.antisymm (fun z hz => (interior_subset hz.1).resolve_right fun h => h hz.2) ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨?_, hβb t⟩
  set e := chartAt (EuclideanHalfSpace 2) (β t)
  have he0 : ∀ z ∈ e.source, z ∈ (𝓡∂ 2).boundary M → (e z).1 0 = 0 := fun z hz hb =>
    Canon.OpenCollarExtension.chart_apply_zero e hz
      ((Canon.manifoldBoundary_eq_boundary (n := 2) (M := M)).symm ▸ hb)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (Ioo_mem_nhds ht.1 ht.2)
    (hβ.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds (mem_chart_source (EuclideanHalfSpace 2) (β t)))))
  set K := Icc (t - ε / 2) (t + ε / 2)
  have hK : ∀ s ∈ K, s ∈ Ioo a b ∧ β s ∈ e.source := fun s hs => hball (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2])
  let φ : M → ℝ := fun z => (e z).1 1
  have hφ : ContinuousOn φ e.source :=
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val).comp_continuousOn
      e.continuousOn
  have hext : ∀ z ∈ e.source, ∀ z' ∈ e.source, z ∈ (𝓡∂ 2).boundary M →
      z' ∈ (𝓡∂ 2).boundary M → φ z = φ z' → z = z' := fun z hz z' hz' hb hb' h => by
    refine e.injOn hz hz' (Subtype.ext (PiLp.ext fun i => ?_))
    fin_cases i
    · exact (he0 z hz hb).trans (he0 z' hz' hb').symm
    · exact h
  have hcont : ContinuousOn (φ ∘ β) K := hφ.comp hβ.continuousOn fun s hs => (hK s hs).2
  have hinj : InjOn (φ ∘ β) K := fun s hs s' hs' h =>
    hβi (hext _ (hK s hs).2 _ (hK s' hs').2 (hβb s) (hβb s') h)
  have hle : t - ε / 2 ≤ t + ε / 2 := by linarith
  have htK : t ∈ Ioo (t - ε / 2) (t + ε / 2) := ⟨by linarith, by linarith⟩
  have hnhds : (φ ∘ β) '' K ∈ 𝓝 ((φ ∘ β) t) := by
    rcases hcont.strictMonoOn_of_injOn_Icc' hle hinj with hm | hm
    · exact Filter.mem_of_superset (Ioo_mem_nhds
        (hm (left_mem_Icc.2 hle) (Ioo_subset_Icc_self htK) htK.1)
        (hm (Ioo_subset_Icc_self htK) (right_mem_Icc.2 hle) htK.2))
        (Ioo_subset_Icc_self.trans (intermediate_value_Icc hle hcont))
    · exact Filter.mem_of_superset (Ioo_mem_nhds
        (hm (Ioo_subset_Icc_self htK) (right_mem_Icc.2 hle) htK.2)
        (hm (left_mem_Icc.2 hle) (Ioo_subset_Icc_self htK) htK.1))
        (Ioo_subset_Icc_self.trans (intermediate_value_Icc' hle hcont))
  rw [mem_interior_iff_mem_nhds]
  have hts : β t ∈ e.source := mem_chart_source (EuclideanHalfSpace 2) (β t)
  filter_upwards [e.open_source.mem_nhds hts,
    (hφ.continuousAt (e.open_source.mem_nhds hts)).preimage_mem_nhds hnhds] with z hz hzK
  by_cases hzb : z ∈ (𝓡∂ 2).boundary M
  · obtain ⟨s, hs, hsz⟩ := hzK
    exact Or.inl ⟨s, (hK s hs).1, hext _ (hK s hs).2 _ hz (hβb s) hzb hsz⟩
  · exact Or.inr hzb

/-- An arc homotopic to the segment `[0, 1]` of an embedded line of the boundary, the ends staying
fixed, is trivial. -/
theorem isTrivialArc_of_homotopy_segment {x y : M} {γ ρ : Path x y} (hγ : Function.Injective γ)
    (hγb : ∀ t, γ t ∈ (𝓡∂ 2).boundary M ↔ t = 0 ∨ t = 1) {β : ℝ → M} (hβ : Continuous β)
    (hβi : Function.Injective β) (hβb : ∀ t, β t ∈ (𝓡∂ 2).boundary M)
    (hρ : ∀ t : I, ρ t = β t) (Hom : Path.Homotopy γ ρ) :
    IsTrivialArc (𝓡∂ 2) (range γ) := by
  classical
  have hM := Surface.isTopologicalManifoldWithBoundary_halfSpace (S := M)
  set X := Canon.OpenCollarExtension 2 M
  let _ := Canon.OpenCollarExtension.chartedSpace hM
  have hX : Canon.HasPlaneCharts X :=
    Canon.hasPlaneCharts_of_manifoldInterior_eq_univ Canon.manifoldInterior_eq_univ_of_chartedSpace
  have hbd : Canon.manifoldBoundary 2 M = (𝓡∂ 2).boundary M :=
    Canon.manifoldBoundary_eq_boundary
  set incl := Canon.OpenCollarExtension.incl 2 M
  set B := (𝓡∂ 2).boundary M with hBdef
  have hBc : IsClosed B := by
    rw [← hbd]
    exact Canon.isClosed_manifoldBoundary
  have hend0 : β 0 = x := by simpa using (hρ 0).symm
  have hend1 : β 1 = y := by simpa using (hρ 1).symm
  -- the two sides of the bigon, over `[-1, 1]`
  set p : ℝ → I := fun r => projIcc 0 1 zero_le_one ((r + 1) / 2) with hp
  have hpc : Continuous p := continuous_projIcc.comp (by fun_prop)
  have hpv : ∀ r ∈ Icc (-1 : ℝ) 1, (p r : ℝ) = (r + 1) / 2 := fun r hr => by
    rw [hp]
    exact congrArg Subtype.val
      (projIcc_of_mem zero_le_one ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hpi : InjOn p (Icc (-1) 1) := fun r hr r' hr' h => by
    have h' := congrArg Subtype.val h
    rw [hpv r hr, hpv r' hr'] at h'
    linarith
  have hps : ∀ u : I, ∃ r ∈ Icc (-1 : ℝ) 1, p r = u := fun u => by
    refine ⟨2 * (u : ℝ) - 1, ⟨by linarith [u.2.1], by linarith [u.2.2]⟩, Subtype.ext ?_⟩
    rw [hpv _ ⟨by linarith [u.2.1], by linarith [u.2.2]⟩]
    ring
  -- the arc meets the segment only at their common ends
  have hmeet : ∀ r ∈ Icc (-1 : ℝ) 1, ∀ c : ℝ, γ (p r) = β c → |r| = 1 ∧ c = (r + 1) / 2 := by
    intro r hr c h
    rcases (hγb (p r)).1 (h ▸ hβb c) with hu | hu
    · have hr' := hpv r hr
      rw [hu, Icc.coe_zero] at hr'
      rw [hu, γ.source, ← hend0] at h
      exact ⟨by rw [show r = -1 by linarith]; simp, (hβi h).symm.trans hr'⟩
    · have hr' := hpv r hr
      rw [hu, Icc.coe_one] at hr'
      rw [hu, γ.target, ← hend1] at h
      exact ⟨by rw [show r = 1 by linarith]; simp, (hβi h).symm.trans hr'⟩
  -- the disc
  obtain ⟨F, hFc, hFu, hFl⟩ := exists_disc_of_pathHomotopy Hom
  have hre : ∀ z ∈ sphere (0 : ℂ) 1, z.re ∈ Icc (-1 : ℝ) 1 := fun z hz =>
    abs_le.1 ((Complex.abs_re_le_norm z).trans (mem_sphere_zero_iff_norm.1 hz).le)
  have hnorm : ∀ z ∈ sphere (0 : ℂ) 1, z.re ^ 2 + z.im ^ 2 = 1 := fun z hz => by
    have := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, mem_sphere_zero_iff_norm.1 hz] at this
    linarith
  have hFl' : ∀ z ∈ sphere (0 : ℂ) 1, z.im ≤ 0 → F z = β ((z.re + 1) / 2) := fun z hz him => by
    rw [hFl z hz him, hρ]
    exact congrArg β (hpv _ (hre z hz))
  have hFi : InjOn F (sphere 0 1) := by
    have hmix : ∀ z ∈ sphere (0 : ℂ) 1, ∀ z' ∈ sphere (0 : ℂ) 1, 0 ≤ z.im → z'.im ≤ 0 →
        F z = F z' → z = z' := fun z hz z' hz' h h' he => by
      rw [hFu z hz h, hFl' z' hz' h'] at he
      obtain ⟨h1, h2⟩ := hmeet _ (hre z hz) _ he
      have hr : z.re = z'.re := by linarith
      have hsq : z.re ^ 2 = 1 := by rw [← sq_abs, h1, one_pow]
      have hz0 : z.im = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith [hnorm z hz])
      have hz0' : z'.im = 0 :=
        pow_eq_zero_iff two_ne_zero |>.1 (by rw [hr] at hsq; linarith [hnorm z' hz'])
      exact Complex.ext hr (hz0.trans hz0'.symm)
    intro z hz z' hz' he
    rcases le_total 0 z.im with h | h <;> rcases le_total 0 z'.im with h' | h'
    · rw [hFu z hz h, hFu z' hz' h'] at he
      have hr := hpi (hre z hz) (hre z' hz') (hγ he)
      exact Complex.ext hr ((sq_eq_sq₀ h h').1 (by
        have := hnorm z hz; have := hnorm z' hz'; rw [hr] at *; linarith))
    · exact hmix z hz z' hz' h h' he
    · exact (hmix z' hz' z hz h' h he.symm).symm
    · rw [hFl' z hz h, hFl' z' hz' h'] at he
      have hr : z.re = z'.re := by linarith [hβi he]
      exact Complex.ext hr (neg_inj.1 ((sq_eq_sq₀ (neg_nonneg.2 h) (neg_nonneg.2 h')).1 (by
        have := hnorm z hz; have := hnorm z' hz'; rw [hr] at *; simp only [neg_sq]; linarith)))
  have hFim : F '' sphere 0 1 = (fun r => γ (p r)) '' Icc (-1) 1 ∪
      (fun r => β ((r + 1) / 2)) '' Icc (-1) 1 := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases le_total 0 z.im with h | h
      · exact Or.inl ⟨z.re, hre z hz, (hFu z hz h).symm⟩
      · exact Or.inr ⟨z.re, hre z hz, (hFl' z hz h).symm⟩
    · have hpt : ∀ r ∈ Icc (-1 : ℝ) 1, ∀ ρ' : ℝ, ρ' ^ 2 = 1 →
          (⟨r, ρ' * Real.sqrt (1 - r ^ 2)⟩ : ℂ) ∈ sphere (0 : ℂ) 1 := fun r hr ρ' hρ' => by
        have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
        rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
        nlinarith [Real.mul_self_sqrt hr2]
      rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
      · exact ⟨_, hpt r hr 1 (by norm_num), hFu _ (hpt r hr 1 (by norm_num))
          (by simp [Real.sqrt_nonneg])⟩
      · exact ⟨_, hpt r hr (-1) (by norm_num), hFl' _ (hpt r hr (-1) (by norm_num))
          (by simp [Real.sqrt_nonneg])⟩
  obtain ⟨q, hq, hqr⟩ := Surface.exists_isDiscMap_of_injOn_sphere_halfSpace hFc hFi
  rw [hFim] at hqr
  have : T2Space X := inferInstanceAs (T2Space {p : M × ℝ //
    p.2 = 0 ∨ p.1 ∈ Canon.manifoldBoundary 2 M ∧ 0 ≤ p.2})
  have : SecondCountableTopology X := IsInducing.subtypeVal.secondCountableTopology
  have hincl : Function.Injective incl := fun u v h => congrArg (fun w : X => w.1.1) h
  have hG : Canon.IsDiscMap (incl ∘ q) :=
    ⟨incl.continuous.comp_continuousOn hq.continuousOn, hincl.comp_injOn hq.injOn⟩
  -- the open disc misses the boundary
  have hqball : ∀ v ∈ ball (0 : ℂ) 1, q v ∉ B := fun v hv hvb => by
    let ray : ℝ → X := fun t => ⟨(q v, max t 0), Or.inr ⟨hbd ▸ hvb, le_max_right _ _⟩⟩
    have hray : Continuous ray := by fun_prop
    have h0 : ray 0 ∈ (incl ∘ q) '' ball 0 1 :=
      ⟨v, hv, Subtype.ext (Prod.ext rfl (max_self (0 : ℝ)).symm)⟩
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
      (((hG.isOpen_image_ball hX).preimage hray).mem_nhds h0)
    obtain ⟨v', -, hv'⟩ := hsub (show r / 2 ∈ ball (0 : ℝ) r by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith)
    have : (0 : ℝ) = max (r / 2) 0 := congrArg (fun w : X => w.1.2) hv'
    linarith [le_max_left (r / 2) 0]
  have hqB : ∀ v ∈ closedBall (0 : ℂ) 1, q v ∈ B → ∃ r ∈ Icc (-1 : ℝ) 1, q v = β ((r + 1) / 2) := by
    intro v hv hvb
    rw [← ball_union_sphere] at hv
    rcases hv with hv | hv
    · exact absurd hvb (hqball v hv)
    · rcases hqr.subset (mem_image_of_mem q hv) with ⟨r, hr, h⟩ | ⟨r, hr, h⟩
      · refine ⟨r, hr, h.symm.trans ?_⟩
        show γ (p r) = _
        rcases (hγb (p r)).1 (by rw [show γ (p r) = q v from h]; exact hvb) with hu | hu <;>
          rw [← hpv r hr, hu] <;> simp [hend0, hend1]
      · exact ⟨r, hr, h.symm⟩
  -- a plane around the disc, and a strip of the collar in it
  obtain ⟨Ψ, hΨ, hΨG, -⟩ := hG.exists_isOpenEmbedding_plane hX isOpen_univ (subset_univ _)
  let κ₁ : ℝ × ℝ → X := fun w => ⟨(β w.1, max w.2 0), Or.inr ⟨hbd ▸ hβb w.1, le_max_right _ _⟩⟩
  have hκ₁ : Continuous κ₁ := by fun_prop
  have hline : Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} ⊆ κ₁ ⁻¹' range Ψ := by
    rintro ⟨c, d⟩ ⟨hc, rfl : d = 0⟩
    obtain ⟨v, hv, hvc⟩ : β c ∈ q '' closedBall 0 1 := by
      refine image_mono sphere_subset_closedBall (hqr.ge (Or.inr ⟨2 * c - 1,
        ⟨by linarith [hc.1], by linarith [hc.2]⟩, ?_⟩))
      show β _ = β c
      ring_nf
    obtain ⟨w, hw⟩ := hΨG (mem_image_of_mem (incl ∘ q) hv)
    exact ⟨w, hw.trans (Subtype.ext (Prod.ext hvc (max_self (0 : ℝ)).symm))⟩
  obtain ⟨δ, hδ, hδsub⟩ := (isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open
    (hΨ.isOpen_range.preimage hκ₁) hline
  set w := 1 + 2 * δ with hw
  let κ : ℂ → X := fun z => κ₁ ((z.re + 1) / 2, -z.im * (δ / 2))
  have hκ : Continuous κ := hκ₁.comp (by fun_prop)
  have hκΨ : ∀ z ∈ Jordan.capStrip w, κ z ∈ range Ψ := by
    rintro z ⟨hx, h1, h2⟩
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    refine hδsub (mem_cthickening_of_dist_le _ (max 0 (min ((z.re + 1) / 2) 1), 0) δ _
      ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, rfl⟩ ?_)
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
    have := Jordan.capHeight_nonneg z.re
    exact ⟨abs_sub_max_min_le zero_le_one hδ.le (by linarith) (by linarith),
      abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩
  have hκsnd : ∀ z ∈ Jordan.capStrip w, (κ z).1.2 = -z.im * (δ / 2) := fun z hz =>
    max_eq_left (by nlinarith [hz.2.2])
  have hκi : InjOn κ (Jordan.capStrip w) := fun z hz z' hz' h => by
    have h1 : β ((z.re + 1) / 2) = β ((z'.re + 1) / 2) := congrArg (fun v : X => v.1.1) h
    have h2 : (κ z).1.2 = (κ z').1.2 := congrArg (fun v : X => v.1.2) h
    rw [hκsnd z hz, hκsnd z' hz'] at h2
    exact Complex.ext (by linarith [hβi h1])
      (neg_inj.1 (mul_right_cancel₀ (half_pos hδ).ne' h2))
  have hκreal : ∀ r : ℝ, κ r = incl (β ((r + 1) / 2)) := fun r =>
    Subtype.ext (Prod.ext (by simp [κ, κ₁, incl, Canon.OpenCollarExtension.incl])
      (by simp [κ, κ₁, incl, Canon.OpenCollarExtension.incl]))
  -- the picture in the plane
  set Ψi := Function.invFun Ψ
  have hΨi : ∀ v ∈ range Ψ, Ψ (Ψi v) = v := fun v hv => Function.invFun_eq hv
  have hΨic : ∀ {Y : Type} [TopologicalSpace Y] (f : Y → X) (s : Set Y), ContinuousOn f s →
      (∀ v ∈ s, f v ∈ range Ψ) → ContinuousOn (Ψi ∘ f) s := fun f s hf hm =>
    hΨ.isInducing.continuousOn_iff.2 (hf.congr fun v hv => hΨi _ (hm v hv))
  have hGΨ : ∀ v ∈ closedBall (0 : ℂ) 1, (incl ∘ q) v ∈ range Ψ := fun v hv =>
    hΨG (mem_image_of_mem _ hv)
  let a : ℝ → X := fun r => incl (γ (p r))
  have haq : ∀ r ∈ Icc (-1 : ℝ) 1, ∃ v ∈ sphere (0 : ℂ) 1, (incl ∘ q) v = a r := fun r hr => by
    obtain ⟨v, hv, hvr⟩ := hqr.ge (Or.inl (mem_image_of_mem (fun r => γ (p r)) hr))
    exact ⟨v, hv, congrArg incl hvr⟩
  have haΨ : ∀ r ∈ Icc (-1 : ℝ) 1, a r ∈ range Ψ := fun r hr => by
    obtain ⟨v, hv, hvr⟩ := haq r hr
    exact hvr ▸ hGΨ v (sphere_subset_closedBall hv)
  have hstrip : ∀ r ∈ Icc (-1 : ℝ) 1, (r : ℂ) ∈ Jordan.capStrip w := fun r hr =>
    ((Jordan.mem_capRegion_inter_capStrip (by linarith)).2
      ⟨by simpa using abs_le.2 hr, by simp⟩).2
  obtain ⟨H, hHc, hHi, hHk, hHcap, hHa⟩ := Jordan.exists_injective_capModel (w := w)
    (by linarith) (k := Ψi ∘ κ) (g := Ψi ∘ (incl ∘ q)) (a := Ψi ∘ a)
    (hΨic κ _ hκ.continuousOn hκΨ)
    (fun z hz z' hz' h => hκi hz hz' (by
      rw [← hΨi _ (hκΨ z hz), ← hΨi _ (hκΨ z' hz')]
      exact congrArg Ψ h))
    (hΨic a _ (incl.continuous.comp (γ.continuous.comp hpc)).continuousOn haΨ)
    (fun r hr r' hr' h => hpi hr hr' (hγ (hincl (by
      rw [show incl (γ (p r)) = a r from rfl, show incl (γ (p r')) = a r' from rfl,
        ← hΨi _ (haΨ r hr), ← hΨi _ (haΨ r' hr')]
      exact congrArg Ψ h))))
    (fun r hr => by
      have hr' : r ∈ Icc (-1 : ℝ) 1 := abs_le.1 hr.le
      show Ψi (a r) = Ψi (κ r)
      rw [hκreal]
      congr 1
      show incl (γ (p r)) = _
      congr 1
      rcases (abs_eq zero_le_one).1 hr with rfl | rfl
      · rw [show p 1 = 1 from Subtype.ext (by rw [hpv 1 hr']; norm_num), γ.target]
        norm_num [hend1]
      · rw [show p (-1) = 0 from Subtype.ext (by rw [hpv (-1) hr']; norm_num), γ.source]
        norm_num [hend0])
    (fun r hr t ht h => (hmeet r hr ((t + 1) / 2) (hincl (by
      rw [← hκreal, show incl (γ (p r)) = a r from rfl, ← hΨi _ (haΨ r hr),
        ← hΨi _ (hκΨ _ (hstrip t ht))]
      exact congrArg Ψ h))).1)
    (hΨic _ _ hG.continuousOn hGΨ)
    (fun v hv v' hv' h => hG.injOn hv hv' (by
      rw [← hΨi _ (hGΨ v hv), ← hΨi _ (hGΨ v' hv')]
      exact congrArg Ψ h))
    (by
      have hk : ∀ r : ℝ, incl (β ((r + 1) / 2)) = κ r := fun r => (hκreal r).symm
      rw [image_comp Ψi (incl ∘ q), image_comp incl q, hqr, image_union, image_union]
      simp only [image_image, hk]
      rfl)
    (by
      rintro _ ⟨⟨v, hv, rfl⟩, z, hz, hzv⟩
      have he : κ z = (incl ∘ q) v := by
        rw [← hΨi _ (hκΨ z hz), ← hΨi _ (hGΨ v hv)]
        exact congrArg Ψ hzv
      have h1 : β ((z.re + 1) / 2) = q v := congrArg (fun u : X => u.1.1) he
      have h2 : (κ z).1.2 = 0 := congrArg (fun u : X => u.1.2) he
      rw [hκsnd z hz, mul_eq_zero, or_iff_left (half_pos hδ).ne', neg_eq_zero] at h2
      obtain ⟨r, hr, hvr⟩ := hqB v hv (h1 ▸ hβb _)
      have hzr : z = (r : ℂ) :=
        Complex.ext (by linarith [hβi (h1.trans hvr), Complex.ofReal_re r]) (by simpa using h2)
      refine ⟨r, hr, ?_⟩
      show (Ψi ∘ κ) (r : ℂ) = _
      rw [← hzr]
      exact hzv)
  set Φ : ℂ → X := Ψ ∘ H
  have hΦc : Continuous Φ := hΨ.continuous.comp hHc
  have hΦi : Function.Injective Φ := hΨ.injective.comp hHi
  have hΦk : ∀ z ∈ Jordan.capStrip w, Φ z = κ z := fun z hz => by
    show Ψ (H z) = κ z
    rw [hHk hz]
    exact hΨi _ (hκΨ z hz)
  have hΦcap : ∀ z ∈ Jordan.capRegion, (Φ z).1.1 ∈ B → z.im = 0 := fun z hz hzb => by
    obtain ⟨v, hv, hvz⟩ := hHcap.subset (mem_image_of_mem H hz)
    have he : Φ z = incl (q v) := by
      show Ψ (H z) = _
      rw [← hvz]
      exact hΨi _ (hGΨ v hv)
    rw [he] at hzb
    obtain ⟨r, hr, hvr⟩ := hqB v hv hzb
    rw [hvr, ← hκreal, ← hΦk _ (hstrip r hr)] at he
    rw [hΦi he]
    simp
  -- a margin around the cap
  obtain ⟨O, hO, hOB⟩ := exists_isOpen_inter_boundary_eq hβ hβi hβb (-δ) (1 + δ)
  set U := {z : ℂ | (Φ z).1.1 ∈ O ∧ (Φ z).1.2 < δ / 2} ∪ {z | (Φ z).1.1 ∉ B}
  have hfst : Continuous fun z => (Φ z).1.1 :=
    (continuous_fst.comp continuous_subtype_val).comp hΦc
  have hUo : IsOpen U :=
    ((hO.preimage hfst).inter (isOpen_lt ((continuous_snd.comp continuous_subtype_val).comp hΦc)
      continuous_const)).union (hBc.isOpen_compl.preimage hfst)
  have hcapU : Jordan.capRegion ⊆ U := fun z hz => by
    by_cases hzb : (Φ z).1.1 ∈ B
    · obtain ⟨hx, -⟩ := Jordan.mem_capRegion.1 hz
      have hy := hΦcap z hz hzb
      have hzs : z ∈ Jordan.capStrip w :=
        ((Jordan.mem_capRegion_inter_capStrip (by linarith)).2 ⟨hx, hy⟩).2
      refine Or.inl ?_
      show (Φ z).1.1 ∈ O ∧ (Φ z).1.2 < δ / 2
      rw [hΦk z hzs]
      constructor
      · exact (hOB.ge ⟨(z.re + 1) / 2, ⟨by linarith [(abs_le.1 hx).1],
          by linarith [(abs_le.1 hx).2]⟩, rfl⟩).1
      · rw [hκsnd z hzs, hy]
        simpa using half_pos hδ
    · exact Or.inr hzb
  have hUpos : ∀ z ∈ U, 0 < z.im → (Φ z).1.1 ∉ B := by
    intro z hz hy hzb
    obtain ⟨hzO, hzt⟩ := hz.resolve_right fun h => h hzb
    obtain ⟨c, hc, hcz⟩ := hOB.le ⟨hzO, hzb⟩
    have ht : 0 ≤ (Φ z).1.2 := (Φ z).2.elim (fun h => h.ge) fun h => h.2
    set z' : ℂ := ⟨2 * c - 1, -(2 * (Φ z).1.2 / δ)⟩ with hz'
    have hlt : 2 * (Φ z).1.2 / δ < 1 := by rw [div_lt_one hδ]; linarith
    have hz's : z' ∈ Jordan.capStrip w := by
      refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_, ?_⟩
      · show -w ≤ 2 * c - 1
        linarith [hc.1]
      · show 2 * c - 1 ≤ w
        linarith [hc.2]
      · show Jordan.capHeight (2 * c - 1) - 2 ≤ -(2 * (Φ z).1.2 / δ)
        linarith [Jordan.capHeight_le (2 * c - 1)]
      · show -(2 * (Φ z).1.2 / δ) ≤ 0
        linarith [div_nonneg (mul_nonneg zero_le_two ht) hδ.le]
    have he : Φ z = Φ z' := by
      refine Subtype.ext (Prod.ext ?_ ?_)
      · rw [hΦk z' hz's, ← hcz]
        show β c = β ((2 * c - 1 + 1) / 2)
        ring_nf
      · rw [hΦk z' hz's, hκsnd z' hz's, hz']
        field_simp
    have := congrArg Complex.im (hΦi he)
    rw [hz'] at this
    linarith [div_nonneg (mul_nonneg zero_le_two ht) hδ.le,
        show z.im = -(2 * (Φ z).1.2 / δ) from this]
  obtain ⟨η₀, hη₀, hη₀U⟩ :=
    Jordan.isCompact_capRegion.exists_cthickening_subset_open hUo hcapU
  set ε := min (min η₀ δ) 1 / 5 with hεdef
  have hεpos : 0 < ε := by positivity
  have hεη : 5 * ε ≤ η₀ := by linarith [min_le_left (min η₀ δ) 1, min_le_left η₀ δ]
  have hεδ : 5 * ε ≤ δ := by linarith [min_le_left (min η₀ δ) 1, min_le_right η₀ δ]
  have hε1 : 5 * ε ≤ 1 := by linarith [min_le_right (min η₀ δ) 1]
  -- the half-plane onto the margin
  let A : EuclideanHalfSpace 2 → ℝ := fun v => min (v.1 0) 3
  let b : EuclideanHalfSpace 2 → ℝ := fun v => max (-3) (min (v.1 1) 3)
  let c : ℝ → ℝ := fun r => max (-1) (min r 1)
  let X₁ : ℝ → ℝ := fun r => (1 - ε) * c r + ε * r
  let Y₁ : ℝ → ℝ → ℝ := fun m r => (1 - ε) * min r m + ε * r
  let P : EuclideanHalfSpace 2 → ℂ := fun v =>
    ⟨X₁ (b v), Y₁ (Jordan.capHeight (b v)) (A v)⟩
  have hPc : Continuous P := by
    have := Jordan.continuous_capHeight
    have h0 : Continuous fun v : EuclideanHalfSpace 2 => v.1 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
    have h1 : Continuous fun v : EuclideanHalfSpace 2 => v.1 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
    simp only [P, X₁, Y₁, c, A, b, Complex.mk_eq_add_mul_I]
    fun_prop
  have hA : ∀ v, 0 ≤ A v := fun v => le_min v.2 (by norm_num)
  have hP0 : ∀ v, (P v).im = 0 ↔ v.1 0 = 0 := fun v => by
    show Y₁ _ (A v) = 0 ↔ _
    have hm := le_min (hA v) (Jordan.capHeight_nonneg (b v))
    constructor
    · intro h
      have : A v = 0 := by nlinarith [hA v, show (1 - ε) * _ + ε * A v = 0 from h]
      rcases min_choice (v.1 0) 3 with h' | h' <;> simp only [A, h'] at this
      · exact this
      · norm_num at this
    · intro h
      simp [Y₁, A, h, Jordan.capHeight_nonneg]
  have hPimnn : ∀ v, 0 ≤ (P v).im := fun v => by
    show (0 : ℝ) ≤ (1 - ε) * _ + ε * A v
    nlinarith [hA v, le_min (hA v) (Jordan.capHeight_nonneg (b v))]
  have hb : ∀ v, |b v| ≤ 3 := fun v => abs_le.2 ⟨le_max_left _ _,
    max_le (by norm_num) (min_le_right _ _)⟩
  have hcb : ∀ r, |r| ≤ 3 → |c r| ≤ 1 ∧ |r - c r| ≤ 2 := fun r hr => by
    obtain ⟨h1, h2⟩ := abs_le.1 hr
    exact ⟨abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩,
      abs_sub_max_min_le (by norm_num) (by norm_num) (by linarith) (by linarith)⟩
  have hPre : ∀ v, |(P v).re| ≤ w := fun v => by
    obtain ⟨h1, h2⟩ := hcb _ (hb v)
    show |(1 - ε) * c (b v) + ε * b v| ≤ w
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hPU : ∀ v, P v ∈ U := fun v => by
    obtain ⟨h1, h2⟩ := hcb _ (hb v)
    set r := b v
    set m := min (A v) (Jordan.capHeight r)
    refine hη₀U (mem_cthickening_of_dist_le _ (⟨c r, m⟩ : ℂ) η₀ _
      (Jordan.mem_capRegion.2 ⟨h1, le_min (hA v) (Jordan.capHeight_nonneg r), ?_⟩) ?_)
    · refine (min_le_right _ _).trans (le_of_eq ?_)
      rcases le_or_gt |r| 1 with hr | hr
      · obtain ⟨hr1, hr2⟩ := abs_le.1 hr
        simp [c, min_eq_left hr2, max_eq_right hr1]
      · rw [Jordan.capHeight_eq_zero hr.le, Jordan.capHeight_eq_zero]
        rcases lt_abs.1 hr with h | h
        · simp [c, min_eq_right h.le]
        · simp [c, min_eq_left (by linarith : r ≤ 1), max_eq_left (by linarith : r ≤ -1)]
    · rw [Complex.dist_eq]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      show |(1 - ε) * c r + ε * r - c r| + |(1 - ε) * m + ε * A v - m| ≤ η₀
      rw [show (1 - ε) * c r + ε * r - c r = ε * (r - c r) by ring,
        show (1 - ε) * m + ε * A v - m = ε * (A v - m) by ring, abs_mul, abs_mul,
        abs_of_pos hεpos]
      have h3 : |A v - m| ≤ 3 := abs_le.2 ⟨by linarith [min_le_left (A v) (Jordan.capHeight r)],
        by linarith [le_min (hA v) (Jordan.capHeight_nonneg r), min_le_right (v.1 0) 3]⟩
      nlinarith
  have hP0s : ∀ v, v.1 0 = 0 → P v ∈ Jordan.capStrip w := fun v h => by
    have hy := (hP0 v).2 h
    refine ⟨hPre v, ?_, hy.le⟩
    rw [hy]
    linarith [Jordan.capHeight_le (P v).re]
  have hΦsnd : ∀ v, (Φ (P v)).1.2 = 0 := fun v => by
    by_cases h : v.1 0 = 0
    · rw [hΦk _ (hP0s v h), hκsnd _ (hP0s v h), (hP0 v).2 h]
      simp
    · have hpos : 0 < (P v).im := (hPimnn v).lt_of_ne fun h' => h ((hP0 v).1 h'.symm)
      exact (Φ (P v)).2.resolve_right fun h' => hUpos _ (hPU v) hpos (hbd ▸ h'.1)
  refine ⟨fun v => (Φ (P v)).1.1, hfst.comp hPc, ?_, fun v => ?_, ?_⟩
  · intro v hv v' hv' h
    have he : P v = P v' :=
      hΦi (Subtype.ext (Prod.ext h ((hΦsnd v).trans (hΦsnd v').symm)))
    have hid : ∀ u ∈ standardHalfDisc, A u = u.1 0 ∧ b u = u.1 1 := fun u hu => by
      obtain ⟨h0, h0'⟩ := abs_le.1 (hu 0)
      obtain ⟨h1, h1'⟩ := abs_le.1 (hu 1)
      exact ⟨min_eq_left h0', by simp [b, min_eq_left h1', max_eq_right h1]⟩
    have hX₁ : StrictMono X₁ := fun r r' hr => by
      have : c r ≤ c r' := max_le_max le_rfl (min_le_min hr.le le_rfl)
      show (1 - ε) * c r + ε * r < (1 - ε) * c r' + ε * r'
      nlinarith
    have hY₁ : ∀ m, StrictMono (Y₁ m) := fun m r r' hr => by
      have : min r m ≤ min r' m := min_le_min hr.le le_rfl
      show (1 - ε) * min r m + ε * r < (1 - ε) * min r' m + ε * r'
      nlinarith
    have h1 : b v = b v' := hX₁.injective (congrArg Complex.re he)
    have h0 : A v = A v' := (hY₁ (Jordan.capHeight (b v))).injective (by
      conv_rhs => rw [h1]
      exact congrArg Complex.im he)
    rw [(hid v hv).1, (hid v' hv').1] at h0
    rw [(hid v hv).2, (hid v' hv').2] at h1
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    · exact h0
    · exact h1
  · constructor
    · intro h
      by_contra hne
      exact hUpos _ (hPU v) ((hPimnn v).lt_of_ne fun h' => hne ((hP0 v).1 h'.symm)) h
    · intro h
      show (Φ (P v)).1.1 ∈ B
      rw [hΦk _ (hP0s v h)]
      exact hβb _
  · have hcc : ∀ v : EuclideanHalfSpace 2, v ∈ cornerCurve → v.1 1 ∈ Icc (-1 : ℝ) 1 ∧
        P v = ⟨v.1 1, Jordan.capHeight (v.1 1)⟩ := fun v hv => by
      have hv' : 4 * v.1 0 = 1 - v.1 1 ^ 2 := hv
      have hle : |v.1 1| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by linarith [v.2])
      obtain ⟨h1, h1'⟩ := abs_le.1 hle
      have hcap := Jordan.capHeight_of_abs_le hle
      have hA' : A v = v.1 0 := min_eq_left (by nlinarith [sq_nonneg (v.1 1)])
      have hb' : b v = v.1 1 := by
        simp [b, min_eq_left (show v.1 1 ≤ 3 by linarith),
          max_eq_right (show (-3 : ℝ) ≤ v.1 1 by linarith)]
      refine ⟨⟨h1, h1'⟩, Complex.ext ?_ ?_⟩
      · show (1 - ε) * c (b v) + ε * b v = v.1 1
        simp [hb', c, min_eq_left h1', max_eq_right h1]
        ring
      · show (1 - ε) * min (A v) (Jordan.capHeight (b v)) + ε * A v = _
        rw [hA', hb', hcap, show v.1 0 = (1 - v.1 1 ^ 2) / 4 by linarith, min_self]
        ring
    have hval : ∀ r ∈ Icc (-1 : ℝ) 1, (Φ ⟨r, Jordan.capHeight r⟩).1.1 = γ (p r) := fun r hr => by
      show (Ψ (H _)).1.1 = _
      rw [hHa r hr]
      show (Ψ (Ψi (a r))).1.1 = _
      rw [hΨi _ (haΨ r hr)]
      rfl
    ext m
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨hr, he⟩ := hcc v hv
      refine ⟨p (v.1 1), ?_⟩
      show γ _ = (Φ (P v)).1.1
      rw [he, hval _ hr]
    · rintro ⟨u, rfl⟩
      obtain ⟨r, hr, rfl⟩ := hps u
      let v : EuclideanHalfSpace 2 := ⟨!₂[(1 - r ^ 2) / 4, r], by
        show (0 : ℝ) ≤ (1 - r ^ 2) / 4
        nlinarith [hr.1, hr.2]⟩
      have hv : v ∈ cornerCurve := by
        show 4 * ((1 - r ^ 2) / 4) = 1 - r ^ 2
        ring
      refine ⟨v, hv, ?_⟩
      show (Φ (P v)).1.1 = _
      rw [(hcc v hv).2]
      exact hval r hr

/-- **An arc homotopic into the boundary is trivial.**  A simple arc of a surface with boundary
that meets the boundary exactly at its ends and is homotopic, the ends staying fixed, to a path
in an embedded line of the boundary cuts off a half-disc. -/
theorem isTrivialArc_of_homotopic_boundary {x y : M} {γ ρ : Path x y}
    (hγ : Function.Injective γ) (hγb : ∀ t, γ t ∈ (𝓡∂ 2).boundary M ↔ t = 0 ∨ t = 1)
    {β : ℝ → M} (hβ : IsEmbedding β) (hβb : ∀ t, β t ∈ (𝓡∂ 2).boundary M)
    (hρ : range ρ ⊆ range β) (h : γ.Homotopic ρ) : IsTrivialArc (𝓡∂ 2) (range γ) := by
  obtain ⟨s₀, hs₀⟩ := hρ ⟨0, ρ.source⟩
  obtain ⟨s₁, hs₁⟩ := hρ ⟨1, ρ.target⟩
  have hne : s₁ - s₀ ≠ 0 := sub_ne_zero.2 fun e => by
    subst e
    exact zero_ne_one (hγ (show γ 0 = γ 1 by rw [γ.source, γ.target, ← hs₀, hs₁]))
  let β' : ℝ → M := fun r => β (s₀ + r * (s₁ - s₀))
  let τ : Path x y :=
    { toFun := fun t => β' t
      continuous_toFun := hβ.continuous.comp (by fun_prop)
      source' := by simp [β', hs₀]
      target' := by simp [β', hs₁] }
  -- both paths are read in the line, which is convex
  have hmem : ∀ t : I, ρ t ∈ range β := fun t => hρ (mem_range_self t)
  let l : I → ℝ := fun t => hβ.toHomeomorph.symm ⟨ρ t, hmem t⟩
  have hl : Continuous l := hβ.toHomeomorph.symm.continuous.comp (ρ.continuous.subtype_mk _)
  have hβl : ∀ t, β (l t) = ρ t := fun t =>
    congrArg Subtype.val (hβ.toHomeomorph.apply_symm_apply ⟨ρ t, hmem t⟩)
  have hl0 : l 0 = s₀ := hβ.injective (by rw [hβl, ρ.source, hs₀])
  have hl1 : l 1 = s₁ := hβ.injective (by rw [hβl, ρ.target, hs₁])
  have hρτ : ρ.Homotopic τ := ⟨{
    toFun := fun v => β ((1 - (v.1 : ℝ)) * l v.2 + (v.1 : ℝ) * (s₀ + (v.2 : ℝ) * (s₁ - s₀)))
    continuous_toFun := hβ.continuous.comp (by fun_prop)
    map_zero_left := fun t => by simp [hβl]
    map_one_left := fun t => by simp; rfl
    prop' := fun v t ht => by
      rcases ht with rfl | rfl
      · show β _ = ρ 0
        rw [← hβl 0, hl0]
        congr 1
        simp
        ring
      · show β _ = ρ 1
        rw [← hβl 1, hl1]
        congr 1
        simp
        ring }⟩
  obtain ⟨Hom⟩ := h.trans hρτ
  exact isTrivialArc_of_homotopy_segment hγ hγb
    (hβ.continuous.comp (by fun_prop : Continuous fun r : ℝ => s₀ + r * (s₁ - s₀)))
    (fun r r' e => mul_right_cancel₀ hne (by linarith [hβ.injective e]))
    (fun r => hβb _) (fun t => rfl) Hom

end Skein
