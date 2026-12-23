/-
A closed surface in the cylinder is a composite of two cobordisms.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.PlaneImplant
import Canon.Lemmas.BarNatan.Underlying.ClosedSphere
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Existence
import Canon.Lemmas.FloerAnalysis.SS.MorseSard
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Tube
import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-!
# Cutting a closed surface

Let `U` be a closed surface inside the solid cylinder, not empty.  It is the regular zero set of a
smooth function `G`.  By the theorem of Morse and Sard there is a level `s` at which a surface
`G = c` near `U` meets the disc transversally, in a curve which is not empty.  Stretching the level
`s` gives a surface isotopic to `U` which is a product near the level `1 / 2`, hence a stack of two
cobordisms.

## Main results

* `RefinedNotions.EmbeddedLocal.exists_plateau`: a reparametrisation of the interval with a plateau.
* `RefinedNotions.EmbeddedLocal.exists_isotopicIn_stack`: a closed surface is isotopic to a stack of
  two cobordisms, with a curve between them that is not empty.
-/

open Set Function Filter Metric Topology Manifold BarNatan
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

open BarNatan.CylinderCobordism BarNatan.EmbeddedCob3 ComparisonTheorems.WehrliEmbedded

/-- A smooth monotone map of the line that is constant near the point `s` and the identity away from
it, and otherwise has positive derivative. -/
theorem exists_flattening (s : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ (f f' : ℝ → ℝ), ContDiff ℝ ∞ f ∧
    (∀ t, HasDerivAt f (f' t) t) ∧ (∀ t, 0 ≤ f' t) ∧ (∀ t, f' t = 0 → f t = s) ∧
      (∀ t, |t - s| ≤ ε → f t = s) ∧ ∀ t, 2 * ε ≤ |t - s| → f t = t := by
  set σ : ℝ → ℝ := fun t => Real.smoothTransition (((t - s) / ε) ^ 2 - 1) with hσ
  set d : ℝ → ℝ := deriv Real.smoothTransition
  have hd0 : ∀ x, 0 ≤ d x := fun x => Real.smoothTransition.monotone.deriv_nonneg
  have hσ0 : ∀ t, 0 ≤ σ t := fun t => Real.smoothTransition.nonneg _
  have hσd : ∀ t, HasDerivAt σ (d (((t - s) / ε) ^ 2 - 1) * (2 * ((t - s) / ε) * (1 / ε))) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => ((t - s) / ε) ^ 2 - 1) (2 * ((t - s) / ε) * (1 / ε)) t := by
      simpa using ((((hasDerivAt_id t).sub_const s).div_const ε).pow 2).sub_const 1
    have h2 := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    exact (h2 _).hasDerivAt.comp t h1
  refine ⟨fun t => s + (t - s) * σ t, fun t => σ t + 2 * ((t - s) / ε) ^ 2 *
    d (((t - s) / ε) ^ 2 - 1), ?_, fun t => ?_, fun t => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop)))
  · refine ((((hasDerivAt_id t).sub_const s).mul (hσd t)).const_add s).congr_deriv ?_
    simp only [id]
    field_simp
  · have := hd0 (((t - s) / ε) ^ 2 - 1)
    have := hσ0 t
    positivity
  · have h1 : 0 ≤ 2 * ((t - s) / ε) ^ 2 * d (((t - s) / ε) ^ 2 - 1) := by
      have := hd0 (((t - s) / ε) ^ 2 - 1)
      positivity
    have h2 : σ t = 0 := le_antisymm (by linarith) (hσ0 t)
    simp [h2]
  · have h1 : σ t = 0 := Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hε]
      exact (div_le_one hε).2 ht)
    simp [h1]
  · have h1 : σ t = 1 := Real.smoothTransition.one_of_one_le (by
      have h2 : 2 ≤ |(t - s) / ε| := by
        rw [abs_div, abs_of_pos hε]
        exact (le_div_iff₀ hε).2 ht
      have h3 : 2 ^ 2 ≤ ((t - s) / ε) ^ 2 := by
        rw [← sq_abs ((t - s) / ε)]
        gcongr
      linarith)
    simp [h1]

/-- **A plateau.**  A smooth monotone map of the line that is `s` near `1 / 2` and the identity near
and beyond `0` and `1`, and otherwise has positive derivative. -/
theorem exists_plateau {η s : ℝ} (hη : 0 < η) (hs : η < s) (hs' : s < 1 - η) :
    ∃ ψ ψ' : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, HasDerivAt ψ (ψ' t) t) ∧ (∀ t, 0 ≤ ψ' t) ∧
      (∀ t, ψ' t = 0 → ψ t = s) ∧ (∀ t, t ≤ η / 2 ∨ 1 - η / 2 ≤ t → ψ t = t) ∧
        ∃ δ > 0, ∀ t, |t - 1 / 2| < δ → ψ t = s := by
  obtain ⟨φ₁, h1, h1', h1l, h1r⟩ := Reparam.exists_bridge (a := 0) (p := η / 2) (q := 1 / 4)
    (α := 1) (β := 0) (α' := η / 2) (β' := s - η / 4) contDiff_id (fun t => by simp)
    (fun t _ => by simp) one_pos (by linarith) (by linarith) (by linarith) (by nlinarith)
  obtain ⟨φ, h2, h2', h2l, h2r⟩ := Reparam.exists_bridge (a := 1 / 4) (p := 3 / 4) (q := 1 - η / 2)
    (α' := 1) (β' := 0) h1 h1' h1r (by linarith) one_pos (by norm_num) (by linarith) (by nlinarith)
  obtain ⟨f, f', hf, hfd, hf0, hfs, hfn, hff⟩ := exists_flattening s (ε := η / 4) (by linarith)
  refine ⟨f ∘ φ, fun t => f' (φ t) * deriv φ t, hf.comp h2, fun t => (hfd _).comp t
    (h2.differentiable (by simp) t).hasDerivAt, fun t => mul_nonneg (hf0 _) (h2' t).le,
    fun t ht => hfs _ ((mul_eq_zero.1 ht).resolve_right (h2' t).ne'), fun t ht => ?_,
    1 / 4, by norm_num, fun t ht => hfn _ ?_⟩
  · have hφ : φ t = t := by
      rcases ht with ht | ht
      · rw [h2l t (by linarith), h1l t ht, id]
      · rw [h2r t ht]
        ring
    rw [comp_apply, hφ]
    refine hff t ?_
    rcases ht with ht | ht
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith)]
      linarith
  · rw [abs_lt] at ht
    rw [h2l t (by linarith), h1r t (by linarith), abs_le]
    constructor <;> nlinarith

/-- **A transverse level.**  Near a closed surface `G = 0` inside the cylinder there is a surface
`G = c` and a level `s` at which it is transverse to the disc and meets it. -/
theorem exists_transverse_level {U : Set (ℂ × ℝ)} (hc : IsCompact U) (hne : U.Nonempty) {η : ℝ}
    (hs : U ⊆ ball 0 1 ×ˢ Ioo η (1 - η)) {G : ℂ × ℝ → ℝ} (hG : IsSubmersiveLevelSet U G) {δ : ℝ}
    (hδ : 0 < δ) : ∃ c s : ℝ, |c| < δ ∧ s ∈ Ioo η (1 - η) ∧ (∃ z, ‖z‖ < 1 ∧ G (z, s) = c) ∧
      ∀ z, G (z, s) = c → ∃ v : ℂ, fderiv ℝ G (z, s) (v, 0) ≠ 0 := by
  obtain ⟨p, hp, hmax⟩ := hc.exists_isMaxOn hne
    (f := fun q : ℂ × ℝ => q.1.re) (by fun_prop)
  have hGd := hG.contDiff.differentiable (by simp)
  have hd : fderiv ℝ G p (1, 0) ≠ 0 := by
    have hU : {x | G x = G p} = U := by
      ext q
      rw [mem_ofPred_eq, (hG.mem_iff p).1 hp, hG.mem_iff]
    obtain ⟨a, b, hab, h⟩ := IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt_1d
      (φ := fun q : ℂ × ℝ => q.1.re) (hU ▸ hmax.localize.isExtr)
      (hG.contDiff.contDiffAt.hasStrictFDerivAt (by simp))
      (φ' := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasStrictFDerivAt
    have h1 := fun v => DFunLike.congr_fun h v
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', Complex.reCLM_apply, zero_apply] at h1
    intro h0
    have h2 := h1 (1, 0)
    rw [h0] at h2
    obtain rfl : b = 0 := by simpa using h2
    obtain ⟨v, hv⟩ := hG.surjective_fderiv p hp 1
    have h3 := h1 v
    rw [hv] at h3
    exact hab (by simpa using h3)
  -- both signs occur on the level of `p`
  have hps := hs hp
  have hGz : ∀ t, Continuous fun z : ℂ => G (z, t) := fun t => by
    have := hG.contDiff.continuous
    fun_prop
  have hGt : ∀ z, Continuous fun t : ℝ => G (z, t) := fun z => by
    have := hG.contDiff.continuous
    fun_prop
  have hdz : fderiv ℝ (fun z : ℂ => G (z, p.2)) p.1 ≠ 0 := fun h => hd <| by
    have h1 : HasFDerivAt (fun z : ℂ => G (z, p.2)) ((fderiv ℝ G p).comp
        ((ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℝ))) p.1 :=
      (hGd p).hasFDerivAt.comp p.1 ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
    rw [h1.fderiv] at h
    exact DFunLike.congr_fun h 1
  have hp0 : G (p.1, p.2) = 0 := (hG.mem_iff p).1 hp
  have hball : ∀ᶠ z in 𝓝 p.1, z ∈ ball (0 : ℂ) 1 := isOpen_ball.mem_nhds hps.1
  obtain ⟨z₁, h₁, hz₁⟩ := ((FurtherNotions.frequently_neg (f := fun z : ℂ => G (z, p.2)) hp0
    hdz).and_eventually hball).exists
  obtain ⟨z₂, h₂, hz₂⟩ := ((FurtherNotions.frequently_neg (f := fun z : ℂ => -G (z, p.2)) (p := p.1)
    (neg_eq_zero.2 hp0) (by rwa [fderiv_fun_neg, neg_ne_zero])).and_eventually hball).exists
  rw [neg_lt_zero] at h₂
  -- regular values are dense
  have hN : IsOpen {x : ℝ × ℝ | |x.1| < δ ∧ x.2 ∈ Ioo η (1 - η) ∧ G (z₁, x.2) < x.1 ∧
      x.1 < G (z₂, x.2)} :=
    (isOpen_lt continuous_fst.abs continuous_const).and ((isOpen_Ioo.preimage continuous_snd).and
      ((isOpen_lt ((hGt z₁).comp continuous_snd) continuous_fst).and
        (isOpen_lt continuous_fst ((hGt z₂).comp continuous_snd))))
  have hf : ContDiff ℝ 2 fun q : ℂ × ℝ => (G q, q.2) :=
    (contDiff_infty.1 hG.contDiff 2).prodMk contDiff_snd
  obtain ⟨⟨c, s⟩, ⟨h1, h2, h3, h4⟩, hreg⟩ :=
    (FloerAnalysis.MorseSard.dense_compl_image_not_surjective_fderiv (r := 2) (by norm_num)
      (by simp) isOpen_univ hf.contDiffOn).inter_open_nonempty _ hN
      ⟨(0, p.2), by simpa using hδ, hps.2, h₁, h₂⟩
  refine ⟨c, s, h1, h2, ?_, fun z hz => ?_⟩
  · obtain ⟨z, hz, h⟩ := (convex_ball (0 : ℂ) 1).isPreconnected.intermediate_value hz₁ hz₂
      (hGz s).continuousOn ⟨h3.le, h4.le⟩
    exact ⟨z, mem_ball_zero_iff.1 hz, h⟩
  · have h5 : Surjective (fderiv ℝ (fun q : ℂ × ℝ => (G q, q.2)) (z, s)) := by
      by_contra h5
      exact hreg ⟨(z, s), ⟨mem_univ _, h5⟩, Prod.ext hz rfl⟩
    obtain ⟨v, hv⟩ := h5 (1, 0)
    rw [((hGd (z, s)).hasFDerivAt.prodMk hasFDerivAt_snd).fderiv] at hv
    have h6 : v = (v.1, 0) := Prod.ext rfl (congrArg Prod.snd hv :)
    refine ⟨v.1, fun h => ?_⟩
    rw [← h6] at h
    exact zero_ne_one (h.symm.trans (congrArg Prod.fst hv))

/-- The differential of a function after a change of the levels. -/
theorem fderiv_comp_level {G : ℂ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (c : ℝ) {χ : ℝ → ℝ} {χ' : ℝ}
    {q : ℂ × ℝ} (hχ : HasDerivAt χ χ' q.2) (v : ℂ × ℝ) :
    fderiv ℝ (fun q : ℂ × ℝ => G (q.1, χ q.2) - c) q v =
      fderiv ℝ G (q.1, χ q.2) (v.1, χ' * v.2) := by
  have h1 : HasFDerivAt (fun q : ℂ × ℝ => (q.1, χ q.2)) _ q :=
    hasFDerivAt_fst.prodMk (hχ.comp_hasFDerivAt q (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt)
  have h2 := (((hG.differentiable (by simp) (q.1, χ q.2)).hasFDerivAt).comp q h1).sub_const c
  exact (DFunLike.congr_fun h2.fderiv v).trans rfl

/-- A change of the levels keeps a zero set regular if it is constant only on transverse levels. -/
theorem fderiv_comp_level_ne_zero {G : ℂ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (c : ℝ) {χ : ℝ → ℝ} {χ' : ℝ}
    {q : ℂ × ℝ} (hχ : HasDerivAt χ χ' q.2) (h : fderiv ℝ G (q.1, χ q.2) ≠ 0)
    (h' : χ' = 0 → ∃ v : ℂ, fderiv ℝ G (q.1, χ q.2) (v, 0) ≠ 0) :
    fderiv ℝ (fun q : ℂ × ℝ => G (q.1, χ q.2) - c) q ≠ 0 := fun h0 => by
  have h1 := fun v => (fderiv_comp_level hG c hχ v).symm.trans (DFunLike.congr_fun h0 v)
  rcases eq_or_ne χ' 0 with h2 | h2
  · obtain ⟨v, hv⟩ := h' h2
    refine hv ?_
    simpa [h2] using h1 (v, 0)
  · refine h (ContinuousLinearMap.ext fun v => ?_)
    have := h1 (v.1, v.2 / χ')
    rwa [mul_div_cancel₀ _ h2] at this

/-- The zero set in the disc of a function which is regular and has no zero on the circle is a
smoothing without boundary points. -/
theorem isSmoothing_of_regular {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hw : ∀ z, ‖z‖ = 1 → g z ≠ 0)
    (hr : ∀ z, ‖z‖ ≤ 1 → g z = 0 → fderiv ℝ g z ≠ 0) : IsSmoothing ∅ {z | ‖z‖ ≤ 1 ∧ g z = 0} := by
  have hsub : {z | ‖z‖ ≤ 1 ∧ g z = 0} ⊆ closedBall 0 1 := fun z hz => mem_closedBall_zero_iff.2 hz.1
  refine ⟨finite_empty, (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    ((isClosed_le continuous_norm continuous_const).and
      (isClosed_eq hg.continuous continuous_const)) hsub, hsub, fun p hp => ?_,
    eq_empty_of_forall_notMem fun z hz => hw z (mem_sphere_zero_iff_norm.1 hz.2) hz.1.2⟩
  refine ⟨{q | ‖q‖ < 1 ∧ fderiv ℝ g q ≠ 0}, g, (isOpen_lt continuous_norm continuous_const).and
    (isOpen_ne_fun (hg.continuous_fderiv (by simp)) continuous_const),
    ⟨hp.1.lt_of_ne fun h => hw p h hp.2, hr p hp.1 hp.2⟩, hg, fun q hq => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hq.2
    exact ⟨v, fun h => absurd h hq.1.ne, hv⟩
  · ext q
    exact ⟨fun h => ⟨h.2, hsub h.1, h.1.2⟩, fun h => ⟨⟨h.1.1.le, h.2.2⟩, h.1⟩⟩

/-- The zero set in the cylinder of a function which is regular, on the two discs too, and has no
zero on the side wall is a cobordism. -/
theorem isCobordism_of_regular {F : ℂ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hw : ∀ q ∈ solidCylinder, ‖q.1‖ = 1 → F q ≠ 0)
    (hr : ∀ q ∈ solidCylinder, F q = 0 → fderiv ℝ F q ≠ 0)
    (he : ∀ q ∈ solidCylinder, q.2 = 0 ∨ q.2 = 1 → F q = 0 → ∃ v : ℂ, fderiv ℝ F q (v, 0) ≠ 0) :
    IsCobordism ∅ {z | ‖z‖ ≤ 1 ∧ F (z, 0) = 0} {z | ‖z‖ ≤ 1 ∧ F (z, 1) = 0}
      {q | q ∈ solidCylinder ∧ F q = 0} := by
  have hS : ∀ u : ℝ, u = 0 ∨ u = 1 → IsSmoothing ∅ {z | ‖z‖ ≤ 1 ∧ F (z, u) = 0} := fun u hu => by
    have hm : ∀ z : ℂ, ‖z‖ ≤ 1 → (z, u) ∈ solidCylinder := fun z hz =>
      mem_solidCylinder.2 ⟨hz, by rcases hu with rfl | rfl <;> simp⟩
    refine isSmoothing_of_regular (hF.comp (contDiff_id.prodMk contDiff_const))
      (fun z hz => hw _ (hm z hz.le) hz) fun z hz h0 h => ?_
    obtain ⟨v, hv⟩ := he _ (hm z hz) hu h0
    have h1 : HasFDerivAt (fun z : ℂ => F (z, u)) ((fderiv ℝ F (z, u)).comp
        ((ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℝ))) z :=
      (hF.differentiable (by simp) (z, u)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).prodMk (hasFDerivAt_const u z))
    exact hv ((DFunLike.congr_fun h1.fderiv v).symm.trans (DFunLike.congr_fun h v))
  refine ⟨hS 0 (Or.inl rfl), hS 1 (Or.inr rfl), ((isCompact_closedBall _ _).prod
    isCompact_Icc).inter_right (isClosed_eq hF.continuous continuous_const), fun q hq => hq.1,
    isNeatSurface_of_regular hF fun p hp h0 => ?_, fun z => ?_, fun z => ?_, fun z t hz => ?_⟩
  · have hn : ∀ᶠ q : ℂ × ℝ in 𝓝 p, ‖q.1‖ < 1 := continuous_fst.norm.continuousAt.eventually_lt_const
      ((mem_solidCylinder'.1 hp).1.lt_of_ne fun h => hw p hp h h0)
    by_cases hp2 : p.2 = 0 ∨ p.2 = 1
    · obtain ⟨v, hv⟩ := he p hp hp2 h0
      exact ⟨fun _ => (v, 0), continuous_const,
        hn.mono fun q hq => ⟨fun h => absurd h hq.ne, fun _ => rfl⟩, hv⟩
    · obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (hr p hp h0)
      rw [not_or] at hp2
      refine ⟨fun _ => v, continuous_const, ?_, hv⟩
      filter_upwards [hn, continuous_snd.continuousAt.eventually_ne hp2.1,
        continuous_snd.continuousAt.eventually_ne hp2.2] with q h1 h2 h3
      exact ⟨fun h => absurd h h1.ne, fun h => absurd h (not_or.2 ⟨h2, h3⟩)⟩
  · show (z, (0 : ℝ)) ∈ solidCylinder ∧ _ ↔ _
    simp [mem_solidCylinder]
  · show (z, (1 : ℝ)) ∈ solidCylinder ∧ _ ↔ _
    simp [mem_solidCylinder]
  · exact iff_of_false (fun h => hw _ h.1 hz h.2) fun h => notMem_empty z h.1

/-- Let `G = c` be regular in the cylinder, off its boundary, and transverse to the level `s`.
After a change of the levels that is constant only at `s`, and at each end is `s` or beyond the
surface, it is a cobordism which is vertical near the two discs. -/
theorem isCobordism_levels {G : ℂ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) {c s η ε : ℝ} (hε : 0 < ε)
    (hreg : ∀ q ∈ solidCylinder, G q = c →
      ‖q.1‖ < 1 ∧ q.2 ∈ Ioo η (1 - η) ∧ fderiv ℝ G q ≠ 0)
    (htr : ∀ z, G (z, s) = c → ∃ v : ℂ, fderiv ℝ G (z, s) (v, 0) ≠ 0) {χ χ' : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχd : ∀ t, HasDerivAt χ (χ' t) t) (hχs : ∀ t, χ' t = 0 → χ t = s)
    (hχ01 : ∀ t ∈ Icc (0 : ℝ) 1, χ t ∈ Icc (0 : ℝ) 1)
    (hend : ∀ u : ℝ, u = 0 ∨ u = 1 → (∀ t ∈ Icc (0 : ℝ) 1, |t - u| < ε → χ t = s) ∨
      ∀ t ∈ Icc (0 : ℝ) 1, |t - u| < ε → χ t ∉ Ioo η (1 - η)) :
    IsCobordism ∅ {z | ‖z‖ ≤ 1 ∧ G (z, χ 0) - c = 0} {z | ‖z‖ ≤ 1 ∧ G (z, χ 1) - c = 0}
      {q | q ∈ solidCylinder ∧ G (q.1, χ q.2) - c = 0} ∧
    IsVertical {q | q ∈ solidCylinder ∧ G (q.1, χ q.2) - c = 0} := by
  have hin : ∀ q ∈ solidCylinder, G (q.1, χ q.2) - c = 0 → ‖q.1‖ < 1 ∧
      χ q.2 ∈ Ioo η (1 - η) ∧ fderiv ℝ G (q.1, χ q.2) ≠ 0 := fun q hq hq0 =>
    have hq' := mem_solidCylinder'.1 hq
    hreg (q.1, χ q.2) (mem_solidCylinder.2 ⟨hq'.1, hχ01 _ hq'.2⟩) (sub_eq_zero.1 hq0)
  refine ⟨isCobordism_of_regular (F := fun q => G (q.1, χ q.2) - c)
    ((hG.comp (contDiff_fst.prodMk (hχ.comp contDiff_snd))).sub contDiff_const)
    (fun q hq hq1 h0 => (hin q hq h0).1.ne hq1) (fun q hq h0 => ?_) fun q hq hq2 h0 => ?_, ?_⟩
  · refine fderiv_comp_level_ne_zero hG c (hχd q.2) (hin q hq h0).2.2 fun h => ?_
    rw [hχs _ h] at h0 ⊢
    exact htr _ (sub_eq_zero.1 h0)
  · have h1 : χ q.2 = s :=
      (hend q.2 hq2).elim (fun h => h _ (mem_solidCylinder'.1 hq).2 (by simpa using hε))
        fun h => absurd (hin q hq h0).2.1 (h _ (mem_solidCylinder'.1 hq).2 (by simpa using hε))
    rw [h1] at h0
    obtain ⟨v, hv⟩ := htr _ (sub_eq_zero.1 h0)
    refine ⟨v, ?_⟩
    rw [fderiv_comp_level hG c (hχd q.2), h1, mul_zero]
    exact hv
  · have hlev : ∀ u : ℝ, u = 0 ∨ u = 1 → ∀ (z : ℂ), ∀ t ∈ Icc (0 : ℝ) 1, |t - u| < ε →
        ((z, t) ∈ {q | q ∈ solidCylinder ∧ G (q.1, χ q.2) - c = 0} ↔
          (z, u) ∈ {q | q ∈ solidCylinder ∧ G (q.1, χ q.2) - c = 0}) := fun u hu z t ht htu => by
      have hu1 : u ∈ Icc (0 : ℝ) 1 := by rcases hu with rfl | rfl <;> simp
      have huu : |u - u| < ε := by simpa using hε
      rcases hend u hu with h | h
      · simp only [mem_ofPred_eq, mem_solidCylinder, h t ht htu, h u hu1 huu, ht.1, ht.2, hu1.1,
          hu1.2]
      · exact iff_of_false (fun h' => h t ht htu (hin _ h'.1 h'.2).2.1)
          fun h' => h u hu1 huu (hin _ h'.1 h'.2).2.1
    refine ⟨min ε 1, lt_min hε one_pos, fun z t => ⟨fun h h' => ?_, fun h h' => ?_⟩⟩
    · exact hlev 0 (Or.inl rfl) z t ⟨h, (h'.trans_le (min_le_right _ _)).le⟩
        (by rw [sub_zero, abs_of_nonneg h]; exact h'.trans_le (min_le_left _ _))
    · have h1 := min_le_left ε 1
      have h2 := min_le_right ε 1
      exact hlev 1 (Or.inr rfl) z t ⟨by linarith, h'⟩
        (by rw [abs_of_nonpos (by linarith)]; linarith)

/-- **Cutting a closed surface.**  A closed surface inside the cylinder, not empty, is isotopic to a
stack of two cobordisms, and the curve between them is not empty. -/
theorem exists_isotopicIn_stack {U : Set (ℂ × ℝ)} (hU : IsCobordism ∅ ∅ ∅ U) (hne : U.Nonempty) :
    ∃ (S : Set ℂ) (A D : Set (ℂ × ℝ)), S.Nonempty ∧ IsCobordism ∅ S ∅ A ∧ IsVertical A ∧
      IsCobordism ∅ ∅ S D ∧ IsVertical D ∧
        IsotopicIn (interior solidCylinder) U (EmbeddedCob3.stack A D) := by
  obtain ⟨-, -, hc, hsub, hneat, h0, h1, hw⟩ := hU
  have hin : ∀ q ∈ U, ‖q.1‖ < 1 ∧ 0 < q.2 ∧ q.2 < 1 := fun q hq => by
    have h := mem_solidCylinder'.1 (hsub hq)
    exact ⟨h.1.lt_of_ne fun h' => notMem_empty _ ((hw q.1 q.2 h').1 hq).1,
      h.2.1.lt_of_ne' fun h' => notMem_empty q.1 ((h0 q.1).1 (h' ▸ hq)),
      h.2.2.lt_of_ne fun h' => notMem_empty q.1 ((h1 q.1).1 (h' ▸ hq))⟩
  -- the surface keeps a distance from the boundary of the cylinder
  obtain ⟨m, hm, hmU⟩ := hc.exists_forall_le'
    (f := fun q : ℂ × ℝ => min (1 - ‖q.1‖) (min q.2 (1 - q.2))) (by fun_prop) (a := 0)
    fun q hq => by
      obtain ⟨h1, h2, h3⟩ := hin q hq
      exact lt_min (by linarith) (lt_min h2 (by linarith))
  set η := m / 2 with hηm
  have hη : 0 < η := half_pos hm
  have hUN : U ⊆ ball 0 (1 - η) ×ˢ Ioo η (1 - η) := fun q hq => by
    have h := hmU q hq
    rw [le_min_iff, le_min_iff] at h
    exact ⟨mem_ball_zero_iff.2 (by linarith), by linarith, by linarith⟩
  obtain ⟨G, hG⟩ := (Underlying.isHypersurface_of_subset hneat fun q hq => ⟨mem_ball_zero_iff.2
    (hin q hq).1, (hin q hq).2⟩).exists_isSubmersiveLevelSet hc.isClosed
  have hGs := hG.contDiff
  -- so do the zeros of functions near `G`
  obtain ⟨δ, hδ, hGδ⟩ : ∃ δ > 0, ∀ q ∈ solidCylinder, |G q| < δ →
      q ∈ ball 0 (1 - η) ×ˢ Ioo η (1 - η) ∧ fderiv ℝ G q ≠ 0 := by
    have hK : IsCompact (solidCylinder ∩ ((ball (0 : ℂ) (1 - η) ×ˢ Ioo η (1 - η))ᶜ ∪
        {q | fderiv ℝ G q = 0})) := ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right
      ((isOpen_ball.prod isOpen_Ioo).isClosed_compl.union
        (isClosed_eq (hGs.continuous_fderiv (by simp)) continuous_const))
    obtain ⟨δ, hδ, h⟩ := hK.exists_forall_le' (f := fun q => |G q|) hGs.continuous.abs.continuousOn
      (a := 0) fun q hq => abs_pos.2 fun h0 => by
        have hqU := (hG.mem_iff q).2 h0
        refine hq.2.elim (fun h => h (hUN hqU)) fun h => ?_
        obtain ⟨v, hv⟩ := hG.surjective_fderiv q hqU 1
        rw [show fderiv ℝ G q = 0 from h] at hv
        exact zero_ne_one hv
    refine ⟨δ, hδ, fun q hq hqδ => ?_⟩
    by_contra h'
    refine absurd (h q ⟨hq, ?_⟩) (not_le.2 hqδ)
    by_cases hqN : q ∈ ball (0 : ℂ) (1 - η) ×ˢ Ioo η (1 - η)
    · exact Or.inr (not_not.1 fun h => h' ⟨hqN, h⟩)
    · exact Or.inl hqN
  obtain ⟨c, s, hcδ, hs, ⟨z₀, hz₀, hz₀c⟩, htr⟩ := exists_transverse_level hc hne
    (hUN.trans (prod_mono (ball_subset_ball (by linarith)) subset_rfl)) hG hδ
  obtain ⟨ψ, ψ', hψ, hψd, hψ0, hψs, hψi, ε₀, hε₀, hψε⟩ := exists_plateau hη hs.1 hs.2
  obtain ⟨ε, hε, hεη, hε'⟩ : ∃ ε > 0, ε ≤ η ∧ ε ≤ ε₀ :=
    ⟨min η ε₀, lt_min hη hε₀, min_le_left _ _, min_le_right _ _⟩
  have hψ01 : ∀ t ∈ Icc (0 : ℝ) 1, ψ t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    have hmono : Monotone ψ := monotone_of_deriv_nonneg (hψ.differentiable (by simp))
      fun t => by rw [(hψd t).deriv]; exact hψ0 t
    have h1 := hmono ht.1
    have h2 := hmono ht.2
    rw [hψi 0 (Or.inl (by linarith))] at h1
    rw [hψi 1 (Or.inr (by linarith))] at h2
    exact ⟨h1, h2⟩
  have hout : ∀ u ∈ Icc (0 : ℝ) 1, u ∉ Ioo η (1 - η) → {z : ℂ | ‖z‖ ≤ 1 ∧ G (z, u) - c = 0} = ∅ :=
    fun u hu hu' => eq_empty_of_forall_notMem fun z hz => hu' (hGδ (z, u)
      (mem_solidCylinder.2 ⟨hz.1, hu⟩) (by rwa [sub_eq_zero.1 hz.2])).1.2
  have hreg : ∀ q ∈ solidCylinder, G q = c →
      ‖q.1‖ < 1 ∧ q.2 ∈ Ioo η (1 - η) ∧ fderiv ℝ G q ≠ 0 := fun q hq h => by
    obtain ⟨h1, h2⟩ := hGδ q hq (by rwa [h])
    exact ⟨(mem_ball_zero_iff.1 h1.1).trans (by linarith), h1.2, h2⟩
  have hA := isCobordism_levels hGs hε hreg htr (χ := fun t => ψ ((t + 1) / 2))
    (χ' := fun t => ψ' ((t + 1) / 2) * (1 / 2))
    (hψ.comp ((contDiff_id.add contDiff_const).div_const 2)) (fun t => (hψd _).comp t
      (((hasDerivAt_id t).add_const 1).div_const 2))
    (fun t ht => hψs _ ((mul_eq_zero.1 ht).resolve_right (by norm_num)))
    (fun t ht => hψ01 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩) fun u hu => by
      rcases hu with rfl | rfl
      · refine Or.inl fun t _ htu => hψε _ ?_
        rw [show (t + 1) / 2 - 1 / 2 = (t - 0) / 2 by ring, abs_div, abs_two]
        linarith
      · refine Or.inr fun t _ htu h => ?_
        have := (abs_lt.1 htu).1
        rw [hψi _ (Or.inr (by linarith))] at h
        linarith [h.2]
  have hD := isCobordism_levels hGs hε hreg htr (χ := fun t => ψ (t / 2))
    (χ' := fun t => ψ' (t / 2) * (1 / 2))
    (hψ.comp (contDiff_id.div_const 2)) (fun t => (hψd _).comp t ((hasDerivAt_id t).div_const 2))
    (fun t ht => hψs _ ((mul_eq_zero.1 ht).resolve_right (by norm_num)))
    (fun t ht => hψ01 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩) fun u hu => by
      rcases hu with rfl | rfl
      · refine Or.inr fun t _ htu h => ?_
        have := (abs_lt.1 htu).2
        rw [hψi _ (Or.inl (by linarith))] at h
        linarith [h.1]
      · refine Or.inl fun t _ htu => hψε _ ?_
        rw [show t / 2 - 1 / 2 = (t - 1) / 2 by ring, abs_div, abs_two]
        linarith
  have hhalf : ψ (1 / 2) = s := hψε _ (by simpa using hε₀)
  simp only [zero_add, hhalf, one_add_one_eq_two, div_self (two_ne_zero' ℝ),
    hψi 1 (Or.inr (by linarith)), hout 1 (by simp) fun h => by linarith [h.2]] at hA
  simp only [zero_div, hψi 0 (Or.inl (by linarith)), hhalf,
    hout 0 (by simp) fun h => by linarith [h.1]] at hD
  refine ⟨{z | ‖z‖ ≤ 1 ∧ G (z, s) - c = 0}, _, _, ⟨z₀, hz₀.le, sub_eq_zero.2 hz₀c⟩, hA.1, hA.2,
    hD.1, hD.2, ?_⟩
  -- the isotopy
  have hr01 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, t + r * (ψ t - t) ∈ Icc (0 : ℝ) 1 :=
    fun r hr t ht => by
      have := (convex_Icc (0 : ℝ) 1).add_smul_sub_mem ht (hψ01 t ht) hr
      simpa using this
  have hint : interior solidCylinder = ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    rw [solidCylinder, interior_prod_eq, interior_closedBall _ one_ne_zero, interior_Icc]
  have hCO : closedBall (0 : ℂ) (1 - η) ×ˢ Icc (η / 2) (1 - η / 2) ⊆ interior solidCylinder := by
    rw [hint]
    exact prod_mono (closedBall_subset_ball (by linarith)) fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hfam : ∀ r ∈ Icc (0 : ℝ) 1, ∀ q ∈ solidCylinder,
      G (q.1, q.2 + r * (ψ q.2 - q.2)) - r * c = 0 →
        q ∈ closedBall (0 : ℂ) (1 - η) ×ˢ Icc (η / 2) (1 - η / 2) ∧
          fderiv ℝ G (q.1, q.2 + r * (ψ q.2 - q.2)) ≠ 0 := fun r hr q hq h => by
    have hq' := mem_solidCylinder'.1 hq
    obtain ⟨h1, h2⟩ := hGδ (q.1, q.2 + r * (ψ q.2 - q.2))
      (mem_solidCylinder.2 ⟨hq'.1, hr01 r hr _ hq'.2⟩) (by
        rw [sub_eq_zero.1 h, abs_mul, abs_of_nonneg hr.1]
        exact (mul_le_of_le_one_left (abs_nonneg c) hr.2).trans_lt hcδ)
    have h3 : q.2 + r * (ψ q.2 - q.2) ∈ Ioo η (1 - η) := h1.2
    refine ⟨⟨ball_subset_closedBall h1.1, ?_, ?_⟩, h2⟩ <;> by_contra h4 <;> rw [not_le] at h4
    · rw [hψi _ (Or.inl h4.le), sub_self, mul_zero, add_zero] at h3
      linarith [h3.1]
    · rw [hψi _ (Or.inr h4.le), sub_self, mul_zero, add_zero] at h3
      linarith [h3.2]
  obtain ⟨Θ, hΘ, hΘG⟩ := FurtherNotions.exists_isSupportedFamily_of_regularOn
    (G := fun r q => G (q.1, q.2 + r * (ψ q.2 - q.2)) - r * c) isOpen_interior
    (by
      have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => ψ p.2.2 := hψ.comp contDiff_snd.snd
      exact ((hGs.comp (contDiff_snd.fst.prodMk (contDiff_snd.snd.add (contDiff_fst.mul
        (h1.sub contDiff_snd.snd))))).sub (contDiff_fst.mul contDiff_const)).contDiffOn)
    ((isCompact_closedBall _ _).prod isCompact_Icc) hCO
    (fun r hr q hq h => Or.inl (hfam r hr q (interior_subset hq) h).1) fun r hr q hq h => by
      refine fderiv_comp_level_ne_zero hGs (r * c) (χ := fun t => t + r * (ψ t - t))
        (χ' := 1 + r * (ψ' q.2 - 1))
        ((hasDerivAt_id _).add (((hψd _).sub (hasDerivAt_id _)).const_mul r))
        (hfam r hr q (interior_subset (hCO hq)) h).2 fun h1 => ?_
      have h2 : 0 ≤ r * ψ' q.2 := mul_nonneg hr.1 (hψ0 _)
      obtain rfl : r = 1 := le_antisymm hr.2 (by linarith)
      have h3 : ψ q.2 = s := hψs _ (by linarith)
      simp only [h3, one_mul, add_sub_cancel] at h ⊢
      exact htr _ (sub_eq_zero.1 h)
  have hst : ∀ q : ℂ × ℝ, q ∈ EmbeddedCob3.stack
      {q | q ∈ solidCylinder ∧ G (q.1, ψ ((q.2 + 1) / 2)) - c = 0}
        {q | q ∈ solidCylinder ∧ G (q.1, ψ (q.2 / 2)) - c = 0} ↔
      q ∈ solidCylinder ∧ G (q.1, ψ q.2) - c = 0 := by
    rintro ⟨z, t⟩
    simp only [mem_stack, mem_ofPred_eq, mem_solidCylinder, sub_add_cancel,
      mul_div_cancel_left₀ t (two_ne_zero' ℝ)]
    constructor
    · rintro (⟨⟨h1, h2, h3⟩, h⟩ | ⟨⟨h1, h2, h3⟩, h⟩) <;>
      exact ⟨⟨h1, by linarith, by linarith⟩, h⟩
    · rintro ⟨⟨h1, h2, h3⟩, h⟩
      rcases le_total t (1 / 2) with h4 | h4
      · exact Or.inl ⟨⟨h1, by linarith, by linarith⟩, h⟩
      · exact Or.inr ⟨⟨h1, by linarith, by linarith⟩, h⟩
  refine ⟨Θ, hΘ, fun q => (hst _).trans ?_⟩
  by_cases hq : q ∈ interior solidCylinder
  · have h := hΘG q hq
    simp only [one_mul, add_sub_cancel, zero_mul, add_zero, sub_zero] at h
    rw [and_iff_right (interior_subset (hΘ.mapsTo 1 hq)), h, hG.mem_iff]
  · rw [hΘ.eq_of_notMem 1 hq]
    refine iff_of_false (fun h => hq (hCO (hfam 1 (by simp) q h.1 ?_).1)) fun h => hq ?_
    · simpa using h.2
    · rw [hint]
      exact ⟨mem_ball_zero_iff.2 (hin q h).1, (hin q h).2⟩

end RefinedNotions.EmbeddedLocal
