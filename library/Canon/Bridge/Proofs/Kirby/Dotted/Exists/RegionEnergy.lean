/-
Energies of the open hollow ball and of the complement of the column region.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.ColumnRegion
import Canon.Lemmas.Manifold.FlowShift
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Regions to shift along the flow

The open hollow ball of a low region, for the flow turned round, and the complement of the hollow
ball with columns are regions into which the flow carries their closures, each with a smooth
energy that decreases along the orbits and tends to infinity at the frontier.

## Main results

* `Kirby.IsLowRegion.exists_isShiftRegion`.
* `Kirby.IsColumns.exists_isShiftRegion`.
-/

open Set Filter Metric Topology Function Canon Canon.FlowHandle
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A cut-off of `1 / x` that vanishes from `κ` on. -/
private def cutEnergy (κ x : ℝ) : ℝ := (1 - Real.smoothTransition (x / κ)) / x

private theorem cutEnergy_nonneg (κ : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cutEnergy κ x :=
  div_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _)) hx

private theorem cutEnergy_eq_zero {κ x : ℝ} (hκ : 0 < κ) (hx : κ ≤ x) : cutEnergy κ x = 0 := by
  rw [cutEnergy, Real.smoothTransition.one_of_one_le (by rwa [le_div_iff₀ hκ, one_mul])]
  simp

private theorem contDiffAt_cutEnergy (κ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (cutEnergy κ) x :=
  (contDiffAt_const.sub (Real.smoothTransition.contDiffAt.comp x (contDiffAt_id.div_const κ))).div
    contDiffAt_id hx

private theorem deriv_cutEnergy_nonpos {κ x : ℝ} (hκ : 0 < κ) (hx : 0 < x) :
    deriv (cutEnergy κ) x ≤ 0 := by
  have hanti : AntitoneOn (cutEnergy κ) (Ioi 0) := fun s (hs : 0 < s) t _ hst =>
    div_le_div₀ (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (sub_le_sub_left (Real.smoothTransition.monotone (div_le_div_of_nonneg_right hst hκ.le)) 1)
      hs hst
  rw [← derivWithin_of_isOpen isOpen_Ioi hx]
  exact hanti.derivWithin_nonpos

private theorem exists_forall_lt_cutEnergy {κ : ℝ} (hκ : 0 < κ) (C : ℝ) :
    ∃ d > 0, d ≤ κ ∧ ∀ x ∈ Ioo 0 d, C < cutEnergy κ x := by
  set s := Real.smoothTransition (1 / 2)
  have hs : s < 1 := Real.smoothTransition.lt_one_of_lt_one (by norm_num)
  set d := min (κ / 2) ((1 - s) / (|C| + 1))
  refine ⟨d, lt_min (half_pos hκ) (div_pos (sub_pos.2 hs) (by positivity)),
    (min_le_left _ _).trans (half_le_self hκ.le), fun x hx => ?_⟩
  have h1 : Real.smoothTransition (x / κ) ≤ s :=
    Real.smoothTransition.monotone (by
      rw [div_le_iff₀ hκ]
      linarith [hx.2.trans_le (min_le_left (κ / 2) _)])
  rw [cutEnergy, lt_div_iff₀ hx.1]
  have h2 := hx.2.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h2
  nlinarith [hx.1, le_abs_self C]

/-- The functions cutting out the hollow ball. -/
private def gauge {k : ℕ} (c : Fin k → ℂ) (ε : ℝ) : Option (Fin k) → E4 → ℝ
  | none => fun p => stretchSq 1 p - 1
  | some i => fun p => ε ^ 2 - ((p 2 - (c i).re) ^ 2 + (p 3 - (c i).im) ^ 2)

/-- A function that does not increase along a half line. -/
private theorem le_zero_time {g : ℝ → ℝ} (hg : ∀ s, 0 ≤ s → ∃ d ≤ 0, HasDerivAt g d s) {t : ℝ}
    (ht : 0 ≤ t) : g t ≤ g 0 := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := deriv g) (convex_Ici 0)
    (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) self_mem_Ici ht ht
  · obtain ⟨d, -, hd⟩ := hg s hs
    exact hd.continuousAt.continuousWithinAt
  · obtain ⟨d, -, hd⟩ := hg s (interior_subset (s := Ici 0) hs)
    exact (hd.deriv ▸ hd).hasDerivWithinAt
  · obtain ⟨d, h0, hd⟩ := hg s (interior_subset (s := Ici 0) hs)
    exact hd.deriv ▸ h0

/-- A local diffeomorphism that is injective on an open set has a smooth inverse there. -/
private theorem inverse_spec {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Type}
    [TopologicalSpace W] [ChartedSpace E4 W] {g : V → W} {O : Set V} (hO : IsOpen O)
    (hinj : InjOn g O) (hg : ∀ p ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, V) (𝓡 4) ∞ g p) {p : V}
    (hp : p ∈ O) :
    g '' O ∈ 𝓝 (g p) ∧ ContMDiffAt (𝓡 4) 𝓘(ℝ, V) ∞ (invFunOn g O) (g p) := by
  obtain ⟨L, hL, he⟩ := hg p hp
  have hop := (L.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (L.open_source.inter hO) inter_subset_left).mem_nhds ⟨p, ⟨hL, hp⟩, (he hL).symm⟩
  have ht : g p ∈ L.target := he hL ▸ L.map_source hL
  refine ⟨mem_of_superset hop ?_,
    (L.symm.contMDiffOn.contMDiffAt (L.open_target.mem_nhds ht)).congr_of_eventuallyEq ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy.2, he hy.1⟩
  filter_upwards [hop] with y hy
  obtain ⟨z, ⟨hz1, hz2⟩, rfl⟩ := hy
  have hz : L z = g z := (he hz1).symm
  show invFunOn g O (L z) = L.symm (L z)
  rw [show L.symm (L z) = z from L.left_inv hz1, hz]
  exact hinj.leftInvOn_invFunOn hz2

variable {k : ℕ} {c : Fin k → ℂ} {ε : ℝ}

private theorem gauge_some (i : Fin k) (p : E4) :
    gauge c ε (some i) p = ε ^ 2 - ‖secondCoord p - c i‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [gauge, secondCoord]
  ring

private theorem contDiff_gauge (c : Fin k → ℂ) (ε : ℝ) :
    ∀ i : Option (Fin k), ContDiff ℝ ∞ (gauge c ε i)
  | none => (contDiff_stretchSq 1).sub contDiff_const
  | some i => by
    have h : ∀ l, ContDiff ℝ ∞ fun p : E4 => p l := fun l => contDiff_piLp_apply 2
    exact contDiff_const.sub ((((h 2).sub contDiff_const).pow 2).add
      (((h 3).sub contDiff_const).pow 2))

private theorem gauge_nonpos_iff (hε : 0 < ε) {p : E4} :
    (∀ i, gauge c ε i p ≤ 0) ↔ p ∈ squeezedHollow c ε 1 := by
  simp only [Option.forall, gauge_some, squeezedHollow, mem_ofPred_eq, sub_nonpos,
    pow_le_pow_iff_left₀ hε.le (norm_nonneg _) two_ne_zero]
  simp [gauge]

private theorem gauge_neg_iff (hε : 0 < ε) {p : E4} :
    (∀ i, gauge c ε i p < 0) ↔ p ∈ openSqueezedHollow c ε 1 := by
  simp only [Option.forall, gauge_some, openSqueezedHollow, mem_ofPred_eq, sub_neg,
    pow_lt_pow_iff_left₀ hε.le (norm_nonneg _) two_ne_zero]
  simp [gauge, sub_neg]

namespace IsLowRegion

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {o : Manifold.Orientation (𝓡 4) W} {f : W → ℝ} {φ : ℝ → W → W} {a : ℝ}
  {Φ : E4 → W} {U : Set E4} {p : E4} {x : W} (hR : IsLowRegion o f φ a c ε Φ U)

/-- The derivative along the flow of a function read in a low region. -/
private def flowRate (φ : ℝ → W → W) (Φ : E4 → W) (U : Set E4) (G : E4 → ℝ) (p : E4) : ℝ :=
  deriv (fun t => G (invFunOn Φ U (φ t (Φ p)))) 0

variable (hc : ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ fun q : ℝ × W => φ q.1 q.2)
  (h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))

include hR

/-- The image of an open part of the domain is open. -/
private theorem image_mem_nhds {S : Set E4} (hS : IsOpen S) (hSU : S ⊆ U) (hp : p ∈ S) :
    Φ '' S ∈ 𝓝 (Φ p) := by
  obtain ⟨L, hL, he⟩ := hR.localDiffeo p (hSU hp)
  refine mem_of_superset ((L.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (L.open_source.inter hS) inter_subset_left).mem_nhds ⟨p, ⟨hL, hp⟩, (he hL).symm⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, hy.2, he hy.1⟩

include hc h0

/-- The derivative along the flow is continuous in the point and is the derivative at each time. -/
private theorem flowRate_spec {G : E4 → ℝ} (hG : ContDiff ℝ ∞ G) (hp : p ∈ U) :
    ContinuousAt (flowRate φ Φ U G) p ∧
      HasDerivAt (fun t => G (invFunOn Φ U (φ t (Φ p)))) (flowRate φ Φ U G p) 0 := by
  set H : ℝ × E4 → ℝ := fun q => G (invFunOn Φ U (φ q.1 (Φ q.2)))
  have hH : ∀ p ∈ U, ContDiffAt ℝ ∞ H (0, p) := fun p hp => by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × E4) (𝓘(ℝ).prod (𝓡 4)) ∞
        (fun q : ℝ × E4 => (q.1, Φ q.2)) (0, p) :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk
        (((hR.localDiffeo p hp).contMDiffAt).comp (f := Prod.snd) ((0 : ℝ), p)
          contDiff_snd.contMDiff.contMDiffAt)
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × E4) (𝓡 4) ∞ (fun q : ℝ × E4 => φ q.1 (Φ q.2)) (0, p) :=
      hc.contMDiffAt.comp ((0 : ℝ), p) h1
    exact contMDiffAt_iff_contDiffAt.1 (hG.contMDiff.contMDiffAt.comp ((0 : ℝ), p)
      (ContMDiffAt.comp (g := invFunOn Φ U) ((0 : ℝ), p)
        (by simpa [h0] using hR.contMDiffAt_invFunOn hp) h2))
  have hd : ∀ p ∈ U, HasDerivAt (fun t => G (invFunOn Φ U (φ t (Φ p))))
      (fderiv ℝ H (0, p) (1, 0)) 0 := fun p hp =>
    ((hH p hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ))
      (f := fun t => (t, p)) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _))
  refine ⟨?_, (hd p hp).differentiableAt.hasDerivAt⟩
  have hcont : ContinuousAt (fun q : E4 => fderiv ℝ H (0, q) (1, 0)) p :=
    (((hH p hp).continuousAt_fderiv (by simp)).comp (f := fun q : E4 => ((0 : ℝ), q))
      (continuousAt_const.prodMk continuousAt_id)).clm_apply continuousAt_const
  refine hcont.congr ?_
  filter_upwards [hR.isOpen.mem_nhds hp] with q hq using (hd q hq).deriv.symm

include hadd in
/-- The derivative along the flow at a later time. -/
private theorem hasDerivAt_flowRate {G : E4 → ℝ} (hG : ContDiff ℝ ∞ G) {s : ℝ} (hp : p ∈ U)
    (hx : φ s x = Φ p) :
    HasDerivAt (fun t => G (invFunOn Φ U (φ t x))) (flowRate φ Φ U G p) s := by
  have e : (fun t => G (invFunOn Φ U (φ t x))) =
      fun t => G (invFunOn Φ U (φ (t - s) (Φ p))) := funext fun t => by
    rw [← hx, ← hadd, sub_add_cancel]
  rw [e]
  exact HasDerivAt.comp_sub_const s s ((sub_self s).symm ▸ (hR.flowRate_spec hc h0 hG hp).2)

/-- On the boundary the gauges increase along the flow. -/
private theorem flowRate_pos (hp : p ∈ squeezedHollow c ε 1) :
    ∀ i, gauge c ε i p = 0 → 0 < flowRate φ Φ U (gauge c ε i) p
  | none, he => by
    obtain ⟨d, hd, hder⟩ := hR.outward 1 ⟨one_pos, le_rfl⟩ p hp (sub_eq_zero.1 he)
    exact ((hR.flowRate_spec hc h0 (contDiff_gauge c ε none) (hR.hollow_subset hp)).2.unique
      (hder.sub_const 1)).symm ▸ hd
  | some i, he => by
    rw [gauge_some, sub_eq_zero, pow_left_inj₀ hR.config.2.1.le (norm_nonneg _) two_ne_zero] at he
    obtain ⟨d, hd, hder⟩ := hR.inward p hp i he.symm
    have h1 := (hR.flowRate_spec hc h0 (contDiff_gauge c ε (some i)) (hR.hollow_subset hp)).2
    simp only [gauge_some] at h1
    exact (h1.unique (hder.const_sub (ε ^ 2))).symm ▸ neg_pos.2 hd

/-- Near the boundary the gauges increase along the flow. -/
private theorem exists_collar : ∃ κ > 0, ∀ i, ∀ p ∈ squeezedHollow c ε 1,
    -κ < gauge c ε i p → 0 < flowRate φ Φ U (gauge c ε i) p := by
  have h : ∀ i, ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ p ∈ squeezedHollow c ε 1,
      -κ < gauge c ε i p → 0 < flowRate φ Φ U (gauge c ε i) p := fun i => by
    set Z := squeezedHollow c ε 1 ∩ flowRate φ Φ U (gauge c ε i) ⁻¹' Iic 0
    have hZ : IsCompact Z := (isCompact_squeezedHollow one_pos le_rfl).of_isClosed_subset
      (ContinuousOn.preimage_isClosed_of_isClosed (fun p hp =>
        (hR.flowRate_spec hc h0 (contDiff_gauge c ε i) (hR.hollow_subset hp)).1.continuousWithinAt)
        (isCompact_squeezedHollow one_pos le_rfl).isClosed isClosed_Iic) inter_subset_left
    rcases Z.eq_empty_or_nonempty with he | hne
    · exact .of_forall fun κ p hp _ => lt_of_not_ge fun hle =>
        (he ▸ (show p ∈ Z from ⟨hp, hle⟩) : p ∈ (∅ : Set E4))
    obtain ⟨z, hz, hmax⟩ := hZ.exists_isMaxOn hne (contDiff_gauge c ε i).continuous.continuousOn
    have hzneg : gauge c ε i z < 0 := ((gauge_nonpos_iff hR.config.2.1).2 hz.1 i).lt_of_ne
      fun he => (hR.flowRate_pos hc h0 hz.1 i he).not_ge hz.2
    filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 hzneg)] with κ hκ p hp hlt
    refine lt_of_not_ge fun hle => ?_
    have : gauge c ε i p ≤ gauge c ε i z := hmax ⟨hp, hle⟩
    linarith [hκ.2]
  obtain ⟨κ, hκ, hκ0⟩ := ((eventually_all.2 h).and self_mem_nhdsWithin).exists
  exact ⟨κ, hκ0, hκ⟩

variable [T2Space W]

include hadd in
/-- The open hollow ball of a low region is a region of the flow turned round. -/
theorem exists_isShiftRegion :
    ∃ e, Manifold.IsShiftRegion (𝓡 4) (fun t => φ (-t)) (Φ '' openSqueezedHollow c ε 1) e := by
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hε := hR.config.2.1
  obtain ⟨κ₀, hκ₀, hcollar⟩ := hR.exists_collar hc h0
  set κ := κ₀ / 2 with hκdef
  have hκ : 0 < κ := half_pos hκ₀
  set q : W → E4 := invFunOn Φ U
  have hq : ∀ p ∈ squeezedHollow c ε 1, q (Φ p) = p := fun p hp =>
    hR.injOn.leftInvOn_invFunOn (hR.hollow_subset hp)
  set e : W → ℝ := fun x => ∑ i, cutEnergy κ (-gauge c ε i (q x))
  have hsmooth : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ e (Φ '' openSqueezedHollow c ε 1) := by
    rintro _ ⟨p, hp, rfl⟩
    have hcd : ContDiffAt ℝ ∞ (fun p => ∑ i, cutEnergy κ (-gauge c ε i p)) p :=
      ContDiffAt.sum fun i _ =>
        (contDiffAt_cutEnergy κ (neg_ne_zero.2 ((gauge_neg_iff hε).2 hp i).ne)).comp
          (f := fun p => -gauge c ε i p) p (contDiff_gauge c ε i).neg.contDiffAt
    refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.comp
      (g := fun p => ∑ i, cutEnergy κ (-gauge c ε i p)) (f := q) (Φ p) ?_
      (hR.contMDiffAt_invFunOn (hR.hollow_subset (openSqueezedHollow_subset hp))))
    rw [show q (Φ p) = p from hq p (openSqueezedHollow_subset hp)]
    exact hcd.contMDiffAt
  have hback : ∀ x ∈ Φ '' squeezedHollow c ε 1, ∀ t : ℝ, 0 < t →
      φ (-t) x ∈ Φ '' openSqueezedHollow c ε 1 := fun x hx t ht =>
    hR.flow_mem_open hc.continuous h0 hadd h1 hx (neg_neg_of_pos ht)
  have hnn : ∀ p ∈ openSqueezedHollow c ε 1, ∀ i, 0 ≤ cutEnergy κ (-gauge c ε i p) :=
    fun p hp i => cutEnergy_nonneg κ (neg_nonneg.2 ((gauge_neg_iff hε).2 hp i).le)
  refine ⟨e, hR.isOpen_image_open h1, hsmooth, ?_, fun x hx t ht => ?_, fun x hx t ht => ?_,
    fun C => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    simp only [e, hq p (openSqueezedHollow_subset hp)]
    exact Finset.sum_nonneg fun i _ => hnn p hp i
  · exact hback x (closure_minimal (image_mono openSqueezedHollow_subset)
      (hR.isCompact_image h1).isClosed hx) t ht
  · have hmem : ∀ s, 0 ≤ s → φ (-s) x ∈ Φ '' openSqueezedHollow c ε 1 := fun s hs => by
      rcases hs.eq_or_lt with rfl | hs'
      · rwa [neg_zero, h0]
      · exact hback x (image_mono openSqueezedHollow_subset hx) s hs'
    have hle := le_zero_time (g := fun s => e (φ (-s) x)) (fun s hs => ?_) ht
    · simpa [h0] using hle
    obtain ⟨p, hp, hpe⟩ := hmem s hs
    have hterm : ∀ i, ∃ d ≤ 0,
        HasDerivAt (fun s => cutEnergy κ (-gauge c ε i (q (φ (-s) x)))) d s := fun i => by
      have hG := (gauge_neg_iff hε).2 hp i
      have hd := (hR.hasDerivAt_flowRate hc h0 hadd (contDiff_gauge c ε i)
        (hR.hollow_subset (openSqueezedHollow_subset hp)) hpe.symm).scomp s (hasDerivAt_neg s)
      rcases le_or_gt (-gauge c ε i p) κ with hle | hgt
      · refine ⟨_, ?_, (((contDiffAt_cutEnergy κ (neg_ne_zero.2 hG.ne)).differentiableAt
          (by simp)).hasDerivAt.comp_of_eq s hd.fun_neg (by
            simp only [← hpe]; rw [hq p (openSqueezedHollow_subset hp)]))⟩
        have := deriv_cutEnergy_nonpos hκ (neg_pos.2 hG)
        have := hcollar i p (openSqueezedHollow_subset hp) (by linarith)
        simp only [smul_eq_mul, neg_mul, one_mul, neg_neg]
        nlinarith
      · refine ⟨0, le_rfl, (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_⟩
        have hc' := hd.continuousAt.neg.eventually (eventually_gt_nhds (b := κ) (by
          simp only [Pi.neg_apply, comp_apply, ← hpe]
          rw [show invFunOn Φ U (Φ p) = p from hq p (openSqueezedHollow_subset hp)]
          exact hgt))
        filter_upwards [hc'] with u hu using cutEnergy_eq_zero hκ hu.le
    choose d hd hder using hterm
    exact ⟨∑ i, d i, Finset.sum_nonpos fun i _ => hd i, HasDerivAt.fun_sum fun i _ => hder i⟩
  · choose d hd hdκ hdlt using exists_forall_lt_cutEnergy hκ
    set M := squeezedHollow c ε 1 ∩ ⋂ i, gauge c ε i ⁻¹' Iic (-d C)
    have hM : IsCompact M := (isCompact_squeezedHollow one_pos le_rfl).inter_right
      (isClosed_iInter fun i => isClosed_Iic.preimage (contDiff_gauge c ε i).continuous)
    have hMo : M ⊆ openSqueezedHollow c ε 1 := fun p hp => (gauge_neg_iff hε).1 fun i =>
      lt_of_le_of_lt (mem_iInter.1 hp.2 i) (neg_lt_zero.2 (hd C))
    have hsub : {x | x ∈ Φ '' openSqueezedHollow c ε 1 ∧ e x ≤ C} ⊆ Φ '' M := by
      rintro _ ⟨⟨p, hp, rfl⟩, hle⟩
      refine ⟨p, ⟨openSqueezedHollow_subset hp, mem_iInter.2 fun i => ?_⟩, rfl⟩
      by_contra hgt
      simp only [mem_preimage, mem_Iic, not_le] at hgt
      have h2 := hdlt C _ ⟨neg_pos.2 ((gauge_neg_iff hε).2 hp i), show -gauge c ε i p < d C by
        linarith⟩
      simp only [e, hq p (openSqueezedHollow_subset hp)] at hle
      linarith [Finset.single_le_sum (fun j _ => hnn p hp j) (Finset.mem_univ i)]
    have heq : {x | x ∈ Φ '' openSqueezedHollow c ε 1 ∧ e x ≤ C} = {x ∈ Φ '' M | e x ≤ C} :=
      Set.ext fun x => ⟨fun hx => ⟨hsub hx, hx.2⟩, fun hx => ⟨image_mono hMo hx.1, hx.2⟩⟩
    rw [heq]
    exact (hM.image_of_continuousOn (hR.continuousOn.mono fun p hp =>
      hR.hollow_subset hp.1)).isClosed.isClosed_le (hsmooth.continuousOn.mono (image_mono hMo))
        continuousOn_const

end IsLowRegion

namespace IsColumns

open IsLowRegion

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] [T2Space W]
  {o : Manifold.Orientation (𝓡 4) W} {f : W → ℝ} {X : W → E4} {φ : ℝ → W → W} {a b : ℝ}
  {Φ : E4 → W} {U : Set E4} {m : ℕ} {B : Fin m → ℂ × ℂ → W} {δ ρ r : ℝ}

/-- The complement of the hollow ball with columns is a region of the flow. -/
theorem exists_isShiftRegion (hC : IsColumns f φ b Φ c ε B δ ρ) (h : IsHandleOrder f X φ a b)
    (hR : IsLowRegion o f φ a c ε Φ U) (hB : IsBoxSystem f X φ a B) (hr : 0 < r) (hrδ : r < δ) :
    ∃ e, Manifold.IsShiftRegion (𝓡 4) φ (columnRegion φ Φ c ε B r ρ)ᶜ e := by
  classical
  have hε := hR.config.2.1
  have hc := h.isFlow.contMDiff
  have h0 := h.isFlow.map_zero
  have hadd := h.isFlow.map_add
  set A : Set W := (columnRegion φ Φ c ε B r ρ)ᶜ
  have hAo : IsOpen A := (hC.isCompact_columnRegion h hR hB hrδ.le).isClosed.isOpen_compl
  have hflow : ∀ x ∈ closure A, ∀ t : ℝ, 0 < t → φ t x ∈ A := fun x hx t ht hmem => by
    rw [hC.closure_compl_columnRegion h hR hB hr hrδ.le] at hx
    refine hx ?_
    have := hC.flow_mem_openColumnRegion h hR hB hr hrδ.le hmem (neg_lt_zero.2 ht)
    rwa [← hadd, neg_add_cancel, h0] at this
  -- a neighbourhood of the hollow ball in which the gauges increase where they are not negative
  set O : Set E4 := {p | p ∈ U ∧ ∀ i, gauge c ε i p < 0 ∨ 0 < flowRate φ Φ U (gauge c ε i) p}
  have hOo : IsOpen O := isOpen_iff_mem_nhds.2 fun p hp => by
    filter_upwards [hR.isOpen.mem_nhds hp.1, eventually_all.2 fun i => show ∀ᶠ y in 𝓝 p,
        gauge c ε i y < 0 ∨ 0 < flowRate φ Φ U (gauge c ε i) y from
      (hp.2 i).elim
        (fun hi => ((contDiff_gauge c ε i).continuous.continuousAt.eventually
          (eventually_lt_nhds hi)).mono fun _ => Or.inl)
        (fun hi => ((hR.flowRate_spec hc h0 (contDiff_gauge c ε i) hp.1).1.eventually
          (eventually_gt_nhds hi)).mono fun _ => Or.inr)] with y h1 h2 using ⟨h1, h2⟩
  have hsO : squeezedHollow c ε 1 ⊆ O := fun p hp => ⟨hR.hollow_subset hp, fun i =>
    (((gauge_nonpos_iff hε).2 hp i).lt_or_eq).imp id (hR.flowRate_pos hc h0 hp i)⟩
  obtain ⟨L, hL, hLi, hLO⟩ :=
    exists_compact_between (isCompact_squeezedHollow one_pos le_rfl) hOo hsO
  have hLU : L ⊆ U := fun p hp => (hLO hp).1
  -- the first part of the energy
  set N : E4 → ℝ := fun p => ∑ i, expNegInvGlue (gauge c ε i p)
  have hNs : ContDiff ℝ ∞ N :=
    ContDiff.sum fun i _ => expNegInvGlue.contDiff.comp (contDiff_gauge c ε i)
  have hN0 : ∀ p ∈ squeezedHollow c ε 1, N p = 0 := fun p hp =>
    Finset.sum_eq_zero fun i _ => expNegInvGlue.zero_of_nonpos ((gauge_nonpos_iff hε).2 hp i)
  have hNpos : ∀ p, p ∉ squeezedHollow c ε 1 → 0 < N p := fun p hp => by
    obtain ⟨i, hi⟩ := not_forall.1 (fun hall => hp ((gauge_nonpos_iff hε).1 hall))
    exact (expNegInvGlue.pos_of_pos (not_le.1 hi)).trans_le
      (Finset.single_le_sum (fun j _ => expNegInvGlue.nonneg (gauge c ε j p)) (Finset.mem_univ i))
  obtain ⟨κ, hκ, hκL⟩ : ∃ κ > 0, ∀ p ∈ L, N p ≤ κ → p ∈ interior L := by
    obtain ⟨κ, hκ, hκle⟩ := (hL.diff isOpen_interior).exists_forall_le' (a := 0)
      hNs.continuous.continuousOn fun p hp => hNpos p fun hh => hp.2 (hLi hh)
    exact ⟨κ / 2, half_pos hκ, fun p hp hle => by_contra fun hn => by
      linarith [hκle p ⟨hp, hn⟩]⟩
  set q : W → E4 := invFunOn Φ U
  have hq : ∀ p ∈ U, q (Φ p) = p := fun p hp => hR.injOn.leftInvOn_invFunOn hp
  set KP : Set W := Φ '' {p | p ∈ L ∧ N p ≤ κ}
  have hKP : IsClosed KP := ((hL.inter_right (isClosed_le hNs.continuous continuous_const))
    |>.image_of_continuousOn (hR.continuousOn.mono fun p hp => hLU hp.1)).isClosed
  have hiL : ∀ p ∈ interior L, Φ '' interior L ∈ 𝓝 (Φ p) := fun p hp =>
    hR.image_mem_nhds isOpen_interior (interior_subset.trans hLU) hp
  set eP : W → ℝ := fun x => if x ∈ Φ '' interior L then cutEnergy κ (N (q x)) else 0
  have hPz : ∀ y, y ∉ KP → eP y = 0 := fun y hy => by
    by_cases hyi : y ∈ Φ '' interior L
    · obtain ⟨p, hp, rfl⟩ := hyi
      simp only [eP, if_pos (mem_image_of_mem Φ hp), hq p (hLU (interior_subset hp))]
      exact cutEnergy_eq_zero hκ (le_of_not_ge fun hle => hy ⟨p, ⟨interior_subset hp, hle⟩, rfl⟩)
    · exact if_neg hyi
  have hPout : ∀ y ∈ A, y ∉ Φ '' interior L → ∀ᶠ z in 𝓝 y, eP z = 0 := fun y hy hyi =>
    eventually_of_mem (hKP.isOpen_compl.mem_nhds fun ⟨p, hp, e⟩ =>
      hyi ⟨p, hκL p hp.1 hp.2, e⟩) hPz
  have hPin : ∀ p ∈ interior L, Φ p ∈ A → 0 < N p ∧
      eP (Φ p) = cutEnergy κ (N p) := fun p hp hA => by
    refine ⟨hNpos p fun hh => hA (Or.inl ⟨p, hh, rfl⟩), ?_⟩
    simp only [eP, if_pos (mem_image_of_mem Φ hp), hq p (hLU (interior_subset hp))]
  -- the parts at the columns
  set κ' := (δ ^ 2 - r ^ 2) / 2 with hκ'def
  have hκ' : 0 < κ' := half_pos (sub_pos.2 (pow_lt_pow_left₀ hrδ hr.le two_ne_zero))
  set Oc : Set (ℂ × ℂ) := {v | ‖v.1‖ < ρ ∧ ‖v.2‖ < δ}
  have hOc : IsOpen Oc := (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have hbox : ∀ v : ℂ × ℂ, ‖v.1‖ ≤ ρ → ‖v.2‖ ≤ δ → v ∈ boxOrbits ∧ ‖v.2‖ < 2 :=
    fun v => hC.mem_boxOrbits
  have hinj : ∀ j, InjOn (boxExtend φ (B j)) Oc := fun j v hv v' hv' e =>
    (hB.boxExtend_injective h (hbox v hv.1.le hv.2.le).1 (hbox v' hv'.1.le hv'.2.le).1
      (hbox v hv.1.le hv.2.le).2 (hbox v' hv'.1.le hv'.2.le).2 e).2
  have hloc : ∀ j, ∀ v ∈ Oc, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (boxExtend φ (B j)) v :=
    fun j v hv => (hB.box j).isLocalDiffeomorphAt_boxExtend h.isFlow (hbox v hv.1.le hv.2.le).1
  have hqj : ∀ j, ∀ v ∈ Oc, invFunOn (boxExtend φ (B j)) Oc (boxExtend φ (B j) v) = v :=
    fun j v hv => (hinj j).leftInvOn_invFunOn hv
  have hsq : ContDiff ℝ ∞ fun v : ℂ × ℂ => ‖v.2‖ ^ 2 - r ^ 2 :=
    ((contDiff_norm_sq ℝ).comp contDiff_snd).sub contDiff_const
  set eC : Fin m → W → ℝ := fun j x => if x ∈ boxExtend φ (B j) '' Oc then
    cutEnergy κ' (‖(invFunOn (boxExtend φ (B j)) Oc x).2‖ ^ 2 - r ^ 2) else 0
  set KC : Fin m → Set W := fun j =>
    boxExtend φ (B j) '' {v | ‖v.1‖ ≤ ρ ∧ ‖v.2‖ ^ 2 ≤ r ^ 2 + κ'}
  have hlt : ∀ v : ℂ × ℂ, ‖v.2‖ ^ 2 ≤ r ^ 2 + κ' → ‖v.2‖ < δ := fun v hv =>
    (pow_lt_pow_iff_left₀ (norm_nonneg _) (hr.trans hrδ).le two_ne_zero).1 (by linarith)
  have hKC : ∀ j, IsClosed (KC j) := fun j => by
    have hbig : IsCompact {v : ℂ × ℂ | ‖v.1‖ ≤ ρ ∧ ‖v.2‖ ^ 2 ≤ r ^ 2 + κ'} := by
      refine ((isCompact_closedBall (0 : ℂ) ρ).prod (isCompact_closedBall (0 : ℂ) δ))
        |>.of_isClosed_subset ((isClosed_le continuous_fst.norm continuous_const).inter
          (isClosed_le (continuous_snd.norm.pow 2) continuous_const)) fun v hv => ?_
      exact ⟨mem_closedBall_zero_iff.2 hv.1, mem_closedBall_zero_iff.2 (hlt v hv.2).le⟩
    exact (hbig.image_of_continuousOn fun v hv => ((hB.box j).isLocalDiffeomorphAt_boxExtend
      h.isFlow (hbox v hv.1 (hlt v hv.2).le).1).contMDiffAt.continuousAt.continuousWithinAt)
        |>.isClosed
  have hCz : ∀ j y, y ∉ KC j → eC j y = 0 := fun j y hy => by
    by_cases hyi : y ∈ boxExtend φ (B j) '' Oc
    · obtain ⟨v, hv, rfl⟩ := hyi
      simp only [eC, if_pos (mem_image_of_mem _ hv), hqj j v hv]
      exact cutEnergy_eq_zero hκ' (le_of_not_ge fun hle => hy ⟨v, ⟨hv.1.le, by linarith⟩, rfl⟩)
    · exact if_neg hyi
  have hCout : ∀ j, ∀ y ∈ A, y ∉ boxExtend φ (B j) '' Oc → ∀ᶠ z in 𝓝 y, eC j z = 0 :=
    fun j y hy hyi => by
      refine eventually_of_mem ((hKC j).isOpen_compl.mem_nhds ?_) (hCz j)
      rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
      rcases hv1.lt_or_eq with hlt' | he
      · exact hyi ⟨v, ⟨hlt', hlt v hv2⟩, rfl⟩
      · exact hy (Or.inl (image_mono openSqueezedHollow_subset (hC.mem_open_of_le h hR hB j he.ge
          (mul_le_mul hv1 (hlt v hv2).le (norm_nonneg _) (zero_le_one.trans hC.one_le)))))
  have hCin : ∀ j, ∀ v ∈ Oc, boxExtend φ (B j) v ∈ A → 0 < ‖v.2‖ ^ 2 - r ^ 2 ∧
      eC j (boxExtend φ (B j) v) = cutEnergy κ' (‖v.2‖ ^ 2 - r ^ 2) := fun j v hv hA => by
    refine ⟨sub_pos.2 (pow_lt_pow_left₀ (lt_of_not_ge fun hle =>
      hA (Or.inr (mem_iUnion.2 ⟨j, v, ⟨hv.1.le, hle⟩, rfl⟩))) hr.le two_ne_zero), ?_⟩
    simp only [eC, if_pos (mem_image_of_mem _ hv), hqj j v hv]
  -- the energy
  set e : W → ℝ := fun x => eP x + ∑ j, eC j x
  have hPnn : ∀ y ∈ A, 0 ≤ eP y := fun y hy => by
    by_cases hyi : y ∈ Φ '' interior L
    · obtain ⟨p, hp, rfl⟩ := hyi
      rw [(hPin p hp hy).2]
      exact cutEnergy_nonneg κ (hPin p hp hy).1.le
    · exact (hPout y hy hyi).self_of_nhds.ge
  have hCnn : ∀ j, ∀ y ∈ A, 0 ≤ eC j y := fun j y hy => by
    by_cases hyi : y ∈ boxExtend φ (B j) '' Oc
    · obtain ⟨v, hv, rfl⟩ := hyi
      rw [(hCin j v hv hy).2]
      exact cutEnergy_nonneg κ' (hCin j v hv hy).1.le
    · exact (hCout j y hy hyi).self_of_nhds.ge
  have hPs : ∀ y ∈ A, ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ eP y := fun y hy => by
    by_cases hyi : y ∈ Φ '' interior L
    · obtain ⟨p, hp, rfl⟩ := hyi
      refine (ContMDiffAt.comp (g := fun p => cutEnergy κ (N p)) (f := q) (Φ p) ?_
        (hR.contMDiffAt_invFunOn (hLU (interior_subset hp)))).congr_of_eventuallyEq
          (eventually_of_mem (hiL p hp) fun z hz => if_pos hz)
      rw [hq p (hLU (interior_subset hp))]
      exact ((contDiffAt_cutEnergy κ (hPin p hp hy).1.ne').comp p hNs.contDiffAt).contMDiffAt
    · exact contMDiffAt_const.congr_of_eventuallyEq (hPout y hy hyi)
  have hCs : ∀ j, ∀ y ∈ A, ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ (eC j) y := fun j y hy => by
    by_cases hyi : y ∈ boxExtend φ (B j) '' Oc
    · obtain ⟨v, hv, rfl⟩ := hyi
      obtain ⟨hnhds, hinv⟩ := inverse_spec hOc (hinj j) (hloc j) hv
      refine (ContMDiffAt.comp (g := fun v : ℂ × ℂ => cutEnergy κ' (‖v.2‖ ^ 2 - r ^ 2)) _ ?_
        hinv).congr_of_eventuallyEq (eventually_of_mem hnhds fun z hz => if_pos hz)
      rw [hqj j v hv]
      exact ((contDiffAt_cutEnergy κ' (hCin j v hv hy).1.ne').comp v hsq.contDiffAt).contMDiffAt
    · exact contMDiffAt_const.congr_of_eventuallyEq (hCout j y hy hyi)
  have hsmooth : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ e A := fun y hy =>
    ((hPs y hy).add (ContMDiffAt.sum (t := Finset.univ) fun j _ => hCs j y hy)).contMDiffWithinAt
  refine ⟨e, hAo, hsmooth, fun y hy => add_nonneg (hPnn y hy)
    (Finset.sum_nonneg fun j _ => hCnn j y hy), hflow, fun x hx t ht => ?_, fun C => ?_⟩
  · -- along an orbit the energy does not increase
    have hle := le_zero_time (g := fun s => e (φ s x)) (fun s hs => ?_) ht
    · simpa [h0] using hle
    have hs' : φ s x ∈ A := hs.eq_or_lt.elim (fun e' => by rwa [← e', h0])
      (fun hs' => hflow x (subset_closure hx) s hs')
    have hcont : Continuous fun u => φ u x :=
      h.isFlow.continuous.comp (continuous_id.prodMk continuous_const)
    obtain ⟨dP, hdP, hderP⟩ : ∃ d ≤ 0, HasDerivAt (fun u => eP (φ u x)) d s := by
      by_cases hyi : φ s x ∈ Φ '' interior L
      · obtain ⟨p, hp, hpe⟩ := hyi
        have hpU := hLU (interior_subset hp)
        have hN' : HasDerivAt (fun u => N (q (φ u x)))
            (∑ i, deriv expNegInvGlue (gauge c ε i p) * flowRate φ Φ U (gauge c ε i) p) s :=
          HasDerivAt.fun_sum fun i _ => (((expNegInvGlue.contDiff (n := 1)).differentiable
            one_ne_zero) _).hasDerivAt.comp_of_eq s
              (hR.hasDerivAt_flowRate hc h0 hadd (contDiff_gauge c ε i) hpU hpe.symm)
              (by simp only [← hpe]; rw [hq p hpU])
        have hpos : 0 ≤ ∑ i, deriv expNegInvGlue (gauge c ε i p) *
            flowRate φ Φ U (gauge c ε i) p := Finset.sum_nonneg fun i _ => by
          rcases (hLO (interior_subset hp)).2 i with hneg | hrate
          · rw [(show IsLocalMin expNegInvGlue (gauge c ε i p) from .of_forall fun z => by
              rw [expNegInvGlue.zero_of_nonpos hneg.le]
              exact expNegInvGlue.nonneg z).deriv_eq_zero, zero_mul]
          · exact mul_nonneg expNegInvGlue.monotone.deriv_nonneg hrate.le
        have hA : Φ p ∈ A := hpe ▸ hs'
        refine ⟨_, mul_nonpos_of_nonpos_of_nonneg
          (deriv_cutEnergy_nonpos hκ (hPin p hp hA).1) hpos,
          ((((contDiffAt_cutEnergy κ (hPin p hp hA).1.ne').differentiableAt
            (by simp)).hasDerivAt.comp_of_eq s hN' (by simp only [← hpe]; rw [hq p hpU]))
            ).congr_of_eventuallyEq ?_⟩
        filter_upwards [hcont.continuousAt.preimage_mem_nhds (hpe ▸ hiL p hp)] with u hu
        exact if_pos hu
      · exact ⟨0, le_rfl, (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
          (hcont.continuousAt.eventually (hPout _ hs' hyi))⟩
    have hterm : ∀ j, ∃ d ≤ 0, HasDerivAt (fun u => eC j (φ u x)) d s := fun j => by
      by_cases hyi : φ s x ∈ boxExtend φ (B j) '' Oc
      · obtain ⟨v, hv, hve⟩ := hyi
        have hpos := (hCin j v hv (hve ▸ hs')).1
        have hexp : HasDerivAt (fun u => (Real.exp (u - s) * ‖v.2‖) ^ 2 - r ^ 2)
            (2 * ‖v.2‖ ^ 2) s := by
          have h2 := ((((hasDerivAt_id s).sub_const s).exp).mul_const ‖v.2‖).fun_pow 2
            |>.sub_const (r ^ 2)
          simpa [pow_two, mul_assoc] using h2
        refine ⟨_, mul_nonpos_of_nonpos_of_nonneg (deriv_cutEnergy_nonpos hκ' hpos)
          (show (0 : ℝ) ≤ 2 * ‖v.2‖ ^ 2 by positivity),
          ((((contDiffAt_cutEnergy κ' hpos.ne').differentiableAt (by simp)).hasDerivAt.comp_of_eq s
            hexp (by simp))).congr_of_eventuallyEq ?_⟩
        have hev : ∀ᶠ u in 𝓝 s, boxFlow (u - s) v ∈ Oc := by
          have hbc : Continuous fun u : ℝ => boxFlow (u - s) v := by
            simp only [boxFlow_apply]
            fun_prop
          exact hbc.continuousAt.preimage_mem_nhds (hOc.mem_nhds (by simpa using hv))
        filter_upwards [hev] with u hu
        have hxu : φ u x = boxExtend φ (B j) (boxFlow (u - s) v) := by
          rw [← (hB.box j).flow_boxExtend h.isFlow (hbox v hv.1.le hv.2.le).1, hve, ← hadd,
            sub_add_cancel]
        simp only [eC, hxu, if_pos (mem_image_of_mem _ hu), hqj j _ hu, comp_apply]
        rw [boxFlow_apply, norm_smul_of_nonneg (Real.exp_pos _).le]
      · exact ⟨0, le_rfl, (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
          (hcont.continuousAt.eventually (hCout j _ hs' hyi))⟩
    choose dC hdC hderC using hterm
    exact ⟨dP + ∑ j, dC j, add_nonpos hdP (Finset.sum_nonpos fun j _ => hdC j),
      hderP.add (HasDerivAt.fun_sum fun j _ => hderC j)⟩
  · -- the sublevels avoid a neighbourhood of the region
    obtain ⟨d, hd, -, hdlt⟩ := exists_forall_lt_cutEnergy hκ C
    obtain ⟨d', hd', hd'κ, hdlt'⟩ := exists_forall_lt_cutEnergy hκ' C
    set SP : Set E4 := interior L ∩ N ⁻¹' Iio d
    set SC : Set (ℂ × ℂ) := {v | ‖v.1‖ < ρ ∧ ‖v.2‖ ^ 2 < r ^ 2 + d'}
    set V : Set W := Φ '' SP ∪ ⋃ j, boxExtend φ (B j) '' SC
    have hSC : SC ⊆ Oc := fun v hv => ⟨hv.1, hlt v (by linarith [hv.2])⟩
    have hSCo : IsOpen SC := (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt (continuous_snd.norm.pow 2) continuous_const)
    have hVo : IsOpen V := by
      refine (isOpen_iff_mem_nhds.2 ?_).union (isOpen_iUnion fun j => isOpen_iff_mem_nhds.2 ?_)
      · rintro _ ⟨p, hp, rfl⟩
        exact hR.image_mem_nhds (isOpen_interior.inter (isOpen_Iio.preimage hNs.continuous))
          (inter_subset_left.trans (interior_subset.trans hLU)) hp
      · rintro _ ⟨v, hv, rfl⟩
        exact (inverse_spec hSCo ((hinj j).mono hSC) (fun w hw => hloc j w (hSC hw)) hv).1
    have hRV : columnRegion φ Φ c ε B r ρ ⊆ V := by
      rintro y (⟨p, hp, rfl⟩ | hy)
      · exact Or.inl ⟨p, ⟨hLi hp, show N p < d by rwa [hN0 p hp]⟩, rfl⟩
      · obtain ⟨j, v, ⟨hv1, hv2⟩, rfl⟩ := mem_iUnion.1 hy
        rcases hv1.lt_or_eq with hlt' | he
        · refine Or.inr (mem_iUnion.2 ⟨j, v, ⟨hlt', ?_⟩, rfl⟩)
          linarith [pow_le_pow_left₀ (norm_nonneg _) hv2 2]
        · obtain ⟨p, hp, hpe⟩ := hC.mem_open_of_le h hR hB j he.ge
            (mul_le_mul hv1 (hv2.trans hrδ.le) (norm_nonneg _) (zero_le_one.trans hC.one_le))
          exact Or.inl ⟨p, ⟨hLi (openSqueezedHollow_subset hp),
            show N p < d by rwa [hN0 p (openSqueezedHollow_subset hp)]⟩, hpe⟩
    have hVA : Vᶜ ⊆ A := compl_subset_compl.2 hRV
    have hsub : {y | y ∈ A ∧ e y ≤ C} ⊆ Vᶜ := by
      rintro y ⟨hy, hle⟩ (⟨p, ⟨hp, hpd⟩, rfl⟩ | hyV)
      · have := hdlt _ ⟨(hPin p hp hy).1, hpd⟩
        have := Finset.sum_nonneg (s := Finset.univ) fun j _ => hCnn j (Φ p) hy
        simp only [e, (hPin p hp hy).2] at hle
        linarith
      · obtain ⟨j, v, hv, rfl⟩ := mem_iUnion.1 hyV
        obtain ⟨hpos, he⟩ := hCin j v (hSC hv) hy
        have := hdlt' _ ⟨hpos, by linarith [hv.2]⟩
        have := Finset.single_le_sum (fun i _ => hCnn i _ hy) (Finset.mem_univ j)
        have := hPnn _ hy
        simp only [e] at hle
        linarith
    have heq : {y | y ∈ A ∧ e y ≤ C} = {y ∈ Vᶜ | e y ≤ C} :=
      Set.ext fun y => ⟨fun hy => ⟨hsub hy, hy.2⟩, fun hy => ⟨hVA hy.1, hy.2⟩⟩
    rw [heq]
    exact hVo.isClosed_compl.isClosed_le (hsmooth.continuousOn.mono hVA) continuousOn_const

end IsColumns

end Kirby

end
