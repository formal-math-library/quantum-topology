/-
Arches over the columns of the cube, for the ribbons that meet in a coupon.
-/
import Canon.Lemmas.CGP.TubeChart
import Canon.Lemmas.DGGPR.ArcModel
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Through

/-!
# Arches over the columns

In the column over one of finitely many points of the square an arch with both ends on the bottom
face is followed by the parameter along it, and a smooth increasing function of the parameter
reads it as the way through the identified discs of a pair, with the coupon on its rising leg.

## Main definitions

* `DefectTQFT.FRS.archPoint`, `DefectTQFT.FRS.archNormal`: the arch and a normal along it.
* `DefectTQFT.FRS.depthAt`, `DefectTQFT.FRS.depthInv`: the depth at a parameter and back.

## Main results

* `DefectTQFT.FRS.exists_archCoord`: coordinates about the arch.
* `DefectTQFT.FRS.archPoint_arcEnd`: the ends are straight.
-/

open Set Filter Function RibbonGraphB
open CGP (tube tubeCentre tubeWidth)
open DGGPR.Spanning (arcPoint centreArc arcEnd endHeight)
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

open CapModel

/-- The depth at the parameter `s` of an arch: from `-1` at the start to `1` at the end. -/
def depthAt (s : ℝ) : ℝ :=
  1 - 2 * (1 - s) ^ 4

/-- The parameter of an arch at a depth. -/
def depthInv (τ : ℝ) : ℝ :=
  1 - √√((1 - τ) / 2)

theorem depthAt_depthInv {τ : ℝ} (h : τ ≤ 1) : depthAt (depthInv τ) = τ := by
  rw [depthAt, depthInv, sub_sub_cancel, show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
    Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
  ring

theorem depthInv_depthAt {s : ℝ} (h : s ≤ 1) : depthInv (depthAt s) = s := by
  rw [depthInv, depthAt, sub_sub_cancel, mul_div_cancel_left₀ _ two_ne_zero,
    show (1 - s) ^ 4 = ((1 - s) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _),
    Real.sqrt_sq (by linarith), sub_sub_cancel]

theorem contDiff_depthAt : ContDiff ℝ ∞ depthAt :=
  contDiff_const.sub (contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 4))

theorem hasDerivAt_depthAt (s : ℝ) : HasDerivAt depthAt (8 * (1 - s) ^ 3) s := by
  have h := ((((hasDerivAt_id s).const_sub 1).pow 4).const_mul 2).const_sub 1
  refine h.congr_deriv ?_
  simp only [id]
  ring

theorem depthAt_lt {s s' : ℝ} (h : s < s') (h' : s' ≤ 1) : depthAt s < depthAt s' := by
  have : (1 - s') ^ 4 < (1 - s) ^ 4 := pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
  simp only [depthAt]
  linarith

theorem depthInv_lt {τ τ' : ℝ} (h : τ < τ') (h' : τ' ≤ 1) : depthInv τ < depthInv τ' := by
  have : √√((1 - τ') / 2) < √√((1 - τ) / 2) :=
    Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) (Real.sqrt_lt_sqrt (by linarith) (by linarith))
  simp only [depthInv]
  linarith

theorem abs_depthAt_lt {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : |depthAt s| < 1 := by
  have h0 := depthAt_lt hs.1 hs.2.le
  have h1 := depthAt_lt hs.2 le_rfl
  simp only [depthAt] at h0 h1 ⊢
  norm_num at h0 h1
  rw [abs_lt]
  constructor <;> linarith

/-- The parameter at the bottom base (`top = false`) or the top base of the coupon. -/
def couponBase (top : Bool) : ℝ :=
  depthInv (outward top / 4)

theorem couponBase_bounds :
    0 < couponBase false ∧ couponBase false < couponBase true ∧ couponBase true < 1 / 3 := by
  refine ⟨?_, depthInv_lt (by norm_num [outward]) (by norm_num [outward]), ?_⟩
  · have h := depthInv_lt (τ := -1) (τ' := outward false / 4) (by norm_num [outward])
      (by norm_num [outward])
    have h0 : depthInv (-1) = 0 := by norm_num [depthInv]
    rwa [h0] at h
  · have h : (2 / 3 : ℝ) < √√((1 - outward true / 4) / 2) := by
      refine Real.lt_sqrt_of_sq_lt (Real.lt_sqrt_of_sq_lt ?_)
      norm_num [outward]
    rw [couponBase, depthInv]
    linarith

theorem depthAt_couponBase (top : Bool) : depthAt (couponBase top) = outward top / 4 :=
  depthAt_depthInv (by cases top <;> norm_num [outward])

variable (n : ℕ) (i : Fin n)

/-- The column over the `i`-th point, as an image of the cube. -/
def tubeMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((tubeCentre n i).1 + tubeWidth n * (p.1 - 1 / 2),
    (tubeCentre n i).2 + tubeWidth n * (p.2.1 - 1 / 2), p.2.2)

/-- The cube read back from the column. -/
def tubeInv (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + (p.1 - (tubeCentre n i).1) / tubeWidth n,
    1 / 2 + (p.2.1 - (tubeCentre n i).2) / tubeWidth n, p.2.2)

theorem tubeInv_tubeMap (p : ℝ × ℝ × ℝ) : tubeInv n i (tubeMap n i p) = p := by
  have := (CGP.tubeWidth_pos n).ne'
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only [tubeInv, tubeMap] <;> field_simp <;> ring

theorem tubeMap_tubeInv (p : ℝ × ℝ × ℝ) : tubeMap n i (tubeInv n i p) = p := by
  have := (CGP.tubeWidth_pos n).ne'
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only [tubeInv, tubeMap] <;> field_simp <;> ring

theorem contDiff_tubeMap : ContDiff ℝ ∞ (tubeMap n i) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_fst.sub contDiff_const))).prodMk
    ((contDiff_const.add (contDiff_const.mul (contDiff_snd.fst.sub contDiff_const))).prodMk
      contDiff_snd.snd)

theorem contDiff_tubeInv : ContDiff ℝ ∞ (tubeInv n i) :=
  (contDiff_const.add ((contDiff_fst.sub contDiff_const).div_const _)).prodMk
    ((contDiff_const.add ((contDiff_snd.fst.sub contDiff_const).div_const _)).prodMk
      contDiff_snd.snd)

theorem hasFDerivAt_tubeInv (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (tubeInv n i) (frameMap ((tubeWidth n)⁻¹, 0, 0) (0, (tubeWidth n)⁻¹, 0) (0, 0, 1))
      p := by
  have e : tubeInv n i = fun q => frameMap ((tubeWidth n)⁻¹, 0, 0) (0, (tubeWidth n)⁻¹, 0)
      (0, 0, 1) q + tubeInv n i 0 := by
    funext q
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [frameMap_apply, tubeInv] <;> ring
  rw [e]
  exact (ContinuousLinearMap.hasFDerivAt _).add_const _

/-- The point at the parameter `q.1` of the arch of the column and the coordinates `q.2` across
it. -/
def archPoint (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  tubeMap n i (arcPoint false q)

/-- A normal along the arch in its column. -/
def archNormal (s : ℝ) : ℝ × ℝ × ℝ :=
  (0, tubeWidth n * (deriv (centreArc false) s).2.2, -(deriv (centreArc false) s).2.1)

theorem contDiff_archPoint : ContDiff ℝ ∞ (archPoint n i) :=
  (contDiff_tubeMap n i).comp (DGGPR.Spanning.contDiff_arcPoint false)

theorem contDiff_archNormal : ContDiff ℝ ∞ (archNormal n) := by
  have hd : ContDiff ℝ ∞ (deriv (centreArc false)) :=
    (contDiff_infty_iff_deriv.1 (contDiff_arc false 0 _)).2
  exact contDiff_const.prodMk ((contDiff_const.mul hd.snd.snd).prodMk hd.snd.fst.neg)

theorem archPoint_snd_coord (s a b : ℝ) :
    archPoint n i (s, a, b) = archPoint n i (s, a, 0) + b • archNormal n s := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [archPoint, tubeMap, arcPoint, archNormal] <;> ring

/-- Near its ends the arch is straight. -/
theorem archPoint_arcEnd (e : Bool) {w : ℝ} (hw : w < 1 / 3) (a y : ℝ) :
    archPoint n i (arcEnd false e w a y) = ((tubeCentre n i).1 + tubeWidth n * a,
      (tubeCentre n i).2 + tubeWidth n * (endHeight e + y - 1 / 2), w) := by
  rw [archPoint, DGGPR.Spanning.arcPoint_arcEnd false e hw, tubeMap]
  simp [level, outward]

/-- Up to the parameter `1 / 3` the arch rises straight. -/
theorem archPoint_of_lt {s : ℝ} (hs : s < 1 / 3) (a b : ℝ) :
    archPoint n i (s, a, b) = ((tubeCentre n i).1 + tubeWidth n * a,
      (tubeCentre n i).2 + tubeWidth n * (b - 1 / 4), s) := by
  have h := archPoint_arcEnd n i false hs a b
  simp [arcEnd, endHeight, outward] at h
  rw [h]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  ring

theorem archPoint_injOn {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : archPoint n i (s, 0, 0) = archPoint n i (s', 0, 0)) : s = s' := by
  have h' := congrArg (tubeInv n i) h
  simp only [archPoint, tubeInv_tubeMap, DGGPR.Spanning.arcPoint_line] at h'
  exact arc_injOn false 0 _ hs hs' (add_right_cancel h')

/-- The arch has independent velocity and normal. -/
theorem linearIndependent_arch (s : ℝ) {k c : ℝ} (hk : k ≠ 0) (hc : c ≠ 0) :
    LinearIndependent ℝ
      ![k • deriv (fun t => archPoint n i (t, 0, 0)) s, c • archNormal n s] := by
  set V := deriv (centreArc false) s with hV
  have hd : HasDerivAt (fun t => archPoint n i (t, 0, 0))
      (0, tubeWidth n * V.2.1, V.2.2) s := by
    have h :=
      ((contDiff_arc false 0 ((1 / 2, 1 / 2) : ℝ × ℝ)).differentiable (by simp) s).hasDerivAt
    have e : (fun t => archPoint n i (t, 0, 0)) = fun t => tubeMap n i (centreArc false t) := by
      funext t
      exact congrArg (tubeMap n i) ((DGGPR.Spanning.arcPoint_line false t 0).trans (add_zero _))
    rw [e]
    have h1 : V.1 = 0 := by
      rw [hV, (hasDerivAt_arc false 0 _ s).deriv]
      simp
    have hy : HasDerivAt (fun t => (centreArc false t).2.1) V.2.1 s :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s h
    have hz : HasDerivAt (fun t => (centreArc false t).2.2) V.2.2 s :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s h
    refine HasDerivAt.prodMk ?_ ((((hy.sub_const (1 / 2)).const_mul _).const_add _).prodMk hz)
    simp only [DGGPR.Spanning.centreArc_fst, sub_self, mul_zero, add_zero]
    exact hasDerivAt_const _ _
  rw [hd.deriv, LinearIndependent.pair_iff]
  intro a b h
  have hne : V ≠ 0 :=
    (linearIndependent_deriv_arc_arcFraming false 0 (1 / 2, 1 / 2) (v := (1, 0))
      (by simp) s).ne_zero 0
  have h1 : V.1 = 0 := by
    rw [hV, (hasDerivAt_arc false 0 _ s).deriv]
    simp
  have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  simp only [archNormal, ← hV, Prod.smul_mk, Prod.snd_add, Prod.fst_add, smul_eq_mul,
    Prod.snd_zero, Prod.fst_zero] at h2 h3
  have hw := CGP.tubeWidth_pos n
  have h2' : a * k * V.2.1 + b * c * V.2.2 = 0 :=
    (mul_eq_zero.1 (show tubeWidth n * (a * k * V.2.1 + b * c * V.2.2) = 0 by
      linear_combination h2)).resolve_left hw.ne'
  have h3' : a * k * V.2.2 - b * c * V.2.1 = 0 := by linear_combination h3
  have hpos : 0 < V.2.1 ^ 2 + V.2.2 ^ 2 := by
    rcases eq_or_ne V.2.1 0 with hy | hy
    · rcases eq_or_ne V.2.2 0 with hz | hz
      · exact absurd (Prod.ext h1 (Prod.ext hy hz)) hne
      · positivity
    · positivity
  have ha : a * k * (V.2.1 ^ 2 + V.2.2 ^ 2) = 0 := by linear_combination V.2.1 * h2' + V.2.2 * h3'
  have hb : b * c * (V.2.1 ^ 2 + V.2.2 ^ 2) = 0 := by linear_combination V.2.2 * h2' - V.2.1 * h3'
  simp [hpos.ne', hk, hc] at ha hb
  exact ⟨ha, hb⟩

/-- **Coordinates about the arch inside its column.** -/
theorem exists_archCoord :
    ∃ (U : Set (ℝ × ℝ × ℝ)) (κ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (ρ : ℝ),
      IsOpen (archPoint n i '' U) ∧ 0 < ρ ∧ ρ < 1 / 3 ∧
      (∀ q ∈ U, q.1 ∈ Ioo (0 : ℝ) 1 ∧ ‖throughPlane q‖ < 1 ∧
        ((archPoint n i q).1, (archPoint n i q).2.1) ∈ tube n i ∧
        (archPoint n i q).2.2 ∈ Ioo (0 : ℝ) 1 ∧ κ (archPoint n i q) = q) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, (s, 0, 0) ∈ U) ∧
      (∀ s ∈ Icc (couponBase false) (couponBase true), ∀ a, |a| < ρ → (s, a, 0) ∈ U) ∧
      (∀ e w a y, 0 < w → w < ρ → |a| < ρ → |y| < ρ → arcEnd false e w a y ∈ U) ∧
      ContDiffOn ℝ ∞ κ (archPoint n i '' U) ∧
      (∀ y ∈ archPoint n i '' U,
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) κ y) ∧
      IsOpen U := by
  obtain ⟨U₁, κ₁, hU₁, haxis, hopen, hκs, hκ, hκo⟩ := DGGPR.Spanning.exists_arcCoord false
  set U₂ := U₁ ∩ {q | ‖throughPlane q‖ < 1} ∩
    {q | ((archPoint n i q).1, (archPoint n i q).2.1) ∈ tube n i ∧ (archPoint n i q).2.2 < 1}
  have hc := (contDiff_archPoint n i).continuous
  have hU₂ : IsOpen U₂ :=
    (hU₁.inter (isOpen_lt continuous_throughPlane.norm continuous_const)).inter
    (((CGP.isOpen_tube n i).preimage (hc.fst.prodMk hc.snd.fst)).inter
      (isOpen_lt hc.snd.snd continuous_const))
  have hw := CGP.tubeWidth_pos n
  have hax : ∀ s ∈ Icc (0 : ℝ) 1, (s, 0, 0) ∈ U₂ := by
    intro s hs
    refine ⟨⟨haxis s hs, by simp [throughPlane, Prod.mk_zero_zero]⟩, ?_, ?_⟩
    · simp only [archPoint, DGGPR.Spanning.arcPoint_line, tubeMap]
      refine CGP.add_mem_tube i ?_ ?_
      · simp [DGGPR.Spanning.centreArc_fst, hw]
      · have h0 := smoothStep_nonneg (1 / 3) (2 / 3) s
        have h1 := smoothStep_le_one (1 / 3) (2 / 3) s
        simp only [Prod.snd_add, Prod.fst_add, add_zero, centreArc, arc]
        rw [abs_mul, abs_of_pos hw]
        have : |(1 / 2 : ℝ) / 2 + smoothStep (1 / 3) (2 / 3) s / 2 - 1 / 2| < 1 := by
          rw [abs_lt]
          constructor <;> linarith
        exact mul_lt_of_lt_one_right hw this
    · simp only [archPoint, DGGPR.Spanning.arcPoint_line, tubeMap, Prod.snd_add, add_zero,
        centreArc, arc]
      have := arcHeight_le_half s
      simp [level, outward]
      linarith
  set U := U₂ ∩ {q | q.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < (archPoint n i q).2.2}
  have hU : IsOpen U := hU₂.inter ((isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_lt continuous_const hc.snd.snd))
  have hmem : ∀ s ∈ Ioo (0 : ℝ) 1, (s, 0, 0) ∈ U := fun s hs => by
    refine ⟨hax s (Ioo_subset_Icc_self hs), hs, ?_⟩
    simp only [archPoint, DGGPR.Spanning.arcPoint_line, tubeMap, Prod.snd_add, add_zero, centreArc,
      arc]
    simpa [level, outward] using arcHeight_pos hs
  obtain ⟨ρ₁, hρ₁, hsub⟩ := (isCompact_Icc.image (f := fun s : ℝ => ((s, 0, 0) : ℝ × ℝ × ℝ))
    (by fun_prop)).exists_thickening_subset_open hU (by
      rintro _ ⟨s, hs, rfl⟩
      exact hmem s ⟨couponBase_bounds.1.trans_le hs.1,
        lt_of_le_of_lt hs.2 (couponBase_bounds.2.2.trans (by norm_num))⟩)
  obtain ⟨ρ₀, hρ₀, hball₀⟩ := Metric.isOpen_iff.1 hU₂ _ (hax 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨ρ₂, hρ₂, hball₂⟩ := Metric.isOpen_iff.1 hU₂ _ (hax 1 ⟨zero_le_one, le_rfl⟩)
  have hsubU : U ⊆ U₁ := fun q hq => hq.1.1.1
  refine ⟨U, κ₁ ∘ tubeInv n i, min (min ρ₁ (1 / 4)) (min ρ₀ ρ₂), ?_,
    lt_min (lt_min hρ₁ (by norm_num)) (lt_min hρ₀ hρ₂),
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num)), fun q hq => ?_, hmem,
    fun s hs a ha => ?_, fun e w a y hw0 hw' ha hy => ?_, ?_, ?_, hU⟩
  · have e : archPoint n i '' U = tubeInv n i ⁻¹' (arcPoint false '' U) := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, hq, (tubeInv_tubeMap n i _).symm⟩
      · rintro ⟨q, hq, h⟩
        exact ⟨q, hq, by rw [archPoint, h, tubeMap_tubeInv]⟩
    rw [e]
    refine IsOpen.preimage (contDiff_tubeInv n i).continuous ?_
    have e' : arcPoint false '' U = arcPoint false '' U₁ ∩ κ₁ ⁻¹' U := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨mem_image_of_mem _ (hsubU hq), by rw [mem_preimage, hκ q (hsubU hq)]; exact hq⟩
      · rintro ⟨⟨q, hq, rfl⟩, hp⟩
        rw [mem_preimage, hκ q hq] at hp
        exact mem_image_of_mem _ hp
    rw [e']
    exact hκs.continuousOn.isOpen_inter_preimage hopen hU
  · refine ⟨hq.2.1, hq.1.1.2, hq.1.2.1, ⟨hq.2.2, hq.1.2.2⟩, ?_⟩
    rw [Function.comp_apply, archPoint, tubeInv_tubeMap, hκ q (hsubU hq)]
  · refine hsub (Metric.mem_thickening_iff.2 ⟨(s, 0, 0), mem_image_of_mem _ hs, ?_⟩)
    have h : |a| < ρ₁ := ha.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    simp [Prod.dist_eq, h]
  · have hw3 : w < 1 / 3 :=
      hw'.trans ((min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num)))
    have h0 : ∀ {r : ℝ}, |r| < min (min ρ₁ (1 / 4)) (min ρ₀ ρ₂) → |r| < ρ₀ ∧ |r| < ρ₂ := fun h =>
      ⟨h.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
        h.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    obtain ⟨hwa, hwb⟩ := h0 (r := w) (by rwa [abs_of_pos hw0])
    obtain ⟨haa, hab⟩ := h0 ha
    obtain ⟨hya, hyb⟩ := h0 hy
    refine ⟨?_, ?_, ?_⟩
    · cases e
      · refine hball₀ ?_
        simp [Metric.mem_ball, Prod.dist_eq, arcEnd, outward, hwa, haa, hya]
      · refine hball₂ ?_
        simp [Metric.mem_ball, Prod.dist_eq, arcEnd, outward, hwb, hab, hyb]
    · cases e <;> simp [arcEnd, hw0] <;> linarith
    · rw [archPoint_arcEnd n i e hw3]
      exact hw0
  · refine hκs.comp (contDiff_tubeInv n i).contDiffOn ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [archPoint, tubeInv_tubeMap]
    exact mem_image_of_mem _ (hsubU hq)
  · rintro _ ⟨q, hq, rfl⟩
    have hin : tubeInv n i (archPoint n i q) ∈ arcPoint false '' U₁ := by
      rw [archPoint, tubeInv_tubeMap]
      exact mem_image_of_mem _ (hsubU hq)
    refine Manifold.Orientation.PreservesAt.comp (hκo _ hin) ?_
      ((hκs.contDiffAt (hopen.mem_nhds hin)).differentiableAt (by simp)).mdifferentiableAt
      ((contDiff_tubeInv n i).differentiable (by simp) _).mdifferentiableAt
    refine preservesAt_space_of_det3_pos ?_
    rw [(hasFDerivAt_tubeInv n i _).fderiv]
    have hinv : 0 < (tubeWidth n)⁻¹ := inv_pos.2 hw
    simp [frameMap_apply, det3]
    positivity

end DefectTQFT.FRS

end
