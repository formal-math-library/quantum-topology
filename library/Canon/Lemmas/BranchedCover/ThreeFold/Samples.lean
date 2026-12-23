/-
Sample angles: slabs away from the balls, and the connectedness they give.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.BallMap
import Canon.Lemmas.BranchedCover.ThreeFold.Connect

/-!
# Sample angles

One angle just above each end height of a lifted link, and one below all of them, separate the
end heights.  For thin tubes the slabs over the segment at these angles miss the balls, and the
new branch set becomes connected when the segments are added: between two consecutive samples at
most one of the two branch circles is cut, and each new arc reaches a branch circle.

## Main results

* `BranchedCover.LiftedLink.Tubes.exists_samples`: the samples and their properties.
-/

open Metric Set Function Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace BranchedCover

/-- The value of the coordinate `z` on the branch circle of a side. -/
def sideValue (σ : Bool) : ℂ := if σ then 2 else -2

/-- The branch circles by sides. -/
theorem mem_cubicBranch_iff {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    y ∈ cubicBranch ↔ ∃ (σ : Bool) (φ : ℝ), y = axisPoint (sideValue σ, φ) := by
  constructor
  · rintro (⟨φ, rfl⟩ | ⟨φ, rfl⟩)
    exacts [⟨true, φ, rfl⟩, ⟨false, φ, rfl⟩]
  · rintro ⟨_ | _, φ, rfl⟩
    exacts [.inr ⟨φ, rfl⟩, .inl ⟨φ, rfl⟩]

/-- The end of a segment on a branch circle. -/
theorem axisPoint_sideValue_mem_sliceSegment (σ : Bool) (θ : ℝ) :
    axisPoint (sideValue σ, θ) ∈ sliceSegment θ := by
  refine ⟨(sideValue σ, θ), ⟨?_, rfl⟩, rfl⟩
  cases σ
  · exact ⟨-2, by norm_num, by simp [sideValue]⟩
  · exact ⟨2, by norm_num, by simp [sideValue]⟩

/-- Angles in `(-π, π)` of one point agree. -/
theorem eq_of_axisPoint_eq {q q' : ℂ × ℝ} (h : axisPoint q = axisPoint q')
    (hq : |q.2 - q'.2| < 2 * Real.pi) : q = q' := by
  obtain ⟨h1, k, hk⟩ := axisPoint_eq_iff.1 h
  rw [hk, show q.2 - (q.2 + k * (2 * Real.pi)) = -(k * (2 * Real.pi)) by ring, abs_neg] at hq
  rw [abs_mul, abs_of_pos Real.two_pi_pos] at hq
  have hk1 : |(k : ℝ)| < 1 := lt_of_mul_lt_mul_right (by simpa using hq) Real.two_pi_pos.le
  rw [← Int.cast_abs] at hk1
  have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk1)
  subst this
  exact Prod.ext h1 (by simpa using hk.symm)

/-- Slabs at angles far enough apart are disjoint. -/
theorem disjoint_image_segmentSlab {θ θ' δ : ℝ} (hθ : |θ| < Real.pi / 2) (hθ' : |θ'| < Real.pi / 2)
    (hδ : δ < Real.pi / 2) (h : 2 * δ < |θ - θ'|) :
    Disjoint (axisPoint '' segmentSlab θ δ) (axisPoint '' segmentSlab θ' δ) := by
  rw [disjoint_left]
  rintro _ ⟨⟨w, φ⟩, ⟨-, hφ⟩, rfl⟩ ⟨⟨w', φ'⟩, ⟨-, hφ'⟩, he⟩
  obtain ⟨h1, h2⟩ : θ - δ < φ ∧ φ < θ + δ := hφ
  obtain ⟨h1', h2'⟩ : θ' - δ < φ' ∧ φ' < θ' + δ := hφ'
  have e := congrArg Prod.snd (eq_of_axisPoint_eq he (by
    rw [abs_lt] at hθ hθ' ⊢
    constructor <;> linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]))
  simp only at e
  rcases lt_abs.1 h with h | h <;> linarith

namespace LiftedLink

variable {L : LiftedLink}

/-- The height of an end. -/
def endHeight (L : LiftedLink) (e : Fin L.numComponents × Bool) : ℝ :=
  (L.curve e.1 (if e.2 then 0 else 1 / 2)).2

namespace Tubes

variable (T : L.Tubes) (ρ : ℝ) (n : Fin L.numComponents → ℤ)

/-- The height, in the tube, of the point `a` of the real diameter at an end. -/
def cutHeight (e : Fin L.numComponents × Bool) (a : ℝ) : ℝ :=
  (T.map e.1 (squeezeShear ρ (n e.1) ((if e.2 then 0 else 1 / 2 : ℝ), (a : ℂ)))).2

/-- The heights at which a ball cuts a branch circle form an interval through the end height. -/
theorem ordConnected_range_cutHeight (e : Fin L.numComponents × Bool) :
    (range (T.cutHeight ρ n e)).OrdConnected := by
  refine IsPreconnected.ordConnected (isPreconnected_range ?_)
  refine continuous_snd.comp ((T.contDiff_map e.1).continuous.comp ?_)
  exact continuous_const.prodMk (Continuous.mul (Continuous.mul (Complex.continuous_ofReal.comp
    (continuous_const.div (by fun_prop) fun a => by positivity)) (by fun_prop)) (by fun_prop))

/-- The end height is a cut height. -/
theorem endHeight_mem_range (e : Fin L.numComponents × Bool) :
    L.endHeight e ∈ range (T.cutHeight ρ n e) :=
  ⟨0, by simp [cutHeight, squeezeShear, endHeight]⟩

/-- At the fixed parameters real discs go to real discs. -/
theorem squeezeShear_end (m : ℤ) (b : Bool) (a : ℝ) :
    (squeezeShear ρ m ((if b then 0 else 1 / 2 : ℝ), (a : ℂ))).2.im = 0 := by
  have hs : Real.sin (2 * Real.pi * m * (if b then 0 else 1 / 2)) = 0 := by
    cases b
    · rw [if_neg Bool.false_ne_true, show 2 * Real.pi * m * (1 / 2) = (m : ℝ) * Real.pi by ring]
      exact Real.sin_int_mul_pi m
    · simp
  simp only [squeezeShear]
  rw [Complex.mul_im, Complex.exp_ofReal_mul_I_im, hs]
  simp

variable {T ρ n}

/-- The real diameter at an end covers the arc of the branch circle at the cut heights. -/
theorem cubicCover_cosPoint_cutHeight (e : Fin L.numComponents × Bool) (a : ℝ) :
    cubicCover (cosPoint (T.map e.1
        (squeezeShear ρ (n e.1) ((if e.2 then 0 else 1 / 2 : ℝ), (a : ℂ))))) =
      axisPoint (sideValue (L.side e.1), T.cutHeight ρ n e a) := by
  set p := squeezeShear ρ (n e.1) ((if e.2 then 0 else 1 / 2 : ℝ), (a : ℂ))
  have h0 : p.2.im = 0 := squeezeShear_end ρ _ _ a
  obtain ⟨l, hl⟩ : ∃ l : ℤ, 2 * p.1 = l := by
    cases h : e.2
    · exact ⟨1, by simp [p, squeezeShear, h]⟩
    · exact ⟨0, by simp [p, squeezeShear, h]⟩
  have hfix : T.map e.1 (tubeFlip p) = T.map e.1 p := by
    rw [show tubeFlip p = (p.1 + ((-l : ℤ) : ℝ), p.2) from
      Prod.ext (by simp [tubeFlip]; linarith) (Complex.conj_eq_iff_im.2 h0), T.map_add_intCast]
  rw [T.map_tubeFlip] at hfix
  have hc : (T.map e.1 p).1 = (reflectCentre (L.side e.1) : ℂ) := by
    linear_combination -(congrArg Prod.fst hfix) / 2
  rw [cubicCover_cosPoint, cosPoint]
  refine congrArg axisPoint (Prod.ext ?_ rfl)
  show 2 * Complex.cos (3 * (T.map e.1 p).1) = _
  rw [hc, show (3 : ℂ) * (reflectCentre (L.side e.1) : ℂ) =
    ((3 * reflectCentre (L.side e.1) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos]
  cases L.side e.1
  · simp [reflectCentre, sideValue, show 3 * (Real.pi / 3) = Real.pi by ring]
  · simp [reflectCentre, sideValue, show 3 * (2 * Real.pi / 3) = 2 * Real.pi by ring]

/-- The cut heights are in the box. -/
theorem IsGoodRadius.abs_cutHeight_lt (hg : T.IsGoodRadius ρ) (e : Fin L.numComponents × Bool)
    (a : ℝ) : |T.cutHeight ρ n e a| < Real.pi / 2 :=
  abs_lt.2 (hg.mem_box e.1 _ (norm_squeezeShear_lt hg.pos _ _).le).2

/-- A ball meets a branch circle at cut heights only. -/
theorem IsGoodRadius.exists_cutHeight_eq (hg : T.IsGoodRadius ρ) {i : Fin L.numComponents}
    {w : ℝ × ℂ} {σ : Bool} {φ : ℝ} (hφ : φ ∈ Icc (-Real.pi) Real.pi)
    (h : T.ballMap ρ n i w = axisPoint (sideValue σ, φ)) :
    ∃ b, L.side i = σ ∧ φ ∈ range (T.cutHeight ρ n (i, b)) := by
  have hw : w.2 = 1 ∨ w.2 = -1 :=
    (hg.ballMap_mem_cubicBranch_iff w).1 (h ▸ mem_cubicBranch_iff.2 ⟨σ, φ, rfl⟩)
  obtain ⟨b, hb⟩ : ∃ b : Bool,
      tubeFold ((if b then 0 else 1 / 2 : ℝ), (w.1 : ℂ)) = w := by
    rcases hw with hw | hw
    · exact ⟨true, Prod.ext (by simp [tubeFold]) (by simp [tubeFold, hw])⟩
    · exact ⟨false, Prod.ext (by simp [tubeFold]) (by
        simp [tubeFold, hw, show 2 * (Real.pi : ℂ) * (2 : ℂ)⁻¹ = (Real.pi : ℂ) by ring])⟩
  rw [← hb, ballMap_tubeFold, Tubes.sphereTube_eq,
    cubicCover_cosPoint_cutHeight (i, b) w.1] at h
  have hc := abs_lt.1 (hg.abs_cutHeight_lt (n := n) (i, b) w.1)
  obtain ⟨h1, h2⟩ := Prod.mk.inj (eq_of_axisPoint_eq h (by
    rw [abs_lt]; constructor <;> linarith [hc.1, hc.2, hφ.1, hφ.2, Real.pi_pos]))
  refine ⟨b, ?_, w.1, h2⟩
  revert h1
  cases L.side i <;> cases σ <;> norm_num [sideValue]

/-- A ball meets a branch circle at every cut height. -/
theorem axisPoint_cutHeight_mem_range (e : Fin L.numComponents × Bool) (a : ℝ) :
    axisPoint (sideValue (L.side e.1), T.cutHeight ρ n e a) ∈ range (T.ballMap ρ n e.1) :=
  ⟨tubeFold ((if e.2 then 0 else 1 / 2 : ℝ), (a : ℂ)), by
    rw [ballMap_tubeFold, Tubes.sphereTube_eq, cubicCover_cosPoint_cutHeight e a]⟩

/-- The first end of each new arc. -/
theorem IsGoodRadius.exists_mem_closure_crossArc (hg : T.IsGoodRadius ρ)
    (i : Fin L.numComponents) (b : Bool) :
    ∃ y ∈ cubicBranch \ ⋃ j, range (T.ballMap ρ n j),
      y ∈ closure (T.ballMap ρ n i '' range (crossArc b)) := by
  set ε : ℝ := if b then 1 else -1 with hε
  have hεa : |ε| = 1 := by rw [hε]; cases b <;> simp
  set p : ℝ × ℂ := (0, ((ρ * ε : ℝ) : ℂ))
  have hp : ‖p.2‖ = ρ := by simp [p, hεa, abs_of_pos hg.pos]
  refine ⟨cubicCover (cosPoint (T.map i p)),
    ⟨(hg.mem_branch_iff i p hp.le).2 ⟨by simp [p], 0, by simp [p]⟩, ?_⟩, ?_⟩
  · rintro hmem
    obtain ⟨j, w, hw⟩ := mem_iUnion.1 hmem
    obtain ⟨q, rfl⟩ := tubeFold_surjective w
    rw [ballMap_tubeFold, Tubes.sphereTube_eq] at hw
    have hq := norm_squeezeShear_lt hg.pos (n j) q
    obtain ⟨-, ⟨hz, -⟩ | ⟨hz, -⟩⟩ := hg.eq_imp j i _ p hq.le hp.le hw <;>
      · have := congrArg (‖·‖) hz
        simp only [hp, Complex.norm_conj] at this
        linarith
  · have hc : Tendsto (fun d : ℝ => ρ * d / Real.sqrt (1 + d ^ 2)) atTop (𝓝 ρ) := by
      have h1 : Tendsto (fun d : ℝ => ρ / Real.sqrt (d⁻¹ ^ 2 + 1)) atTop (𝓝 ρ) := by
        have h := (((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).add_const 1).sqrt
        simpa [Pi.div_def] using (tendsto_const_nhds (x := ρ)).div h (by simp)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with d hd
      rw [show 1 + d ^ 2 = d ^ 2 * (d⁻¹ ^ 2 + 1) by field_simp,
        Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le, mul_comm ρ d,
        mul_div_mul_left _ _ hd.ne']
    have hG : Continuous fun s : ℝ => cubicCover (cosPoint (T.map i (0, ((s * ε : ℝ) : ℂ)))) :=
      continuous_cubicCover.comp (continuous_cosPoint.comp ((T.contDiff_map i).continuous.comp
        (continuous_const.prodMk (Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const)))))
    refine mem_closure_of_tendsto ((hG.tendsto ρ).comp hc) ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    set l := 1 / 2 - Real.sqrt ((d - 1 / 2) / 2) with hl
    have hs : 1 / 2 ≤ Real.sqrt ((d - 1 / 2) / 2) := Real.le_sqrt_of_sq_le (by linarith)
    have hdepth : arcDepth l = d := by
      rw [arcDepth, hl, show 1 / 2 - Real.sqrt ((d - 1 / 2) / 2) - 1 / 2 =
        -Real.sqrt ((d - 1 / 2) / 2) by ring, neg_sq, Real.sq_sqrt (by linarith)]
      ring
    have hturn : arcTurn l = 0 := by
      simp [arcTurn, Real.smoothTransition.zero_of_nonpos (show l ≤ 0 by rw [hl]; linarith)]
    refine ⟨_, ⟨l, rfl⟩, ?_⟩
    rw [crossArc, hdepth, hturn, show (if b then d else -d) = d * ε by rw [hε]; cases b <;> simp,
      ballMap_tubeFold, Tubes.sphereTube_eq]
    refine congrArg (fun z => cubicCover (cosPoint (T.map i z))) (Prod.ext rfl ?_)
    simp only [squeezeShear, Complex.norm_real, Real.norm_eq_abs, abs_mul, hεa, mul_one, sq_abs,
      mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    push_cast
    ring

/-- The segments join the branch set with the new arcs to a connected set. -/
theorem IsGoodRadius.isPreconnected_union_samples (hg : T.IsGoodRadius ρ) {S : Finset ℝ}
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ S) (hbelow : ∀ e, θ₀ < L.endHeight e)
    (habove : ∀ e, ∃ θ ∈ S, L.endHeight e < θ)
    (hsep : ∀ e e', L.endHeight e < L.endHeight e' →
      ∃ θ ∈ S, L.endHeight e < θ ∧ θ < L.endHeight e')
    (hS : ∀ θ ∈ S, |θ| < Real.pi)
    (hmiss : ∀ θ ∈ S, ∀ i, Disjoint (sliceSegment θ) (range (T.ballMap ρ n i))) :
    IsPreconnected (T.newBranch ρ n ∪ ⋃ θ ∈ S, sliceSegment θ) := by
  classical
  set base := (cubicBranch \ ⋃ i, range (T.ballMap ρ n i)) ∪ ⋃ θ ∈ S, sliceSegment θ
  set F := T.newBranch ρ n ∪ ⋃ θ ∈ S, sliceSegment θ
  have hbF : base ⊆ F := union_subset_union_left _ subset_union_left
  set x₀ := axisPoint (sideValue true, θ₀)
  have hseg : ∀ θ ∈ S, sliceSegment θ ⊆ base := fun θ hθ y hy =>
    .inr (mem_iUnion₂.2 ⟨θ, hθ, hy⟩)
  set C := connectedComponentIn F x₀
  have hx₀ : x₀ ∈ C := mem_connectedComponentIn
    (hbF (hseg θ₀ hθ₀ (axisPoint_sideValue_mem_sliceSegment true θ₀)))
  have hjoin : ∀ {t : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}, IsPreconnected t → t ⊆ F →
      ∀ {a}, a ∈ t → a ∈ C → t ⊆ C := fun ht htF a hat haC => by
    have h := ht.subset_connectedComponentIn hat htF
    rwa [← connectedComponentIn_eq haC] at h
  -- a cut interval is strictly between the samples
  have hcut : ∀ e, ∀ θ ∈ S, θ ∉ range (T.cutHeight ρ n e) := by
    rintro e θ hθ ⟨a, rfl⟩
    exact disjoint_left.1 (hmiss _ hθ e.1) (axisPoint_sideValue_mem_sliceSegment _ _)
      (axisPoint_cutHeight_mem_range e a)
  have hbetween : ∀ e, ∀ θ ∈ S, ∀ x ∈ range (T.cutHeight ρ n e),
      (θ < x → θ < L.endHeight e) ∧ (x < θ → L.endHeight e < θ) := by
    intro e θ hθ x hx
    have hh := T.endHeight_mem_range ρ n e
    have ho := T.ordConnected_range_cutHeight ρ n e
    exact ⟨fun hlt => not_le.1 fun hc => hcut e θ hθ (ho.out hh hx ⟨hc, hlt.le⟩),
      fun hlt => not_le.1 fun hc => hcut e θ hθ (ho.out hx hh ⟨hlt.le, hc⟩)⟩
  -- the uncut arcs
  have harc : ∀ (σ : Bool) (a b : ℝ), a ∈ Icc (-Real.pi) Real.pi → b ∈ Icc (-Real.pi) Real.pi →
      a ≤ b → (∀ e, L.side e.1 = σ → ∀ φ ∈ Icc a b, φ ∉ range (T.cutHeight ρ n e)) →
      (axisPoint (sideValue σ, a) ∈ C ↔ axisPoint (sideValue σ, b) ∈ C) := by
    intro σ a b ha hb hab hun
    set t := axisPoint '' ({sideValue σ} ×ˢ Icc a b)
    have ht : IsPreconnected t :=
      (isPreconnected_singleton.prod isPreconnected_Icc).image _ continuous_axisPoint.continuousOn
    have htF : t ⊆ F := by
      rintro _ ⟨⟨z, φ⟩, ⟨hz, hφ⟩, rfl⟩
      obtain rfl : z = sideValue σ := hz
      refine hbF (.inl ⟨mem_cubicBranch_iff.2 ⟨σ, φ, rfl⟩, fun h => ?_⟩)
      obtain ⟨i, w, hw⟩ := mem_iUnion.1 h
      obtain ⟨c, hc, hmem⟩ :=
        hg.exists_cutHeight_eq ⟨ha.1.trans hφ.1, hφ.2.trans hb.2⟩ hw
      exact hun (i, c) hc φ hφ hmem
    have hat : axisPoint (sideValue σ, a) ∈ t :=
      mem_image_of_mem _ ⟨rfl, left_mem_Icc.2 hab⟩
    have hbt : axisPoint (sideValue σ, b) ∈ t :=
      mem_image_of_mem _ ⟨rfl, right_mem_Icc.2 hab⟩
    exact ⟨fun h => hjoin ht htF hat h hbt, fun h => hjoin ht htF hbt h hat⟩
  have hIcc : ∀ θ ∈ S, θ ∈ Icc (-Real.pi) Real.pi := fun θ hθ =>
    ⟨(abs_lt.1 (hS θ hθ)).1.le, (abs_lt.1 (hS θ hθ)).2.le⟩
  have hends : ∀ θ ∈ S, ∀ σ, axisPoint (sideValue σ, θ) ∈ C → sliceSegment θ ⊆ C :=
    fun θ hθ σ h => hjoin (isPreconnected_sliceSegment θ) ((hseg θ hθ).trans hbF)
      (axisPoint_sideValue_mem_sliceSegment σ θ) h
  -- all segments are in the component
  have hall : ∀ θ ∈ S, sliceSegment θ ⊆ C := by
    by_contra hne
    push Not at hne
    obtain ⟨θ₁, hθ₁, hθ₁n⟩ := hne
    obtain ⟨θ, hθmem, hmin⟩ := (S.filter fun θ => ¬sliceSegment θ ⊆ C).exists_min_image id
      ⟨θ₁, Finset.mem_filter.2 ⟨hθ₁, hθ₁n⟩⟩
    obtain ⟨hθ, hθn⟩ := Finset.mem_filter.1 hθmem
    have h0 : sliceSegment θ₀ ⊆ C := hends θ₀ hθ₀ true hx₀
    have hlow : ∀ θ' ∈ S, θ' < θ → sliceSegment θ' ⊆ C := fun θ' h' hlt => by
      by_contra hc
      exact (not_le.2 hlt) (hmin θ' (Finset.mem_filter.2 ⟨h', hc⟩))
    by_cases hlt : θ₀ < θ
    swap
    · -- a sample below `θ₀`: no end is between
      rcases eq_or_lt_of_le (not_lt.1 hlt) with heq | hlt'
      · exact hθn (heq ▸ h0)
      refine hθn (hends θ hθ true ((harc true θ θ₀ (hIcc θ hθ) (hIcc θ₀ hθ₀) hlt'.le ?_).2
        (h0 (axisPoint_sideValue_mem_sliceSegment true θ₀))))
      intro e _ φ hφ hmem
      rcases eq_or_lt_of_le hφ.2 with h | h
      · exact hcut e θ₀ hθ₀ (h ▸ hmem)
      · have := ((hbetween e θ₀ hθ₀ φ hmem).2 h).trans_le le_rfl
        linarith [hbelow e]
    obtain ⟨θ', hθ'mem, hmax⟩ := (S.filter (· < θ)).exists_max_image id
      ⟨θ₀, Finset.mem_filter.2 ⟨hθ₀, hlt⟩⟩
    obtain ⟨hθ', hθ'lt⟩ := Finset.mem_filter.1 hθ'mem
    have hgap : ∀ e, (range (T.cutHeight ρ n e) ∩ Icc θ' θ).Nonempty →
        θ' < L.endHeight e ∧ L.endHeight e < θ := by
      rintro e ⟨x, hx, hx1, hx2⟩
      exact ⟨(hbetween e θ' hθ' x hx).1 (lt_of_le_of_ne hx1 fun h => hcut e θ' hθ' (h ▸ hx)),
        (hbetween e θ hθ x hx).2 (lt_of_le_of_ne hx2 fun h => hcut e θ hθ (h ▸ hx))⟩
    have huniq : ∀ e e', (range (T.cutHeight ρ n e) ∩ Icc θ' θ).Nonempty →
        (range (T.cutHeight ρ n e') ∩ Icc θ' θ).Nonempty → e = e' := by
      intro e e' he he'
      obtain ⟨h1, h2⟩ := hgap e he
      obtain ⟨h1', h2'⟩ := hgap e' he'
      rcases lt_trichotomy (L.endHeight e) (L.endHeight e') with h | h | h
      · obtain ⟨ψ, hψ, ha, hb⟩ := hsep e e' h
        have := hmax ψ (Finset.mem_filter.2 ⟨hψ, hb.trans h2'⟩)
        simp only [id] at this
        linarith
      · exact L.ends_injective h
      · obtain ⟨ψ, hψ, ha, hb⟩ := hsep e' e h
        have := hmax ψ (Finset.mem_filter.2 ⟨hψ, hb.trans h2⟩)
        simp only [id] at this
        linarith
    obtain ⟨σ, hσ⟩ : ∃ σ, ∀ e, L.side e.1 = σ → ∀ φ ∈ Icc θ' θ,
        φ ∉ range (T.cutHeight ρ n e) := by
      by_cases h : ∃ e, (range (T.cutHeight ρ n e) ∩ Icc θ' θ).Nonempty
      · obtain ⟨e, he⟩ := h
        refine ⟨!L.side e.1, fun e' he' φ hφ hmem => ?_⟩
        obtain rfl := huniq e e' he ⟨φ, hmem, hφ⟩
        cases hs : L.side e.1 <;> simp [hs] at he'
      · exact ⟨true, fun e _ φ hφ hmem => h ⟨e, φ, hmem, hφ⟩⟩
    exact hθn (hends θ hθ σ ((harc σ θ' θ (hIcc θ' hθ') (hIcc θ hθ) hθ'lt.le hσ).1
      (hlow θ' hθ' hθ'lt (axisPoint_sideValue_mem_sliceSegment σ θ'))))
  -- the uncut part of the circles
  have hbase : base ⊆ C := by
    rintro y (⟨hy, hyn⟩ | hy)
    swap
    · obtain ⟨θ, hθ, hy⟩ := mem_iUnion₂.1 hy
      exact hall θ hθ hy
    obtain ⟨σ, φ₁, rfl⟩ := mem_cubicBranch_iff.1 hy
    obtain ⟨φ, hφ, heq⟩ : ∃ φ ∈ Icc (-Real.pi) Real.pi,
        axisPoint (sideValue σ, φ₁) = axisPoint (sideValue σ, φ) := by
      refine ⟨toIcoMod Real.two_pi_pos (-Real.pi) φ₁, ⟨(toIcoMod_mem_Ico Real.two_pi_pos _ φ₁).1,
        by linarith [(toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) φ₁).2]⟩, ?_⟩
      refine axisPoint_eq_iff.2 ⟨rfl, -toIcoDiv Real.two_pi_pos (-Real.pi) φ₁, ?_⟩
      have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (-Real.pi) φ₁
      rw [zsmul_eq_mul] at h
      push_cast
      linarith
    rw [heq] at hyn ⊢
    have hfree : ∀ e, L.side e.1 = σ → φ ∉ range (T.cutHeight ρ n e) := by
      rintro e hs ⟨a, rfl⟩
      exact hyn (mem_iUnion.2 ⟨e.1, hs ▸ axisPoint_cutHeight_mem_range e a⟩)
    by_cases hle : ∃ θ ∈ S, θ ≤ φ
    swap
    · push Not at hle
      refine (harc σ φ θ₀ hφ (hIcc θ₀ hθ₀) (hle θ₀ hθ₀).le ?_).2
        (hall θ₀ hθ₀ (axisPoint_sideValue_mem_sliceSegment σ θ₀))
      intro e _ x hx hmem
      have := (hbetween e θ₀ hθ₀ x hmem).2 (lt_of_le_of_ne hx.2 fun h => hcut e θ₀ hθ₀ (h ▸ hmem))
      linarith [hbelow e]
    obtain ⟨θ, hθmem, hmax⟩ := (S.filter (· ≤ φ)).exists_max_image id
      (hle.imp fun θ h => Finset.mem_filter.2 h)
    obtain ⟨hθ, hθle⟩ := Finset.mem_filter.1 hθmem
    by_cases hclear : ∀ e, L.side e.1 = σ → ∀ x ∈ Icc θ φ, x ∉ range (T.cutHeight ρ n e)
    · exact (harc σ θ φ (hIcc θ hθ) hφ hθle hclear).1
        (hall θ hθ (axisPoint_sideValue_mem_sliceSegment σ θ))
    push Not at hclear
    obtain ⟨e, hes, x, hx, hxe⟩ := hclear
    have heθ : θ < L.endHeight e := (hbetween e θ hθ x hxe).1
      (lt_of_le_of_ne hx.1 fun h => hcut e θ hθ (h ▸ hxe))
    have heφ : L.endHeight e < φ := by
      by_contra hc
      exact hfree e hes ((T.ordConnected_range_cutHeight ρ n e).out hxe
        (T.endHeight_mem_range ρ n e) ⟨hx.2, not_lt.1 hc⟩)
    have hgt : ∃ ψ ∈ S, φ ≤ ψ := by
      obtain ⟨ψ, hψ, hψe⟩ := habove e
      refine ⟨ψ, hψ, ?_⟩
      by_contra hc
      have := hmax ψ (Finset.mem_filter.2 ⟨hψ, (not_le.1 hc).le⟩)
      simp only [id] at this
      linarith
    obtain ⟨ψ, hψmem, hmin⟩ := (S.filter (φ ≤ ·)).exists_min_image id
      (hgt.imp fun ψ h => Finset.mem_filter.2 h)
    obtain ⟨hψ, hψle⟩ := Finset.mem_filter.1 hψmem
    refine (harc σ φ ψ hφ (hIcc ψ hψ) hψle ?_).2
      (hall ψ hψ (axisPoint_sideValue_mem_sliceSegment σ ψ))
    intro e' hes' x' hx' hxe'
    have h'ψ : L.endHeight e' < ψ := (hbetween e' ψ hψ x' hxe').2
      (lt_of_le_of_ne hx'.2 fun h => hcut e' ψ hψ (h ▸ hxe'))
    have hφ' : φ < L.endHeight e' := by
      by_contra hc
      exact hfree e' hes' ((T.ordConnected_range_cutHeight ρ n e').out
        (T.endHeight_mem_range ρ n e') hxe' ⟨not_lt.1 hc, hx'.1⟩)
    obtain ⟨χ, hχ, hχ1, hχ2⟩ := hsep e e' (heφ.trans hφ')
    rcases le_or_gt χ φ with h | h
    · have := hmax χ (Finset.mem_filter.2 ⟨hχ, h⟩)
      simp only [id] at this
      linarith
    · have := hmin χ (Finset.mem_filter.2 ⟨hχ, h.le⟩)
      simp only [id] at this
      linarith
  -- the new arcs
  have hF : F ⊆ C := by
    rintro y ((hy | hy) | hy)
    · exact hbase (.inl hy)
    swap
    · exact hbase (.inr hy)
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hy
    rw [image_crossHomeomorph_lines] at hw
    obtain ⟨b, hb⟩ : ∃ b, w ∈ range (crossArc b) := hw.elim (⟨true, ·⟩) (⟨false, ·⟩)
    have hAF : T.ballMap ρ n i '' range (crossArc b) ⊆ F := by
      rintro _ ⟨v, hv, rfl⟩
      refine .inl (.inr (mem_iUnion.2 ⟨i, v, ?_, rfl⟩))
      rw [image_crossHomeomorph_lines]
      cases b
      exacts [.inr hv, .inl hv]
    obtain ⟨z, hz, hzA⟩ := hg.exists_mem_closure_crossArc i b
    have hA : IsPreconnected (insert z (T.ballMap ρ n i '' range (crossArc b))) := by
      refine IsPreconnected.subset_closure ((isPreconnected_range ?_).image _
        (T.continuous_ballMap ρ n i).continuousOn) (subset_insert _ _)
        (insert_subset hzA subset_closure)
      unfold crossArc
      refine continuous_tubeFold.comp (contDiff_arcTurn.continuous.prodMk ?_)
      cases b
      · simp only [Bool.false_eq_true, if_false, Complex.ofReal_neg]
        exact (Complex.continuous_ofReal.comp contDiff_arcDepth.continuous).neg
      · simpa using! Complex.continuous_ofReal.comp contDiff_arcDepth.continuous
    exact hjoin hA (insert_subset (hbF (.inl hz)) hAF) (mem_insert _ _) (hbase (.inl hz))
      (mem_insert_of_mem _ (mem_image_of_mem _ hb))
  rw [show F = C from Subset.antisymm hF (connectedComponentIn_subset _ _)]
  exact isPreconnected_connectedComponentIn

variable (T)

/-- Sample angles for all small radii: the slabs are pairwise disjoint and miss the balls, and the
segments make the new branch set connected. -/
theorem exists_samples :
    ∃ (S : Finset ℝ) (δ : ℝ), 0 < δ ∧ δ < Real.pi ∧
      (S : Set ℝ).PairwiseDisjoint (fun θ => axisPoint '' segmentSlab θ δ) ∧
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ n : Fin L.numComponents → ℤ,
        (∀ θ ∈ S, ∀ i, Disjoint (axisPoint '' segmentSlab θ δ) (range (T.ballMap ρ n i))) ∧
          IsPreconnected (T.newBranch ρ n ∪ ⋃ θ ∈ S, sliceSegment θ) ∧
          (T.newBranch ρ n ∪ ⋃ θ ∈ S, sliceSegment θ).Nonempty := by
  classical
  have hh : ∀ e, |L.endHeight e| < Real.pi / 2 := fun e => abs_lt.2 (L.height_mem _ _)
  obtain ⟨ε, ⟨hε0, hεπ⟩, hbot, htop, hgap⟩ :
      ∃ ε, (0 < ε ∧ ε < Real.pi / 2) ∧ (∀ e, -(Real.pi / 2) + ε < L.endHeight e) ∧
        (∀ e, L.endHeight e + ε < Real.pi / 2) ∧
        ∀ e e', L.endHeight e ≠ L.endHeight e' → ε < |L.endHeight e - L.endHeight e'| := by
    have hev : ∀ {c : ℝ}, 0 < c → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < c := fun hc => by
      filter_upwards [Ioo_mem_nhdsGT hc] with ε h using h.2
    have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
    refine ((hpos.and
      (hev (half_pos Real.pi_pos))).and ((eventually_all.2 fun e => ?_).and
        ((eventually_all.2 fun e => ?_).and
          (eventually_all.2 fun e => eventually_all.2 fun e' => ?_)))).exists
    · filter_upwards [hev (show 0 < L.endHeight e + Real.pi / 2 by
        linarith [(abs_lt.1 (hh e)).1])] with ε h
      linarith
    · filter_upwards [hev (show 0 < Real.pi / 2 - L.endHeight e by
        linarith [(abs_lt.1 (hh e)).2])] with ε h
      linarith
    · by_cases h : L.endHeight e = L.endHeight e'
      · exact .of_forall fun _ hne => absurd h hne
      · filter_upwards [hev (abs_pos.2 (sub_ne_zero.2 h))] with ε h' _ using h'
  set S : Finset ℝ := insert (-(Real.pi / 2) + ε) (Finset.univ.image fun e => L.endHeight e + ε)
  have habove : ∀ e, L.endHeight e + ε ∈ S := fun e =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  have hS : ∀ θ ∈ S, |θ| < Real.pi / 2 ∧ ∀ e, L.endHeight e ≠ θ := by
    intro θ hθ
    rcases Finset.mem_insert.1 hθ with rfl | hθ
    · exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, fun e => (hbot e).ne'⟩
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.1 hθ
    refine ⟨abs_lt.2 ⟨by linarith [(abs_lt.1 (hh e')).1], htop e'⟩, fun e h => ?_⟩
    have := hgap e e' (by linarith)
    rw [show L.endHeight e - L.endHeight e' = ε by linarith, abs_of_pos hε0] at this
    linarith
  have hmiss : ∀ θ ∈ S, ∃ δ > 0, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i p, ‖p.2‖ ≤ ρ →
      cubicCover (cosPoint (T.map i p)) ∉ axisPoint '' segmentSlab θ δ := fun θ hθ =>
    T.exists_miss_segmentSlab (abs_lt.1 (hS θ hθ).1) fun i t ht h => by
      rcases ht with rfl | rfl
      · exact (hS θ hθ).2 (i, true) (by simpa [endHeight] using h)
      · exact (hS θ hθ).2 (i, false) (by simpa [endHeight] using h)
  choose! d hd hev using hmiss
  obtain ⟨δ, ⟨hδ0, hδπ⟩, hδd, hδS⟩ :
      ∃ δ, (0 < δ ∧ δ < Real.pi / 2) ∧ (∀ θ ∈ S, δ ≤ d θ) ∧
        ∀ θ ∈ S, ∀ θ' ∈ S, θ ≠ θ' → 2 * δ < |θ - θ'| := by
    have hev' : ∀ {c : ℝ}, 0 < c → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < c := fun hc => by
      filter_upwards [Ioo_mem_nhdsGT hc] with ε h using h.2
    have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
    refine ((hpos.and
      (hev' (half_pos Real.pi_pos))).and (((eventually_all_finset S).2 fun θ hθ => ?_).and
        ((eventually_all_finset S).2 fun θ hθ =>
          (eventually_all_finset S).2 fun θ' hθ' => ?_))).exists
    · filter_upwards [hev' (hd θ hθ)] with δ h using h.le
    · by_cases h : θ = θ'
      · exact .of_forall fun _ hne => absurd h hne
      · filter_upwards [hev' (half_pos (abs_pos.2 (sub_ne_zero.2 h)))] with δ h' _
        linarith
  refine ⟨S, δ, hδ0, by linarith [Real.pi_pos], fun θ hθ θ' hθ' hne =>
    disjoint_image_segmentSlab (hS θ hθ).1 (hS θ' hθ').1 hδπ (hδS θ hθ θ' hθ' hne), ?_⟩
  filter_upwards [(eventually_all_finset S).2 hev, T.eventually_isGoodRadius] with ρ hρ hg n
  have hdisj : ∀ θ ∈ S, ∀ i,
      Disjoint (axisPoint '' segmentSlab θ δ) (range (T.ballMap ρ n i)) := by
    intro θ hθ i
    rw [disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨w, hw⟩
    obtain ⟨p, rfl⟩ := tubeFold_surjective w
    rw [ballMap_tubeFold, Tubes.sphereTube_eq] at hw
    have hq' : q ∈ segmentSlab θ (d θ) := ⟨thickening_mono (hδd θ hθ) _ hq.1,
      ⟨by linarith [hq.2.1, hδd θ hθ], by linarith [hq.2.2, hδd θ hθ]⟩⟩
    refine hρ θ hθ i _ (norm_squeezeShear_lt hg.pos (n i) p).le ?_
    rw [hw]
    exact mem_image_of_mem _ hq'
  refine ⟨hdisj, ?_, ⟨axisPoint (sideValue true, -(Real.pi / 2) + ε), .inr (mem_iUnion₂.2
    ⟨_, Finset.mem_insert_self _ _, axisPoint_sideValue_mem_sliceSegment _ _⟩)⟩⟩
  refine hg.isPreconnected_union_samples (Finset.mem_insert_self _ _) hbot
    (fun e => ⟨_, habove e, by linarith⟩) (fun e e' h => ⟨_, habove e, by linarith, ?_⟩)
    (fun θ hθ => by linarith [(hS θ hθ).1, Real.pi_pos])
    fun θ hθ i => (hdisj θ hθ i).mono_left (sliceSegment_subset_slab hδ0)
  have := hgap e e' h.ne
  rw [abs_of_neg (sub_neg.2 h)] at this
  linarith

end Tubes

end LiftedLink

end BranchedCover
