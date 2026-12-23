import Canon.Lemmas.DiscEmbedding.Good.CollarPhase
import Canon.Lemmas.DiscEmbedding.Grope.PairTube.Circles
import Canon.Lemmas.DiscEmbedding.HandleModel.Cone
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.CircleTwist
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.PairedBand
import Mathlib.Topology.TietzeExtension

/-!
# The phase of the fibres over a stage of paired discs

The coordinates of a tube and those of the way back turn against those of the disc.  On the disc
outside the holes there is one phase which is theirs at the feet and along the band and is half a
turn near the rim: the windings about the two feet of a couple cancel, and what is left has a
continuous logarithm.

## Main results

* `DiscEmbedding.PairedDiscs.exists_stagePhase`: the phase.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

namespace StageEmbedding

open PairTube

/-- Coordinates about a couple of feet in which both are the origin and the segment between them
is the negative axis, folded up above the segment. -/
def footChart (ε l : ℝ) (u : ℂ) : ℂ :=
  ((max (|u.re| - l) (-(3 * ε)) + 4 * max 0 (u.im - 3 * ε) : ℝ) : ℂ) + (u.im : ℂ) * I

/-- A phase winding `j` times in opposite senses about the two feet, between them above the
segment. -/
def footTurn (j : ℤ) (ε l : ℝ) (u : ℂ) : ℂ :=
  bandPhase j (arg (footChart ε l u) / (2 * Real.pi))

theorem norm_footTurn (j : ℤ) (ε l : ℝ) (u : ℂ) : ‖footTurn j ε l u‖ = 1 := norm_bandPhase _ _

variable {ε l r θ : ℝ} {u : ℂ}

theorem continuousOn_footTurn (j : ℤ) (hl : 0 ≤ l) (hε : 0 < ε) :
    ContinuousOn (footTurn j ε l) {u | u ≠ (l : ℂ) ∧ u ≠ -(l : ℂ)} := by
  have hc : Continuous (footChart ε l) := by unfold footChart; fun_prop
  have hp : ∀ n : ℤ, ∀ t, bandPhase j (t + n) = bandPhase j t := fun n t => bandPhase_add_int j t n
  have h1 : Periodic (bandPhase j) 1 := fun t => by simpa using hp 1 t
  have hb := (contDiff_bandPhase j).continuous
  have hre := continuousOn_periodic_turns (continuous_re.comp hb) (h1.comp re)
  have him := continuousOn_periodic_turns (continuous_im.comp hb) (h1.comp im)
  have hmaps : MapsTo (footChart ε l) {u | u ≠ (l : ℂ) ∧ u ≠ -(l : ℂ)} {0}ᶜ := fun u hu h0 => by
    rw [mem_singleton_iff, Complex.ext_iff] at h0
    simp [footChart] at h0
    obtain ⟨e1, e2⟩ := h0
    rw [e2, zero_sub, max_eq_left (a := (0 : ℝ)) (by linarith), mul_zero, add_zero] at e1
    have e3 : |u.re| = l := by
      rcases max_choice (|u.re| - l) (-(3 * ε)) with e | e <;> rw [e] at e1 <;> linarith
    rcases (abs_eq hl).1 e3 with e | e
    · exact hu.1 (Complex.ext (by simp [e]) (by simp [e2]))
    · exact hu.2 (Complex.ext (by simp [e]) (by simp [e2]))
  refine ((continuous_ofReal.comp_continuousOn (hre.comp hc.continuousOn hmaps)).add
    ((continuous_ofReal.comp_continuousOn (him.comp hc.continuousOn hmaps)).mul
      (continuousOn_const (c := I)))).congr fun u _ => ?_
  simp [footTurn, re_add_im, Function.comp_def]

/-- Angles in the band of turns. -/
theorem fract_arg_of_not_band {q : ℂ} (h : q.im ≤ 0 ∨ q.im ≤ -q.re ∨ 0 ≤ q.re) :
    Int.fract (arg q / (2 * Real.pi)) ≤ 1 / 4 ∨ 3 / 8 ≤ Int.fract (arg q / (2 * Real.pi)) := by
  by_contra! hh
  set t := arg q / (2 * Real.pi) with ht
  have hπ := Real.pi_pos
  have harg : arg q = 2 * Real.pi * t := by rw [ht]; field_simp
  have ht1 : -(1 / 2) < t ∧ t ≤ 1 / 2 := by
    constructor <;> nlinarith [neg_pi_lt_arg q, arg_le_pi q]
  have hfr : Int.fract t = t := by
    rcases lt_or_ge t 0 with h0 | h0
    · have : Int.fract t = t + 1 := Int.fract_eq_iff.2 ⟨by linarith, by linarith, -1, by simp⟩
      linarith [hh.1, hh.2]
    · exact Int.fract_eq_self.2 ⟨h0, by linarith⟩
  rw [hfr] at hh
  have hlo : Real.pi / 2 < arg q := by rw [harg]; nlinarith [hh.1]
  have hhi : arg q < 3 * Real.pi / 4 := by rw [harg]; nlinarith [hh.2]
  have hq : 0 < ‖q‖ := norm_pos_iff.2 fun h0 => by simp [h0] at hlo; linarith
  have hcos := Real.cos_neg_of_pi_div_two_lt_of_lt hlo (by linarith)
  have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith : (0 : ℝ) < arg q) (by linarith)
  have hsum : 0 < Real.sin (arg q + Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four] at hsum
  have hsc : 0 < Real.sin (arg q) + Real.cos (arg q) := by nlinarith [Real.sqrt_pos.2 two_pos]
  have h1 := norm_mul_cos_arg q
  have h2 := norm_mul_sin_arg q
  rcases h with h | h | h <;> 
    nlinarith [mul_pos hq hsin, mul_pos hq hsc, mul_neg_of_pos_of_neg hq hcos]

/-- Away from the space above the segment the phase is `1`. -/
theorem footTurn_eq_one (j : ℤ) (hε : 0 < ε)
    (h : u.im ≤ 0 ∨ 4 * ε ≤ u.im ∨ l ≤ |u.re| ∨ (u.im ≤ l - |u.re| ∧ u.im ≤ 3 * ε)) :
    footTurn j ε l u = 1 := by
  have h1 := le_max_right (|u.re| - l) (-(3 * ε))
  have h2 := le_max_left (|u.re| - l) (-(3 * ε))
  have h3 := le_max_left 0 (u.im - 3 * ε)
  have h4 := le_max_right 0 (u.im - 3 * ε)
  refine bandPhase_eq_one j (fract_arg_of_not_band ?_)
  simp only [footChart, add_im, mul_im, ofReal_im, ofReal_re, I_re, I_im, mul_zero, mul_one,
    zero_add, add_zero, add_re, mul_re, sub_zero]
  rcases h with h | h | h | ⟨ha, hb⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr (by linarith))
  · exact Or.inr (Or.inr (by linarith))
  · refine Or.inr (Or.inl ?_)
    rw [max_eq_left (by linarith : u.im - 3 * ε ≤ 0)]
    rcases max_choice (|u.re| - l) (-(3 * ε)) with e | e <;> rw [e] <;> linarith

/-- About the two feet the phase follows the angle, in opposite senses. -/
theorem footTurn_ring (j : ℤ) (hr : 0 < r) (hr3 : r ≤ 3 * ε) (hl : 3 * ε < l)
    (θ : ℝ) : footTurn j ε l ((l : ℂ) + polarPoint (r, θ)) = bandPhase j θ ∧
      footTurn j ε l (-(l : ℂ) + polarPoint (r, -θ - 1 / 2)) = bandPhase j θ := by
  have key : ∀ t : ℝ, bandPhase j (arg (polarPoint (r, t)) / (2 * Real.pi)) = bandPhase j t := by
    intro t
    have hne : polarPoint (r, t) ≠ 0 := norm_ne_zero_iff.1 (by
      rw [norm_polarPoint (q := (r, t)) hr.le]; exact hr.ne')
    have h1 := norm_mul_exp_arg_mul_I (polarPoint (r, t))
    obtain ⟨-, m, hm⟩ := (polarPoint_eq_polarPoint_iff
      (q := (r, t)) (q' := (r, arg (polarPoint (r, t)) / (2 * Real.pi))) hr hr).1 (by
      conv_rhs => rw [polarPoint, circlePoint]
      dsimp only
      rw [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]
      rw [norm_polarPoint (q := (r, t)) hr.le] at h1
      exact h1.symm)
    dsimp only at hm
    rw [show arg (polarPoint (r, t)) / (2 * Real.pi) = t + m by linarith, bandPhase_add_int]
  have hb : ∀ t, |(polarPoint (r, t)).re| ≤ r ∧ |(polarPoint (r, t)).im| ≤ r := fun t => by
    have h := norm_polarPoint (q := (r, t)) hr.le
    exact ⟨(abs_re_le_norm _).trans h.le, (abs_im_le_norm _).trans h.le⟩
  constructor
  · obtain ⟨hx, hy⟩ := hb θ
    rw [abs_le] at hx hy
    rw [footTurn, ← key θ]
    congr
    rw [footChart]
    refine Complex.ext ?_ (by simp)
    simp
    rw [max_eq_left (a := 0) (by linarith), abs_of_pos (by linarith), add_sub_cancel_left,
      max_eq_left (by linarith), mul_zero, add_zero]
  · obtain ⟨hx, hy⟩ := hb (-θ - 1 / 2)
    rw [abs_le] at hx hy
    rw [footTurn, ← bandPhase_add_int j θ 1, ← key (θ + (1 : ℤ))]
    congr
    have he : polarPoint (r, θ + ((1 : ℤ) : ℝ)) =
        -(starRingEnd ℂ) (polarPoint (r, -θ - 1 / 2)) := by
      rw [polarPoint_eq, polarPoint_eq, show 2 * Real.pi * (-θ - 1 / 2) =
        -(2 * Real.pi * θ + Real.pi) by ring, Real.cos_neg, Real.sin_neg, Real.cos_add_pi,
        Real.sin_add_pi, show 2 * Real.pi * (θ + ((1 : ℤ) : ℝ)) = 2 * Real.pi * θ + 2 * Real.pi by
          push_cast; ring, Real.cos_add_two_pi, Real.sin_add_two_pi]
      refine Complex.ext ?_ ?_ <;>
        simp only [add_re, add_im, neg_re, neg_im, conj_re, conj_im, mul_re, mul_im, ofReal_re,
          ofReal_im, I_re, I_im] <;> ring
    rw [he, footChart]
    refine Complex.ext ?_ (by simp)
    simp
    rw [max_eq_left (a := 0) (by linarith), abs_of_neg (by linarith), mul_zero, add_zero,
      max_eq_left (by linarith)]
    ring

/-- Along the band the phase is `1`. -/
theorem footTurn_sheetBand (j : ℤ) (hε : 0 < ε) (hl : 26 * ε < l) {q : ℝ × ℝ}
    (hq : q ∈ bandBox) : footTurn j ε l (sheetBand ε l q) = 1 := by
  obtain ⟨h1, h2⟩ := reach_mul_cos_le hε hl hq
  obtain ⟨hC, hS⟩ := cos_mem_of_abs_le (abs_le.2 hq.2)
  obtain ⟨hK0, hK⟩ := bandReach_mem hε hq.1
  have him : (sheetBand ε l q).im ≤ bandReach ε q.1 * (1 / 10) := by
    refine (le_abs_self _).trans ?_
    rw [im_sheetBand, abs_mul, abs_neg, abs_of_pos (hε.trans_le hK0)]
    exact mul_le_mul_of_nonneg_left hS (hε.le.trans hK0)
  have hKC : bandReach ε q.1 * (1 / 10) ≤ bandReach ε q.1 * Real.cos (2 * Real.pi * q.2) :=
    mul_le_mul_of_nonneg_left (by linarith [hC.1]) (hε.le.trans hK0)
  refine footTurn_eq_one j hε (Or.inr (Or.inr (Or.inr ⟨?_, by linarith⟩)))
  rcases abs_choice (sheetBand ε l q).re with e | e <;> rw [e] <;> linarith

end StageEmbedding

namespace PairedDiscs

open StageEmbedding PairTube

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  (P : PairedDiscs J M ι) {ε : ℝ} {i : ι} {n : ℕ}

/-- The band and the feet of a couple keep near its segment. -/
theorem near_segment (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) {k : (ι × ℂ) × (ι × ℂ)}
    (h : k ∈ P.couples) {u : ℂ}
    (hu : (∃ b, ‖u - endShift P.halfLength b‖ = 2 * ε) ∨
      u ∈ sheetBand ε P.halfLength '' bandBox) :
    |u.im| ≤ 3 * ε ∧ ‖k.1.2 + u‖ < 1 - P.radius + 3 * ε := by
  have hk := (P.norm_couples k h).1
  rcases hu with ⟨b, hb⟩ | ⟨q, hq, rfl⟩
  · refine ⟨?_, ?_⟩
    · have := abs_im_le_norm (u - endShift P.halfLength b)
      rw [sub_im, im_endShift, sub_zero] at this
      linarith
    · linarith [norm_add_le k.1.2 u, norm_le_norm_add_norm_sub' u (endShift P.halfLength b),
        norm_endShift P.halfLength_pos.le b]
  · have hl := P.halfLength_gt hεr hε h
    obtain ⟨h1, h2⟩ := reach_mul_cos_le hε hl hq
    obtain ⟨hC, hS⟩ := cos_mem_of_abs_le (abs_le.2 hq.2)
    obtain ⟨hK0, hK⟩ := bandReach_mem hε hq.1
    have him : |(sheetBand ε P.halfLength q).im| ≤ 26 * ε * (1 / 10) := by
      rw [im_sheetBand, abs_mul, abs_neg, abs_of_pos (hε.trans_le hK0)]
      exact mul_le_mul hK hS (abs_nonneg _) (by linarith)
    have hre : |(sheetBand ε P.halfLength q).re| ≤ P.halfLength := by
      have := mul_nonneg (hε.le.trans hK0) (show 0 ≤ Real.cos (2 * Real.pi * q.2)
        by linarith [hC.1])
      rw [abs_le]
      constructor <;> linarith
    exact ⟨by linarith, by linarith [norm_add_le k.1.2 (sheetBand ε P.halfLength q),
      norm_le_abs_re_add_abs_im (sheetBand ε P.halfLength q)]⟩

/-- **The phase of a stage.** -/
theorem exists_stagePhase (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius)
    {q : Fin n → {k // k ∈ P.couples}} (hq : ∀ a, (q a).1.1.1 = i) (hqi : Injective q)
    (jt jf : Fin n → ℤ) :
    ∃ g : ℂ → ℂ, ContinuousOn g (P.kept ε i) ∧ (∀ x ∈ P.kept ε i, ‖g x‖ = 1) ∧
      (∀ x ∈ P.kept ε i, 1 - P.radius / 2 ≤ ‖x‖ → g x = -1) ∧
      ∀ a, (∀ θ : ℝ,
        g ((q a).1.1.2 + ((P.halfLength : ℂ) + polarPoint (2 * ε, θ))) = bandPhase (jt a) θ ∧
        g ((q a).1.1.2 + (-(P.halfLength : ℂ) + polarPoint (2 * ε, -θ - 1 / 2))) =
          -bandPhase (jt a) θ) ∧
        ∀ z ∈ bandBox, z.1 ∈ Icc (1 / 8 : ℝ) (7 / 8) →
          g ((q a).1.1.2 + sheetBand ε P.halfLength z) =
            circlePoint (blend z.1 / 2) * bandPhase (jf a) z.1 := by
  set l := P.halfLength
  have hl : ∀ a, 26 * ε < l := fun a => P.halfLength_gt hεr hε (q a).2
  set p : Fin n → ℂ := fun a => (q a).1.1.2
  have hrow : ∀ a b, a ≠ b → 2 * P.radius < |(p a - p b).im| := fun a b hab =>
    (P.rows _ (q a).2 _ (q b).2).1 ((hq a).trans (hq b).symm) fun he => hab (hqi (Subtype.ext he))
  -- the data of the logarithm
  set ring : Fin n → Bool → Set ℂ := fun a b =>
    {x | ‖x - (p a + endShift l b)‖ = 2 * ε}
  set val : Fin n → ℝ → ℝ := fun a s => blend s / 2 + jf a * bandAngle s
  set piece : Fin n → Set (ℂ × ℝ) := fun a =>
    ring a true ×ˢ {0} ∪ ring a false ×ˢ {1 / 2 + (jf a : ℝ)} ∪
      (fun z => (p a + sheetBand ε l z, val a z.1)) ''
        (Icc (1 / 8 : ℝ) (7 / 8) ×ˢ Icc (-(1 / 64)) (1 / 64))
  set rimPiece : Set (ℂ × ℝ) := {x | 1 - P.radius / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} ×ˢ {1 / 2}
  have hring : ∀ a b, IsCompact (ring a b) := fun a b => by
    refine (isCompact_sphere (p a + endShift l b) (2 * ε)).of_isClosed_subset
      (isClosed_eq (continuous_id.sub continuous_const).norm continuous_const) fun x hx => ?_
    rwa [mem_sphere, dist_eq_norm]
  have hT : IsCompact (rimPiece ∪ ⋃ a, piece a) := by
    refine (((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun x hx =>
          mem_closedBall_zero_iff.2 hx.2).prod isCompact_singleton).union
      (isCompact_iUnion fun a => (((hring a true).prod isCompact_singleton).union
        ((hring a false).prod isCompact_singleton)).union ?_)
    refine (isCompact_Icc.prod isCompact_Icc).image ((continuous_const.add
      (continuous_sheetBand ε l)).prodMk ?_)
    exact ((contDiff_blend.continuous.comp continuous_fst).div_const _).add
      (continuous_const.mul (contDiff_bandAngle.continuous.comp continuous_fst))
  have hpiece : ∀ a, ∀ w ∈ piece a, ∃ u, w.1 = p a + u ∧
      ((∃ b, ‖u - endShift l b‖ = 2 * ε) ∨ u ∈ sheetBand ε l '' bandBox) := by
    rintro a w ((⟨hw, -⟩ | ⟨hw, -⟩) | ⟨z, hz, rfl⟩)
    · exact ⟨w.1 - p a, by simp, Or.inl ⟨true, by rw [sub_sub]; exact hw⟩⟩
    · exact ⟨w.1 - p a, by simp, Or.inl ⟨false, by rw [sub_sub]; exact hw⟩⟩
    · exact ⟨_, rfl, Or.inr ⟨z, ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩, rfl⟩⟩
  have hsame : ∀ a, ∀ v ∈ piece a, ∀ w ∈ piece a, v.1 = w.1 → v.2 = w.2 := by
    intro a
    have hlr : ∀ x, x ∈ ring a true → x ∉ ring a false := fun x h1 h2 => by
      have h1' : ‖x - (p a + endShift l true)‖ = 2 * ε := h1
      have h2' : ‖x - (p a + endShift l false)‖ = 2 * ε := h2
      have := norm_sub_le_norm_sub_add_norm_sub (p a + endShift l true) x (p a + endShift l false)
      rw [norm_sub_rev _ x, h1', h2', show p a + endShift l true - (p a + endShift l false) =
        ((2 * l : ℝ) : ℂ) by simp [endShift]; ring, norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [hl a])] at this
      linarith [hl a]
    have hband : ∀ z ∈ Icc (1 / 8 : ℝ) (7 / 8) ×ˢ Icc (-(1 / 64) : ℝ) (1 / 64),
        (p a + sheetBand ε l z ∈ ring a true → val a z.1 = 0) ∧
        (p a + sheetBand ε l z ∈ ring a false → val a z.1 = 1 / 2 + jf a) := by
      intro z hz
      have hz' : z ∈ bandBox := ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
      obtain ⟨e1, e2⟩ := end_of_norm_le hε (hl a) hz'
      constructor <;> intro h <;> simp only [ring, mem_ofPred_eq, add_sub_add_left_eq_sub] at h
      · have hs := e1 (by simp [endShift] at h; linarith)
        simp only [val, blend_eq_zero (by linarith : z.1 ≤ 3 / 8), bandAngle]
        rw [Int.fract_eq_self.2 ⟨by linarith [hz.1.1], by linarith⟩,
          Int.floor_eq_zero_iff.2 ⟨by linarith [hz.1.1], by linarith⟩,
          Real.smoothTransition.zero_of_nonpos (by linarith)]
        simp
      · have hs := e2 (by simp [endShift] at h; linarith)
        simp only [val, blend_eq_one (by linarith : 5 / 8 ≤ z.1), bandAngle]
        rw [Int.fract_eq_self.2 ⟨by linarith, by linarith [hz.1.2]⟩,
          Int.floor_eq_zero_iff.2 ⟨by linarith, by linarith [hz.1.2]⟩,
          Real.smoothTransition.one_of_one_le (by linarith)]
        simp
    rintro v ((⟨hv, hv'⟩ | ⟨hv, hv'⟩) | ⟨z, hz, rfl⟩)
      w ((⟨hw, hw'⟩ | ⟨hw, hw'⟩) | ⟨z', hz', rfl⟩) he
    · exact Eq.trans hv' (Eq.symm hw')
    · exact absurd (he ▸ hw) (hlr _ hv)
    · exact Eq.trans hv' ((hband z' hz').1 (by rw [he] at hv; exact hv)).symm
    · exact absurd hv (hlr _ (he ▸ hw))
    · exact Eq.trans hv' (Eq.symm hw')
    · exact Eq.trans hv' ((hband z' hz').2 (by rw [he] at hv; exact hv)).symm
    · exact ((hband z hz).1 (by rw [← he] at hw; exact hw)).trans (Eq.symm hw')
    · exact ((hband z hz).2 (by rw [← he] at hw; exact hw)).trans (Eq.symm hw')
    · obtain rfl := injOn_sheetBand hε (hl a)
        ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
        ⟨⟨by linarith [hz'.1.1], by linarith [hz'.1.2]⟩, hz'.2⟩ (add_left_cancel he)
      rfl
  have hval : ∀ v ∈ rimPiece ∪ ⋃ a, piece a, ∀ w ∈ rimPiece ∪ ⋃ a, piece a,
      v.1 = w.1 → v.2 = w.2 := by
    have hrimne : ∀ a, ∀ v ∈ rimPiece, ∀ w ∈ piece a, v.1 ≠ w.1 := fun a v hv w hw he => by
      obtain ⟨u, hu, hu'⟩ := hpiece a w hw
      have := (P.near_segment hε hεr (q a).2 hu').2
      rw [← hu, ← he] at this
      linarith [hv.1.1, P.radius_pos]
    rintro v (hv | hv) w (hw | hw) he
    · exact Eq.trans hv.2 (Eq.symm hw.2)
    · obtain ⟨a, hw⟩ := mem_iUnion.1 hw
      exact absurd he (hrimne a v hv w hw)
    · obtain ⟨a, hv⟩ := mem_iUnion.1 hv
      exact absurd he.symm (hrimne a w hw v hv)
    · obtain ⟨a, hv⟩ := mem_iUnion.1 hv
      obtain ⟨b, hw⟩ := mem_iUnion.1 hw
      by_cases hab : a = b
      · exact hsame a v hv w (hab ▸ hw) he
      obtain ⟨u, hu, hu'⟩ := hpiece a v hv
      obtain ⟨u', hu₂, hu₂'⟩ := hpiece b w hw
      have h1 := (P.near_segment hε hεr (q a).2 hu').1
      have h2 := (P.near_segment hε hεr (q b).2 hu₂').1
      have h3 := hrow a b hab
      rw [show (p a - p b).im = u'.im - u.im by
        have := congrArg im (hu.symm.trans (he.trans hu₂))
        simp at this ⊢; linarith] at h3
      linarith [abs_sub u'.im u.im]
  set T := rimPiece ∪ ⋃ a, piece a
  have hT' : IsCompact ((fun w : ℂ × ℝ => (w.1, w)) '' T) := hT.image (by fun_prop)
  obtain ⟨f, hfc, -, hfv⟩ := exists_bijOn_of_graph hT'
    (by rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ he
        exact Prod.ext he (Prod.ext he (hval v hv w hw he)))
    (by rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ (he : v = w); rw [he])
  have hfst : Prod.fst '' ((fun w : ℂ × ℝ => (w.1, w)) '' T) = Prod.fst '' T := by
    rw [image_image]
  rw [hfst] at hfc
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq (hT.image continuous_fst).isClosed
    ⟨fun x : Prod.fst '' T => (f x).2, continuous_snd.comp hfc.domRestrict⟩
  have hFv : ∀ w ∈ T, F w.1 = w.2 := fun w hw => by
    have h1 : F w.1 = (f w.1).2 := DFunLike.congr_fun hF ⟨w.1, mem_image_of_mem _ hw⟩
    rw [h1, hfv (w.1, w) ⟨w, hw, rfl⟩]
  set g : ℂ → ℂ := fun x => circlePoint (F x) * ∏ a, footTurn (jt a) ε l (x - p a)
  have hprod : ∀ a u, |u.im| ≤ 3 * ε →
      ∏ b, footTurn (jt b) ε l (p a + u - p b) = footTurn (jt a) ε l u := by
    intro a u hu
    rw [Finset.prod_eq_single a (fun b _ hb => footTurn_eq_one _ hε ?_) (by simp),
      add_sub_cancel_left]
    have h3 := hrow a b (Ne.symm hb)
    obtain ⟨h4, h5⟩ := abs_le.1 hu
    simp only [sub_im, add_im] at h3 ⊢
    rcases lt_abs.1 h3 with h | h
    · exact Or.inr (Or.inl (by linarith [P.radius_pos]))
    · exact Or.inl (by linarith)
  refine ⟨g, ?_, fun x _ => ?_, fun x hx hxr => ?_, fun a => ⟨fun θ => ?_, fun z hz hz8 => ?_⟩⟩
  · refine ((continuous_circlePoint.comp F.continuous).continuousOn).mul
      (continuousOn_finsetProd _ fun a _ =>
        (continuousOn_footTurn _ P.halfLength_pos.le hε).comp
          (continuous_id.sub continuous_const).continuousOn fun x hx => ?_)
    have h2 := hx.2 _ (q a).2 (hq a)
    constructor <;> intro he
    · have := h2 true
      rw [show x - ((q a).1.1.2 + endShift P.halfLength true) = x - p a - l by
        simp [endShift, p, l]; ring, he, sub_self, norm_zero] at this
      linarith
    · have := h2 false
      rw [show x - ((q a).1.1.2 + endShift P.halfLength false) = x - p a + l by
        simp [endShift, p, l]; ring, he, neg_add_cancel, norm_zero] at this
      linarith
  · simp [g, norm_circlePoint, norm_prod, norm_footTurn]
  · have h1 : F x = 1 / 2 := hFv (x, 1 / 2) (Or.inl ⟨⟨hxr, hx.1⟩, rfl⟩)
    have h2 : ∀ b, footTurn (jt b) ε l (x - p b) = 1 := fun b => by
      refine footTurn_eq_one _ hε ?_
      by_contra! hh
      obtain ⟨h3, h4, h5, -⟩ := hh
      have := norm_le_norm_add_norm_sub' x (p b)
      have h6 := norm_le_abs_re_add_abs_im (x - p b)
      rw [abs_of_pos h3] at h6
      linarith [(P.norm_couples _ (q b).2).1]
    simp only [g, h1, h2, Finset.prod_const_one, mul_one, circlePoint]
    rw [show ((2 * Real.pi * (1 / 2) : ℝ) : ℂ) * I = Real.pi * I by push_cast; ring, exp_pi_mul_I]
  · obtain ⟨e1, e2⟩ := footTurn_ring (jt a) (show 0 < 2 * ε by linarith) (by linarith)
      (by linarith [hl a] : 3 * ε < l) θ
    have hn : ∀ t, ‖polarPoint (2 * ε, t)‖ = 2 * ε := fun t => norm_polarPoint (by simp; linarith)
    constructor
    · have hF1 : F (p a + ((l : ℂ) + polarPoint (2 * ε, θ))) = 0 :=
        hFv (_, 0) (Or.inr (mem_iUnion.2 ⟨a, Or.inl (Or.inl ⟨by
          simp [ring, endShift, hn], rfl⟩)⟩))
      show circlePoint _ * _ = _
      rw [hF1, hprod a, e1]
      · simp [circlePoint]
      · exact (P.near_segment hε hεr (q a).2 (Or.inl ⟨true, by simp [endShift, l, hn]⟩)).1
    · have hF1 : F (p a + (-(l : ℂ) + polarPoint (2 * ε, -θ - 1 / 2))) = 1 / 2 + (jf a : ℝ) :=
        hFv (_, 1 / 2 + (jf a : ℝ)) (Or.inr (mem_iUnion.2 ⟨a, Or.inl (Or.inr ⟨by
          simp [ring, endShift, hn], rfl⟩)⟩))
      show circlePoint _ * _ = _
      rw [hF1, hprod a, e2, circlePoint_add,
        circlePoint_eq_circlePoint_iff.2 (⟨-jf a, by push_cast; ring⟩ :
          ∃ m : ℤ, (0 : ℝ) - jf a = m)]
      · rw [show circlePoint (1 / 2) = -1 by
          rw [circlePoint, show ((2 * Real.pi * (1 / 2) : ℝ) : ℂ) * I = Real.pi * I by
            push_cast; ring, exp_pi_mul_I]]
        simp [circlePoint]
      · exact (P.near_segment hε hεr (q a).2 (Or.inl ⟨false, by simp [endShift, l, hn]⟩)).1
  · have hF1 : F (p a + sheetBand ε l z) = val a z.1 :=
      hFv (_, val a z.1) (Or.inr (mem_iUnion.2 ⟨a, Or.inr ⟨z, ⟨hz8, hz.2⟩, rfl⟩⟩))
    show circlePoint _ * _ = _
    rw [hF1, hprod a _ ((P.near_segment hε hεr (q a).2 (Or.inr ⟨z, hz, rfl⟩)).1),
      footTurn_sheetBand _ hε (hl a) hz, mul_one, circlePoint_add]
    congr 1
    rw [bandPhase, circlePoint]
    congr 1
    push_cast
    ring

end PairedDiscs

end DiscEmbedding
