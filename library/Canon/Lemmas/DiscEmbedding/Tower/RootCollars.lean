/-
The collars used in the embedded model of a first stage with halved children.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.Assembly
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.CircleTwist
import Canon.Lemmas.DiscEmbedding.Tower.RootPieces

/-!
# Collars of the model of a first stage

The model of a first stage is the part of the long handle that the shrink sends to the room of
the stage, the annuli left free outside the halved children, and, once the disc is stretched, a
ring outside the handle.  Here are these three parts, the fibre of their readings, which passes
from that of the shrink to the linear one, and their collars at the sockets and at the rim.

## Main results

* `DiscEmbedding.rimStretch_mem_parts`: the stretched model lies in the three parts.
* `DiscEmbedding.StageEmbedding.IsStageFrame.socketAnnulus_eq_iff`,
  `DiscEmbedding.StageEmbedding.IsStageFrame.rimAnnulus_eq_iff`: the collars are one to one.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

open StageEmbedding StageHandle

/-! ## The fibres -/

section Blend

variable {R T l s t : ℝ}

/-- The fibre factor between that of the shrink, for `l = 0`, and the linear one, for `l = 1`. -/
def shrinkBlend (R T l s : ℝ) : ℝ := (1 - l) * handleShrinkFactor R T s + l * T⁻¹

theorem continuous_shrinkBlend (hR : 0 < R) :
    Continuous fun q : ℝ × ℝ => shrinkBlend R T q.1 q.2 := by
  have h : Continuous fun q : ℝ × ℝ => handleShrinkFactor R T q.2 :=
    ((continuous_const.div (continuous_const.max continuous_snd)
      fun _ => (lt_max_of_lt_left (half_pos hR)).ne').const_add _).div_const _
  exact ((continuous_const.sub continuous_fst).mul h).add (continuous_fst.mul continuous_const)

/-- The shrunk radius increases. -/
theorem handleShrinkFactor_mul_lt (hR : 0 < R) (hT : R ≤ T) (hs : 0 ≤ s) (h : s < t) :
    handleShrinkFactor R T s * s < handleShrinkFactor R T t * t := by
  have key : ∀ u : ℝ, handleShrinkFactor R T u * u =
      (u + (T - R) * (u / max (R / 2) u)) / (2 * T - R) := fun u => by
    rw [handleShrinkFactor]
    ring
  have hd : 0 < 2 * T - R := by linarith
  have hms : 0 < max (R / 2) s := lt_max_of_lt_left (half_pos hR)
  have hmt : 0 < max (R / 2) t := lt_max_of_lt_left (half_pos hR)
  have hq : s / max (R / 2) s ≤ t / max (R / 2) t := by
    rw [div_le_div_iff₀ hms hmt]
    rcases max_cases (R / 2) s with ⟨e, _⟩ | ⟨e, _⟩ <;>
      rcases max_cases (R / 2) t with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;> nlinarith
  rw [key, key]
  exact div_lt_div_of_pos_right
    (add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left hq (by linarith))) hd

theorem shrinkBlend_pos (hR : 0 < R) (hT : R ≤ T) (hl : l ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    0 < shrinkBlend R T l s := by
  have h1 := handleShrinkFactor_pos hR hT s
  have h2 : 0 < T⁻¹ := inv_pos.2 (hR.trans_le hT)
  rcases hl.1.eq_or_lt with h | h
  · simpa [shrinkBlend, ← h] using h1
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hl.2) h1.le) (mul_pos h h2)

theorem norm_shrinkBlend_smul (hR : 0 < R) (hT : R ≤ T) (hl : l ∈ Icc (0 : ℝ) 1) (b : ℂ) :
    ‖shrinkBlend R T l ‖b‖ • b‖ = shrinkBlend R T l ‖b‖ * ‖b‖ := by
  rw [norm_smul, Real.norm_of_nonneg (shrinkBlend_pos hR hT hl _).le]

/-- The long handle up to `T` goes into the handle. -/
theorem norm_shrinkBlend_smul_le (hR : 0 < R) (hT : R ≤ T) (hl : l ∈ Icc (0 : ℝ) 1) {b : ℂ}
    (hb : ‖b‖ ≤ T) : ‖shrinkBlend R T l ‖b‖ • b‖ ≤ 1 := by
  have h1 : handleShrinkFactor R T ‖b‖ * ‖b‖ ≤ 1 := by
    rw [← norm_handleShrink_snd hR hT ((0 : ℂ), b)]
    exact (handle_bound (mapsTo_handleShrink (z := ((0 : ℂ), b)) hR hT (by simp) hb)).2
  have h2 : T⁻¹ * ‖b‖ ≤ 1 := by rwa [inv_mul_le_one₀ (hR.trans_le hT)]
  rw [norm_shrinkBlend_smul hR hT hl, shrinkBlend]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hl.2),
    mul_le_mul_of_nonneg_left h2 hl.1]

/-- At each depth the fibre is mapped one to one. -/
theorem shrinkBlend_smul_injective (hR : 0 < R) (hT : R ≤ T) (hl : l ∈ Icc (0 : ℝ) 1) :
    Injective fun b : ℂ => shrinkBlend R T l ‖b‖ • b := by
  have key : ∀ {s t : ℝ}, 0 ≤ s → s < t →
      shrinkBlend R T l s * s < shrinkBlend R T l t * t := fun {s t} hs h => by
    have h1 := handleShrinkFactor_mul_lt hR hT hs h
    have h2 : T⁻¹ * s < T⁻¹ * t := mul_lt_mul_of_pos_left h (inv_pos.2 (hR.trans_le hT))
    rcases hl.1.eq_or_lt with e | e
    · simpa [shrinkBlend, ← e] using h1
    · rw [shrinkBlend, shrinkBlend]
      nlinarith [mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hl.2), mul_lt_mul_of_pos_left h2 e]
  intro a b h
  have hn := congrArg norm h
  simp only [norm_shrinkBlend_smul hR hT hl] at hn
  have hab : ‖a‖ = ‖b‖ := by
    rcases lt_trichotomy ‖a‖ ‖b‖ with h' | h' | h'
    · exact absurd hn (key (norm_nonneg a) h').ne
    · exact h'
    · exact absurd hn.symm (key (norm_nonneg b) h').ne
  simp only [hab] at h
  exact smul_right_injective ℂ (shrinkBlend_pos hR hT hl _).ne' h

theorem shrinkBlend_zero (R T s : ℝ) : shrinkBlend R T 0 s = handleShrinkFactor R T s := by
  simp [shrinkBlend]

theorem shrinkBlend_one (R T s : ℝ) : shrinkBlend R T 1 s = T⁻¹ := by simp [shrinkBlend]

end Blend

/-! ## The collars -/

/-- The fibre of the collar of a socket. -/
def socketAnnulusFibre (e R T : ℝ) (x : ℝ × ℝ × ℂ) : ℂ :=
  stageFibre e (shrinkBlend R T x.2.1 ‖x.2.2‖ • x.2.2)

/-- The collar of a socket at turn `x.1` and depth `x.2.1`. -/
def socketAnnulus (η e R T : ℝ) (x : ℝ × ℝ × ℂ) : ℂ × ℂ :=
  (⟨x.1, η * (socketAnnulusFibre e R T x).re⟩,
    ⟨η * (1 + x.2.1), η * (socketAnnulusFibre e R T x).im⟩)

/-- The point of a long child in the collar of its socket. -/
def childAnnulus (x : ℝ × ℝ × ℂ) : ℂ × ℂ := ((1 - x.2.1 / 2 : ℝ) • circlePoint x.1, x.2.2)

/-- The collar of the rim in the coordinates of the disc. -/
def rimAnnulus (η R T : ℝ) (x : ℂ × ℝ × ℂ) : ℂ × ℂ :=
  ((1 - η + η * x.2.1 : ℝ) • x.1,
    η • (circlePoint ((x.2.1 - 1) / 4) * shrinkBlend R T x.2.1 ‖x.2.2‖ • x.2.2))

/-- The disc stretched outside radius `a₀`, the unit circle going to radius `2`. -/
def rimStretch (a₀ : ℝ) (a : ℂ) : ℂ :=
  (1 + max 0 (‖a‖ - a₀) / ((1 - a₀) * max a₀ ‖a‖)) • a

theorem norm_circlePoint_smul {t : ℝ} (ht : 0 ≤ t) (s : ℝ) : ‖t • circlePoint s‖ = t := by
  rw [norm_smul, norm_circlePoint, mul_one, Real.norm_of_nonneg ht]

theorem continuous_rimStretch {a₀ : ℝ} (h0 : 0 < a₀) (h1 : a₀ < 1) :
    Continuous (rimStretch a₀) :=
  (continuous_const.add ((continuous_const.max (continuous_norm.sub continuous_const)).div
    (continuous_const.mul (continuous_const.max continuous_norm))
      fun _ => (mul_pos (sub_pos.2 h1) (lt_max_of_lt_left h0)).ne')).smul continuous_id

theorem norm_rimStretch {a₀ : ℝ} (h0 : 0 < a₀) (h1 : a₀ < 1) (a : ℂ) :
    ‖rimStretch a₀ a‖ = ‖a‖ + max 0 (‖a‖ - a₀) / (1 - a₀) := by
  have hd : 0 < 1 - a₀ := sub_pos.2 h1
  rw [rimStretch, norm_smul, Real.norm_of_nonneg (by positivity)]
  rcases le_total ‖a‖ a₀ with h | h
  · simp [h]
  · rw [max_eq_right (sub_nonneg.2 h), max_eq_right h, add_mul, one_mul]
    have := (h0.trans_le h).ne'
    field_simp

theorem rimStretch_of_le {a₀ : ℝ} {a : ℂ} (h : ‖a‖ ≤ a₀) : rimStretch a₀ a = a := by
  simp [rimStretch, max_eq_left (sub_nonpos.2 h)]

theorem rimStretch_injective {a₀ : ℝ} (h0 : 0 < a₀) (h1 : a₀ < 1) :
    Injective (rimStretch a₀) := by
  intro a b h
  have key : ∀ {s t : ℝ}, s < t →
      s + max 0 (s - a₀) / (1 - a₀) < t + max 0 (t - a₀) / (1 - a₀) := fun hst =>
    add_lt_add_of_lt_of_le hst ((div_le_div_iff_of_pos_right (sub_pos.2 h1)).2
      (max_le_max le_rfl (by linarith)))
  have hn := congrArg norm h
  rw [norm_rimStretch h0 h1, norm_rimStretch h0 h1] at hn
  have hab : ‖a‖ = ‖b‖ := by
    rcases lt_trichotomy ‖a‖ ‖b‖ with h' | h' | h'
    · exact absurd hn (key h').ne
    · exact h'
    · exact absurd hn.symm (key h').ne
  rw [rimStretch, rimStretch, hab] at h
  refine smul_right_injective ℂ (ne_of_gt ?_) h
  have hd : 0 < 1 - a₀ := sub_pos.2 h1
  positivity

theorem exists_circlePoint_eq {a : ℂ} (ha : ‖a‖ = 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, circlePoint s = a := by
  refine ⟨Int.fract (a.arg / (2 * Real.pi)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  have h : circlePoint (Int.fract (a.arg / (2 * Real.pi))) =
      circlePoint (a.arg / (2 * Real.pi)) := by
    rw [circlePoint_eq_circlePoint_iff]
    exact ⟨⌊a.arg / (2 * Real.pi)⌋, Int.self_sub_fract _⟩
  rw [h, circlePoint, mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I a, ha, Complex.ofReal_one, one_mul]

theorem circlePoint_neg_quarter : circlePoint (-1 / 4) = -Complex.I := by
  have h : circlePoint (-1 / 4) * Complex.I = 1 := by
    rw [← circlePoint_quarter, ← circlePoint_add, circlePoint_eq_one_iff]
    exact ⟨0, by norm_num⟩
  calc circlePoint (-1 / 4) = circlePoint (-1 / 4) * Complex.I * -Complex.I := by
        rw [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]
    _ = -Complex.I := by rw [h, one_mul]

theorem norm_socketAnnulus {η e R T : ℝ} (hR : 0 < R) (hT : R ≤ T) (hη : 0 ≤ η) (he : |e| = 1)
    {x : ℝ × ℝ × ℂ} (hl : x.2.1 ∈ Icc (0 : ℝ) 1) (hb : ‖x.2.2‖ ≤ T) :
    |(socketAnnulus η e R T x).1.im| ≤ η ∧ ‖(socketAnnulus η e R T x).2‖ ≤ 3 * η := by
  have hn := norm_shrinkBlend_smul_le hR hT hl hb
  set y := shrinkBlend R T x.2.1 ‖x.2.2‖ • x.2.2
  have h1 : |η * (socketAnnulusFibre e R T x).re| ≤ η := by
    show |η * y.im| ≤ η
    rw [abs_mul, abs_of_nonneg hη]
    exact mul_le_of_le_one_right hη ((Complex.abs_im_le_norm _).trans hn)
  have h2 : |η * (socketAnnulusFibre e R T x).im| ≤ η := by
    show |η * (e * y.re)| ≤ η
    rw [abs_mul, abs_mul, he, one_mul, abs_of_nonneg hη]
    exact mul_le_of_le_one_right hη ((Complex.abs_re_le_norm _).trans hn)
  refine ⟨h1, (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  show |η * (1 + x.2.1)| + |η * (socketAnnulusFibre e R T x).im| ≤ 3 * η
  rw [abs_of_nonneg (mul_nonneg hη (by linarith [hl.1]) : 0 ≤ η * (1 + x.2.1))]
  linarith [mul_le_of_le_one_right hη hl.2]

theorem norm_rimAnnulus {η R T : ℝ} (hR : 0 < R) (hT : R ≤ T) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    {x : ℂ × ℝ × ℂ} (ha : ‖x.1‖ = 1) (hl : x.2.1 ∈ Icc (0 : ℝ) 1) (hb : ‖x.2.2‖ ≤ T) :
    ‖(rimAnnulus η R T x).1‖ = 1 - η + η * x.2.1 ∧ ‖(rimAnnulus η R T x).2‖ ≤ η := by
  refine ⟨?_, ?_⟩
  · show ‖(1 - η + η * x.2.1 : ℝ) • x.1‖ = _
    rw [norm_smul, ha, mul_one, Real.norm_of_nonneg]
    linarith [mul_nonneg hη hl.1]
  · show ‖η • (circlePoint _ * _)‖ ≤ η
    rw [norm_smul, norm_mul, norm_circlePoint, one_mul, Real.norm_of_nonneg hη]
    exact mul_le_of_le_one_right hη (norm_shrinkBlend_smul_le hR hT hl hb)

theorem continuous_socketAnnulus {η e R T : ℝ} (hR : 0 < R) :
    Continuous (socketAnnulus η e R T) := by
  have hb : Continuous fun x : ℝ × ℝ × ℂ => socketAnnulusFibre e R T x :=
    (continuous_stageFibre e).comp (((continuous_shrinkBlend hR).comp
      (continuous_snd.fst.prodMk continuous_snd.snd.norm)).smul continuous_snd.snd)
  have h : Continuous fun p : (ℝ × ℝ × ℂ) × ℂ =>
      ((⟨p.1.1, η * p.2.re⟩ : ℂ), (⟨η * (1 + p.1.2.1), η * p.2.im⟩ : ℂ)) := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  exact h.comp (continuous_id.prodMk hb)

theorem continuous_rimAnnulus {η R T : ℝ} (hR : 0 < R) : Continuous (rimAnnulus η R T) := by
  have hb : Continuous fun x : ℂ × ℝ × ℂ => shrinkBlend R T x.2.1 ‖x.2.2‖ • x.2.2 :=
    ((continuous_shrinkBlend hR).comp (continuous_snd.fst.prodMk continuous_snd.snd.norm)).smul
      continuous_snd.snd
  exact ((continuous_const.add (continuous_const.mul continuous_snd.fst)).smul
    continuous_fst).prodMk (((continuous_circlePoint.comp
      ((continuous_snd.fst.sub continuous_const).div_const 4)).mul hb).const_smul η)

/-! ## The three parts of the model -/

/-- The part of the long handle that the shrink sends to the room of the stage. -/
def shrunkRoom (R T : ℝ) (n : ℕ) : Set (ℂ × ℂ) :=
  {z | ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ T} ∩ handleShrink R T ⁻¹' stageRoom n

/-- The parameters of the annulus of a child: turn, depth and fibre. -/
def annulusBox (T : ℝ) : Set (ℝ × ℝ × ℂ) := Icc 0 1 ×ˢ Icc 0 1 ×ˢ closedBall 0 T

/-- The parameters of the ring outside the handle: direction, depth and fibre. -/
def rimBox (T : ℝ) : Set (ℂ × ℝ × ℂ) := sphere 0 1 ×ˢ Icc 0 1 ×ˢ closedBall 0 T

/-- The annulus outside a halved child, in the long handle. -/
def childCollar (R : ℝ) {n : ℕ} (i : Fin n × Bool) (x : ℝ × ℝ × ℂ) : ℂ × ℂ :=
  longMap R (child n i) (childAnnulus x)

/-- The ring outside the handle. -/
def rimRing (x : ℂ × ℝ × ℂ) : ℂ × ℂ := ((1 + x.2.1 : ℝ) • x.1, x.2.2)

/-- The handle less the open children is the room of the stage. -/
theorem mem_stageRoom_or_child (n : ℕ) {w : ℂ × ℂ} (hw : w ∈ closedBall (0 : ℂ × ℂ) 1) :
    w ∈ stageRoom n ∨ ∃ i, ∃ u : ℂ × ℂ, ‖u.1‖ ≤ 1 ∧ ‖u.2‖ ≤ 1 ∧ child n i u = w := by
  rcases handle_subset_pieces n hw with h | h
  · exact Or.inl h
  · obtain ⟨i, u, hu, he⟩ := mem_iUnion.1 h
    exact Or.inr ⟨i, u, mem_closedBall_zero_iff.1 hu.1, mem_closedBall_zero_iff.1 hu.2, he⟩

/-- A child meets the room of the stage only in its attaching region. -/
theorem norm_fst_eq_one_of_mem_stageRoom {n : ℕ} (i : Fin n × Bool) {z : ℂ × ℂ} (h1 : ‖z.1‖ ≤ 1)
    (h2 : ‖z.2‖ ≤ 1) (h : child n i z ∈ stageRoom n) : ‖z.1‖ = 1 := by
  rcases h with h | h
  · exact norm_fst_eq_one_of_mem_planar i h1 h2 h
  · obtain ⟨j, w, hw, he⟩ := mem_iUnion.1 h
    exact norm_fst_eq_one_of_mem_stage i h1 h2 hw he.symm

/-- The children lie over a smaller disc. -/
theorem exists_norm_child_fst_le (n : ℕ) : ∃ a₀ ∈ Ioo (0 : ℝ) 1,
    ∀ i, ∀ u : ℂ × ℂ, ‖u.1‖ ≤ 1 → ‖u.2‖ ≤ 1 → ‖(child n i u).1‖ ≤ a₀ := by
  set K := ⋃ i, child n i '' (closedBall 0 1 ×ˢ closedBall 0 1)
  have hK : IsCompact K := isCompact_iUnion fun i =>
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image (continuous_child i)
  have hlt : ∀ w ∈ K, (0 : ℝ) < 1 - ‖w.1‖ := by
    intro w hw
    obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hw
    exact sub_pos.2 (norm_child_fst_lt i (mem_closedBall_zero_iff.1 hu.1)
      (mem_closedBall_zero_iff.1 hu.2))
  obtain ⟨d, hd, hle⟩ := hK.exists_forall_le'
    (continuous_const.sub continuous_fst.norm).continuousOn hlt
  refine ⟨max (1 - d) (1 / 2), ⟨lt_max_of_lt_right (by norm_num),
    max_lt (by linarith) (by norm_num)⟩, fun i u h1 h2 => le_max_of_le_left ?_⟩
  have := hle _ (mem_iUnion.2 ⟨i, u, ⟨mem_closedBall_zero_iff.2 h1,
    mem_closedBall_zero_iff.2 h2⟩, rfl⟩)
  simp only [Pi.sub_apply] at this
  linarith

/-- The long halved child is the outer half of the long child left out. -/
theorem longMap_rootHandle {R T : ℝ} {n : ℕ} (hR : 0 < R) (hT : R ≤ T) (i : Fin n × Bool)
    {z : ℂ × ℂ} (h1 : ‖z.1‖ ≤ 1) (h2 : ‖z.2‖ ≤ T) :
    longMap R (rootHandle n i) z = longMap R (child n i) ((1 / 2 : ℝ) • z.1, z.2) := by
  refine injective_handleShrink (T := T) hR hT ?_
  rw [handleShrink_longMap hR hT (isLevelled_rootHandle i) h1 h2,
    handleShrink_longMap hR hT (isLevelled_child i) (z := ((1 / 2 : ℝ) • z.1, z.2)) ?_ h2]
  · rfl
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith

section Parts

variable {R T a₀ : ℝ} {n : ℕ} {i i' : Fin n × Bool} {x x' : ℝ × ℝ × ℂ}

theorem isCompact_shrunkRoom (hR : 0 < R) : IsCompact (shrunkRoom R T n) :=
  ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 T)).of_isClosed_subset
    (((isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_le continuous_snd.norm continuous_const)).inter
        ((isCompact_stageRoom n).isClosed.preimage (continuous_handleShrink hR)))
    fun _ hz => ⟨mem_closedBall_zero_iff.2 hz.1.1, mem_closedBall_zero_iff.2 hz.1.2⟩

theorem norm_childAnnulus (hx : x ∈ annulusBox T) :
    ‖(childAnnulus x).1‖ = 1 - x.2.1 / 2 ∧ ‖(childAnnulus x).1‖ ≤ 1 ∧
      ‖(childAnnulus x).2‖ ≤ T := by
  have h : ‖(childAnnulus x).1‖ = 1 - x.2.1 / 2 :=
    norm_circlePoint_smul (by linarith [hx.2.1.2]) _
  exact ⟨h, by linarith [hx.2.1.1], mem_closedBall_zero_iff.1 hx.2.2⟩

theorem continuousOn_childCollar (hR : 0 < R) :
    ContinuousOn (childCollar R i) (annulusBox T) := by
  refine ((isHandleMap_child i).isLong hR).continuousOn.comp ?_ fun x hx => ?_
  · exact (((continuous_const.sub (continuous_snd.fst.div_const 2)).smul
      (continuous_circlePoint.comp continuous_fst)).prodMk continuous_snd.snd).continuousOn
  · exact (norm_childAnnulus hx).2.1

/-- The shrink sends the annulus of a child into the child. -/
theorem handleShrink_childCollar (hR : 0 < R) (hT : R ≤ T) (hx : x ∈ annulusBox T) :
    handleShrink R T (childCollar R i x) = child n i (handleShrink R T (childAnnulus x)) ∧
      handleShrink R T (childAnnulus x) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 := by
  obtain ⟨-, h1, h2⟩ := norm_childAnnulus hx
  obtain ⟨h3, h4⟩ := handle_bound (mapsTo_handleShrink hR hT h1 h2)
  exact ⟨handleShrink_longMap hR hT (isLevelled_child i) h1 h2,
    mem_closedBall_zero_iff.2 h3, mem_closedBall_zero_iff.2 h4⟩

theorem norm_childCollar_fst_le (hR : 0 < R) (hT : R ≤ T)
    (ha : ∀ i, ∀ u : ℂ × ℂ, ‖u.1‖ ≤ 1 → ‖u.2‖ ≤ 1 → ‖(child n i u).1‖ ≤ a₀)
    (hx : x ∈ annulusBox T) : ‖(childCollar R i x).1‖ ≤ a₀ := by
  obtain ⟨he, h1, h2⟩ := handleShrink_childCollar (i := i) hR hT hx
  show ‖(handleShrink R T (childCollar R i x)).1‖ ≤ a₀
  rw [he]
  exact ha i _ (mem_closedBall_zero_iff.1 h1) (mem_closedBall_zero_iff.1 h2)

/-- At depth `0` the annulus of a child lies in the shrunk room. -/
theorem childCollar_mem_shrunkRoom_iff (hR : 0 < R) (hT : R ≤ T) (hx : x ∈ annulusBox T) :
    childCollar R i x ∈ shrunkRoom R T n ↔ x.2.1 = 0 := by
  obtain ⟨he, h3, h4⟩ := handleShrink_childCollar (i := i) hR hT hx
  obtain ⟨h0, h1, h2⟩ := norm_childAnnulus hx
  refine ⟨fun hm => ?_, fun hl => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · have hm' : child n i (handleShrink R T (childAnnulus x)) ∈ stageRoom n := he ▸ hm.2
    have := norm_fst_eq_one_of_mem_stageRoom i (mem_closedBall_zero_iff.1 h3)
      (mem_closedBall_zero_iff.1 h4) hm'
    change ‖(childAnnulus x).1‖ = 1 at this
    linarith
  · show ‖(handleShrink R T (childCollar R i x)).1‖ ≤ 1
    rw [he]
    exact (norm_child_fst_lt i (mem_closedBall_zero_iff.1 h3) (mem_closedBall_zero_iff.1 h4)).le
  · have hm := (isHandleMap_child i).max_longMap hR (z := childAnnulus x) h1
    calc ‖(childCollar R i x).2‖ ≤ max R ‖(childCollar R i x).2‖ := le_max_right _ _
      _ = max R ‖(childAnnulus x).2‖ := hm.1
      _ ≤ T := max_le hT h2
  · show handleShrink R T (childCollar R i x) ∈ stageRoom n
    obtain ⟨w, hw, hwe⟩ := exists_stage_eq i (z := handleShrink R T (childAnnulus x))
      (show ‖(childAnnulus x).1‖ = 1 by linarith) (mem_closedBall_zero_iff.1 h4)
    rw [he]
    exact Or.inr (mem_iUnion.2 ⟨i.1, w, hw, hwe⟩)

theorem childCollar_eq_iff (hR : 0 < R) (hT : R ≤ T) (hx : x ∈ annulusBox T)
    (hx' : x' ∈ annulusBox T) :
    childCollar R i x = childCollar R i' x' ↔
      i = i' ∧ (x.2 = x'.2 ∧ ∃ m : ℤ, x'.1 = x.1 + m) := by
  refine ⟨fun he => ?_, ?_⟩
  · obtain ⟨h, hu⟩ := handleShrink_childCollar (i := i) hR hT hx
    obtain ⟨h', hu'⟩ := handleShrink_childCollar (i := i') hR hT hx'
    rw [he] at h
    obtain rfl : i = i' := by_contra fun hne => disjoint_left.1 (disjoint_child hne)
      ⟨_, hu, rfl⟩ ⟨_, hu', (h.symm.trans h').symm⟩
    have hz := injective_handleShrink hR hT (injOn_child i hu hu' (h.symm.trans h'))
    obtain ⟨hc, hb⟩ := Prod.ext_iff.1 hz
    have hl : x.2.1 = x'.2.1 := by
      have := congrArg norm hc
      rw [(norm_childAnnulus hx).1, (norm_childAnnulus hx').1] at this
      linarith
    simp only [childAnnulus, ← hl] at hc
    obtain ⟨m, hm⟩ := circlePoint_eq_circlePoint_iff.1
      (smul_right_injective ℂ (show (1 - x.2.1 / 2 : ℝ) ≠ 0 by linarith [hx.2.1.2]) hc)
    exact ⟨rfl, Prod.ext hl hb, m, by linarith⟩
  · rintro ⟨rfl, he, m, hm⟩
    simp only [childCollar, childAnnulus, he, hm]
    rw [show circlePoint (x.1 + m) = circlePoint x.1 from
      circlePoint_eq_circlePoint_iff.2 ⟨-m, by push_cast; ring⟩]

theorem norm_rimRing {y : ℂ × ℝ × ℂ} (hy : y ∈ rimBox T) :
    ‖y.1‖ = 1 ∧ ‖(rimRing y).1‖ = 1 + y.2.1 := by
  have ha := mem_sphere_zero_iff_norm.1 hy.1
  refine ⟨ha, ?_⟩
  show ‖(1 + y.2.1 : ℝ) • y.1‖ = _
  rw [norm_smul, ha, mul_one, Real.norm_of_nonneg (by linarith [hy.2.1.1])]

theorem rimRing_injOn : InjOn rimRing (rimBox T) := by
  intro y hy y' hy' he
  obtain ⟨hc, hb⟩ := Prod.ext_iff.1 he
  have hl : y.2.1 = y'.2.1 := by
    linarith [congrArg norm hc, (norm_rimRing hy).2, (norm_rimRing hy').2]
  change ((1 + y.2.1 : ℝ) • y.1 : ℂ) = (1 + y'.2.1 : ℝ) • y'.1 at hc
  rw [hl] at hc
  exact Prod.ext (smul_right_injective ℂ
    (show (1 + y'.2.1 : ℝ) ≠ 0 by linarith [hy'.2.1.1]) hc) (Prod.ext hl hb)

theorem rimRing_mem_shrunkRoom_iff (hR : 0 < R) (hT : R ≤ T) {y : ℂ × ℝ × ℂ}
    (hy : y ∈ rimBox T) : rimRing y ∈ shrunkRoom R T n ↔ y.2.1 = 0 := by
  obtain ⟨ha, hn⟩ := norm_rimRing hy
  have hb := mem_closedBall_zero_iff.1 hy.2.2
  refine ⟨fun hm => by linarith [hm.1.1, hy.2.1.1], fun hl => ?_⟩
  have he : rimRing y = (y.1, y.2.2) := by simp [rimRing, hl]
  rw [he]
  obtain ⟨-, h4⟩ := handle_bound (mapsTo_handleShrink (z := (y.1, y.2.2)) hR hT ha.le hb)
  refine ⟨⟨ha.le, hb⟩, Or.inl ?_⟩
  rw [planar_eq]
  refine ⟨⟨mem_closedBall_zero_iff.2 ha.le, fun j ⟨w, hw, hwe⟩ => ?_⟩,
    mem_closedBall_zero_iff.2 h4⟩
  exact (norm_parallelDisc_lt j (mem_ball_zero_iff.1 hw).le).ne (hwe ▸ ha)

/-- The stretched model lies in the three parts. -/
theorem rimStretch_mem_parts (hR : 0 < R) (hT : R ≤ T) (ha₀ : 0 < a₀) (ha₁ : a₀ < 1)
    (ha : ∀ i, ∀ u : ℂ × ℂ, ‖u.1‖ ≤ 1 → ‖u.2‖ ≤ 1 → ‖(child n i u).1‖ ≤ a₀) {z : ℂ × ℂ}
    (hz : z ∈ blockDom R T (rootHandle n)) :
    (rimStretch a₀ z.1, z.2) ∈ shrunkRoom R T n ∨
      (∃ i : Fin n × Bool, ∃ x ∈ annulusBox T, childCollar R i x = (rimStretch a₀ z.1, z.2)) ∨
        ∃ x ∈ rimBox T, rimRing x = (rimStretch a₀ z.1, z.2) := by
  obtain ⟨⟨hz1, hz2⟩, hz⟩ := hz
  have hn := norm_rimStretch ha₀ ha₁ z.1
  set w := rimStretch a₀ z.1 with hw
  rcases lt_or_ge ‖w‖ 1 with h1 | h1
  swap
  · have hnum : max 0 (‖z.1‖ - a₀) / (1 - a₀) ≤ 1 := by
      rw [div_le_one (sub_pos.2 ha₁)]
      exact max_le (by linarith) (by linarith)
    refine Or.inr (Or.inr ⟨((‖w‖⁻¹ : ℝ) • w, ‖w‖ - 1, z.2),
      ⟨?_, ⟨by linarith, by linarith⟩, mem_closedBall_zero_iff.2 hz2⟩, Prod.ext ?_ rfl⟩)
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (by linarith)]
    · show (1 + (‖w‖ - 1) : ℝ) • (‖w‖⁻¹ • w) = w
      rw [add_sub_cancel, smul_inv_smul₀ (by linarith : ‖w‖ ≠ 0)]
  by_cases hs : handleShrink R T (w, z.2) ∈ stageRoom n
  · exact Or.inl ⟨⟨h1.le, hz2⟩, hs⟩
  obtain ⟨i, u, hu1, hu2, hu⟩ := (mem_stageRoom_or_child n
    (mapsTo_handleShrink (z := (w, z.2)) hR hT h1.le hz2)).resolve_left hs
  have hle : ‖z.1‖ ≤ a₀ := by
    by_contra hlt
    have := ha i u hu1 hu2
    rw [hu] at this
    change ‖w‖ ≤ a₀ at this
    linarith [div_nonneg (le_max_left 0 (‖z.1‖ - a₀)) (sub_nonneg.2 ha₁.le)]
  have hσz : (w, z.2) = z := Prod.ext (rimStretch_of_le hle) rfl
  rw [hσz] at hu
  obtain ⟨q, hq1, hq2, rfl⟩ := exists_handleShrink_eq hR hT (mem_handle hu1 hu2)
  rw [← hq1] at hu1
  have hzq : longMap R (child n i) q = z := by
    refine injective_handleShrink (T := T) hR hT ?_
    rw [handleShrink_longMap hR hT (isLevelled_child i) hu1 hq2, hu]
  have hhalf : 1 / 2 ≤ ‖q.1‖ := by
    by_contra hlt
    refine hz (mem_iUnion.2 ⟨i, ((2 : ℝ) • q.1, q.2), ?_, ?_⟩)
    · show ‖(2 : ℝ) • q.1‖ < 1
      rw [norm_smul, Real.norm_two]
      linarith
    rw [longMap_rootHandle hR hT i (z := ((2 : ℝ) • q.1, q.2)) ?_ hq2, smul_smul]
    · norm_num [hzq]
    · rw [norm_smul, Real.norm_two]
      linarith
  obtain ⟨s, hs', hse⟩ := exists_circlePoint_eq (a := (‖q.1‖⁻¹ : ℝ) • q.1)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)])
  refine Or.inr (Or.inl ⟨i, (s, 2 * (1 - ‖q.1‖), q.2),
    ⟨hs', ⟨by linarith, by linarith⟩, mem_closedBall_zero_iff.2 hq2⟩, ?_⟩)
  rw [hσz, ← hzq]
  refine congrArg (longMap R (child n i)) (Prod.ext ?_ rfl)
  show (1 - 2 * (1 - ‖q.1‖) / 2 : ℝ) • circlePoint s = q.1
  rw [hse, show (1 - 2 * (1 - ‖q.1‖) / 2 : ℝ) = ‖q.1‖ by ring,
    smul_inv_smul₀ (by linarith : ‖q.1‖ ≠ 0)]

end Parts

/-! ## The collars in a frame -/

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {n : ℕ} {D : ℂ × ℂ → M} {e : ℝ} {C : Fin n → Bool → ℂ × ℂ → M} {c : Bool → ℝ}
  {φ : Bool → ℝ → ℝ} {S : Set M} {N : M × ℂ → M} {κ η R T : ℝ}

/-- A point near the sockets has one socket coordinate on each of the crossing sockets. -/
theorem StageEmbedding.IsStageFrame.socket_cases (hF : IsStageFrame J D e C c φ S N κ)
    {i j : Fin n} {ε ε' : Bool} {p q : ℂ × ℂ} (hp1 : |p.1.im| ≤ κ) (hp2 : ‖p.2‖ ≤ κ)
    (hq1 : |q.1.im| ≤ κ) (hq2 : ‖q.2‖ ≤ κ) (he : C i ε p = C j ε' q) :
    i = j ∧ (ε = ε' → p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m) ∧ (ε ≠ ε' → p.2.re = -q.2.re) := by
  have hpe : C i ε p = N (C i ε (p.1, 0), socketFibre ε p.2) := by
    rw [hF.socket_eq i ε p.1 _ hp1 (by rwa [norm_socketFibre]), socketFibre_socketFibre]
  have hqe : C j ε' q = N (C j ε' (q.1, 0), socketFibre ε' q.2) := by
    rw [hF.socket_eq j ε' q.1 _ hq1 (by rwa [norm_socketFibre]), socketFibre_socketFibre]
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hF.injOn
    ⟨hF.socket_mem i ε _ hp1, mem_closedBall_zero_iff.2 (by rwa [norm_socketFibre])⟩
    ⟨hF.socket_mem j ε' _ hq1, mem_closedBall_zero_iff.2 (by rwa [norm_socketFibre])⟩
    (hpe.symm.trans (he.trans hqe)))
  obtain rfl : i = j := by_contra fun hij => hF.disjoint i j hij ε ε' _ _ hp1 hq1 h1
  refine ⟨rfl, fun hεε => ?_, fun hεε => ?_⟩
  · subst hεε
    obtain ⟨h3, h4⟩ := (((hF.crossing i).isTube ε).eq_iff p q).1 he
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 h4
    simp only [zsmul_eq_mul, mul_one] at hm
    exact ⟨h3, m, by rw [hm]; ring⟩
  · have h3 := congrArg Complex.re h2
    cases ε <;> cases ε' <;> simp [socketFibre, holeLevel] at h3 hεε ⊢ <;> linarith

/-- Thin fibres of the disc near its rim have one coordinate. -/
theorem StageEmbedding.IsStageFrame.rim_injective (hF : IsStageFrame J D e C c φ S N κ)
    (hDi : InjOn (fun x => D (x, 0)) {x | 1 - κ ≤ ‖x‖ ∧ ‖x‖ ≤ 1}) {x x' v v' : ℂ}
    (hx : |‖x‖ - 1| ≤ κ) (hv : ‖v‖ ≤ κ) (hx' : 1 - κ ≤ ‖x'‖ ∧ ‖x'‖ ≤ 1) (hv' : ‖v'‖ ≤ κ)
    (h : D (x, v) = D (x', v')) : x = x' ∧ v = v' := by
  have hflip : ∀ w : ℂ, ‖(⟨w.re, e * w.im⟩ : ℂ)‖ = ‖w‖ ∧
      (⟨w.re, e * (e * w.im)⟩ : ℂ) = w := fun w => by
    have he : e * e = 1 := by rw [← abs_mul_abs_self, hF.abs_sign, one_mul]
    refine ⟨?_, Complex.ext rfl (by simp [← mul_assoc, he])⟩
    rw [Complex.norm_def, Complex.norm_def, Complex.normSq_mk, Complex.normSq_apply,
      mul_mul_mul_comm, he, one_mul]
  obtain ⟨hS, hN⟩ := hF.rim_eq x' hx'.1 hx'.2
  have hN' : N (D (x', 0), ⟨v'.re, e * v'.im⟩) = D (x', v') := by
    rw [hN _ ((hflip v').1.trans_le hv'), (hflip v').2]
  obtain ⟨hx1, hs⟩ := hF.rim_unique _ hS x v _ hx hv ((hflip v').1.trans_le hv')
    (hN'.trans h.symm)
  obtain rfl : x = x' := (hDi hx' ⟨by linarith [(abs_le.1 hx).1], hx1⟩ hs).symm
  obtain ⟨hS, hN⟩ := hF.rim_eq x hx'.1 hx'.2
  have hN'' : N (D (x, 0), ⟨v.re, e * v.im⟩) = D (x, v) := by
    rw [hN _ ((hflip v).1.trans_le hv), (hflip v).2]
  obtain ⟨-, h2⟩ := Prod.ext_iff.1 (hF.injOn
    ⟨hS, mem_closedBall_zero_iff.2 ((hflip v).1.trans_le hv)⟩
    ⟨hS, mem_closedBall_zero_iff.2 ((hflip v').1.trans_le hv')⟩
    (hN''.trans (h.trans hN'.symm)))
  refine ⟨rfl, ?_⟩
  rw [← (hflip v).2, ← (hflip v').2]
  simp only [Complex.mk.injEq] at h2
  rw [h2.1, h2.2]

/-- The collars of the sockets are one to one. -/
theorem StageEmbedding.IsStageFrame.socketAnnulus_eq_iff (hF : IsStageFrame J D e C c φ S N κ)
    (hR : 0 < R) (hT : R ≤ T) (hη : 0 < η) (hκ : 3 * η ≤ κ) {i i' : Fin n × Bool}
    {x x' : ℝ × ℝ × ℂ} (hx : x ∈ annulusBox T) (hx' : x' ∈ annulusBox T) :
    C i.1 i.2 (socketAnnulus η e R T x) = C i'.1 i'.2 (socketAnnulus η e R T x') ↔
      i = i' ∧ (x.2 = x'.2 ∧ ∃ m : ℤ, x'.1 = x.1 + m) := by
  refine ⟨fun he => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := norm_socketAnnulus (η := η) hR hT hη.le hF.abs_sign hx.2.1
      (mem_closedBall_zero_iff.1 hx.2.2)
    obtain ⟨h1', h2'⟩ := norm_socketAnnulus (η := η) hR hT hη.le hF.abs_sign hx'.2.1
      (mem_closedBall_zero_iff.1 hx'.2.2)
    obtain ⟨hij, hsame, hdiff⟩ := hF.socket_cases (p := socketAnnulus η e R T x)
      (q := socketAnnulus η e R T x') (by linarith) (by linarith) (by linarith) (by linarith) he
    by_cases hεε : i.2 = i'.2
    swap
    · have hd := hdiff hεε
      change η * (1 + x.2.1) = -(η * (1 + x'.2.1)) at hd
      linarith [mul_nonneg hη.le hx.2.1.1, mul_nonneg hη.le hx'.2.1.1]
    obtain rfl : i = i' := Prod.ext hij hεε
    obtain ⟨hp2, m, hm⟩ := hsame rfl
    simp only [socketAnnulus, Complex.mk.injEq] at hp2
    have hre := congrArg Complex.re hm
    have him := congrArg Complex.im hm
    simp only [socketAnnulus, Complex.add_re, Complex.add_im, Complex.intCast_re,
      Complex.intCast_im, add_zero] at hre him
    have hl : x.2.1 = x'.2.1 := add_left_cancel (mul_left_cancel₀ hη.ne' hp2.1)
    have hfib : socketAnnulusFibre e R T x = socketAnnulusFibre e R T x' :=
      Complex.ext (mul_left_cancel₀ hη.ne' him.symm) (mul_left_cancel₀ hη.ne' hp2.2)
    simp only [socketAnnulusFibre, stageFibre, Complex.mk.injEq] at hfib
    have he0 : e ≠ 0 := fun e0 => by have := hF.abs_sign; simp [e0] at this
    rw [← hl] at hfib
    exact ⟨rfl, Prod.ext hl (shrinkBlend_smul_injective hR hT hx.2.1
      (Complex.ext (mul_left_cancel₀ he0 hfib.2) hfib.1)), m, hre⟩
  · rintro ⟨rfl, he, m, hm⟩
    refine (((hF.crossing i.1).isTube i.2).eq_iff _ _).2 ⟨?_, ?_⟩
    · simp [socketAnnulus, socketAnnulusFibre, he]
    · refine AddSubgroup.mem_zmultiples_iff.2 ⟨m, ?_⟩
      apply Complex.ext <;> simp [socketAnnulus, socketAnnulusFibre, he, hm]

/-- The collar of the rim is one to one. -/
theorem StageEmbedding.IsStageFrame.rimAnnulus_eq_iff (hF : IsStageFrame J D e C c φ S N κ)
    (hDi : InjOn (fun x => D (x, 0)) {x | 1 - κ ≤ ‖x‖ ∧ ‖x‖ ≤ 1})
    (hR : 0 < R) (hT : R ≤ T) (hη : 0 < η) (hκ : η ≤ κ) (hη1 : η < 1) {x x' : ℂ × ℝ × ℂ}
    (hx : x ∈ rimBox T) (hx' : x' ∈ rimBox T) :
    D (rimAnnulus η R T x) = D (rimAnnulus η R T x') ↔ x = x' := by
  refine ⟨fun he => ?_, fun he => by rw [he]⟩
  obtain ⟨h1, h2⟩ := norm_rimAnnulus hR hT hη.le hη1.le (mem_sphere_zero_iff_norm.1 hx.1) hx.2.1
    (mem_closedBall_zero_iff.1 hx.2.2)
  obtain ⟨h1', h2'⟩ := norm_rimAnnulus hR hT hη.le hη1.le (mem_sphere_zero_iff_norm.1 hx'.1)
    hx'.2.1 (mem_closedBall_zero_iff.1 hx'.2.2)
  obtain ⟨hc, hv⟩ := hF.rim_injective hDi
    (x := (rimAnnulus η R T x).1) (x' := (rimAnnulus η R T x').1)
    (by rw [abs_le]; constructor <;>
      linarith [mul_nonneg hη.le hx.2.1.1, mul_le_of_le_one_right hη.le hx.2.1.2])
    (h2.trans hκ)
    ⟨by linarith [mul_nonneg hη.le hx'.2.1.1], by linarith [mul_le_of_le_one_right hη.le hx'.2.1.2]⟩
    (h2'.trans hκ) he
  have hl : x.2.1 = x'.2.1 := by
    have := congrArg norm hc
    rw [h1, h1'] at this
    exact mul_left_cancel₀ hη.ne' (by linarith)
  simp only [rimAnnulus, ← hl] at hc hv
  exact Prod.ext (smul_right_injective ℂ
    (show (1 - η + η * x.2.1 : ℝ) ≠ 0 by linarith [mul_nonneg hη.le hx.2.1.1]) hc)
    (Prod.ext hl (shrinkBlend_smul_injective hR hT hx.2.1
      (mul_left_cancel₀ (circlePoint_ne_zero _) (smul_right_injective ℂ hη.ne' hv))))

/-- The collar of the rim misses the sockets. -/
theorem StageEmbedding.IsStageFrame.rimAnnulus_ne_socket (hF : IsStageFrame J D e C c φ S N κ)
    {j : Fin n} {ε : Bool} {p : ℂ × ℂ} {x v : ℂ} (hp1 : |p.1.im| ≤ κ) (hp2 : ‖p.2‖ ≤ κ)
    (hx : |‖x‖ - 1| ≤ κ) (hv : ‖v‖ ≤ κ) : C j ε p ≠ D (x, v) := by
  intro he
  have hN : N (C j ε (p.1, 0), socketFibre ε p.2) = D (x, v) := by
    rw [hF.socket_eq j ε p.1 _ hp1 (by rwa [norm_socketFibre]), socketFibre_socketFibre]
    exact he
  obtain ⟨-, hs⟩ := hF.rim_unique _ (hF.socket_mem j ε p.1 hp1) x v _ hx hv
    (by rwa [norm_socketFibre]) hN
  exact hF.rim_socket j ε p.1 x hp1 hx hs

end DiscEmbedding
