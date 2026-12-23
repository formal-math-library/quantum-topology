import Canon.Lemmas.DiscEmbedding.Grope.PairTube.Sockets
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.Frame
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.PairedPhase

/-!
# The pieces of a stage of paired discs

The stage of a disc consists of the disc outside the holes and the tubes.  Given a phase, each
piece has coordinates across it which agree at the feet and which, on the sockets, are theirs.

## Main results

* `DiscEmbedding.PairedDiscs.exists_socketBase_meridian`,
  `DiscEmbedding.PairedDiscs.exists_socketBase_longitude`: the sockets in these coordinates.
* `DiscEmbedding.PairedDiscs.stagePiece_zero_cases`: how the pieces meet.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff ComplexConjugate Topology

noncomputable section

namespace DiscEmbedding

namespace StageEmbedding

open OpenPartialHomeomorph

theorem univBall_zero_eq_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {δ : ℝ} (hδ : 0 < δ) (v : E) : univBall 0 δ v = (δ * (√(1 + ‖v‖ ^ 2))⁻¹) • v := by
  simp [univBall, hδ, univUnitBall_apply, unitBallBall, smul_smul]

theorem univBall_zero_mul {δ : ℝ} (hδ : 0 < δ) {u : ℂ} (hu : ‖u‖ = 1) (v : ℂ) :
    univBall (0 : ℂ) δ (u * v) = u * univBall (0 : ℂ) δ v := by
  rw [univBall_zero_eq_smul hδ, univBall_zero_eq_smul hδ, norm_mul, hu, one_mul, mul_smul_comm]

theorem univBall_zero_neg {δ : ℝ} (hδ : 0 < δ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E) : univBall (0 : E) δ (-v) = -univBall (0 : E) δ v := by
  rw [univBall_zero_eq_smul hδ, univBall_zero_eq_smul hδ, norm_neg, smul_neg]

theorem norm_univBall_zero_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E) : ‖univBall (0 : E) δ v‖ ≤ ‖v‖ := by
  rw [univBall_zero_eq_smul hδ, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_of_le_one_left (norm_nonneg v) (mul_le_one₀ hδ1 (by positivity) ?_)
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith [norm_nonneg v]))

/-- Between the squeezed fibre coordinate, for `l = 0`, and the given one, for `l = 1`. -/
def blendSqueeze (δ l : ℝ) (v : ℂ) : ℂ := (1 - l) • univBall (0 : ℂ) δ v + l • v

theorem continuous_blendSqueeze (δ : ℝ) :
    Continuous fun q : ℝ × ℂ => blendSqueeze δ q.1 q.2 := by
  unfold blendSqueeze
  exact ((continuous_const.sub continuous_fst).smul
    ((continuous_univBall _ _).comp continuous_snd)).add (continuous_fst.smul continuous_snd)

theorem blendSqueeze_zero (δ : ℝ) (v : ℂ) : blendSqueeze δ 0 v = univBall (0 : ℂ) δ v := by
  simp [blendSqueeze]

theorem norm_blendSqueeze_le {δ l : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hl : l ∈ Icc (0 : ℝ) 1)
    (v : ℂ) : ‖blendSqueeze δ l v‖ ≤ ‖v‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hl.1, Real.norm_of_nonneg (sub_nonneg.2 hl.2)]
  nlinarith [mul_le_mul_of_nonneg_left (norm_univBall_zero_le hδ hδ1 v) (sub_nonneg.2 hl.2)]

theorem blendSqueeze_injective {δ l : ℝ} (hδ : 0 < δ) (hl : l ∈ Icc (0 : ℝ) 1) :
    Injective (blendSqueeze δ l) := by
  intro a b he
  have hf : ∀ v : ℂ,
      blendSqueeze δ l v = ((1 - l) * (δ * (√(1 + ‖v‖ ^ 2))⁻¹) + l) • v := fun v => by
    simp only [blendSqueeze, univBall_zero_eq_smul hδ, add_smul, mul_smul]
  have hpos : ∀ r : ℝ, 0 < (1 - l) * (δ * (√(1 + r ^ 2))⁻¹) + l := fun r => by
    have : 0 < δ * (√(1 + r ^ 2))⁻¹ := by positivity
    rcases hl.1.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [hl.2]
  have hmono : ∀ r s : ℝ, 0 ≤ r → r < s →
      ((1 - l) * (δ * (√(1 + r ^ 2))⁻¹) + l) * r <
        ((1 - l) * (δ * (√(1 + s ^ 2))⁻¹) + l) * s := fun r s hr hrs => by
    have h1 : r * √(1 + s ^ 2) < s * √(1 + r ^ 2) := by
      rw [← Real.sqrt_sq hr, ← Real.sqrt_sq (hr.trans hrs.le), ← Real.sqrt_mul (sq_nonneg _),
        ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr, Real.sqrt_sq (hr.trans hrs.le)]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have h2 : (√(1 + r ^ 2))⁻¹ * r < (√(1 + s ^ 2))⁻¹ * s := by
      rw [inv_mul_eq_div, inv_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      exact h1
    rcases hl.2.eq_or_lt with h | h
    · rw [h]; linarith
    · nlinarith [mul_lt_mul_of_pos_left h2 (mul_pos (sub_pos.2 h) hδ),
        mul_le_mul_of_nonneg_left hrs.le hl.1]
  rw [hf, hf] at he
  have hn := congrArg norm he
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (hpos _).le, Real.norm_of_nonneg (hpos _).le] at hn
  have hab : ‖a‖ = ‖b‖ := by
    rcases lt_trichotomy ‖a‖ ‖b‖ with h | h | h
    · exact absurd hn (hmono _ _ (norm_nonneg a) h).ne
    · exact h
    · exact absurd hn.symm (hmono _ _ (norm_nonneg b) h).ne
  rw [hab] at he
  exact smul_right_injective ℂ (hpos _).ne' he

/-- How round the fibres are: not at all away from the rim, fully near it. -/
def rimWeight (r : ℝ) (x : ℂ) : ℝ := max 0 (min 1 ((‖x‖ - (1 - r / 2)) * (4 / r)))

theorem rimWeight_mem (r : ℝ) (x : ℂ) : rimWeight r x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem rimWeight_eq_zero {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : ‖x‖ ≤ 1 - r / 2) :
    rimWeight r x = 0 :=
  max_eq_left (min_le_of_right_le (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))

theorem rimWeight_eq_one {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : 1 - r / 4 ≤ ‖x‖) :
    rimWeight r x = 1 := by
  have h : 1 ≤ (‖x‖ - (1 - r / 2)) * (4 / r) := by
    calc (1 : ℝ) = r / 4 * (4 / r) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [rimWeight, min_eq_left h, max_eq_right zero_le_one]

/-- The parameters of a tube. -/
def pieceBox : Set ℂ := Icc 0 1 ×ℂ Icc (-1) 1

/-- The side of a foot on which the disc has the coordinate of the tube. -/
def footSign (b : Bool) : ℂ := if b then 1 else -1

end StageEmbedding

namespace PairedDiscs

open StageEmbedding PairTube StageHandle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  (P : PairedDiscs J M ι) {ε δ : ℝ} {i : ι} {n : ℕ} {k : (ι × ℂ) × (ι × ℂ)}

/-- The place in the sheet with the holes of a point of a tube near its end `b`. -/
def footPlace (ε : ℝ) (k : (ι × ℂ) × (ι × ℂ)) (b : Bool) (z : ℂ) : ℂ :=
  k.1.2 + (endShift P.halfLength b +
    polarPoint (ε * (1 + z.im ^ 2), if b then z.re else -z.re - 1 / 2))

theorem continuous_footPlace (ε : ℝ) (k : (ι × ℂ) × (ι × ℂ)) (b : Bool) :
    Continuous (P.footPlace ε k b) := by
  refine continuous_const.add (continuous_const.add (contDiff_polarPoint.continuous.comp ?_))
  refine (by fun_prop : Continuous fun z : ℂ => ε * (1 + z.im ^ 2)).prodMk ?_
  cases b <;> simp <;> fun_prop

theorem norm_footPlace_sub (hε : 0 < ε) (k : (ι × ℂ) × (ι × ℂ)) (b : Bool) (z : ℂ) :
    ‖P.footPlace ε k b z - (k.1.2 + endShift P.halfLength b)‖ = ε * (1 + z.im ^ 2) := by
  rw [footPlace, ← add_assoc, add_sub_cancel_left, norm_polarPoint (q := (_, _)) (by positivity)]

/-- Near its ends a tube is the disc with the holes. -/
theorem tubeMap_foot (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) (h : k ∈ P.couples) (b : Bool)
    {z w : ℂ} (hz : 3 / 4 < if b then z.im else -z.im) (hz' : |z.im| ≤ 1)
    (hw : ‖w‖ < P.radius) :
    P.tubeMap ε k (z, w) = P.toFun k.1.1 (P.footPlace ε k b z, footSign b * w) := by
  have hsq : z.im ^ 2 ≤ 1 := by nlinarith [abs_nonneg z.im, sq_abs z.im]
  have hρ : ∀ θ : ℝ, ‖polarPoint (ε * (1 + z.im ^ 2), θ)‖ < P.radius := fun θ => by
    rw [norm_polarPoint (q := (_, _)) (by positivity)]
    dsimp only
    nlinarith
  obtain ⟨hb, hs⟩ := P.mem_pairs k h b
  have hp := P.plumbed _ hb (polarPoint (ε * (1 + z.im ^ 2), if b then z.re else -z.re - 1 / 2))
    (footSign b * w) (hρ _) (by cases b <;> simpa [footSign] using hw)
  rw [hs] at hp
  cases b
  · simp only [Bool.false_eq_true, if_false] at hz hp
    rw [tubeMap, tubeModel_of_lt_neg _ _ (p := (z, w)) (show z.im < -(3 / 4) by linarith)]
    have hconj : conj (polarPoint (ε * (1 + z.im ^ 2), -z.re - 1 / 2)) =
        polarPoint (ε * (1 + z.im ^ 2), z.re + 1 / 2) := by
      rw [polarPoint, polarPoint, map_mul, conj_ofReal, circlePoint, circlePoint, ← exp_conj]
      simp [Complex.conj_ofNat]
      left
      congr 1
      ring
    simp only [endPair, endShift, sheetFlip, footSign, Bool.false_eq_true, if_false, hconj] at hp
    simp only [footPlace, footSign, endShift, Bool.false_eq_true, if_false, ← add_assoc]
    simp [← add_assoc, sub_eq_add_neg] at hp ⊢
    exact hp.symm
  · simp only [if_true] at hz hp
    rw [tubeMap, tubeModel_of_three_quarters_lt _ _ (p := (z, w)) hz]
    simp only [endPair, endShift, sheetFlip, footSign, if_true] at hp
    simp only [footPlace, footSign, endShift, if_true, ← add_assoc]
    simp [← add_assoc] at hp ⊢
    exact hp.symm

/-- A point within a radius of a centre and two radii of a tube from it is kept. -/
theorem add_endShift_mem_kept (hεr : 2 * ε ≤ P.radius) (h : k ∈ P.couples) (b : Bool) {a : ℂ}
    (ha : 2 * ε ≤ ‖a‖) (ha' : ‖a‖ ≤ P.radius) :
    k.1.2 + endShift P.halfLength b + a ∈ P.kept ε k.1.1 := by
  have hl := P.radius_lt_halfLength h
  refine ⟨by linarith [norm_add_le (k.1.2 + endShift P.halfLength b) a,
    norm_add_le k.1.2 (endShift P.halfLength b), norm_endShift P.halfLength_pos.le b,
    (P.norm_couples k h).1], fun k' h' hi b' => ?_⟩
  by_cases hk : k' = k
  · subst hk
    by_cases hb : b' = b
    · rw [hb, add_sub_cancel_left]; exact ha
    · rw [show k'.1.2 + endShift P.halfLength b + a - (k'.1.2 + endShift P.halfLength b') =
        (endShift P.halfLength b - endShift P.halfLength b') + a by ring]
      have h2 : ‖endShift P.halfLength b - endShift P.halfLength b'‖ = 2 * P.halfLength := by
        have e : ‖(P.halfLength : ℂ) + P.halfLength‖ = 2 * P.halfLength := by
          rw [← two_mul, norm_mul, norm_real, Real.norm_of_nonneg P.halfLength_pos.le]
          norm_num
        cases b <;> cases b'
        · exact absurd rfl hb
        · simp only [endShift, Bool.false_eq_true, if_false, if_true]
          rw [← norm_neg, ← e]
          ring_nf
        · simp only [endShift, Bool.false_eq_true, if_false, if_true, sub_neg_eq_add]
          exact e
        · exact absurd rfl hb
      linarith [norm_sub_le_norm_add (endShift P.halfLength b - endShift P.halfLength b') a]
  · refine le_trans ?_ (abs_im_le_norm _)
    have h5 := (P.rows k' h' k h).1 hi hk
    simp only [sub_im, add_im, im_endShift, add_zero] at h5 ⊢
    rw [abs_sub_comm] at h5
    have h6 := abs_im_le_norm a
    have h7 := abs_sub_abs_le_abs_sub (k.1.2.im - k'.1.2.im) (-a.im)
    rw [abs_neg, sub_neg_eq_add, show k.1.2.im - k'.1.2.im + a.im =
      k.1.2.im + a.im - k'.1.2.im by ring] at h7
    linarith

/-- A point of the band is outside any holes no wider than its reach. -/
theorem sheetBand_mem_kept (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (h : k ∈ P.couples) {z : ℝ × ℝ}
    (hz : z ∈ bandBox) {ε' : ℝ} (hε' : 2 * ε' ≤ bandReach ε z.1) :
    k.1.2 + sheetBand ε P.halfLength z ∈ P.kept ε' k.1.1 := by
  have hl := P.halfLength_gt hεr hε h
  obtain ⟨him, hin⟩ := P.near_segment hε hεr h
    (Or.inr (mem_image_of_mem (sheetBand ε P.halfLength) hz))
  obtain ⟨hd, hd'⟩ := bandReach_le_norm hε hl hz
  have hK := (bandReach_mem hε hz.1).2
  refine ⟨by linarith [P.radius_pos], fun k' hk hki b => ?_⟩
  by_cases hka : k' = k
  · subst hka
    rw [add_sub_add_left_eq_sub]
    cases b <;> simp [endShift] <;> linarith
  · refine le_trans ?_ (abs_im_le_norm _)
    have h5 := (P.rows k' hk k h).1 hki hka
    simp only [sub_im, add_im, im_endShift, add_zero] at h5 ⊢
    have h7 := abs_sub_abs_le_abs_sub (k.1.2.im - k'.1.2.im)
      (-(sheetBand ε P.halfLength z).im)
    rw [abs_neg, sub_neg_eq_add, show k.1.2.im - k'.1.2.im + (sheetBand ε P.halfLength z).im =
      k.1.2.im + (sheetBand ε P.halfLength z).im - k'.1.2.im by ring] at h7
    rw [abs_sub_comm] at h5
    linarith

/-- The disc outside the holes is embedded. -/
theorem eq_of_kept (hε : 0 < ε) {x y : ℂ} (hx : x ∈ P.kept ε i) (hy : y ∈ P.kept ε i)
    (he : P.toFun i (x, 0) = P.toFun i (y, 0)) : x = y := by
  rcases PlumbedDiscs.eq_cases (mem_closedBall_zero_iff.2 hx.1) (mem_closedBall_zero_iff.2 hy.1)
      (by simpa using P.radius_pos) (by simpa using P.radius_pos) he with
    ⟨-, h, -⟩ | ⟨pq, hpq, ⟨h1, -, h3, -⟩ | ⟨-, h1, h3, -⟩⟩
  · exact h
  all_goals
    obtain ⟨k, hk, b, rfl⟩ := P.exists_couple pq hpq
    exfalso
  · have h4 := hx.2 k hk h1 b
    simp [h3, endPair, sheetFlip_zero] at h4
    linarith
  · have h4 := hy.2 k hk h1 b
    simp [h3, endPair, sheetFlip_zero] at h4
    linarith

/-- The pieces of a stage with their fibre coordinates, for turns `j` and a phase `g`. -/
def stagePiece (ε δ : ℝ) (i : ι) (q : Fin n → {k // k ∈ P.couples}) (j : Fin n → Bool → ℤ)
    (g : ℂ → ℂ) : Option (Fin n) → ℂ × ℂ → M
  | none => fun z =>
      P.toFun i (z.1, g z.1 * -blendSqueeze δ (rimWeight P.radius z.1) (conj z.2))
  | some a => fun z => P.tubeMap ε (q a).1
      (z.1, bandPhase (j a false) z.1.re * -OpenPartialHomeomorph.univBall (0 : ℂ) δ (conj z.2))

/-- The bases of the pieces. -/
def stageBase (ε : ℝ) (i : ι) : Option (Fin n) → Set ℂ
  | none => P.kept ε i
  | some _ => pieceBox

/-- The phases fit the coordinates of the tubes and of the loops. -/
structure IsStagePhase (ε : ℝ) (i : ι) (q : Fin n → {k // k ∈ P.couples})
    (j : Fin n → Bool → ℤ) (g : ℂ → ℂ) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn g (P.kept ε i)
  /-- It has norm one. -/
  norm_eq : ∀ x ∈ P.kept ε i, ‖g x‖ = 1
  /-- It is half a turn near the rim. -/
  rim : ∀ x ∈ P.kept ε i, 1 - P.radius / 2 ≤ ‖x‖ → g x = -1
  /-- At the feet it follows the tubes. -/
  foot : ∀ a b z, |z.im| = 1 →
    g (P.footPlace ε (q a).1 b z) = footSign b * bandPhase (j a false) z.re
  /-- Along the bands it follows the loops. -/
  band : ∀ a, ∀ z ∈ bandBox, z.1 ∈ Icc (1 / 8 : ℝ) (7 / 8) →
    g ((q a).1.1.2 + sheetBand ε P.halfLength z) =
      circlePoint (blend z.1 / 2) * bandPhase (j a true) z.1

theorem exists_isStagePhase (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius)
    {q : Fin n → {k // k ∈ P.couples}} (hq : ∀ a, (q a).1.1.1 = i) (hqi : Injective q)
    (j : Fin n → Bool → ℤ) : ∃ g, P.IsStagePhase ε i q j g := by
  obtain ⟨g, hc, hn, hr, hg⟩ := P.exists_stagePhase hε hεr hq hqi (fun a => j a false)
    (fun a => j a true)
  refine ⟨g, hc, hn, hr, fun a b z hz => ?_, fun a z hz hz8 => (hg a).2 z hz hz8⟩
  have hsq : z.im ^ 2 = 1 := by rw [← sq_abs, hz, one_pow]
  rw [footPlace, hsq, show ε * (1 + 1) = 2 * ε by ring]
  cases b
  · simpa [endShift, footSign] using ((hg a).1 z.re).2
  · simpa [endShift, footSign] using ((hg a).1 z.re).1

variable {P} {q : Fin n → {k // k ∈ P.couples}} {j : Fin n → Bool → ℤ} {g : ℂ → ℂ}

theorem stagePiece_zero (o : Option (Fin n)) (x : ℂ) :
    P.stagePiece ε δ i q j g o (x, 0) = match o with
      | none => P.toFun i (x, 0)
      | some a => P.tubeMap ε (q a).1 (x, 0) := by
  rcases o with _ | a <;>
    simp [stagePiece, blendSqueeze, OpenPartialHomeomorph.univBall_apply_zero]

/-- The bases of the pieces make the stage. -/
theorem iUnion_stageBase (hq : ∀ a, (q a).1.1.1 = i)
    (hall : ∀ k ∈ P.couples, k.1.1 = i → ∃ a, (q a).1 = k) :
    (⋃ o, (fun x => P.stagePiece ε δ i q j g o (x, 0)) '' P.stageBase ε i o) = P.stage ε i := by
  ext y
  rw [P.mem_stage_iff]
  simp only [mem_iUnion, mem_image, stagePiece_zero]
  constructor
  · rintro ⟨_ | a, x, hx, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨_, (q a).2, hq a, x, abs_le.2 hx.2, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨k, h, hk, z, hz, rfl⟩)
    · exact ⟨none, x, hx, rfl⟩
    obtain ⟨a, rfl⟩ := hall k h hk
    refine ⟨some a, ⟨Int.fract z.re, z.im⟩,
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.1 hz⟩, ?_⟩
    show P.tubeMap ε (q a).1 _ = _
    rw [show (z, (0 : ℂ)) =
      ((⟨Int.fract z.re, z.im⟩ : ℂ) + (⌊z.re⌋ : ℂ), 0) from
        Prod.ext (Complex.ext (by simp) (by simp)) rfl]
    exact (P.tubeMap_add (⟨Int.fract z.re, z.im⟩, 0) (mem_circlePeriods.2 ⟨_, rfl⟩)).symm

theorem footPlace_mem_kept (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (h : k ∈ P.couples)
    (b : Bool) {z : ℂ} (hz : |z.im| = 1) : P.footPlace ε k b z ∈ P.kept ε k.1.1 ∧
      ‖P.footPlace ε k b z‖ ≤ 1 - P.radius / 2 ∧ |(P.footPlace ε k b z - k.1.2).im| ≤ 3 * ε := by
  have hn := P.norm_footPlace_sub hε k b z
  rw [← sq_abs, hz, one_pow, show ε * (1 + 1) = 2 * ε by ring] at hn
  have h1 := P.near_segment hε hεr h (u := P.footPlace ε k b z - k.1.2)
    (Or.inl ⟨b, by rw [sub_sub]; exact hn⟩)
  rw [add_sub_cancel] at h1
  refine ⟨?_, by linarith [h1.2], h1.1⟩
  rw [show P.footPlace ε k b z = k.1.2 + endShift P.halfLength b +
    (P.footPlace ε k b z - (k.1.2 + endShift P.halfLength b)) by ring]
  exact P.add_endShift_mem_kept (by linarith) h b hn.ge (by linarith)

/-- The pieces agree at the feet. -/
theorem stagePiece_foot (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (hδ : 0 < δ) (hδr : δ ≤ P.radius)
    (hq : ∀ a, (q a).1.1.1 = i) (hg : P.IsStagePhase ε i q j g) (a : Fin n) (b : Bool) {z : ℂ}
    (hz : |z.im| = 1) (hb : 3 / 4 < if b then z.im else -z.im) (v : ℂ) :
    P.stagePiece ε δ i q j g none (P.footPlace ε (q a).1 b z, v) =
      P.stagePiece ε δ i q j g (some a) (z, v) := by
  have hw : ‖bandPhase (j a false) z.re *
      -OpenPartialHomeomorph.univBall (0 : ℂ) δ (conj v)‖ < P.radius := by
    rw [norm_mul, norm_bandPhase, one_mul, norm_neg]
    exact (show ‖_‖ < δ by simpa using univBall_mem_ball (0 : ℂ) hδ (conj v)).trans_le hδr
  simp only [stagePiece]
  rw [P.tubeMap_foot hε (by linarith) (q a).2 b hb hz.le hw, hq a, hg.foot a b z hz,
    rimWeight_eq_zero P.radius_pos (footPlace_mem_kept hε hεr (q a).2 b hz).2.1,
    blendSqueeze_zero]
  simp [mul_assoc]

theorem exists_side {z : ℂ} (hz : |z.im| = 1) :
    ∃ b : Bool, 3 / 4 < if b then z.im else -z.im := by
  rcases (abs_eq zero_le_one).1 hz with h | h
  · exact ⟨true, by simp [h]; norm_num⟩
  · exact ⟨false, by simp [h]; norm_num⟩

/-- How the pieces meet: a point with itself, two turns of a tube, and the feet. -/
theorem stagePiece_zero_cases (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius)
    (hq : ∀ a, (q a).1.1.1 = i) (hqi : Injective q) {o o' : Option (Fin n)} {x y : ℂ}
    (hx : x ∈ P.stageBase ε i o) (hy : y ∈ P.stageBase ε i o')
    (he : P.stagePiece ε δ i q j g o (x, 0) = P.stagePiece ε δ i q j g o' (y, 0)) :
    (o = none ∧ o' = none ∧ x = y) ∨ (∃ a, o = some a ∧ o' = some a ∧ y - x ∈ circlePeriods) ∨
      ∃ a, (∃ b, o = none ∧ o' = some a ∧ |y.im| = 1 ∧ (3 / 4 < if b then y.im else -y.im) ∧
          x = P.footPlace ε (q a).1 b y) ∨
        ∃ b, o' = none ∧ o = some a ∧ |x.im| = 1 ∧ (3 / 4 < if b then x.im else -x.im) ∧
          y = P.footPlace ε (q a).1 b x := by
  have h16 : 16 * ε ≤ P.radius := by linarith
  have hfoot : ∀ a, ∀ x ∈ P.kept ε i, ∀ y ∈ pieceBox,
      P.toFun i (x, 0) = P.tubeMap ε (q a).1 (y, 0) → |y.im| = 1 ∧
        ∃ b : Bool, (3 / 4 < if b then y.im else -y.im) ∧ x = P.footPlace ε (q a).1 b y := by
    intro a x hx y hy he
    obtain ⟨-, hy1⟩ := P.eq_of_kept_tube hε h16 (q a).2 hx (abs_le.2 hy.2) he.symm
    obtain ⟨b, hb⟩ := exists_side hy1
    refine ⟨hy1, b, hb, P.eq_of_kept hε hx (hq a ▸ (footPlace_mem_kept hε hεr (q a).2 b hy1).1) ?_⟩
    rw [he, P.tubeMap_foot hε h16 (q a).2 b hb hy1.le (by simpa using P.radius_pos), mul_zero,
      hq a]
  rw [stagePiece_zero, stagePiece_zero] at he
  rcases o with _ | a <;> rcases o' with _ | a'
  · exact Or.inl ⟨rfl, rfl, P.eq_of_kept hε hx hy he⟩
  · obtain ⟨h1, b, h2, h3⟩ := hfoot a' x hx y hy he
    exact Or.inr (Or.inr ⟨a', Or.inl ⟨b, rfl, rfl, h1, h2, h3⟩⟩)
  · obtain ⟨h1, b, h2, h3⟩ := hfoot a y hy x hx he.symm
    exact Or.inr (Or.inr ⟨a, Or.inr ⟨b, rfl, rfl, h1, h2, h3⟩⟩)
  · obtain ⟨hk, hp⟩ := P.eq_of_tube_tube hε h16 (q a).2 (q a').2
      ((abs_le.2 hx.2).trans one_le_two) ((abs_le.2 hy.2).trans one_le_two) he
    obtain rfl := hqi (Subtype.ext hk)
    exact Or.inr (Or.inl ⟨a, rfl, rfl, hp⟩)

/-- The pieces agree where their bases meet. -/
theorem stagePiece_seam (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (hδ : 0 < δ)
    (hδr : δ ≤ P.radius) (hq : ∀ a, (q a).1.1.1 = i) (hqi : Injective q)
    (hg : P.IsStagePhase ε i q j g) {o o' : Option (Fin n)} {x y : ℂ}
    (hx : x ∈ P.stageBase ε i o) (hy : y ∈ P.stageBase ε i o')
    (he : P.stagePiece ε δ i q j g o (x, 0) = P.stagePiece ε δ i q j g o' (y, 0)) (v : ℂ) :
    P.stagePiece ε δ i q j g o (x, v) = P.stagePiece ε δ i q j g o' (y, v) := by
  rcases stagePiece_zero_cases hε hεr hq hqi hx hy he with ⟨rfl, rfl, rfl⟩ |
      ⟨a, rfl, rfl, hp⟩ | ⟨a, ⟨b, rfl, rfl, h1, h2, rfl⟩ | ⟨b, rfl, rfl, h1, h2, rfl⟩⟩
  · rfl
  · obtain ⟨m, hm⟩ := mem_circlePeriods.1 hp
    obtain rfl : y = x + m := by rw [hm]; ring
    simp only [stagePiece, add_re, intCast_re, bandPhase_add_int]
    exact (P.tubeMap_add (x, _) (mem_circlePeriods.2 ⟨m, rfl⟩)).symm
  · exact stagePiece_foot hε hεr hδ hδr hq hg a b h1 h2 v
  · exact (stagePiece_foot hε hεr hδ hδr hq hg a b h1 h2 v).symm

/-- The turned meridian in the coordinates of its tube. -/
theorem exists_socketBase_meridian (hδ : 0 < δ) (hδ1 : δ ≤ 1) (a : Fin n)
    {z : ℂ} (hz : |z.im| ≤ 1) :
    ∃ y ∈ pieceBox, y.im = OpenPartialHomeomorph.univBall (0 : ℝ) δ z.im ∧
      (∃ m : ℤ, y.re = z.re + m) ∧
      ∀ v, P.stagePiece ε δ i q j g (some a) (y, v) =
        P.turnedSocket ε δ (j a false) true (q a) (z, socketFibre false v) := by
  set t := OpenPartialHomeomorph.univBall (0 : ℝ) δ z.im
  refine ⟨⟨Int.fract z.re, t⟩, ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.1 ?_⟩, rfl,
    ⟨-⌊z.re⌋, by simp [Int.fract, sub_eq_add_neg]⟩, fun v => ?_⟩
  · have h := norm_univBall_zero_le hδ hδ1 z.im
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact h.trans hz
  have hf : socketFibre false v = -conj v := by simp [socketFibre, holeLevel]
  rw [turnedSocket, socket_true, meridian, bandCircle, hf]
  dsimp only
  rw [univBall_zero_mul hδ (norm_bandPhase _ _), univBall_zero_neg hδ]
  simp only [stagePiece]
  rw [show bandPhase (j a false) (Int.fract z.re) = bandPhase (j a false) z.re by
      rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, bandPhase_add_int],
    show (z.re : ℂ) + (t : ℂ) * I = (⟨Int.fract z.re, t⟩ : ℂ) + (⌊z.re⌋ : ℂ) from
      Complex.ext (by simp) (by simp)]
  exact (P.tubeMap_add (_, _) (mem_circlePeriods.2 ⟨_, rfl⟩)).symm

/-- The turned loop in the coordinates of its tube and of the disc. -/
theorem exists_socketBase_longitude (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (hδ : 0 < δ)
    (hδr : δ ≤ P.radius) (hq : ∀ a, (q a).1.1.1 = i) (hg : P.IsStagePhase ε i q j g) (a : Fin n)
    {z : ℂ} (hz : |z.im| ≤ 1 / 64) :
    (∃ m : ℤ, |z.re - m| ≤ 1 / 8 ∧ ∃ y ∈ pieceBox,
      y.re = 1 / 2 + -OpenPartialHomeomorph.univBall (0 : ℝ) δ z.im ∧ y.im = 8 * (z.re - m) ∧
      ∀ v, P.stagePiece ε δ i q j g (some a) (y, v) =
        P.turnedSocket ε δ (j a true) false (q a) (z, socketFibre true v)) ∨
    ∃ x ∈ P.kept ε i, |(x - (q a).1.1.2).im| ≤ 3 * ε ∧ ‖x‖ ≤ 1 - P.radius / 2 ∧
      x = (q a).1.1.2 + sheetBand ε P.halfLength
        (Int.fract z.re, -OpenPartialHomeomorph.univBall (0 : ℝ) δ z.im) ∧
      ∀ v, P.stagePiece ε δ i q j g none (x, v) =
        P.turnedSocket ε δ (j a true) false (q a) (z, socketFibre true v) := by
  have h16 : 16 * ε ≤ P.radius := by linarith
  have hδ1 : δ ≤ 1 := by
    linarith [(P.norm_couples _ (q a).2).1, norm_nonneg (q a).1.1.2, P.halfLength_pos]
  set t := -OpenPartialHomeomorph.univBall (0 : ℝ) δ z.im with ht
  have ht' : |t| ≤ 1 / 64 := by
    rw [ht, abs_neg]
    exact ((show |OpenPartialHomeomorph.univBall (0 : ℝ) δ z.im| ≤ |z.im| by
      simpa using norm_univBall_zero_le hδ hδ1 z.im)).trans hz
  have hC : ∀ v, P.turnedSocket ε δ (j a true) false (q a) (z, socketFibre true v) =
      P.loopMap ε (q a).1 ((z.re : ℂ) + (t : ℂ) * I,
        bandPhase (j a true) z.re * -OpenPartialHomeomorph.univBall (0 : ℂ) δ (conj v)) :=
      fun v => by
    rw [turnedSocket, socket_false]
    simp only [longitude, bandCircle, socketFibre, holeLevel, one_smul, conj_re, conj_im, ← neg_mul,
      univBall_zero_neg hδ, ht]
    rw [neg_mul, univBall_zero_neg hδ, univBall_zero_mul hδ (norm_bandPhase _ _), mul_neg]
  have hw : ∀ v, ‖bandPhase (j a true) z.re *
      -OpenPartialHomeomorph.univBall (0 : ℂ) δ (conj v)‖ < P.radius := fun v => by
    rw [norm_mul, norm_bandPhase, one_mul, norm_neg]
    exact (show ‖_‖ < δ by simpa using univBall_mem_ball (0 : ℂ) hδ (conj v)).trans_le hδr
  rcases fract_or_near z.re with ⟨m, hm⟩ | hs
  · refine Or.inl ⟨m, hm, ((1 / 2 + t : ℝ) : ℂ) + ((8 * (z.re - m) : ℝ) : ℂ) * I, ?_,
      by simp, by simp, fun v => ?_⟩
    · obtain ⟨h1, h2⟩ := abs_le.1 hm
      obtain ⟨h3, h4⟩ := abs_le.1 ht'
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
    · rw [hC, P.loopMap_eq_tube hε h16 (q a).2 (n := m) (hw v) (by simp; linarith)]
      simp only [stagePiece, crossing]
      rw [show bandPhase (j a true) z.re = 1 by
        rw [show z.re = (z.re - m) + m by ring, bandPhase_add_int,
          bandPhase_eq_one_of_abs_le _ (by linarith)]]
      congr 2
      · simp
      · rw [show (((1 / 2 + t : ℝ) : ℂ) + ((8 * (z.re - m) : ℝ) : ℂ) * I).re = 1 / 2 + t by simp,
          bandPhase_middle _ (by linarith)]
  · set s := Int.fract z.re with hs'
    have hbox : (s, t) ∈ bandBox := ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, abs_le.1 ht'⟩
    have hl := P.halfLength_gt hεr hε (q a).2
    obtain ⟨him, hin⟩ := P.near_segment hε hεr (q a).2
      (Or.inr (mem_image_of_mem (sheetBand ε P.halfLength) hbox))
    have hK : 2 * ε ≤ bandReach ε s := by
      have hR : 2 * ε ≤ rightRadius ε s := by
        rw [rightRadius]
        nlinarith [mul_self_le_mul_self zero_le_one (show 1 ≤ 8 * s by linarith [hs.1])]
      have hL : 2 * ε ≤ leftRadius ε s := by
        rw [leftRadius]
        nlinarith [mul_self_le_mul_self zero_le_one (show 1 ≤ 8 * (1 - s) by linarith [hs.2])]
      obtain ⟨b0, b1⟩ := blend_mem s
      rw [bandReach]
      nlinarith [mul_le_mul_of_nonneg_left hR (sub_nonneg.2 b1), mul_le_mul_of_nonneg_left hL b0]
    obtain ⟨hd, hd'⟩ := bandReach_le_norm hε hl hbox
    have hkept := P.sheetBand_mem_kept hε hεr (q a).2 hbox hK
    rw [hq a] at hkept
    have hxr : ‖(q a).1.1.2 + sheetBand ε P.halfLength (s, t)‖ ≤ 1 - P.radius / 2 := by linarith
    refine Or.inr ⟨_, hkept, by rw [add_sub_cancel_left]; exact him, hxr, rfl, fun v => ?_⟩
    rw [hC, P.loopMap_eq_sheet hε h16 (q a).2 (hw v) (by simpa using hs), hq a]
    simp only [stagePiece, rimWeight_eq_zero P.radius_pos hxr, blendSqueeze_zero,
      hg.band a (s, t) hbox (Ioo_subset_Icc_self hs)]
    congr 1
    refine Prod.ext ?_ ?_
    · simp [sheetBand, loopModel, ← hs']
    · simp only [loopModel, Prod.snd_add, zero_add, add_re, mul_re, ofReal_re, ofReal_im, I_re,
        I_im, add_zero, mul_zero, sub_zero, mul_one]
      rw [show bandPhase (j a true) s = bandPhase (j a true) z.re by
        rw [hs', Int.fract, sub_eq_add_neg, ← Int.cast_neg, bandPhase_add_int], circlePoint]
      rw [← hs', show 2 * Real.pi * (blend s / 2) = Real.pi * blend s by ring]
      ring

end PairedDiscs

end DiscEmbedding
