import Canon.Lemmas.DiscEmbedding.HandleModel.Rescale
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.Straighten
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.Transport
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Motions at sockets

At a socket the straightening of the channel, rounding of the square face into the disc, in
coordinates scaled to the thickness of a stage, is a motion of the manifold supported in a small
box on the side of the child.

## Main definitions

* `DiscEmbedding.StageEmbedding.socketBox`: the box of a socket.

## Main results

* `DiscEmbedding.StageEmbedding.exists_socketMotion`: the motion.
-/

open Set Metric Function Complex Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.StageEmbedding

/-- How far the face is rounded at a point. -/
def rounded (Y R U : ℝ) : ℝ := max 0 (1 - |R - 1|) * (1 - max 0 (min 1 (max |Y| |U| - 1)))

theorem rounded_mem (Y R U : ℝ) : rounded Y R U ∈ Icc (0 : ℝ) 1 := by
  have h1 : max 0 (1 - |R - 1|) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg (R - 1)])⟩
  have h2 : 1 - max 0 (min 1 (max |Y| |U| - 1)) ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [max_le zero_le_one (min_le_left 1 (max |Y| |U| - 1))],
      by linarith [le_max_left 0 (min 1 (max |Y| |U| - 1))]⟩
  exact ⟨mul_nonneg h1.1 h2.1, mul_le_one₀ h1.2 h2.1 h2.2⟩

/-- The coordinates of the face, rounded into those of a disc, along rays. -/
def roundedPoint (p : ℂ × ℂ) : ℂ :=
  ((1 - rounded p.1.im p.2.re p.2.im : ℝ) : ℂ) * ⟨p.1.im, p.2.im⟩ +
    (rounded p.1.im p.2.re p.2.im : ℂ) *
      ⟨(round (p.1.im, p.2.im)).im, (round (p.1.im, p.2.im)).re⟩

/-- The factor by which a point of the plane of the face is moved. -/
def roundFactor (Y R U : ℝ) : ℝ :=
  1 - rounded Y R U + rounded Y R U * (‖(Y, U)‖ / ‖(⟨U, Y⟩ : ℂ)‖)

theorem roundedPoint_eq (p : ℂ × ℂ) :
    roundedPoint p = roundFactor p.1.im p.2.re p.2.im • ⟨p.1.im, p.2.im⟩ := by
  have h : round (p.1.im, p.2.im) =
      (‖(p.1.im, p.2.im)‖ / ‖(⟨p.2.im, p.1.im⟩ : ℂ)‖) • (⟨p.2.im, p.1.im⟩ : ℂ) := rfl
  rw [roundedPoint, h, roundFactor]
  refine Complex.ext ?_ ?_ <;> simp <;> ring

theorem half_le_ratio {Y U : ℝ} (hne : (⟨Y, U⟩ : ℂ) ≠ 0) :
    1 / 2 ≤ ‖(Y, U)‖ / ‖(⟨U, Y⟩ : ℂ)‖ := by
  have hn : 0 < ‖(⟨U, Y⟩ : ℂ)‖ := norm_pos_iff.2 fun h => hne <| by
    obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h
    exact Complex.ext h2 h1
  rw [le_div_iff₀ hn, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have := Complex.norm_le_abs_re_add_abs_im (⟨U, Y⟩ : ℂ)
  simp at this
  linarith [le_max_left |Y| |U|, le_max_right |Y| |U|]

theorem ratio_le_one (Y U : ℝ) : ‖(Y, U)‖ / ‖(⟨U, Y⟩ : ℂ)‖ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (norm_nonneg _)⟩
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_im_le_norm ⟨U, Y⟩) (abs_re_le_norm ⟨U, Y⟩)

theorem roundFactor_pos {Y U : ℝ} (R : ℝ) (h : (⟨Y, U⟩ : ℂ) ≠ 0) :
    1 / 2 ≤ roundFactor Y R U := by
  have h1 := rounded_mem Y R U
  have h2 := half_le_ratio h
  have := mul_le_mul_of_nonneg_left h2 h1.1
  unfold roundFactor
  linarith [h1.2]

/-- Further out along a ray less is rounded. -/
theorem roundFactor_le {Y U t : ℝ} (R : ℝ) (ht : 1 ≤ t) :
    roundFactor Y R U ≤ roundFactor (t * Y) R (t * U) := by
  have ht0 : 0 < t := by linarith
  have hr : ‖(t * Y, t * U)‖ / ‖(⟨t * U, t * Y⟩ : ℂ)‖ = ‖(Y, U)‖ / ‖(⟨U, Y⟩ : ℂ)‖ := by
    rw [show (t * Y, t * U) = t • (Y, U) by simp,
      show (⟨t * U, t * Y⟩ : ℂ) = t • (⟨U, Y⟩ : ℂ) by
        refine Complex.ext ?_ ?_ <;> simp, norm_smul, norm_smul, mul_div_mul_left _ _
          (by simp [ht0.ne'])]
  have hw : rounded (t * Y) R (t * U) ≤ rounded Y R U := by
    refine mul_le_mul_of_nonneg_left ?_ (le_max_left _ _)
    have : max |Y| |U| ≤ max |t * Y| |t * U| := by
      rw [abs_mul, abs_mul, abs_of_pos ht0]
      exact max_le_max (le_mul_of_one_le_left (abs_nonneg _) ht)
        (le_mul_of_one_le_left (abs_nonneg _) ht)
    have h2 := max_le_max (le_refl (0 : ℝ)) (min_le_min (le_refl (1 : ℝ))
      (sub_le_sub_right this 1))
    linarith
  have := mul_le_mul_of_nonneg_right hw (show 0 ≤ 1 - ‖(Y, U)‖ / ‖(⟨U, Y⟩ : ℂ)‖ by
    linarith [(ratio_le_one Y U).2])
  unfold roundFactor
  rw [hr]
  linarith

/-- Rounding the face. -/
def roundFace (p : ℂ × ℂ) : ℂ × ℂ :=
  (⟨p.1.re, (roundedPoint p).re⟩, ⟨p.2.re, (roundedPoint p).im⟩)

theorem continuous_roundFace : Continuous roundFace := by
  have hr : Continuous fun p : ℂ × ℂ => round (p.1.im, p.2.im) :=
    continuous_round.comp (by fun_prop)
  have hc : Continuous roundedPoint := by
    unfold roundedPoint rounded
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  unfold roundFace
  simp only [Complex.mk_eq_add_mul_I]
  exact (((by fun_prop : Continuous fun p : ℂ × ℂ => (p.1.re : ℂ))).add
    ((continuous_ofReal.comp (continuous_re.comp hc)).mul continuous_const)).prodMk
    (((by fun_prop : Continuous fun p : ℂ × ℂ => (p.2.re : ℂ))).add
      ((continuous_ofReal.comp (continuous_im.comp hc)).mul continuous_const))

theorem roundFace_injective : Injective roundFace := by
  intro p q he
  simp only [roundFace, Prod.mk.injEq] at he
  obtain ⟨h1, h2⟩ := he
  have e1 := congrArg Complex.re h1
  have e2 := congrArg Complex.re h2
  simp only at e1 e2
  have e3 : roundedPoint p = roundedPoint q :=
    Complex.ext (congrArg Complex.im h1 :) (congrArg Complex.im h2 :)
  rw [roundedPoint_eq, roundedPoint_eq, e2] at e3
  set R := q.2.re
  set a : ℂ := ⟨p.1.im, p.2.im⟩ with ha_def
  set b : ℂ := ⟨q.1.im, q.2.im⟩ with hb_def
  have hpos : ∀ z : ℂ, z ≠ 0 → 0 < roundFactor z.re R z.im := fun z hz => by
    linarith [roundFactor_pos (Y := z.re) (U := z.im) R hz]
  have e4 : roundFactor a.re R a.im • a = roundFactor b.re R b.im • b := e3
  have hmono : ∀ (z : ℂ) (t : ℝ), 1 ≤ t →
      roundFactor z.re R z.im ≤ roundFactor (t • z).re R (t • z).im := fun z t ht => by
    simpa using roundFactor_le (Y := z.re) (U := z.im) R ht
  have hab : a = b := by
    by_cases ha : a = 0
    · rw [ha, smul_zero] at e4
      by_contra hne
      exact hne (ha.trans ((smul_eq_zero.1 e4.symm).resolve_left
        (hpos b fun h => hne (ha.trans h.symm)).ne').symm)
    by_cases hb : b = 0
    · rw [hb, smul_zero] at e4
      exact absurd ((smul_eq_zero.1 e4).resolve_left (hpos a ha).ne') ha
    set t := roundFactor b.re R b.im / roundFactor a.re R a.im with ht
    have ht0 : 0 < t := div_pos (hpos b hb) (hpos a ha)
    have hat : a = t • b := by
      rw [ht, div_eq_inv_mul, mul_smul, ← e4, inv_smul_smul₀ (hpos a ha).ne']
    suffices t = 1 by rw [hat, this, one_smul]
    rcases le_total 1 t with h | h
    · have := hmono b t h
      rw [← hat] at this
      exact le_antisymm (by rw [ht, div_le_one (hpos a ha)]; exact this) h
    · have := hmono a t⁻¹ (by rw [one_le_inv₀ ht0]; exact h)
      rw [show t⁻¹ • a = b by rw [hat, inv_smul_smul₀ ht0.ne']] at this
      exact le_antisymm h (by rw [ht, one_le_div (hpos a ha)]; exact this)
  exact Prod.ext (Complex.ext e1 (congrArg Complex.re hab :))
    (Complex.ext e2 (congrArg Complex.im hab :))

theorem roundFace_of_outside {p : ℂ × ℂ}
    (h : p.2.re ≤ 0 ∨ 2 ≤ p.2.re ∨ 2 ≤ |p.1.im| ∨ 2 ≤ |p.2.im|) : roundFace p = p := by
  have h1 : rounded p.1.im p.2.re p.2.im = 0 := by
    rcases h with h | h | h | h
    · rw [rounded, max_eq_left (by linarith [neg_le_abs (p.2.re - 1)]), zero_mul]
    · rw [rounded, max_eq_left (by linarith [le_abs_self (p.2.re - 1)]), zero_mul]
    · rw [rounded, min_eq_left (by linarith [le_max_left |p.1.im| |p.2.im|]),
        max_eq_right zero_le_one, sub_self, mul_zero]
    · rw [rounded, min_eq_left (by linarith [le_max_right |p.1.im| |p.2.im|]),
        max_eq_right zero_le_one, sub_self, mul_zero]
  simp [roundFace, roundedPoint, h1]

theorem roundFace_attach (s : ℝ) {Y U : ℝ} (hY : |Y| ≤ 1) (hU : |U| ≤ 1) :
    roundFace ((s : ℂ) + Y * I, 1 + U * I) =
      ((s : ℂ) + (round (Y, U)).im * I, 1 + (round (Y, U)).re * I) := by
  have hw : rounded Y 1 U = 1 := by
    rw [rounded, min_eq_right (show max |Y| |U| - 1 ≤ 1 by linarith [max_le hY hU]),
      max_eq_left (show max |Y| |U| - 1 ≤ 0 by linarith [max_le hY hU])]
    norm_num
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [roundFace, roundedPoint, hw]

/-- The points of the plane of the face moved back are bounded by those moved. -/
theorem norm_le_roundedPoint (p : ℂ × ℂ) :
    ‖(⟨p.1.im, p.2.im⟩ : ℂ)‖ ≤ 2 * ‖roundedPoint p‖ := by
  by_cases h : (⟨p.1.im, p.2.im⟩ : ℂ) = 0
  · rw [h, norm_zero]; positivity
  have hk := roundFactor_pos p.2.re h
  rw [roundedPoint_eq, norm_smul, Real.norm_of_nonneg (by linarith)]
  nlinarith [norm_nonneg (⟨p.1.im, p.2.im⟩ : ℂ)]

theorem isProperMap_roundFace : IsProperMap roundFace := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_roundFace, fun K hK => ?_⟩
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  refine (isCompact_closedBall (0 : ℂ × ℂ) (6 * B)).of_isClosed_subset
    (hK.isClosed.preimage continuous_roundFace) fun p hp => ?_
  have h := hB _ hp
  rw [Prod.norm_def, max_le_iff] at h
  have hB0 : 0 ≤ B := (norm_nonneg _).trans h.1
  have h1 : |p.1.re| ≤ B := (abs_re_le_norm (roundFace p).1).trans h.1
  have h2 : |p.2.re| ≤ B := (abs_re_le_norm (roundFace p).2).trans h.2
  have h3 : |(roundedPoint p).re| ≤ B := (abs_im_le_norm (roundFace p).1).trans h.1
  have h4 : |(roundedPoint p).im| ≤ B := (abs_im_le_norm (roundFace p).2).trans h.2
  have h5 := norm_le_roundedPoint p
  have h6 := Complex.norm_le_abs_re_add_abs_im (roundedPoint p)
  have h7 : |p.1.im| ≤ ‖(⟨p.1.im, p.2.im⟩ : ℂ)‖ := abs_re_le_norm ⟨p.1.im, p.2.im⟩
  have h8 : |p.2.im| ≤ ‖(⟨p.1.im, p.2.im⟩ : ℂ)‖ := abs_im_le_norm ⟨p.1.im, p.2.im⟩
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le ((Complex.norm_le_abs_re_add_abs_im _).trans (by linarith))
    ((Complex.norm_le_abs_re_add_abs_im _).trans (by linarith))

theorem roundFace_surjective : Surjective roundFace := fun q => by
  -- along the ray of the point the factor takes every value
  by_cases hq : (⟨q.1.im, q.2.im⟩ : ℂ) = 0
  · obtain ⟨h1, h2⟩ := Complex.ext_iff.1 hq
    simp only [zero_re, zero_im] at h1 h2
    refine ⟨q, Prod.ext (Complex.ext rfl ?_) (Complex.ext rfl ?_)⟩ <;>
      simp [roundFace, roundedPoint_eq, h1, h2]
  set g : ℝ → ℝ := fun t => roundFactor (t * q.1.im) q.2.re (t * q.2.im) * t
  have hg : ContinuousOn g (Icc (1 / 2) 2) := by
    have : ∀ t ∈ Icc (1 / 2 : ℝ) 2, ‖(⟨t * q.2.im, t * q.1.im⟩ : ℂ)‖ ≠ 0 := fun t ht h => by
      obtain ⟨e1, e2⟩ := Complex.ext_iff.1 (norm_eq_zero.1 h)
      simp only [zero_re, zero_im, mul_eq_zero] at e1 e2
      exact hq (Complex.ext (e2.resolve_left (by linarith [ht.1]))
        (e1.resolve_left (by linarith [ht.1])))
    simp only [g, roundFactor, rounded, Complex.mk_eq_add_mul_I] at this ⊢
    fun_prop (disch := assumption)
  have hk : ∀ t, 0 < t → roundFactor (t * q.1.im) q.2.re (t * q.2.im) ∈ Icc (1 / 2 : ℝ) 1 :=
    fun t ht => by
      refine ⟨roundFactor_pos _ fun h => hq ?_, ?_⟩
      · obtain ⟨e1, e2⟩ := Complex.ext_iff.1 h
        simp only [zero_re, zero_im, mul_eq_zero, ht.ne', false_or] at e1 e2
        exact Complex.ext e1 e2
      · have h1 := rounded_mem (t * q.1.im) q.2.re (t * q.2.im)
        have := mul_le_mul_of_nonneg_left (ratio_le_one (t * q.1.im) (t * q.2.im)).2 h1.1
        unfold roundFactor
        linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 2) hg
    (show (1 : ℝ) ∈ Icc (g (1 / 2)) (g 2) from
      ⟨by simp only [g]; linarith [(hk (1 / 2) (by norm_num)).2],
        by simp only [g]; linarith [(hk 2 two_pos).1]⟩)
  refine ⟨(⟨q.1.re, t * q.1.im⟩, ⟨q.2.re, t * q.2.im⟩), ?_⟩
  simp only [roundFace, roundedPoint_eq]
  have ht' : roundFactor (t * q.1.im) q.2.re (t * q.2.im) * t = 1 := ht
  refine Prod.ext (Complex.ext rfl ?_) (Complex.ext rfl ?_) <;>
    simp [← mul_assoc, ht']

/-- Rounding the face is a homeomorphism. -/
def roundFaceHomeomorph : ℂ × ℂ ≃ₜ ℂ × ℂ :=
  (Equiv.ofBijective roundFace ⟨roundFace_injective, roundFace_surjective⟩)
    |>.toHomeomorphOfContinuousClosed continuous_roundFace isProperMap_roundFace.isClosedMap

/-- The scaled coordinates of a socket. -/
def socketScale {η : ℝ} (hη : η ≠ 0) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) : ℂ × ℂ ≃ₜ ℂ × ℂ where
  toFun p := (⟨p.1.re, α * (η * p.1.im)⟩, ⟨η * p.2.re, β * (η * p.2.im)⟩)
  invFun q := (⟨q.1.re, q.1.im / (α * η)⟩, ⟨q.2.re / η, q.2.im / (β * η)⟩)
  left_inv p := by
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp <;> field_simp
  right_inv q := by
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp <;> field_simp
  continuous_toFun := by simp only [Complex.mk_eq_add_mul_I]; fun_prop
  continuous_invFun := by simp only [Complex.mk_eq_add_mul_I]; fun_prop

/-- The box in which a socket is moved: on the side of the child, of the size of the thickness. -/
def socketBox (η : ℝ) : Set (ℂ × ℂ) :=
  {p | 0 < p.2.re ∧ p.2.re < 2 * η ∧ |p.1.im| < 2 * η ∧ |p.2.im| < 2 * η}

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [T2Space M] [IsManifold J ∞ M] {C : ℂ × ℂ → M}

/-- **The motion at a socket.** It keeps the box and what is outside, takes the bent face to the
round one, turned by `L`, and pushes nothing across. -/
theorem exists_socketMotion (hC : IsTube J circlePeriods C) {L : ℝ → ℝ} (hL : Continuous L)
    (hLm : StrictMono L) (hL1 : ∀ t, L (t + 1) = L t + 1) {η : ℝ} (hη : 0 < η) {α β : ℝ}
    (hα : |α| = 1) (hβ : |β| = 1) :
    ∃ f : M ≃ₜ M, (∀ y, y ∉ C '' socketBox η → f y = y) ∧
      (∀ (t Y U : ℝ), |Y| ≤ 1 → |U| ≤ 1 →
        f (C (⟨t, α * (η * (Y / max (1 / 2) (max |Y| |U|)))⟩,
            ⟨η * max (1 / 2) (max |Y| |U|), β * (η * U)⟩)) =
          C (⟨L t, α * (η * (round (Y, U)).im)⟩, ⟨η, β * (η * (round (Y, U)).re)⟩)) ∧
      (∀ p ∈ socketBox η, ∃ q ∈ socketBox η, f (C p) = C q ∧
        (p.2.re ≤ η → (η ≤ |p.1.im| ∨ p.2.re ≤ max (η / 2) |p.2.im|) → q.2.re ≤ η)) ∧
      ∀ t : ℝ, ∀ R ∈ Icc 0 η, ∃ t' : ℝ,
        f (C ((t' : ℂ), ((R / 2 : ℝ) : ℂ))) = C ((t : ℂ), (R : ℂ)) := by
  have hα0 : α ≠ 0 := fun h => by simp [h] at hα
  have hβ0 : β ≠ 0 := fun h => by simp [h] at hβ
  set D := socketScale hη.ne' hα0 hβ0
  set T := (straighten L hL hLm hL1).trans roundFaceHomeomorph
  set W := (D.symm.trans T).trans D
  have hT : ∀ p, T p = roundFace (straighten L hL hLm hL1 p) := fun p => rfl
  have hD : ∀ p, D p = (⟨p.1.re, α * (η * p.1.im)⟩, ⟨η * p.2.re, β * (η * p.2.im)⟩) := fun p => rfl
  have hD' : ∀ q, D.symm q =
      (⟨q.1.re, q.1.im / (α * η)⟩, ⟨q.2.re / η, q.2.im / (β * η)⟩) := fun q => rfl
  have habs : ∀ {γ : ℝ}, |γ| = 1 → ∀ x : ℝ, |x / (γ * η)| = |x| / η := fun hγ x => by
    rw [abs_div, abs_mul, hγ, one_mul, abs_of_pos hη]
  have hTout : ∀ p : ℂ × ℂ, (p.2.re ≤ 0 ∨ 2 ≤ p.2.re ∨ 2 ≤ |p.1.im| ∨ 2 ≤ |p.2.im|) → T p = p :=
    fun p hp => by rw [hT, straighten_of_outside L hL hLm hL1 hp, roundFace_of_outside hp]
  have hout : ∀ p, p ∉ socketBox η → W p = p := fun p hp => by
    simp only [socketBox, mem_ofPred_eq, not_and_or, not_lt] at hp
    show D (T (D.symm p)) = p
    rw [hTout (D.symm p), D.apply_symm_apply]
    simp only [hD', habs hα, habs hβ]
    rcases hp with h | h | h | h
    · exact Or.inl (div_nonpos_of_nonpos_of_nonneg h hη.le)
    · exact Or.inr (Or.inl (by rwa [le_div_iff₀ hη]))
    · exact Or.inr (Or.inr (Or.inl (by rwa [le_div_iff₀ hη])))
    · exact Or.inr (Or.inr (Or.inr (by rwa [le_div_iff₀ hη])))
  have hper : ∀ (p : ℂ × ℂ) (n : ℤ), W (p.1 + n, p.2) = ((W p).1 + n, (W p).2) := fun p n => by
    have h1 : D.symm (p.1 + n, p.2) = ((D.symm p).1 + n, (D.symm p).2) := by
      refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp [hD']
    have h3 : ∀ q : ℂ × ℂ, roundFace (q.1 + n, q.2) = ((roundFace q).1 + n, (roundFace q).2) := by
      intro q
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [roundFace, roundedPoint]
    show D (T (D.symm _)) = _
    rw [h1, hT, straighten_add, h3]
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [W, hD, hT, add_comm]
  obtain ⟨f, hf, hfix⟩ := hC.exists_homeomorph W hper (K := 4 * η) fun p hp => hout p fun hb => by
    rcases hp with hp | hp
    · linarith [hb.2.2.1]
    · linarith [Complex.norm_le_abs_re_add_abs_im p.2, abs_of_pos hb.1, hb.2.1, hb.2.2.2]
  have hmem : ∀ p ∈ socketBox η, W p ∈ socketBox η := fun p hp => by
    by_contra h
    exact h ((W.injective (hout _ h)).symm ▸ hp)
  refine ⟨f, fun y hy => ?_, fun t Y U hY hU => ?_, fun p hp => ⟨W p, hmem p hp, hf p, ?_⟩,
    fun t R hR => ?_⟩
  · by_cases hyC : y ∈ range C
    · obtain ⟨p, rfl⟩ := hyC
      rw [hf p, hout p fun hp => hy ⟨p, hp, rfl⟩]
    · exact hfix y fun h => hyC (image_subset_range _ _ h)
  · rw [hf]
    congr 1
    set r := max (1 / 2) (max |Y| |U|)
    have hsymm : D.symm (⟨t, α * (η * (Y / r))⟩, ⟨η * r, β * (η * U)⟩) =
        ((t : ℂ) + (Y / r : ℝ) * I, (r : ℂ) + U * I) := by
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
        simp [hD'] <;> field_simp
    show D (T (D.symm _)) = _
    rw [hsymm, hT, straighten_attach L hL hLm hL1 t hY hU, roundFace_attach (L t) hY hU, hD]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp
  · intro hR hch
    have hW : (W p).2.re = η * (straighten L hL hLm hL1 (D.symm p)).2.re := by
      simp [W, hD, hT, roundFace]
    rw [hW]
    refine mul_le_of_le_one_right hη.le (straighten_fst_le L hL hLm hL1 ?_ ?_)
    · simpa [hD', div_le_one hη] using hR
    · simp only [hD', habs hα, habs hβ]
      rcases hch with h | h
      · exact Or.inl (by rwa [one_le_div hη])
      · refine Or.inr ((div_le_iff₀ hη).2 (h.trans_eq ?_))
        rw [max_mul_of_nonneg _ _ hη.le, div_mul_cancel₀ _ hη.ne']
        ring_nf
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, 2 * η * r = R := ⟨R / (2 * η), mul_div_cancel₀ _ (by linarith)⟩
    obtain ⟨t', ht'⟩ := exists_straighten_eq L hL hLm hL1 t (R := r)
      ⟨by nlinarith [hR.1], by nlinarith [hR.2]⟩
    refine ⟨t', ?_⟩
    rw [hf]
    congr 1
    have hsymm : D.symm ((t' : ℂ), ((R / 2 : ℝ) : ℂ)) = ((t' : ℂ), (r : ℂ)) := by
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [hD', ← hr]
      field_simp
    show D (T (D.symm _)) = _
    rw [hsymm, hT, ht', hD]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
      simp [roundFace, roundedPoint_eq, ← hr]
    ring

end DiscEmbedding.StageEmbedding
