/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Cells
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ColumnChart
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PillowChart
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.Skein.BallCompress

/-!
# The column squashed into the ball

Space is squashed in the horizontal directions towards a centre, keeping a disc fixed, into a
larger disc, and a height rises steeply near the two ends of the column.  A column followed by
the squashing lies inside the ball and shows the same figure over the fixed disc.

## Main definitions

* `DefectTQFT.MoveBall.squash`, `DefectTQFT.MoveBall.core`: the squashing and where it is fixed.
* `DefectTQFT.MoveBall.columnLevel`: the height in the column.

## Main results

* `DefectTQFT.MoveBall.isPositiveMap_squash`: the squashing is a positive map.
* `DefectTQFT.MoveBall.image_squash_comp`: the figure over the fixed disc is unchanged.
* `DefectTQFT.MoveBall.mapsTo_squash_comp`: the squashed column lies inside the ball.
-/

open Set Filter RibbonGraphB
open LatticeConjectures.Skein (IsPositiveMap)
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace DefectTQFT.MoveBall

/-! ### The squashing -/

/-- The square of the horizontal distance from the centre. -/
def centreDistSq (x : ℝ × ℝ × ℝ) : ℝ :=
  (x.1 - 4 / 5) ^ 2 + x.2.1 ^ 2

/-- The points over the open disc that the squashing fixes. -/
def core : Set (ℝ × ℝ × ℝ) :=
  {x | centreDistSq x < 2401 / 400}

/-- By how much the square of the distance is divided, less one. -/
def squashGain (t : ℝ) : ℝ :=
  (t - 2401 / 400) / (121 / 16) * expNegInvGlue ((t - 2401 / 400) / (39 / 25))

/-- The factor of the distance. -/
def squashRate (t : ℝ) : ℝ :=
  (√(1 + squashGain t))⁻¹

/-- **Space squashed into the cylinder of radius `11 / 4` about the centre.** -/
def squash (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (4 / 5 + squashRate (centreDistSq x) * (x.1 - 4 / 5), squashRate (centreDistSq x) * x.2.1, x.2.2)

theorem squashGain_nonneg (t : ℝ) : 0 ≤ squashGain t := by
  rcases le_or_gt t (2401 / 400) with h | h
  · simp [squashGain, expNegInvGlue.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (by norm_num : (0 : ℝ) ≤ 39 / 25))]
  · exact mul_nonneg (div_nonneg (sub_nonneg.2 h.le) (by norm_num)) (expNegInvGlue.nonneg _)

theorem one_add_squashGain_pos (t : ℝ) : 0 < 1 + squashGain t := by
  linarith [squashGain_nonneg t]

theorem contDiff_squashGain : ContDiff ℝ ∞ squashGain :=
  ((contDiff_id.sub contDiff_const).div_const _).mul
    (expNegInvGlue.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

theorem contDiff_squashRate : ContDiff ℝ ∞ squashRate :=
  ((contDiff_const.add contDiff_squashGain).sqrt fun t => (one_add_squashGain_pos t).ne').inv
    fun t => (Real.sqrt_pos.2 (one_add_squashGain_pos t)).ne'

theorem squashRate_sq (t : ℝ) : squashRate t ^ 2 = (1 + squashGain t)⁻¹ := by
  rw [squashRate, inv_pow, Real.sq_sqrt (one_add_squashGain_pos t).le]

theorem squashRate_pos (t : ℝ) : 0 < squashRate t :=
  inv_pos.2 (Real.sqrt_pos.2 (one_add_squashGain_pos t))

theorem squashRate_of_le {t : ℝ} (h : t ≤ 2401 / 400) : squashRate t = 1 := by
  simp [squashRate, squashGain, expNegInvGlue.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (by norm_num : (0 : ℝ) ≤ 39 / 25))]

/-- The square of the distance after squashing, as a function of that before. -/
theorem hasDerivAt_squashedSq (t : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t => t * squashRate t ^ 2) d t := by
  set v := (t - 2401 / 400) / (39 / 25 : ℝ) with hv
  have hG : HasDerivAt expNegInvGlue (deriv expNegInvGlue v) v :=
    ((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero v).hasDerivAt
  have hk : HasDerivAt squashGain (1 / (121 / 16) * expNegInvGlue v +
      (t - 2401 / 400) / (121 / 16) * (deriv expNegInvGlue v * (1 / (39 / 25)))) t :=
    (((hasDerivAt_id t).sub_const (2401 / 400 : ℝ)).div_const (121 / 16)).mul
      (hG.comp (h := fun t : ℝ => (t - 2401 / 400) / (39 / 25)) t
        (((hasDerivAt_id t).sub_const _).div_const _))
  have h := (hasDerivAt_id t).div (hk.const_add 1) (one_add_squashGain_pos t).ne'
  refine ⟨_, ?_, h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)⟩
  swap
  · simp [squashRate_sq, div_eq_mul_inv]
  refine div_pos ?_ (pow_pos (one_add_squashGain_pos t) 2)
  have hgain : squashGain t = (t - 2401 / 400) / (121 / 16) * expNegInvGlue v := rfl
  rw [hgain]
  simp only [id]
  rcases le_or_gt v 0 with hv0 | hv0
  · have hd : v * (v * deriv expNegInvGlue v) = 0 := by
      rw [← mul_assoc, ← sq, Skein.sq_mul_deriv_expNegInvGlue,
        expNegInvGlue.zero_of_nonpos hv0]
    rw [expNegInvGlue.zero_of_nonpos hv0]
    rcases mul_eq_zero.1 hd with hv' | hv'
    · rw [show t - 2401 / 400 = 0 by rw [hv] at hv'; linarith]
      norm_num
    · rw [show t - 2401 / 400 = v * (39 / 25) by rw [hv]; ring]
      nlinarith
  · have hD : deriv expNegInvGlue v = expNegInvGlue v / v ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hv0.ne'), mul_comm, Skein.sq_mul_deriv_expNegInvGlue]
    have hlt : expNegInvGlue v * (1 + 1 / v) < 1 := by
      have h1 : expNegInvGlue v = Real.exp (-v⁻¹) := by simp [expNegInvGlue, not_le.2 hv0]
      have h2 : v⁻¹ + 1 < Real.exp v⁻¹ := Real.add_one_lt_exp (inv_pos.2 hv0).ne'
      rw [h1, one_div, Real.exp_neg, inv_mul_lt_one₀ (Real.exp_pos _)]
      linarith
    have hG0 := expNegInvGlue.nonneg v
    have hG1 : expNegInvGlue v / v ≥ 0 := div_nonneg hG0 hv0.le
    rw [hD, show t - 2401 / 400 = v * (39 / 25) by rw [hv]; ring,
      show t = v * (39 / 25) + 2401 / 400 by rw [hv]; ring]
    rw [show expNegInvGlue v * (1 + 1 / v) = expNegInvGlue v + expNegInvGlue v / v by ring] at hlt
    field_simp
    have := mul_lt_mul_of_pos_right hlt hv0
    rw [add_mul, div_mul_cancel₀ _ hv0.ne'] at this
    nlinarith

theorem strictMono_squashedSq : StrictMono fun t => t * squashRate t ^ 2 := by
  refine strictMono_of_deriv_pos fun t => ?_
  obtain ⟨d, hd, h⟩ := hasDerivAt_squashedSq t
  rwa [h.deriv]

theorem centreDistSq_nonneg (x : ℝ × ℝ × ℝ) : 0 ≤ centreDistSq x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem centreDistSq_squash (x : ℝ × ℝ × ℝ) :
    centreDistSq (squash x) = centreDistSq x * squashRate (centreDistSq x) ^ 2 := by
  simp only [squash, centreDistSq]
  ring

theorem squash_of_le {x : ℝ × ℝ × ℝ} (h : centreDistSq x ≤ 2401 / 400) : squash x = x := by
  rw [squash, squashRate_of_le h]
  simp

theorem squash_height (x : ℝ × ℝ × ℝ) : (squash x).2.2 = x.2.2 :=
  rfl

/-- The squashing lands over the disc of radius `11 / 4`. -/
theorem centreDistSq_squash_lt (x : ℝ × ℝ × ℝ) : centreDistSq (squash x) < 121 / 16 := by
  rw [centreDistSq_squash, squashRate_sq, ← div_eq_mul_inv, div_lt_iff₀ (one_add_squashGain_pos _)]
  set t := centreDistSq x with ht
  rcases le_or_gt t (2401 / 400) with h | h
  · nlinarith [squashGain_nonneg t]
  · set v := (t - 2401 / 400) / (39 / 25 : ℝ) with hv
    have hv0 : 0 < v := div_pos (sub_pos.2 h) (by norm_num)
    have h1 := Skein.unitSquash_lt_one v
    rw [Skein.unitSquash, div_lt_one (Skein.one_add_mul_expNegInvGlue_pos v)] at h1
    have e : t - 2401 / 400 = v * (39 / 25) := by rw [hv]; ring
    rw [squashGain, ← hv, e]
    field_simp
    nlinarith

theorem injective_squash : Function.Injective squash := by
  intro x y h
  have ht : centreDistSq x = centreDistSq y := strictMono_squashedSq.injective (by
    simp only [← centreDistSq_squash, h])
  simp only [squash, ht, Prod.mk.injEq] at h
  have hr := (squashRate_pos (centreDistSq y)).ne'
  refine Prod.ext ?_ (Prod.ext (mul_left_cancel₀ hr h.2.1) h.2.2)
  have := mul_left_cancel₀ hr (add_left_cancel h.1)
  linarith

theorem contDiff_centreDistSq : ContDiff ℝ ∞ centreDistSq := by
  unfold centreDistSq
  fun_prop

theorem contDiff_squash : ContDiff ℝ ∞ squash :=
  ((contDiff_const.add ((contDiff_squashRate.comp contDiff_centreDistSq).mul
      (contDiff_fst.sub contDiff_const))).prodMk
    (((contDiff_squashRate.comp contDiff_centreDistSq).mul
      (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)))

/-- The derivative of the squashing. -/
theorem fderiv_squash (x v : ℝ × ℝ × ℝ) :
    fderiv ℝ squash x v =
      (deriv squashRate (centreDistSq x) * (2 * ((x.1 - 4 / 5) * v.1 + x.2.1 * v.2.1)) *
          (x.1 - 4 / 5) + squashRate (centreDistSq x) * v.1,
        deriv squashRate (centreDistSq x) * (2 * ((x.1 - 4 / 5) * v.1 + x.2.1 * v.2.1)) * x.2.1 +
          squashRate (centreDistSq x) * v.2.1, v.2.2) := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h₁ := (contDiff_squash.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hline (by simp)
  refine h₁.unique ?_
  have haff : ∀ c d : ℝ, HasDerivAt (fun t : ℝ => c + t * d) d 0 := fun c d => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c
  have hd : HasDerivAt (fun t : ℝ => centreDistSq (x + t • v))
      (2 * ((x.1 - 4 / 5) * v.1 + x.2.1 * v.2.1)) 0 := by
    refine ((((haff x.1 v.1).sub_const (4 / 5)).pow 2).add ((haff x.2.1 v.2.1).pow 2)).congr_deriv ?_
      |>.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · simp
      ring
    · simp [centreDistSq]
  have hr : HasDerivAt (fun t : ℝ => squashRate (centreDistSq (x + t • v)))
      (deriv squashRate (centreDistSq x) * (2 * ((x.1 - 4 / 5) * v.1 + x.2.1 * v.2.1))) 0 := by
    have h₂ : HasDerivAt squashRate (deriv squashRate (centreDistSq x))
        ((fun t : ℝ => centreDistSq (x + t • v)) 0) := by
      simpa using (contDiff_squashRate.differentiable (by simp) (centreDistSq x)).hasDerivAt
    exact h₂.comp (h := fun t : ℝ => centreDistSq (x + t • v)) (0 : ℝ) hd
  refine (((hr.mul ((haff x.1 v.1).sub_const (4 / 5))).const_add (4 / 5 : ℝ)).prodMk
    ((hr.mul (haff x.2.1 v.2.1)).prodMk (haff x.2.2 v.2.2))).congr_of_eventuallyEq
    (Eventually.of_forall fun t => by simp [squash, Pi.mul_apply]) |>.congr_deriv ?_
  simp

/-- **The squashing is a positive map.** -/
theorem isPositiveMap_squash : IsPositiveMap squash univ := by
  refine ⟨contDiff_squash.contDiffOn, injective_squash.injOn, fun x _ => ?_⟩
  obtain ⟨d, hd, h⟩ := hasDerivAt_squashedSq (centreDistSq x)
  have he := h.unique ((hasDerivAt_id _).mul
    ((contDiff_squashRate.differentiable (by simp) (centreDistSq x)).hasDerivAt.pow 2))
  rw [fderiv_squash, fderiv_squash, fderiv_squash]
  simp only [det3]
  simp only [centreDistSq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, one_mul] at he ⊢
  linear_combination hd + he

/-- A point over the fixed disc comes only from itself. -/
theorem eq_of_squash_eq {x y : ℝ × ℝ × ℝ} (hy : y ∈ core) (h : squash x = y) : x = y :=
  injective_squash (h.trans (squash_of_le hy.le).symm)

theorem isOpen_core : IsOpen core :=
  isOpen_lt contDiff_centreDistSq.continuous continuous_const

variable {C : Type u} [CategoryTheory.Category.{v} C]

/-- **Over the fixed disc the squashed figure is the figure.** -/
theorem image_squash_comp {F : Figure C} {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hg : Continuous g)
    (hstrands : ∀ z ∈ F.1, g z.1 ∈ core) (hcoupons : ∀ w ∈ F.2, ∀ q, g (w.1 q) ∈ core) :
    Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (squash ∘ g) F = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) g F := by
  refine Prod.ext (image_congr fun z hz => ?_) (Set.ext fun w => ?_)
  · have he : squash ∘ g =ᶠ[𝓝 z.1] g :=
      Filter.Eventually.mono (p := fun p => g p ∈ core)
        (hg.continuousAt.preimage_mem_nhds (isOpen_core.mem_nhds (hstrands z hz)))
        fun p hp => squash_of_le (le_of_lt hp)
    simp only [mfderiv_eq_fderiv, he.fderiv_eq]
    rw [show (squash ∘ g) z.1 = g z.1 from he.self_of_nhds]
  · refine exists_congr fun w₀ => and_congr_right fun hw => ?_
    rw [show (squash ∘ g) ∘ w₀.1 = g ∘ w₀.1 from funext fun q =>
      squash_of_le (hcoupons w₀ hw q).le]

/-- Points over the fixed disc outside a part of the column stay outside after squashing. -/
theorem notMem_image_squash_comp {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {S : Set (ℝ × ℝ × ℝ)}
    {y : ℝ × ℝ × ℝ} (hy : y ∈ core) (h : y ∉ g '' S) : y ∉ (squash ∘ g) '' S :=
  fun ⟨p, hp, e⟩ => h ⟨p, hp, eq_of_squash_eq hy e⟩

/-! ### The height in the column -/

/-- **The height in the column**: affine on `[1 / 4, 15 / 4]` and steep beyond. -/
def columnLevel (z : ℝ) : ℝ :=
  2 / 7 * (z - 1 / 4) - 10 * Pillow.softPart (1 / 20) (1 / 4 - z) +
    10 * Pillow.softPart (1 / 20) (z - 15 / 4)

theorem hasDerivAt_columnLevel (z : ℝ) : HasDerivAt columnLevel
    (2 / 7 + 10 * Real.smoothTransition ((1 / 4 - z) / (1 / 20)) +
      10 * Real.smoothTransition ((z - 15 / 4) / (1 / 20))) z := by
  refine (((((hasDerivAt_id' z).sub_const (1 / 4 : ℝ)).const_mul (2 / 7 : ℝ)).sub
    (((Pillow.hasDerivAt_softPart (by norm_num) _).comp z
      ((hasDerivAt_id' z).const_sub (1 / 4 : ℝ))).const_mul 10)).add
    (((Pillow.hasDerivAt_softPart (by norm_num) _).comp z
      ((hasDerivAt_id' z).sub_const (15 / 4 : ℝ))).const_mul 10)).congr_deriv ?_
  ring

theorem contDiff_columnLevel : ContDiff ℝ ∞ columnLevel :=
  ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub
    (contDiff_const.mul ((Pillow.contDiff_softPart (by norm_num)).comp
      (contDiff_const.sub contDiff_id)))).add
    (contDiff_const.mul ((Pillow.contDiff_softPart (by norm_num)).comp
      (contDiff_id.sub contDiff_const)))

theorem deriv_columnLevel_pos (z : ℝ) : 0 < deriv columnLevel z := by
  rw [(hasDerivAt_columnLevel z).deriv]
  linarith [Real.smoothTransition.nonneg ((1 / 4 - z) / (1 / 20)),
    Real.smoothTransition.nonneg ((z - 15 / 4) / (1 / 20))]

theorem columnLevel_of_mem {z : ℝ} (h : z ∈ Icc (1 / 4 : ℝ) (15 / 4)) :
    columnLevel z = 2 / 7 * (z - 1 / 4) := by
  rw [columnLevel, Pillow.softPart_of_nonpos (by norm_num) (by linarith [h.1]),
    Pillow.softPart_of_nonpos (by norm_num) (by linarith [h.2])]
  ring

theorem columnLevel_le {z : ℝ} (h : z ≤ 15 / 4) :
    columnLevel z ≤ 2 / 7 * (z - 1 / 4) - 10 * (1 / 4 - z - 1 / 20) := by
  rw [columnLevel, Pillow.softPart_of_nonpos (by norm_num) (u := z - 15 / 4) (by linarith)]
  linarith [(Pillow.sub_le_softPart (δ := 1 / 20) (by norm_num) (1 / 4 - z)).1]

theorem le_columnLevel {z : ℝ} (h : 1 / 4 ≤ z) :
    2 / 7 * (z - 1 / 4) + 10 * (z - 15 / 4 - 1 / 20) ≤ columnLevel z := by
  rw [columnLevel, Pillow.softPart_of_nonpos (by norm_num) (u := 1 / 4 - z) (by linarith)]
  linarith [(Pillow.sub_le_softPart (δ := 1 / 20) (by norm_num) (z - 15 / 4)).1]

theorem columnLevel_surjective : Function.Surjective columnLevel := fun y => by
  have hM : |y| / 2 + 5 ≥ 5 := by linarith [abs_nonneg y]
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc (a := -(|y| / 2 + 5)) (b := |y| / 2 + 5)
    (by linarith) contDiff_columnLevel.continuous.continuousOn (show y ∈ Icc _ _ from
    ⟨(columnLevel_le (by linarith)).trans (by linarith [neg_abs_le y]),
      le_trans (by linarith [le_abs_self y]) (le_columnLevel (by linarith))⟩)
  exact ⟨z, hz⟩

/-- The column lies at heights inside the ball. -/
theorem mem_height_of_columnLevel_mem {z : ℝ} (h : columnLevel z ∈ Icc (-1 : ℝ) 2) :
    z ∈ Icc (1 / 10 : ℝ) (39 / 10) := by
  constructor <;> by_contra hz <;> rw [not_le] at hz
  · linarith [h.1, columnLevel_le (z := z) (by linarith)]
  · linarith [h.2, le_columnLevel (z := z) (by linarith)]

/-- **The cylinder over the disc of radius `11 / 4` is inside the ball.** -/
theorem cylinder_subset_interior_ballSpace {x : ℝ × ℝ × ℝ} (h : centreDistSq x < 121 / 16)
    (hz : x.2.2 ∈ Ioo (1 / 50 : ℝ) (199 / 50)) : x ∈ interior ballSpace := by
  have hopen : IsOpen {y : ℝ × ℝ × ℝ | centreDistSq y < 121 / 16 ∧
      y.2.2 ∈ Ioo (1 / 50 : ℝ) (199 / 50)} :=
    (isOpen_lt contDiff_centreDistSq.continuous continuous_const).inter
      (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))
  refine interior_maximal ?_ hopen ⟨h, hz⟩
  rintro ⟨a, b, c⟩ ⟨hd, hc₀, hc₁⟩
  simp only [centreDistSq] at hd
  have hp : 1 / 16 ≤ pentagonDepth (a, b) := by
    simp only [pentagonDepth, edgeForm, position, le_min_iff]
    simp
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg (2 * (a - 4 / 5) + b), sq_nonneg (2 * (a - 4 / 5) - b),
        sq_nonneg ((a - 4 / 5) + 4 * b), sq_nonneg ((a - 4 / 5) - 4 * b), sq_nonneg b,
        sq_nonneg (a - 4 / 5), sq_nonneg (a - 2 * b - 4 / 5), sq_nonneg (a + 2 * b - 4 / 5)]
  refine ⟨by linarith, hc₀.le.trans' (by norm_num), ?_⟩
  rw [roofLevel, min_eq_left (by linarith), max_eq_right zero_le_one]
  dsimp only at hc₁ ⊢
  linarith

/-- **The squashed column lies inside the ball.** -/
theorem mapsTo_squash_comp (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :
    MapsTo (squash ∘ g) {q | (g q).2.2 ∈ Ioo (1 / 50 : ℝ) (199 / 50)} (interior ballSpace) :=
  fun _ hq => cylinder_subset_interior_ballSpace (centreDistSq_squash_lt _) hq

end DefectTQFT.MoveBall

end
