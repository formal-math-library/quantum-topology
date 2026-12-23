/-
Montesinos' move of the standard three-fold covering, in coordinates.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.Slices
import Canon.Lemmas.BranchedCover.ThreeFold.Twist
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# Montesinos' move in coordinates

Alexander's trick deforms a homeomorphism of the plane with compact support to the identity.  In
the coordinates `(w, φ)` this makes a twist of three half turns near the segment a homeomorphism
of space that is the identity below the angles of a slice and the twist above them, and likewise
the lift, a twist by one half turn, in the coordinates upstairs.  Conjugated by the two, the
standard covering stays what it was outside a compact part of the slice, while its two branch
lines are exchanged inside.

## Main definitions

* `BranchedCover.shrink`: Alexander's trick.
* `BranchedCover.moveHomeo`: the homeomorphisms of space.
* `BranchedCover.moveCore`: the compact part of the slice.
* `BranchedCover.movePath`: the new branch line, a smooth graph over the angle.

## Main results

* `BranchedCover.moveMap_eq_cubic`: the moved covering is the standard one outside the core.
* `BranchedCover.moveHomeo_symm_mem_iff`: so is its branch set.
* `BranchedCover.contDiff_movePath`.
-/

open Set Function
open scoped ContDiff Topology

noncomputable section

namespace BranchedCover

/-! ### Alexander's trick -/

/-- The map `w ↦ t f (w / t)`, the identity for `t = 0`. -/
def shrink (f : ℂ → ℂ) (t : ℝ) (w : ℂ) : ℂ := if t = 0 then w else t * f (w / t)

variable {f f' : ℂ → ℂ} {t : ℝ} {w : ℂ}

/-- At time `0` nothing moves. -/
theorem shrink_zero (f : ℂ → ℂ) (w : ℂ) : shrink f 0 w = w := if_pos rfl

/-- At time `1` it is the map. -/
theorem shrink_one (f : ℂ → ℂ) (w : ℂ) : shrink f 1 w = f w := by simp [shrink]

/-- Alexander's trick commutes with inverses. -/
theorem shrink_shrink (h : ∀ v, f (f' v) = v) (t : ℝ) (w : ℂ) :
    shrink f t (shrink f' t w) = w := by
  by_cases ht : t = 0
  · simp [shrink, ht]
  · have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
    simp only [shrink, if_neg ht]
    rw [mul_div_cancel_left₀ _ htC, h, mul_div_cancel₀ _ htC]

/-- A map with compact support is deformed continuously to the identity. -/
theorem continuous_shrink (hf : Continuous f) {C : ℝ} (hC : ∀ v, ‖f v - v‖ ≤ C) :
    Continuous fun p : ℝ × ℂ => shrink f p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t, w⟩ => ?_
  by_cases ht : t = 0
  · subst ht
    have h1 : Filter.Tendsto (fun p : ℝ × ℂ => shrink f p.1 p.2 - p.2) (𝓝 (0, w)) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun p : ℝ × ℂ => |p.1| * C) (fun p => ?_)
        ((continuous_fst.abs.mul continuous_const).tendsto' _ _ (by simp))
      by_cases hp : p.1 = 0
      · simp [shrink, hp]
      · have hpC : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp
        simp only [shrink, if_neg hp]
        calc ‖(p.1 : ℂ) * f (p.2 / p.1) - p.2‖
            = ‖(p.1 : ℂ) * (f (p.2 / p.1) - p.2 / p.1)‖ := by rw [mul_sub, mul_div_cancel₀ _ hpC]
          _ ≤ |p.1| * C := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
    have h2 := h1.add (continuous_snd.tendsto ((0 : ℝ), w))
    simpa [ContinuousAt, shrink] using h2
  · refine ContinuousAt.congr (f := fun p : ℝ × ℂ => (p.1 : ℂ) * f (p.2 / p.1)) ?_ ?_
    · refine ContinuousAt.mul (by fun_prop) (hf.continuousAt.comp ?_)
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (Complex.ofReal_ne_zero.2 ht)
    · filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds (show t ≠ 0 from ht)] with p hp
      exact (if_neg hp).symm

/-- A map supported in an elliptical region is deformed within it. -/
theorem shrink_of_notMem {η : ℝ} (hf : ∀ v ∉ focalDisc η, f v = v) (ht : t ∈ Icc (0 : ℝ) 1)
    (hw : w ∉ focalDisc η) : shrink f t w = w := by
  rcases ht.1.eq_or_lt with rfl | h0
  · exact shrink_zero f w
  · rw [shrink, if_neg h0.ne', hf _ (notMem_focalDisc_div h0 ht.2 hw),
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h0.ne')]

/-! ### The twist in space -/

/-- The time of the deformation at the angle `φ`: `0` up to `θ - δ / 2`, `1` from `θ + δ / 2` on. -/
def moveTime (θ δ φ : ℝ) : ℝ := Real.smoothTransition ((φ - (θ - δ / 2)) / δ)

/-- The time is in `[0, 1]`. -/
theorem moveTime_mem (θ δ φ : ℝ) : moveTime θ δ φ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Below the slice the time is `0`, above it `1`. -/
theorem moveTime_eq {θ δ φ : ℝ} (hδ : 0 < δ) (h : φ ∉ Ioo (θ - δ / 2) (θ + δ / 2)) :
    moveTime θ δ φ = 0 ∨ moveTime θ δ φ = 1 := by
  by_cases h1 : φ ≤ θ - δ / 2
  · exact Or.inl (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))
  · refine Or.inr (Real.smoothTransition.one_of_one_le ?_)
    rw [le_div_iff₀ hδ]
    linarith [not_lt.1 fun h2 => h ⟨not_le.1 h1, h2⟩]

/-- The time is smooth. -/
theorem contDiff_moveTime (θ δ : ℝ) : ContDiff ℝ ∞ (moveTime θ δ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The value at `0` of the angle. -/
theorem halfTurns_zero {η : ℝ} (hη : 0 < η) (k : ℤ) : halfTurns η k 0 = k * Real.pi :=
  halfTurns_of_le hη (by linarith) k

/-- Opposite twists are inverse. -/
theorem cosTwist_halfTurns_neg {η : ℝ} (hη : 0 < η) (k : ℤ) (w : ℂ) :
    cosTwist (halfTurns η k) (cosTwist (halfTurns η (-k)) w) = w := by
  rw [cosTwist_cosTwist (halfTurns_zero hη k) (halfTurns_zero hη (-k))]
  convert cosTwist_zero w using 2
  funext y
  simp [halfTurns]

/-- The deformations of the twists are continuous. -/
theorem continuous_shrink_cosTwist {η : ℝ} (hη : 0 < η) (k : ℤ) :
    Continuous fun p : ℝ × ℂ => shrink (cosTwist (halfTurns η k)) p.1 p.2 := by
  have hc := continuous_cosTwist (contDiff_halfTurns η k).continuous (halfTurns_zero hη k)
  obtain ⟨C, hC⟩ := ((isCompact_focalDisc η).exists_bound_of_continuousOn
    (hc.sub continuous_id).continuousOn)
  refine continuous_shrink hc (C := max C 0) fun v => ?_
  by_cases hv : v ∈ focalDisc η
  · exact (hC v hv).trans (le_max_left _ _)
  · rw [cosTwist_halfTurns_of_notMem hη k hv, sub_self, norm_zero]
    exact le_max_right _ _

variable {η θ δ : ℝ} (hη : 0 < η) (k : ℤ)

/-- The twist by `k` half turns above the slice, deformed to the identity below it. -/
def moveHomeo (θ δ : ℝ) : ℂ × ℝ ≃ₜ ℂ × ℝ where
  toFun p := (shrink (cosTwist (halfTurns η k)) (moveTime θ δ p.2) p.1, p.2)
  invFun p := (shrink (cosTwist (halfTurns η (-k))) (moveTime θ δ p.2) p.1, p.2)
  left_inv p := by
    refine Prod.ext (shrink_shrink (fun v => ?_) _ _) rfl
    simpa using cosTwist_halfTurns_neg hη (-k) v
  right_inv p := Prod.ext (shrink_shrink (cosTwist_halfTurns_neg hη k) _ _) rfl
  continuous_toFun := ((continuous_shrink_cosTwist hη k).comp
    (((contDiff_moveTime θ δ).continuous.comp continuous_snd).prodMk continuous_fst)).prodMk
      continuous_snd
  continuous_invFun := ((continuous_shrink_cosTwist hη (-k)).comp
    (((contDiff_moveTime θ δ).continuous.comp continuous_snd).prodMk continuous_fst)).prodMk
      continuous_snd

/-- The inverse of a move is the opposite one. -/
theorem moveHomeo_symm_apply (p : ℂ × ℝ) :
    (moveHomeo hη k θ δ).symm p = moveHomeo hη (-k) θ δ p := rfl

/-- Outside the elliptical region the move is the identity. -/
theorem moveHomeo_of_notMem {p : ℂ × ℝ} (hp : p.1 ∉ focalDisc η) :
    moveHomeo hη k θ δ p = p :=
  Prod.ext (shrink_of_notMem (fun _ hv => cosTwist_halfTurns_of_notMem hη k hv)
    (moveTime_mem θ δ p.2) hp) rfl

/-- The move keeps the elliptical region. -/
theorem moveHomeo_fst_mem_iff (p : ℂ × ℝ) :
    (moveHomeo hη k θ δ p).1 ∈ focalDisc η ↔ p.1 ∈ focalDisc η := by
  refine ⟨fun h => by_contra fun hp => hp ?_, fun hp => by_contra fun h => h ?_⟩
  · rwa [moveHomeo_of_notMem hη k hp] at h
  · rwa [(moveHomeo hη k θ δ).injective (moveHomeo_of_notMem hη k h)]

/-- The part of the slice where the covering changes. -/
def moveCore (η θ δ : ℝ) : Set (ℂ × ℝ) := focalDisc η ×ˢ Icc (θ - δ / 2) (θ + δ / 2)

/-- The core is compact. -/
theorem isCompact_moveCore (η θ δ : ℝ) : IsCompact (moveCore η θ δ) :=
  (isCompact_focalDisc η).prod isCompact_Icc

/-- A thin core lies in the slice. -/
theorem moveCore_subset_segmentSlab (hη : 0 < η) (hδ : 0 < δ)
    (hηδ : 2 * (Real.exp η - 1) < δ) : moveCore η θ δ ⊆ segmentSlab θ δ :=
  prod_mono (focalDisc_subset_thickening hη.le hηδ)
    (Icc_subset_Ioo (by linarith) (by linarith))

/-- The move keeps the slice. -/
theorem moveHomeo_mem_segmentSlab_iff (hηδ : 2 * (Real.exp η - 1) < δ) (p : ℂ × ℝ) :
    moveHomeo hη k θ δ p ∈ segmentSlab θ δ ↔ p ∈ segmentSlab θ δ := by
  by_cases hp : p.1 ∈ focalDisc η
  · exact and_congr_left' (iff_of_true
      (focalDisc_subset_thickening hη.le hηδ ((moveHomeo_fst_mem_iff hη k p).2 hp))
      (focalDisc_subset_thickening hη.le hηδ hp))
  · rw [moveHomeo_of_notMem hη k hp]

/-- The standard covering in coordinates. -/
def cubicLevel (q : ℂ × ℝ) : ℂ × ℝ := (cubic q.1, q.2)

/-- The standard covering after Montesinos' move. -/
def moveMap (θ δ : ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  moveHomeo hη 3 θ δ (cubicLevel ((moveHomeo (show 0 < η / 3 by linarith) 1 θ δ).symm q))

/-- The moved covering is the standard one outside the core. -/
theorem moveMap_eq_cubic (hδ : 0 < δ) {q : ℂ × ℝ} (hq : cubicLevel q ∉ moveCore η θ δ) :
    moveMap hη θ δ q = cubicLevel q := by
  have hη' : 0 < η / 3 := by linarith
  by_cases hD : cubic q.1 ∈ focalDisc η
  · have hφ : q.2 ∉ Ioo (θ - δ / 2) (θ + δ / 2) := fun h =>
      hq ⟨hD, Ioo_subset_Icc_self h⟩
    rw [moveMap, moveHomeo_symm_apply]
    refine Prod.ext ?_ rfl
    show shrink (cosTwist (halfTurns η 3)) (moveTime θ δ q.2)
      (cubic (shrink (cosTwist (halfTurns (η / 3) (-1))) (moveTime θ δ q.2) q.1)) = cubic q.1
    rcases moveTime_eq hδ hφ with h | h <;> rw [h]
    · rw [shrink_zero, shrink_zero]
    · rw [shrink_one, shrink_one, cubic_cosTwist (halfTurns_zero hη (-3)) (halfTurns_zero hη' (-1))
        (fun y => ?_), cosTwist_halfTurns_neg hη 3]
      simp only [halfTurns]
      rw [show (η - 3 * y) / (η / 2) = (η / 3 - y) / (η / 3 / 2) by field_simp]
      push_cast
      ring
  · rw [moveMap, moveHomeo_symm_apply, moveHomeo_of_notMem hη' (-1)
      (fun h => hD ((cubic_mem_focalDisc_iff hη.le _).2 h))]
    exact moveHomeo_of_notMem hη 3 hD

/-- Outside the core the moved branch lines are the old ones. -/
theorem moveHomeo_symm_mem_iff (hδ : 0 < δ) {k : ℤ} (hk : Odd k) {q : ℂ × ℝ}
    (hq : q ∉ moveCore η θ δ) :
    ((moveHomeo hη k θ δ).symm q).1 ∈ ({2, -2} : Set ℂ) ↔ q.1 ∈ ({2, -2} : Set ℂ) := by
  by_cases hD : q.1 ∈ focalDisc η
  · have hφ : q.2 ∉ Ioo (θ - δ / 2) (θ + δ / 2) := fun h => hq ⟨hD, Ioo_subset_Icc_self h⟩
    rw [moveHomeo_symm_apply]
    show shrink (cosTwist (halfTurns η (-k))) (moveTime θ δ q.2) q.1 ∈ _ ↔ _
    rcases moveTime_eq hδ hφ with h | h <;> rw [h]
    · rw [shrink_zero]
    · rw [shrink_one]
      have h2 := two_mem_focalDisc (η / 2)
      constructor
      · intro hmem
        have he := cosTwist_halfTurns_neg hη k q.1
        rcases hmem with hm | hm <;> rw [hm] at he
        · rw [cosTwist_halfTurns_of_mem hη hk h2.1] at he
          exact Or.inr he.symm
        · rw [cosTwist_halfTurns_of_mem hη hk h2.2, neg_neg] at he
          exact Or.inl he.symm
      · rintro (hm | hm) <;> rw [hm]
        · rw [cosTwist_halfTurns_of_mem hη hk.neg h2.1]
          exact Or.inr rfl
        · rw [cosTwist_halfTurns_of_mem hη hk.neg h2.2, neg_neg]
          exact Or.inl rfl
  · rw [moveHomeo_symm_apply, moveHomeo_of_notMem hη (-k) hD]

/-! ### The new branch lines -/

/-- The branch line that starts at `2` below the slice. -/
def movePath (θ δ φ : ℝ) : ℂ := (moveHomeo hη 3 θ δ (2, φ)).1

/-- The move of a branch point. -/
theorem moveHomeo_two (φ : ℝ) : moveHomeo hη 3 θ δ (2, φ) = (movePath hη θ δ φ, φ) := rfl

/-- The other line is opposite. -/
theorem moveHomeo_neg_two (φ : ℝ) : moveHomeo hη 3 θ δ (-2, φ) = (-movePath hη θ δ φ, φ) := by
  refine Prod.ext ?_ rfl
  show shrink _ _ (-2) = -shrink _ _ 2
  unfold shrink
  split_ifs
  · rfl
  · rw [neg_div, cosTwist_neg (halfTurns_zero hη 3)]
    ring

/-- The two new lines do not meet. -/
theorem movePath_ne_zero (φ : ℝ) : movePath hη θ δ φ ≠ 0 := by
  intro h
  have h1 : moveHomeo hη 3 θ δ (2, φ) = moveHomeo hη 3 θ δ (-2, φ) := by
    rw [moveHomeo_two, moveHomeo_neg_two, h, neg_zero]
  have := congrArg Prod.fst ((moveHomeo hη 3 θ δ).injective h1)
  norm_num at this

/-- The new lines stay in the region. -/
theorem movePath_mem (φ : ℝ) : movePath hη θ δ φ ∈ focalDisc η :=
  (moveHomeo_fst_mem_iff hη 3 (2, φ)).2 (two_mem_focalDisc η).1

include hη in
/-- The path of `2` under Alexander's trick is smooth at the times in `[0, 1]`. -/
theorem contDiffAt_shrink_two {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun t => shrink (cosTwist (halfTurns η 3)) t 2) t := by
  rcases ht.1.eq_or_lt with rfl | h0
  · refine (contDiffAt_const (c := (2 : ℂ))).congr_of_eventuallyEq ?_
    have hlim : ∀ᶠ s : ℝ in 𝓝 0, 4 * Real.cosh η * |s| < 4 :=
      (show Continuous fun s : ℝ => 4 * Real.cosh η * |s| by fun_prop).continuousAt.eventually
        (Iio_mem_nhds (show 4 * Real.cosh η * |0| < 4 by norm_num))
    filter_upwards [hlim] with s hs
    by_cases hs0 : s = 0
    · exact if_pos hs0
    · rw [shrink, if_neg hs0, cosTwist_halfTurns_of_notMem hη, mul_div_cancel₀ _
        (Complex.ofReal_ne_zero.2 hs0)]
      intro hmem
      have h1 : ‖(2 : ℂ) / s - 2‖ + ‖(2 : ℂ) / s + 2‖ ≤ 4 * Real.cosh η := hmem
      have h2 := norm_add_le ((2 : ℂ) / s - 2) ((2 : ℂ) / s + 2)
      rw [show (2 : ℂ) / s - 2 + ((2 : ℂ) / s + 2) = 4 / s by ring, norm_div,
        RCLike.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        div_le_iff₀ (abs_pos.2 hs0)] at h2
      nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg s)]
  rcases ht.2.eq_or_lt with rfl | h1
  · refine (contDiffAt_const (c := (-2 : ℂ))).congr_of_eventuallyEq ?_
    have hlim : ∀ᶠ s : ℝ in 𝓝 1, focalSum ((2 : ℂ) / s) < 4 * Real.cosh (η / 2) ∧ s ≠ 0 := by
      refine Filter.Eventually.and ?_ (eventually_ne_nhds one_ne_zero)
      have hc : ContinuousAt (fun s : ℝ => focalSum ((2 : ℂ) / s)) 1 :=
        continuous_focalSum.continuousAt.comp
          (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
      refine hc.eventually (Iio_mem_nhds ?_)
      have hgt : (1 : ℝ) < Real.cosh (η / 2) := Real.one_lt_cosh.2 (by linarith)
      norm_num [focalSum]
      linarith
    filter_upwards [hlim] with s hs
    rw [shrink, if_neg hs.2, cosTwist_halfTurns_of_mem hη (k := 3) ⟨1, by norm_num⟩ hs.1.le,
      mul_neg, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hs.2)]
  · have hs1 : 1 < 1 / t := by rw [lt_div_iff₀ h0]; linarith
    set g : ℝ → ℂ := fun s => (s : ℂ) * (2 * Complex.cos
      ((Real.arcosh (1 / s) : ℂ) * Complex.I + (halfTurns η 3 (Real.arcosh (1 / s)) : ℂ)))
    have harc : ContDiffAt ℝ ∞ (fun s : ℝ => Real.arcosh (1 / s)) t :=
      (Real.contDiffAt_arcosh hs1).comp t (contDiffAt_const.div contDiffAt_id h0.ne')
    have hg : ContDiffAt ℝ ∞ g t := by
      have hof : ∀ {u : ℝ → ℝ}, ContDiffAt ℝ ∞ u t → ContDiffAt ℝ ∞ (fun s => (u s : ℂ)) t :=
        fun hu => Complex.ofRealCLM.contDiff.contDiffAt.comp t hu
      exact (hof contDiffAt_id).mul (contDiffAt_const.mul
        ((Complex.contDiff_cos.restrict_scalars ℝ).contDiffAt.comp t
          (((hof harc).mul contDiffAt_const).add
            (hof ((contDiff_halfTurns η 3).contDiffAt.comp t harc)))))
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h0 h1] with s hs
    have hy : 1 ≤ 1 / s := by rw [le_div_iff₀ hs.1]; linarith [hs.2]
    have hcos : (2 : ℂ) / s = 2 * Complex.cos ((Real.arcosh (1 / s) : ℂ) * Complex.I) := by
      rw [Complex.cos_mul_I, ← Complex.ofReal_cosh, Real.cosh_arcosh hy]
      push_cast
      ring
    rw [shrink, if_neg hs.1.ne', hcos, cosTwist_two_mul_cos (halfTurns_zero hη 3)]
    simp only [g, twistAngle, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, if_pos (Real.arcosh_nonneg hy)]

/-- The new branch lines are smooth graphs over the angle. -/
theorem contDiff_movePath : ContDiff ℝ ∞ (movePath hη θ δ) :=
  contDiff_iff_contDiffAt.2 fun φ =>
    (contDiffAt_shrink_two hη (moveTime_mem θ δ φ)).comp φ (contDiff_moveTime θ δ).contDiffAt

end BranchedCover
