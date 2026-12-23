/-
The box round the ball of a separating cut.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.LegFigure
import Canon.Lemmas.Skein.CubeChart
import Canon.Other.Proofs.Lemmas.FiniteType.Box.Straightening
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumBox
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.WindowColumn

/-!
# The box round the ball of a separating cut

The places of a row and its width are moved onto the directions of the legs and of the coupon, the
heights below the cube are compressed and then divided by the lengths of the directions, and the
cube is carried round the unit ball.  So a vertical line below the middle goes to a ray through
its place, at a distance from the centre that depends on the depth alone, and the column down to
the depth five stays within the collar.

## Main definitions

* `DGGPR.SphereSum.IsPlaceProfile`, `DGGPR.SphereSum.IsDepthProfile`: the changes of variable.
* `DGGPR.SphereSum.placeShear`, `DGGPR.SphereSum.sumBox`: the box.

## Main results

* `DGGPR.SphereSum.exists_isPlaceProfile`, `DGGPR.SphereSum.exists_isDepthProfile`
* `DGGPR.SphereSum.exists_motion_sumBox`: near the cube it is the end of a motion.
* `DGGPR.SphereSum.sumBox_radial`, `DGGPR.SphereSum.fderiv_sumBox_radial`
* `DGGPR.SphereSum.closedBall_subset_sumBox`
-/

noncomputable section

open Set Function Metric Real Canon DGGPR.Spanning
open scoped Manifold ContDiff Topology

namespace DGGPR.SphereSum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The change `w` of places fixes the places of `n` legs and the edges of the cube and carries
the unit interval about zero onto the width of the coupon. -/
structure IsPlaceProfile (n : ℕ) (w : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ w
  deriv_pos : ∀ t, 0 < deriv w t
  place : ∀ j, w (legPlace n j - 1 / 2) = legPlace n j - 1 / 2
  left : w (-(1 / 2)) = couponMargin n - 1 / 2
  right : w (1 / 2) = 1 / 2 - couponMargin n
  leftEdge : w (-1) = -1
  rightEdge : w 1 = 1

/-- The changes of places exist when there is a leg. -/
theorem exists_isPlaceProfile {n : ℕ} (hn : 0 < n) : ∃ w, IsPlaceProfile n w := by
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  set m := couponMargin n with hm
  have hm0 := couponMargin_pos n
  have hm1 : m < 1 / (n + 1 : ℝ) := by
    rw [hm, couponMargin, one_div_lt_one_div (by positivity) hn1]
    linarith
  have hm2 : 1 / (n + 1 : ℝ) ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact one_div_le_one_div_of_le two_pos (by linarith)
  -- the values at the places and at the ends of the width
  set e : Fin (n + 2) → ℝ := fun i => (i : ℕ) / (n + 1 : ℝ) - 1 / 2 with he
  set p : Fin (n + 2) → ℝ := fun i =>
    if (i : ℕ) = 0 then m - 1 / 2 else if (i : ℕ) = n + 1 then 1 / 2 - m else e i with hp
  set t' : Fin (n + 4) → ℝ := fun i =>
    if (i : ℕ) = 0 then -1 else if h : (i : ℕ) < n + 3 then e ⟨i - 1, by omega⟩ else 1 with ht'
  set p' : Fin (n + 4) → ℝ := fun i =>
    if (i : ℕ) = 0 then -1 else if h : (i : ℕ) < n + 3 then p ⟨i - 1, by omega⟩ else 1 with hp'
  have hem : StrictMono e := fun a b h => by
    simp only [he]
    have : (a : ℝ) < b := by exact_mod_cast h
    gcongr
  have he01 : ∀ i, e i ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := fun i => by
    have h1 : ((i : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have h2 : ((i : ℕ) : ℝ) / (n + 1) ≤ 1 := (div_le_one hn1).2 h1
    have h3 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) / (n + 1) := by positivity
    simp only [he, mem_Icc]
    constructor <;> linarith
  have hpm : StrictMono p := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    have hi : (i : ℕ) < n + 1 := i.2
    simp only [hp, he, Fin.val_castSucc, Fin.val_succ, Nat.succ_ne_zero, if_false]
    rw [if_neg (show ¬ (i : ℕ) = n + 1 by omega)]
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · rw [if_pos h0, h0, if_neg (by omega)]
      push_cast
      rw [sub_lt_sub_iff_right]
      simpa using hm1
    · rw [if_neg (by omega)]
      by_cases h1 : (i : ℕ) + 1 = n + 1
      · rw [if_pos h1]
        have e' : ((i : ℕ) : ℝ) = n := by exact_mod_cast (show (i : ℕ) = n by omega)
        rw [e', show (n : ℝ) / (n + 1) = 1 - 1 / (n + 1 : ℝ) by field_simp; ring]
        linarith
      · rw [if_neg h1]
        push_cast
        gcongr
        linarith
  have hp01 : ∀ i, p i ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := fun i => by
    simp only [hp]
    split_ifs
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact he01 i
  have hmono : ∀ q : Fin (n + 2) → ℝ, StrictMono q → (∀ i, q i ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) →
      StrictMono fun i : Fin (n + 4) => if (i : ℕ) = 0 then (-1 : ℝ) else
        if h : (i : ℕ) < n + 3 then q ⟨i - 1, by omega⟩ else 1 := fun q hq hq' => by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    have hi : (i : ℕ) < n + 3 := i.2
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.succ_ne_zero, if_false, dif_pos hi]
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · rw [if_pos h0, dif_pos (by omega)]
      linarith [(hq' ⟨(i : ℕ) + 1 - 1, by omega⟩).1]
    · rw [if_neg (by omega)]
      by_cases h1 : (i : ℕ) + 1 < n + 3
      · rw [dif_pos h1]
        exact hq (show (i : ℕ) - 1 < (i : ℕ) + 1 - 1 by omega)
      · rw [dif_neg h1]
        linarith [(hq' ⟨(i : ℕ) - 1, by omega⟩).2]
  obtain ⟨w, hw, hw', hwv⟩ := exists_increasing_through (n + 3) t' p' (hmono e hem he01)
    (hmono p hpm hp01)
  have hval : ∀ (k : ℕ) (hk : k < n + 2), w (e ⟨k, hk⟩) = p ⟨k, hk⟩ := fun k hk => by
    have := hwv ⟨k + 1, by omega⟩
    simpa [ht', hp', show k + 1 < n + 3 by omega] using this
  refine ⟨w, hw, hw', fun j => ?_, ?_, ?_, ?_, ?_⟩
  · have hj := j.2
    have := hval ((j : ℕ) + 1) (by omega)
    rw [show legPlace n j - 1 / 2 = e ⟨(j : ℕ) + 1, by omega⟩ by simp [he, legPlace], this]
    simp [hp, show ¬ (j : ℕ) = n by omega]
  · simpa [hp, he] using hval 0 (by omega)
  · have := hval (n + 1) (by omega)
    simp only [hp, he, Nat.succ_ne_zero, if_false, if_true, Nat.cast_add, Nat.cast_one] at this
    rwa [div_self hn1.ne', show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at this
  · simpa [ht', hp'] using hwv 0
  · simpa [ht', hp'] using hwv (Fin.last (n + 3))

/-- The change `k` of heights keeps the cube and compresses the column below it into the collar,
with the two coupons at the depths nine to seven tenths and sixteen to fourteen fifths. -/
structure IsDepthProfile (k : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ k
  deriv_pos : ∀ t, 0 < deriv k t
  floor : k (-5) = -(9 / 5)
  farCoupon : k (-(16 / 5)) = -(8 / 5) ∧ k (-(14 / 5)) = -(7 / 5)
  below : k (-(16 / 15)) = -(16 / 15)
  bottom : k (-1) = -1
  nearCoupon : k (-(9 / 10)) = -(9 / 10) ∧ k (-(7 / 10)) = -(7 / 10)
  middle : k (-(1 / 2)) = -(1 / 2)
  top : k 1 = 1
  above : k (16 / 15) = 16 / 15

/-- The changes of heights exist. -/
theorem exists_isDepthProfile : ∃ k, IsDepthProfile k := by
  obtain ⟨k, hk, hk', hkt⟩ := exists_increasing_through 9
    ![-5, -(16 / 5), -(14 / 5), -(16 / 15), -1, -(9 / 10), -(7 / 10), -(1 / 2), 1, 16 / 15]
    ![-(9 / 5), -(8 / 5), -(7 / 5), -(16 / 15), -1, -(9 / 10), -(7 / 10), -(1 / 2), 1, 16 / 15]
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp [Fin.castSucc] <;> norm_num)
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp [Fin.castSucc] <;> norm_num)
  exact ⟨k, hk, hk', hkt 0, ⟨hkt 1, hkt 2⟩, hkt 3, hkt 4, ⟨hkt 5, hkt 6⟩, hkt 7, hkt 8, hkt 9⟩

/-- The change of places with the heights changed by `k` and divided by the lengths of the
directions. -/
def placeShear (w k : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[w (z 0), k (z 1) / √(1 + w (z 0) ^ 2), z 2]

/-- The box with the places `w` and the heights `k`. -/
def sumBox (w k : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ballBox (placeShear w k z)

private theorem sqrt_dir_pos (a : ℝ) : 0 < √(1 + a ^ 2) := sqrt_pos.2 (by positivity)

variable {n : ℕ} {w k : ℝ → ℝ}

/-- The change of places is strictly increasing. -/
theorem IsPlaceProfile.strictMono (h : IsPlaceProfile n w) : StrictMono w :=
  strictMono_of_deriv_pos h.deriv_pos

/-- The change of depths is strictly increasing. -/
theorem IsDepthProfile.strictMono (hk : IsDepthProfile k) : StrictMono k :=
  strictMono_of_deriv_pos hk.deriv_pos

/-- The places of the cube go into the cube. -/
theorem IsPlaceProfile.abs_le (h : IsPlaceProfile n w) {x : ℝ} (hx : |x| ≤ 1) : |w x| ≤ 1 := by
  obtain ⟨h1, h2⟩ := _root_.abs_le.1 hx
  exact _root_.abs_le.2 ⟨h.leftEdge ▸ h.strictMono.monotone h1,
    h.rightEdge ▸ h.strictMono.monotone h2⟩

/-- The width goes into the width of the coupon. -/
theorem IsPlaceProfile.abs_le_half (h : IsPlaceProfile n w) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |w x| ≤ 1 / 2 := by
  obtain ⟨h1, h2⟩ := _root_.abs_le.1 hx
  have := couponMargin_pos n
  exact _root_.abs_le.2 ⟨le_trans (by linarith) (h.left ▸ h.strictMono.monotone h1),
    le_trans (h.strictMono.monotone h2) (by linarith [h.right])⟩

private theorem contDiff_placeShear (hw : ContDiff ℝ ∞ w) (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (placeShear w k) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun z : E3 => z i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact hw.comp (hc 0)
  · exact (hk.comp (hc 1)).div ((contDiff_const.add ((hw.comp (hc 0)).pow 2)).sqrt fun z =>
      (show (0 : ℝ) < 1 + w (z 0) ^ 2 by positivity).ne') fun z => (sqrt_dir_pos _).ne'
  · exact hc 2

private theorem placeShear_injective (h : IsPlaceProfile n w) (hk : IsDepthProfile k) :
    Injective (placeShear w k) :=
  fun u v e => by
  have e0 := congrArg (fun q : E3 => q 0) e
  have e1 := congrArg (fun q : E3 => q 1) e
  have e2 := congrArg (fun q : E3 => q 2) e
  simp [placeShear] at e0 e1 e2
  have h0 : u 0 = v 0 := h.strictMono.injective e0
  rw [h0] at e1
  have h1 : u 1 = v 1 := hk.strictMono.injective ((div_left_inj' (sqrt_dir_pos _).ne').1 e1)
  ext i
  fin_cases i
  exacts [h0, h1, e2]

/-- The rate of the second coordinate of the shear along the first. -/
private def shearRate (w k : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(k (z 1) * w (z 0) * deriv w (z 0)) / √(1 + w (z 0) ^ 2) ^ 3

private theorem fderiv_placeShear (hw : ContDiff ℝ ∞ w) (hk : ContDiff ℝ ∞ k) (z u : E3) :
    fderiv ℝ (placeShear w k) z u =
      !₂[deriv w (z 0) * u 0, deriv k (z 1) * u 1 / √(1 + w (z 0) ^ 2) + shearRate w k z * u 0,
        u 2] := by
  have hd := (contDiff_placeShear hw hk).differentiable (by simp) z
  have hwd : HasDerivAt (fun s : ℝ => w (z 0 + s * u 0)) (deriv w (z 0) * u 0) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => z 0 + s * u 0) (u 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u 0)).const_add (z 0)
    exact HasDerivAt.comp (0 : ℝ) (by simpa using (hw.differentiable (by simp) (z 0)).hasDerivAt) h1
  have h1 : HasDerivAt (fun s : ℝ => k (z 1 + s * u 1)) (deriv k (z 1) * u 1) 0 := by
    have h1' : HasDerivAt (fun s : ℝ => z 1 + s * u 1) (u 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u 1)).const_add (z 1)
    exact HasDerivAt.comp (0 : ℝ)
      (by simpa using (hk.differentiable (by simp) (z 1)).hasDerivAt) h1'
  have h2 : HasDerivAt (fun s : ℝ => z 2 + s * u 2) (u 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u 2)).const_add (z 2)
  have hs := ((hwd.pow 2).const_add 1).sqrt (show (1 : ℝ) + w (z 0 + 0 * u 0) ^ 2 ≠ 0 from
    (show (0 : ℝ) < 1 + w (z 0 + 0 * u 0) ^ 2 by positivity).ne')
  have hq := h1.div hs (sqrt_dir_pos _).ne'
  ext i
  refine (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp _
    hd.hasFDerivAt).hasLineDerivAt u).unique ?_
  show HasDerivAt (fun s : ℝ => placeShear w k (z + s • u) i) _ 0
  fin_cases i
  · simpa [placeShear] using hwd
  · have hq' : HasDerivAt (fun s : ℝ => k (z 1 + s * u 1) / √(1 + w (z 0 + s * u 0) ^ 2))
        (deriv k (z 1) * u 1 / √(1 + w (z 0) ^ 2) + shearRate w k z * u 0) 0 := by
      refine hq.congr_deriv ?_
      have h0 := (sqrt_dir_pos (w (z 0))).ne'
      simp [shearRate]
      field_simp
      ring
    simpa [placeShear] using hq'
  · simpa [placeShear] using h2

private theorem isPositiveEmbedding_placeShear (h : IsPlaceProfile n w)
    (hk : IsDepthProfile k) :
    Skein.IsPositiveEmbedding (standardOrientation 3) (placeShear w k) := by
  refine isPositiveEmbedding_of_det_fderiv_pos (contDiff_placeShear h.contDiff hk.contDiff)
    (placeShear_injective h hk) fun z => ?_
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, fderiv_placeShear h.contDiff hk.contDiff]
  exact mul_pos (h.deriv_pos _) (div_pos (hk.deriv_pos _) (sqrt_dir_pos _))

/-- In a ball of radius ten about the cube the box is the end of a motion of space. -/
theorem exists_motion_sumBox (h : IsPlaceProfile n w) (hk : IsDepthProfile k) :
    ∃ Φ : AmbientIsotopy, ∀ z ∈ closedBall (0 : E3) 10, Φ.toFun 1 z = sumBox w k z := by
  obtain ⟨H, hH⟩ := exists_ambientIsotopy_eqOn_id (isPositiveEmbedding_placeShear h hk)
    (isCompact_closedBall (0 : E3) 10)
  obtain ⟨Ψ, hΨ⟩ := exists_motion_ballBox
  refine ⟨H.symm.trans Ψ, fun z hz => ?_⟩
  show Ψ.toFun 1 (H.symm.toFun 1 z) = _
  rw [hΨ]
  refine congrArg ballBox ?_
  have := congrArg (H.symm.toFun 1) (hH z hz)
  rw [show H.symm.toFun 1 (H.toFun 1 (placeShear w k z)) = placeShear w k z
    from H.left_inv 1 _] at this
  exact this.symm

/-- **Below the middle the box is radial.** -/
theorem sumBox_radial (h : IsPlaceProfile n w) (hk : IsDepthProfile k) {x y : ℝ} (hx : |x| ≤ 1 / 2)
    (hy : y ≤ -(1 / 2)) :
    sumBox w k !₂[x, y, 0] = (11 / 5 * -k y / √(1 + w x ^ 2)) • !₂[w x, -1, 0] := by
  have hX := h.abs_le_half hx
  have hs : √(1 + w x ^ 2) ≤ 9 / 8 := by
    rw [sqrt_le_left (by norm_num)]
    nlinarith [sq_abs (w x), abs_nonneg (w x)]
  have hky : k y ≤ -(1 / 2) := hk.middle ▸ hk.strictMono.monotone hy
  have hy' : k y / √(1 + w x ^ 2) ≤ -(3 / 8) := by
    rw [div_le_iff₀ (sqrt_dir_pos _)]
    nlinarith
  rw [sumBox, placeShear]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [ballBox_radial _ hy']
  congr 1
  ring

/-- At those points the box is no nearer or further than the depth says. -/
theorem norm_sumBox_radial (h : IsPlaceProfile n w) (hk : IsDepthProfile k) {x y : ℝ}
    (hx : |x| ≤ 1 / 2) (hy : y ≤ -(1 / 2)) : ‖sumBox w k !₂[x, y, 0]‖ = 11 / 5 * -k y := by
  have hky : k y ≤ -(1 / 2) := hk.middle ▸ hk.strictMono.monotone hy
  have hn : ‖(!₂[w x, -1, 0] : E3)‖ = √(1 + w x ^ 2) := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    ring_nf
  rw [sumBox_radial h hk hx hy, norm_smul, hn, Real.norm_of_nonneg
    (div_nonneg (by linarith) (sqrt_nonneg _)), div_mul_cancel₀ _ (sqrt_dir_pos _).ne']

/-- There upwards is inwards along the ray, to the right is to the right up to the ray and off the
plane is off the plane. -/
theorem fderiv_sumBox_radial (h : IsPlaceProfile n w) (hk : IsDepthProfile k) {x y : ℝ}
    (hx : |x| ≤ 1 / 2) (hy : y ≤ -(1 / 2)) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < c ∧ ∀ u : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (sumBox w k) !₂[x, y, 0] u =
        (a * u 0) • EuclideanSpace.single 0 1 +
          (b * u 0 - c * u 1) • !₂[w x, -1, 0] +
          (11 / 5 * u 2) • EuclideanSpace.single 2 1 := by
  set z : E3 := !₂[x, y, 0]
  have hX := h.abs_le_half hx
  have hs : √(1 + w x ^ 2) ≤ 9 / 8 := by
    rw [sqrt_le_left (by norm_num)]
    nlinarith [sq_abs (w x), abs_nonneg (w x)]
  have hky : k y ≤ -(1 / 2) := hk.middle ▸ hk.strictMono.monotone hy
  have hy' : k y / √(1 + w x ^ 2) < -(3 / 8) := by
    rw [div_lt_iff₀ (sqrt_dir_pos _)]
    nlinarith
  obtain ⟨Ψ, hΨ⟩ := exists_motion_ballBox
  have hb : Differentiable ℝ ballBox := hΨ ▸ (Ψ.smooth_at 1).differentiable (by simp)
  refine ⟨-(11 / 5) * deriv w x * (k y / √(1 + w x ^ 2)), -(11 / 5) * shearRate w k z,
    11 / 5 * deriv k y / √(1 + w x ^ 2),
    mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) (h.deriv_pos x))
      (lt_trans hy' (by norm_num)),
    div_pos (mul_pos (by norm_num) (hk.deriv_pos y)) (sqrt_dir_pos _), fun u => ?_⟩
  have he : sumBox w k = ballBox ∘ placeShear w k := rfl
  rw [he, fderiv_comp z (hb _)
    ((contDiff_placeShear h.contDiff hk.contDiff).differentiable (by simp) z)]
  show fderiv ℝ ballBox (placeShear w k z) (fderiv ℝ (placeShear w k) z u) = _
  rw [fderiv_ballBox (by simpa [placeShear, z] using hy'), fderiv_placeShear h.contDiff hk.contDiff]
  ext i
  fin_cases i <;> simp [placeShear, z] <;> ring

/-- The cube goes into the ball of radius four. -/
theorem sumBox_mem_ball (h : IsPlaceProfile n w) (hk : IsDepthProfile k)
    {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ Skein.columnBox (-(16 / 15)) (16 / 15)) : sumBox w k z ∈ ball (0 : E3) 4 := by
  obtain ⟨h0, h2, h1⟩ := hz
  have hs : 1 ≤ √(1 + w (z 0) ^ 2) := one_le_sqrt.2 (by nlinarith)
  refine ballBox_mem_ball (by simpa [placeShear] using h.abs_le h0) ?_
    (by simpa [placeShear] using h2)
  have hle : |k (z 1) / √(1 + w (z 0) ^ 2)| ≤ 16 / 15 := by
    rw [abs_div, abs_of_pos (sqrt_dir_pos _)]
    exact (div_le_self (abs_nonneg _) hs).trans (_root_.abs_le.2
      ⟨hk.below ▸ hk.strictMono.monotone h1.1, hk.above ▸ hk.strictMono.monotone h1.2⟩)
  simpa [mem_Icc, placeShear] using _root_.abs_le.1 hle

/-- The cube covers the unit ball. -/
theorem closedBall_subset_sumBox (h : IsPlaceProfile n w) (hk : IsDepthProfile k) :
    closedBall (0 : E3) 1 ⊆ sumBox w k '' Skein.modelBox := by
  intro v hv
  obtain ⟨q, hq, rfl⟩ := closedBall_one_subset_ballBox hv
  have hn := norm_ballBox_sq q
  have hv1 : ‖ballBox q‖ ^ 2 ≤ 1 := by
    nlinarith [mem_closedBall_zero_iff.1 hv, norm_nonneg (ballBox q)]
  have hq1 : |q 1| ≤ 1 / 2 := abs_le_of_sq_le_sq
    (by nlinarith [sq_nonneg (q 0 * ballBoxWidth (q 1)), sq_nonneg (q 2)]) (by norm_num)
  obtain ⟨x, hx, hxq⟩ : q 0 ∈ w '' Ioo (-1) 1 := by
    have := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1) h.contDiff.continuous.continuousOn
    rw [h.leftEdge, h.rightEdge] at this
    exact this (by simpa [abs_lt] using hq 0)
  obtain ⟨y, hy, hyq⟩ : q 1 * √(1 + q 0 ^ 2) ∈ k '' Ioo (-1) 1 := by
    have := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1) hk.contDiff.continuous.continuousOn
    rw [hk.bottom, hk.top] at this
    refine this (_root_.abs_lt.1 ?_)
    have hq0 : |q 0| < 1 := hq 0
    have hs : √(1 + q 0 ^ 2) < 3 / 2 := by
      rw [sqrt_lt' (by norm_num)]
      nlinarith [sq_abs (q 0), abs_nonneg (q 0)]
    rw [abs_mul, abs_of_pos (sqrt_dir_pos _)]
    nlinarith [abs_nonneg (q 1), sqrt_dir_pos (q 0)]
  refine ⟨!₂[x, y, q 2], fun i => ?_, ?_⟩
  · fin_cases i
    · simpa [abs_lt] using hx
    · simpa [abs_lt] using hy
    · simpa using hq 2
  · show ballBox _ = ballBox q
    congr 1
    ext i
    fin_cases i <;> simp [placeShear, hxq, hyq, (sqrt_dir_pos (q 0)).ne']

end DGGPR.SphereSum

end
