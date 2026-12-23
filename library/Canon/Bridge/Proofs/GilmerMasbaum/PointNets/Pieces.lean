/-
The framed pieces of a picture with legs.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Tracks
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.FlatRow
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.PlanarComponent
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.CyclicPieces

/-!
# The framed pieces of a picture with legs

The pieces lie flat at one half height.  A parameter turns their vectors from horizontal ones,
transverse to the tracks, to the vertical one.  The horizontal vectors depend on the tracks alone,
not on their speeds: away from the legs they are unit normals, and along a leg they lie on the first
axis with a length which depends on the height alone.  Where the leg is away from the rows this
length is its level, so that the straight segments along it are graphs of the same level with
nearby slopes: sectors where the leg is a ray.

## Main definitions

* `Canon.BHMVPlanar.legStart`: the place that a leg leaves.
* `Canon.BHMVPlanar.sideVector`, `Canon.BHMVPlanar.sideWidth`: the horizontal vectors.
* `Canon.BHMVPlanar.framedPiece`: the pieces.

## Main results

* `Canon.BHMVPlanar.isPieceFamily_framedPiece`
* `Canon.BHMVPlanar.sideVector_legStart_eq`, `Canon.BHMVPlanar.sideVector_legStart`
-/

noncomputable section

open Set Function Real Bundle
open Canon.PlanarMatching (petalSize bundleSize)
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.BoxAlgebra (flatPt)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g n : ℕ} {a b : Fin g → ℕ} {c : Fin n → ℕ}
  (D : PlanarMatching 0 (petalSize a + bundleSize c))
  (E : PlanarMatching 0 (petalSize b + bundleSize c))

/-! ### The legs among the places -/

/-- The place that a leg leaves: on the upper row for an even leg and on the lower for an odd. -/
def legStart (a b : Fin g → ℕ) (c : Fin n → ℕ) (q : Fin (bundleSize c)) : Place a b c :=
  if Even (q : ℕ) then .inr (Fin.natAdd _ q) else .inl (Fin.natAdd _ q)

/-- The sign of a leg along the first axis: positive for the legs running down. -/
def legSign (c : Fin n → ℕ) (q : Fin (bundleSize c)) : ℝ :=
  if Even (q : ℕ) then 1 else -1

/-- The time on the leg from the lower row at a time on its piece. -/
def legTime (c : Fin n → ℕ) (q : Fin (bundleSize c)) (t : ℝ) : ℝ :=
  if Even (q : ℕ) then 1 - t else t

theorem injective_legStart (a b : Fin g → ℕ) (c : Fin n → ℕ) :
    Injective (legStart a b c) := fun q q' h => by
  unfold legStart at h
  split_ifs at h <;>
    simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff, Fin.val_natAdd] at h
  all_goals exact Fin.ext (by omega)

theorem not_isOutward_legStart (q : Fin (bundleSize c)) : ¬ IsOutward (legStart a b c q) := by
  have ha := PlanarMatching.even_petalSize a
  have hb := PlanarMatching.even_petalSize b
  unfold legStart
  split_ifs with h <;> simp only [IsOutward, Fin.val_natAdd, Nat.even_add, ha, hb, true_iff]
  · exact not_not.2 h
  · exact h

/-- The piece of a leg is the leg. -/
theorem track_legStart (q : Fin (bundleSize c)) (t : ℝ) :
    track D E (legStart a b c q) t = legTrack a b c q (legTime c q t) := by
  rw [track, if_neg (not_isOutward_legStart q)]
  unfold legStart legTime
  split_ifs <;> simp [innerTrack]

/-- The tilt of a piece: the sign of a leg and zero for caps and petals. -/
def tilt (p : Place a b c) : ℝ :=
  if IsOutward p then 0
  else Sum.elim (Fin.append (fun _ => 0) fun _ => -1) (Fin.append (fun _ => 0) fun _ => 1) p

theorem tilt_legStart (q : Fin (bundleSize c)) : tilt (legStart a b c q) = legSign c q := by
  rw [tilt, if_neg (not_isOutward_legStart q)]
  unfold legStart legSign
  split_ifs <;> simp

/-- Only legs are tilted. -/
theorem tilt_cases (p : Place a b c) : tilt p = 0 ∨ ∃ q, legStart a b c q = p := by
  have ha := PlanarMatching.even_petalSize a
  have hb := PlanarMatching.even_petalSize b
  by_cases h : IsOutward p
  · exact .inl (if_pos h)
  rcases p with i | i <;> induction i using Fin.addCases
  · exact .inl (by simp [tilt, h])
  · rename_i q
    refine .inr ⟨q, if_neg ?_⟩
    simpa [IsOutward, Nat.even_add, ha] using h
  · exact .inl (by simp [tilt, h])
  · rename_i q
    refine .inr ⟨q, if_pos ?_⟩
    simpa [IsOutward, Nat.even_add, hb] using h

/-! ### The horizontal vectors -/

/-- One away from the rows, zero next to them. -/
def middleWindow (g : ℕ) (y : ℝ) : ℝ :=
  smoothTransition ((y - 21 / 20) * 10) * smoothTransition ((netHeight g - 21 / 20 - y) * 10)

theorem middleWindow_mem (g : ℕ) (y : ℝ) : middleWindow g y ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
      (smoothTransition.le_one _)⟩

theorem middleWindow_eq_zero {y : ℝ} (h : y ≤ 21 / 20 ∨ netHeight g - 21 / 20 ≤ y) :
    middleWindow g y = 0 := by
  rcases h with h | h
  · rw [middleWindow, smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [middleWindow, smoothTransition.zero_of_nonpos
      (x := (netHeight g - 21 / 20 - y) * 10) (by linarith), mul_zero]

theorem middleWindow_eq_one {y : ℝ} (h : y ∈ Icc (23 / 20) (netHeight g - 23 / 20)) :
    middleWindow g y = 1 := by
  rw [middleWindow, smoothTransition.one_of_one_le (by linarith [h.1]),
    smoothTransition.one_of_one_le (by linarith [h.2]), one_mul]

/-- Near its ends a leg is next to the rows. -/
theorem middleWindow_legRise (g m m' : ℕ) {t : ℝ} (h : |t| < 1 / 3 ∨ |1 - t| < 1 / 3) :
    middleWindow g (legRise g m m' t) = 0 := by
  have k : ∀ (k : ℕ) {u : ℝ}, |u| < 1 / 3 → petalProfile k (6 * u) ≤ 21 / 20 := fun k u hu =>
    (petalProfile_spec k).2.2.2.2.2.1 ▸
      (strictMono_petalProfile k).monotone (by linarith [(abs_lt.1 hu).2])
  rcases h with h | h
  · rw [legRise_of_le g m m' (abs_lt.1 h).2.le]
    exact middleWindow_eq_zero (.inl (k m h))
  · rw [legRise_of_ge g m m' (by linarith [(abs_lt.1 h).2])]
    exact middleWindow_eq_zero (.inr (by linarith [k m' h]))

/-- The tilt in the middle of a piece. -/
def tiltAt (p : Place a b c) (t : ℝ) : ℝ :=
  tilt p * middleWindow g (track D E p t).2

/-- The unit normal to the left of a vector. -/
def unitNormal (v : ℝ × ℝ) : ℝ × ℝ := (√(v.1 ^ 2 + v.2 ^ 2))⁻¹ • (-v.2, v.1)

/-- The length of the horizontal vector of a leg at a height. -/
def sideWidth (g : ℕ) (y : ℝ) : ℝ :=
  1 - middleWindow g y ^ 2 + middleWindow g y * legLevel g y

/-- The horizontal vector along a piece. -/
def sideVector (p : Place a b c) (t : ℝ) : ℝ × ℝ :=
  (1 - tiltAt D E p t ^ 2) • unitNormal (deriv (track D E p) t) +
    (tiltAt D E p t * legLevel g (track D E p t).2, 0)

theorem sq_speed_pos (p : Place a b c) (t : ℝ) :
    0 < (deriv (track D E p) t).1 ^ 2 + (deriv (track D E p) t).2 ^ 2 := by
  rcases eq_or_ne (deriv (track D E p) t).1 0 with h | h
  · have : (deriv (track D E p) t).2 ≠ 0 := fun h' => deriv_track_ne_zero D E p t (Prod.ext h h')
    positivity
  · positivity

theorem contDiff_tiltAt (p : Place a b c) : ContDiff ℝ ∞ (tiltAt D E p) := by
  have := (contDiff_track D E p).snd
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold tiltAt middleWindow
  fun_prop

theorem contDiff_sideVector (p : Place a b c) : ContDiff ℝ ∞ (sideVector D E p) := by
  have hd : ContDiff ℝ ∞ (deriv (track D E p)) :=
    (contDiff_infty_iff_deriv.1 (contDiff_track D E p)).2
  have := contDiff_tiltAt D E p
  have := contDiff_legLevel g
  have := (contDiff_track D E p).snd
  have h1 := hd.fst
  have h2 := hd.snd
  have hs : ContDiff ℝ ∞ fun t =>
      (√((deriv (track D E p) t).1 ^ 2 + (deriv (track D E p) t).2 ^ 2))⁻¹ :=
    (ContDiff.sqrt (by fun_prop) fun t => (sq_speed_pos D E p t).ne').inv fun t =>
      (Real.sqrt_pos.2 (sq_speed_pos D E p t)).ne'
  unfold sideVector unitNormal
  fun_prop

/-- At both ends the pieces are untilted. -/
theorem tiltAt_eq_zero (p : Place a b c) {τ : ℝ} (hτ : |τ| < 1 / 3) :
    tiltAt D E p τ = 0 ∧ tiltAt D E p (1 + τ) = 0 := by
  rcases tilt_cases p with h | ⟨q, rfl⟩
  · simp [tiltAt, h]
  have hτ' : |-τ| < 1 / 3 := by rwa [abs_neg]
  simp only [tiltAt, track_legStart, legTrack, legTime]
  constructor <;> refine mul_eq_zero_of_right _ (middleWindow_legRise g _ _ ?_) <;> split_ifs
  · exact .inr (by rwa [sub_sub_cancel])
  · exact .inl hτ
  · exact .inl (by rwa [show (1 : ℝ) - (1 + τ) = -τ by ring])
  · exact .inr (by rwa [show (1 : ℝ) - (1 + τ) = -τ by ring])

/-- The second velocity of a leg has the sign opposite to its tilt. -/
theorem tilt_mul_deriv_neg (q : Fin (bundleSize c)) (t : ℝ) :
    tilt (legStart a b c q) * (deriv (track D E (legStart a b c q)) t).2 < 0 := by
  have h2 : ∀ s, (deriv (legTrack a b c q) s).2 =
      deriv (legRise g (petalSize a) (petalSize b)) s := fun s =>
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
      ((contDiff_legTrack (a := a) (b := b) q).differentiable (by simp) s).hasDerivAt).deriv).symm
  have hr := deriv_legRise_pos g (petalSize a) (petalSize b)
  rw [tilt_legStart, funext (track_legStart D E q)]
  unfold legSign legTime
  split_ifs with h
  · rw [deriv_comp_const_sub (f := legTrack a b c q), Prod.snd_neg, h2, one_mul]
    linarith [hr (1 - t)]
  · rw [h2]
    linarith [hr t]

/-- The horizontal vector is to the left of the track. -/
theorem det_sideVector_pos (p : Place a b c) (t : ℝ) :
    0 < (deriv (track D E p) t).1 * (sideVector D E p t).2 -
      (deriv (track D E p) t).2 * (sideVector D E p t).1 := by
  set v := deriv (track D E p) t with hv
  have hq := sq_speed_pos D E p t
  rw [← hv] at hq
  have hv0 : 0 < √(v.1 ^ 2 + v.2 ^ 2) := Real.sqrt_pos.2 hq
  have e : v.1 * (sideVector D E p t).2 - v.2 * (sideVector D E p t).1 =
      (1 - tiltAt D E p t ^ 2) * √(v.1 ^ 2 + v.2 ^ 2) +
        middleWindow g (track D E p t).2 * legLevel g (track D E p t).2 * -(tilt p * v.2) := by
    simp only [sideVector, unitNormal, tiltAt, ← hv, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    field_simp
    linear_combination (-(1 - tilt p ^ 2 * middleWindow g (track D E p t).2 ^ 2)) *
      Real.mul_self_sqrt hq.le
  rw [e]
  obtain ⟨w0, w1⟩ := middleWindow_mem g (track D E p t).2
  rcases tilt_cases p with h | ⟨q, rfl⟩
  · simp [tiltAt, h, hv0]
  have hs := tilt_mul_deriv_neg D E q t
  rw [← hv] at hs
  have hH := legLevel_pos g (track D E (legStart a b c q) t).2
  have hsq : tiltAt D E (legStart a b c q) t ^ 2 =
      middleWindow g (track D E (legStart a b c q) t).2 ^ 2 := by
    rw [tiltAt, tilt_legStart, legSign]
    split_ifs <;> ring
  rw [hsq]
  rcases eq_or_lt_of_le w0 with w | w
  · rw [← w]
    simpa using hv0
  · have := mul_pos (mul_pos w hH) (neg_pos.2 hs)
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 w1)
      (add_nonneg zero_le_one w0)) hv0.le]

/-- The horizontal vector of a leg lies on the first axis and depends only on the height. -/
theorem sideVector_legStart_eq (q : Fin (bundleSize c)) (t : ℝ) :
    sideVector D E (legStart a b c q) t =
      (legSign c q * sideWidth g (track D E (legStart a b c q) t).2, 0) := by
  obtain ⟨s0, s2⟩ : legSign c q ≠ 0 ∧ legSign c q ^ 2 = 1 := by
    rw [legSign]
    split_ifs <;> norm_num
  set y := (track D E (legStart a b c q) t).2 with hy
  rw [sideVector, tiltAt, tilt_legStart, sideWidth, ← hy, mul_pow, s2, one_mul]
  by_cases hm : y ∈ Icc (23 / 20) (netHeight g - 23 / 20)
  · simp [middleWindow_eq_one hm]
  -- near the rows the leg is upright
  have hfar : ∀ z, z < 23 / 20 ∨ netHeight g - 23 / 20 < z → legLevel g z = crossHeight g := by
    intro z hz
    obtain ⟨y0, y1⟩ := crossHeight_mem g
    obtain ⟨w0, w1⟩ := crossWindow_mem g
    refine legLevel_of_le_abs ?_
    simp only [netHeight] at hz
    rcases hz with hz | hz
    exacts [le_abs.2 (.inr (by linarith)), le_abs.2 (.inl (by linarith))]
  have hd := ((contDiff_track D E (legStart a b c q)).differentiable (by simp) t).hasDerivAt
  have h1 : (deriv (track D E (legStart a b c q)) t).1 = 0 := by
    refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).unique
      ((hasDerivAt_const t (legSlope g c q * crossHeight g)).congr_of_eventuallyEq ?_)
    filter_upwards [(contDiff_track D E (legStart a b c q)).snd.continuous.continuousAt
      ((isOpen_Iio.union isOpen_Ioi).mem_nhds (x := y) (show y ∈ Iio (23 / 20) ∪
        Ioi (netHeight g - 23 / 20) by
          simpa [imp_iff_not_or, not_and_or] using hm))] with u hu
    simp only [mem_preimage, mem_union, mem_Iio, mem_Ioi, track_legStart] at hu
    simp only [Function.comp_apply, ContinuousLinearMap.coe_fst', track_legStart, legTrack] at hu ⊢
    rw [hfar _ hu]
  have h2 := tilt_mul_deriv_neg D E q t
  rw [tilt_legStart] at h2
  have habs : √((deriv (track D E (legStart a b c q)) t).2 ^ 2) =
      -(legSign c q * (deriv (track D E (legStart a b c q)) t).2) := by
    rw [← one_mul ((deriv (track D E (legStart a b c q)) t).2 ^ 2), ← s2, ← mul_pow,
      Real.sqrt_sq_eq_abs, abs_of_neg h2]
  rw [unitNormal, h1, zero_pow two_ne_zero, zero_add, habs]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero, Prod.mk.injEq, and_true]
  have v0 : (deriv (track D E (legStart a b c q)) t).2 ≠ 0 := (mul_ne_zero_iff.1 h2.ne).2
  field_simp
  linear_combination (-(1 - middleWindow g y ^ 2)) * s2

/-- Away from the rows the horizontal vector of a leg is its level, with its sign. -/
theorem sideVector_legStart (q : Fin (bundleSize c)) {t : ℝ}
    (h : (track D E (legStart a b c q) t).2 ∈ Icc (23 / 20) (netHeight g - 23 / 20)) :
    sideVector D E (legStart a b c q) t =
      (legSign c q * legLevel g (track D E (legStart a b c q) t).2, 0) := by
  simp [sideVector_legStart_eq, sideWidth, middleWindow_eq_one h]

/-! ### The pieces -/

/-- A piece with its vector turned upright by the parameter. -/
def framedPiece (p : Place a b c) (x : ℝ × ℝ) : TangentBundle (𝓡 3) Space :=
  framed (𝓡 3) (slabMap id) (flatPt (track D E p x.2),
    !₂[(1 - x.1) * (sideVector D E p x.2).1, (1 - x.1) * (sideVector D E p x.2).2, x.1])

/-- A piece lies at one half height over its track. -/
theorem proj_framedPiece (p : Place a b c) (x : ℝ × ℝ) :
    (framedPiece D E p x).proj = !₂[(track D E p x.2).1, (track D E p x.2).2, 1 / 2] := by
  ext i
  fin_cases i <;> simp [framedPiece, flatPt, Skein.Encircling.graphPt]

/-- The framed pieces close up to a family of framed links. -/
theorem isPieceFamily_framedPiece :
    IsPieceFamily (placeSucc D E) (framedPiece D E) := by
  have hφ := isPositiveEmbedding_slabMap_id
  have hP : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => flatPt (track D E p x.2) := fun p => by
    have h := (contDiff_track D E p).comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ))
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [h.fst, h.snd, contDiff_const]
  have hU : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => (!₂[(1 - x.1) * (sideVector D E p x.2).1,
      (1 - x.1) * (sideVector D E p x.2).2, x.1] : Space) := fun p => by
    have h := (contDiff_sideVector D E p).comp
      (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ))
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [(contDiff_const.sub contDiff_fst).mul h.fst, (contDiff_const.sub contDiff_fst).mul
      h.snd, contDiff_fst]
  refine ⟨fun p => (Skein.contMDiff_chartPoint hφ (hP p) (hU p)).contMDiffOn,
    fun p s τ hτ => ?_, fun p s t _ => ?_, fun s p r σ hσ τ hτ e => ?_⟩
  · have e₁ := track_next D E p hτ
    have hd : deriv (track D E p) (1 + τ) = deriv (track D E (placeSucc D E p)) τ := by
      rw [← deriv_comp_const_add]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hτ] with u hu
      exact track_next D E p hu
    have hs : sideVector D E p (1 + τ) = sideVector D E (placeSucc D E p) τ := by
      simp [sideVector, (tiltAt_eq_zero D E p hτ).2, (tiltAt_eq_zero D E _ hτ).1, hd]
    simp only [framedPiece, e₁, hs]
  · refine Skein.linearIndependent_chartPoint hφ
      (((hP p).comp (contDiff_prodMk_right s)).differentiable (by simp) t) ?_
    have hc := ((contDiff_track D E p).differentiable (by simp) t).hasDerivAt
    have hd : HasDerivAt (fun u => flatPt (track D E p u))
        (flatPt (deriv (track D E p) t)) t :=
      Skein.LineKink.hasDerivAt_of_coords fun k => by
        fin_cases k
        exacts [(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hc,
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hc, hasDerivAt_const t 0]
    rw [show deriv (fun u => flatPt (track D E p (s, u).2)) t = _ from hd.deriv,
      LinearIndependent.pair_iff]
    intro k l hkl
    have e0 : k * (deriv (track D E p) t).1 + l * ((1 - s) * (sideVector D E p t).1) = 0 := by
      simpa [flatPt, Skein.Encircling.graphPt] using congrArg (fun v : Space => v 0) hkl
    have e1 : k * (deriv (track D E p) t).2 + l * ((1 - s) * (sideVector D E p t).2) = 0 := by
      simpa [flatPt, Skein.Encircling.graphPt] using congrArg (fun v : Space => v 1) hkl
    have e2 : l * s = 0 := by
      simpa [flatPt, Skein.Encircling.graphPt] using congrArg (fun v : Space => v 2) hkl
    have hdet := (det_sideVector_pos D E p t).ne'
    have hl : l = 0 := by
      rcases mul_eq_zero.1 e2 with h | rfl
      · exact h
      · refine (mul_eq_zero.1 ?_).resolve_right hdet
        linear_combination (deriv (track D E p) t).1 * e1 - (deriv (track D E p) t).2 * e0
    subst hl
    refine ⟨by_contra fun hk => deriv_track_ne_zero D E p t (Prod.ext ?_ ?_), rfl⟩
    · exact (mul_eq_zero.1 (by simpa using e0)).resolve_left hk
    · exact (mul_eq_zero.1 (by simpa using e1)).resolve_left hk
  · rw [proj_framedPiece, proj_framedPiece] at e
    exact track_inj D E hσ hτ (Prod.ext (by simpa using congrArg (fun v : Space => v 0) e)
      (by simpa using congrArg (fun v : Space => v 1) e))

/-- At the parameter one the pieces are the flat points with vertical vectors. -/
theorem image_framedPiece_one (p : Place a b c) (S : Set ℝ) :
    (fun t => framedPiece D E p (1, t)) '' S =
      framed (𝓡 3) (slabMap id) '' Skein.Encircling.planarLift (track D E p '' S) := by
  have hv : (!₂[(0 : ℝ), 0, 1] : Space) = Skein.vertical := by
    ext i
    fin_cases i <;> simp [Skein.vertical]
  ext z
  simp only [mem_image, Skein.BoxAlgebra.mem_planarLift_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, by simp [framedPiece, hv]⟩
  · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
    exact ⟨t, ht, by simp [framedPiece, hv]⟩

end Canon.BHMVPlanar

end
