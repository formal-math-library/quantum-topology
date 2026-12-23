/-
Laying the cut circles flat in the plane of the drawing.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.CutPositivity
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubledLink.Basic
import Canon.Other.Proofs.Knot.Framed.Sphere
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.SqueezeMaps
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.HeightChange

/-!
# Laying the cut circles flat

A motion of space lays circles in parallel planes across the first axis into the plane of the
drawing. It first stretches each plane so that the circle is straight near the cut, then tilts the
planes and shears the result flat, and at last squashes the heights. At its end it commutes with
the reflection in the cut, the circles show a straight row of pairs of ends there, and a given
compact set off the cut is pushed beyond the heights `±1`.

## Main results

* `Canon.exists_cutFlattening`
-/

noncomputable section

open Real Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

open Skein (evenCutoff heightChange IsStraightRow RibbonPicture coord)
open SlicedTangle (cutPairEnds NoCoupon)

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The ends of a row of pairs come two to a colour. -/
theorem SlicedTangle.length_pairEnds {κ : Type*} (l : List κ) :
    (cutPairEnds l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [cutPairEnds, ih]; omega

/-- The ends of a row of pairs alternate, the upward one first. -/
theorem SlicedTangle.getElem_pairEnds {κ : Type*} :
    ∀ (l : List κ) (n : ℕ) (h : n < (cutPairEnds l).length),
      (cutPairEnds l)[n] = (l[n / 2]'(by rw [length_pairEnds] at h; omega), decide (n % 2 = 0))
  | [], n, h => absurd h (Nat.not_lt_zero n)
  | c :: l, 0, _ => by simp [cutPairEnds]
  | c :: l, 1, _ => by simp [cutPairEnds]
  | c :: l, n + 2, h => by
    have hn : n < (cutPairEnds l).length := by
      simp [cutPairEnds] at h
      omega
    simpa [cutPairEnds, Nat.add_div_right n two_pos, Nat.add_mod_right] using
      SlicedTangle.getElem_pairEnds l n hn

namespace CutFlattening

variable {g : ℕ} (U : CutAxis g)

/-- The factor of the stretch across the axis: in the plane of a circle and near the cut it makes
the circle straight. -/
def stretch (d η x y : ℝ) : ℝ :=
  1 + ∑ i, evenCutoff (d / 4) (d / 2) (x - U.centre i) *
    (U.radius i / √(U.radius i ^ 2 - evenCutoff η (2 * η) y * y ^ 2) - 1)

/-- The shear that takes a tilted plane back into the plane of the drawing. -/
def shear (d e u : ℝ) : ℝ :=
  ∑ i, evenCutoff (d / 4) (d / 2) (u - U.centre i) * ((u - U.centre i) / e)

/-- The stretched third coordinate at a time of the motion. -/
def depth (d η σ : ℝ) (z : E) : ℝ := (1 + σ * (stretch U d η (z 0) (z 1) - 1)) * z 2

/-- The tilted first coordinate at a time of the motion. -/
def place (d η e σ : ℝ) (z : E) : ℝ := z 0 - σ * e * depth U d η σ z

/-- The stretch, the tilt, the shear and the scaling at a time of the motion. -/
def tilt (d η e L σ : ℝ) (z : E) : E :=
  !₂[(1 + σ * (L - 1)) * place U d η e σ z, z 1,
    (1 + σ * (L - 1)) * (depth U d η σ z + σ * shear U d e (place U d η e σ z))]

/-- The depth recovered from a tilted point. -/
def untiltDepth (d e L σ : ℝ) (w : E) : ℝ :=
  w 2 / (1 + σ * (L - 1)) - σ * shear U d e (w 0 / (1 + σ * (L - 1)))

/-- The first coordinate recovered from a tilted point. -/
def untiltPlace (d e L σ : ℝ) (w : E) : ℝ :=
  w 0 / (1 + σ * (L - 1)) + σ * e * untiltDepth U d e L σ w

/-- The inverse of `tilt`. -/
def untilt (d η e L σ : ℝ) (w : E) : E :=
  !₂[untiltPlace U d e L σ w, w 1, untiltDepth U d e L σ w /
    (1 + σ * (stretch U d η (untiltPlace U d e L σ w) (w 1) - 1))]

/-- The squash of the heights into `(-2, 2)` at a time of the motion. -/
def squash (η σ y : ℝ) : ℝ := y + σ * (2 * (y / η / √(1 + (y / η) ^ 2)) - y)

/-- The motion. -/
def motion (d η e L s : ℝ) : E → E :=
  heightChange (squash η (smoothTransition s)) ∘ tilt U d η e L (smoothTransition s)

variable {d η e L σ : ℝ}

/-- The bounds on the cut-off height that the stretch needs. -/
def Small (η : ℝ) : Prop := ∀ i, 4 * η ≤ U.radius i

variable {U}

private theorem radicand_ge (hη : 0 < η) (hs : Small U η) (i : Fin g) (y : ℝ) :
    U.radius i ^ 2 * (1 / 4) ≤ U.radius i ^ 2 - evenCutoff η (2 * η) y * y ^ 2 := by
  have hr := U.radius_pos i
  have h := hs i
  rcases le_or_gt (2 * η) |y| with hy | hy
  · rw [Skein.evenCutoff_of_le_abs hη.le (by linarith) hy]
    nlinarith
  · have h1 := Skein.evenCutoff_mem η (2 * η) y
    have h2 : y ^ 2 ≤ (2 * η) ^ 2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ (abs_nonneg y) hy.le 2
    nlinarith [sq_nonneg y]

private theorem ratio_mem (hη : 0 < η) (hs : Small U η) (i : Fin g) (y : ℝ) :
    1 ≤ U.radius i / √(U.radius i ^ 2 - evenCutoff η (2 * η) y * y ^ 2) ∧
      U.radius i / √(U.radius i ^ 2 - evenCutoff η (2 * η) y * y ^ 2) ≤ 2 := by
  have hr := U.radius_pos i
  have hq := radicand_ge hη hs i y
  have hle : U.radius i ^ 2 - evenCutoff η (2 * η) y * y ^ 2 ≤ U.radius i ^ 2 :=
    sub_le_self _ (mul_nonneg (Skein.evenCutoff_mem η (2 * η) y).1 (sq_nonneg y))
  set q := U.radius i ^ 2 - evenCutoff η (2 * η) y * y ^ 2
  have hpos : 0 < √q := sqrt_pos.2 (by nlinarith)
  have h1 : √q ≤ U.radius i := (sqrt_le_sqrt hle).trans_eq (sqrt_sq hr.le)
  have h2 : U.radius i / 2 ≤ √q := le_sqrt_of_sq_le (by nlinarith)
  rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor <;> linarith

private theorem one_le_stretch (hη : 0 < η) (hs : Small U η) (x y : ℝ) :
    1 ≤ stretch U d η x y :=
  le_add_of_nonneg_right <| Finset.sum_nonneg fun i _ =>
    mul_nonneg (Skein.evenCutoff_mem _ _ _).1 (sub_nonneg.2 (ratio_mem hη hs i y).1)

private theorem contDiff_stretch (hη : 0 < η) (hs : Small U η) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => stretch U d η p.1 p.2 := by
  refine contDiff_const.add (ContDiff.sum fun i _ => ?_)
  have hne : ∀ p : ℝ × ℝ,
      U.radius i ^ 2 - evenCutoff η (2 * η) p.2 * p.2 ^ 2 ≠ 0 := fun p => by
    have := radicand_ge hη hs i p.2
    nlinarith [U.radius_pos i]
  refine ((Skein.contDiff_evenCutoff _ _).comp (contDiff_fst.sub contDiff_const)).mul
    ((contDiff_const.div ((contDiff_const.sub
      (((Skein.contDiff_evenCutoff _ _).comp contDiff_snd).mul (contDiff_snd.pow 2))).sqrt hne)
      fun p => ?_).sub contDiff_const)
  refine sqrt_ne_zero'.2 ?_
  have := radicand_ge hη hs i p.2
  simp only [comp_apply]
  nlinarith [U.radius_pos i]

private theorem contDiff_shear : ContDiff ℝ ∞ (shear U d e) :=
  ContDiff.sum fun _ _ => ((Skein.contDiff_evenCutoff _ _).comp
    (contDiff_id.sub contDiff_const)).mul ((contDiff_id.sub contDiff_const).div_const e)

private theorem contDiff_depth (hη : 0 < η) (hs : Small U η) :
    ContDiff ℝ ∞ fun p : ℝ × E => depth U d η p.1 p.2 := by
  have hz : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : ℝ × E => p.2 k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_snd
  exact (contDiff_const.add (contDiff_fst.mul
    (((contDiff_stretch hη hs).comp ((hz 0).prodMk (hz 1))).sub contDiff_const))).mul (hz 2)

private theorem contDiff_tilt (hη : 0 < η) (hs : Small U η) :
    ContDiff ℝ ∞ fun p : ℝ × E => tilt U d η e L p.1 p.2 := by
  have hz : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : ℝ × E => p.2 k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_snd
  have hl : ContDiff ℝ ∞ fun p : ℝ × E => 1 + p.1 * (L - 1) :=
    contDiff_const.add (contDiff_fst.mul contDiff_const)
  have hd : ContDiff ℝ ∞ fun p : ℝ × E => depth U d η p.1 p.2 := contDiff_depth hη hs
  have hp : ContDiff ℝ ∞ fun p : ℝ × E => place U d η e p.1 p.2 :=
    (hz 0).sub ((contDiff_fst.mul contDiff_const).mul hd)
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · simpa [tilt] using hl.mul hp
  · simpa [tilt] using hz 1
  · simpa [tilt] using hl.mul (hd.add (contDiff_fst.mul (contDiff_shear.comp hp)))

private theorem scale_pos (hL : 0 < L) (hσ : σ ∈ Icc (0 : ℝ) 1) : 0 < 1 + σ * (L - 1) := by
  rcases hσ.1.eq_or_lt with h | h
  · simp [← h]
  · nlinarith [mul_pos h hL, hσ.2]

private theorem factor_pos (hη : 0 < η) (hs : Small U η) (hσ : σ ∈ Icc (0 : ℝ) 1) (x y : ℝ) :
    0 < 1 + σ * (stretch U d η x y - 1) :=
  lt_add_of_pos_of_le zero_lt_one (mul_nonneg hσ.1 (sub_nonneg.2 (one_le_stretch hη hs x y)))

private theorem untilt_tilt (hη : 0 < η) (hs : Small U η) (hL : 0 < L) (hσ : σ ∈ Icc (0 : ℝ) 1)
    (z : E) : untilt U d η e L σ (tilt U d η e L σ z) = z := by
  have hl := (scale_pos hL hσ).ne'
  have hd : untiltDepth U d e L σ (tilt U d η e L σ z) = depth U d η σ z := by
    simp [untiltDepth, tilt, mul_div_cancel_left₀ _ hl]
  have hp : untiltPlace U d e L σ (tilt U d η e L σ z) = z 0 := by
    simp [untiltPlace, hd]
    simp [tilt, mul_div_cancel_left₀ _ hl, place]
  ext k
  fin_cases k
  · simpa [untilt] using hp
  · simp [untilt, tilt]
  · simp [untilt, hd, hp]
    simp [tilt, depth, mul_div_cancel_left₀ _ (factor_pos hη hs hσ (z 0) (z 1)).ne']

private theorem contDiff_untilt (hη : 0 < η) (hs : Small U η) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (untilt U d η e L σ) := by
  have hz : ∀ k : Fin 3, ContDiff ℝ ∞ fun w : E => w k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hd : ContDiff ℝ ∞ fun w : E => untiltDepth U d e L σ w :=
    ((hz 2).div_const _).sub (contDiff_const.mul (contDiff_shear.comp ((hz 0).div_const _)))
  have hp : ContDiff ℝ ∞ fun w : E => untiltPlace U d e L σ w :=
    ((hz 0).div_const _).add (contDiff_const.mul hd)
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · simpa [untilt] using hp
  · simpa [untilt] using hz 1
  · simp [untilt]
    exact hd.div (contDiff_const.add (contDiff_const.mul
      (((contDiff_stretch hη hs).comp (hp.prodMk (hz 1))).sub contDiff_const)))
      fun w => (factor_pos hη hs hσ _ _).ne'

private theorem one_add_sq_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

private theorem contDiff_squash : ContDiff ℝ ∞ fun p : ℝ × ℝ => squash η p.1 p.2 := by
  have hy : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 / η := contDiff_snd.div_const η
  exact contDiff_snd.add (contDiff_fst.mul ((contDiff_const.mul (hy.div
    ((contDiff_const.add (hy.pow 2)).sqrt fun p => (one_add_sq_pos _).ne')
    fun p => (sqrt_pos.2 (one_add_sq_pos _)).ne')).sub contDiff_snd))

private theorem deriv_squash_pos (hη : 0 < η) (hσ : σ ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    0 < deriv (squash η σ) y := by
  set t := y / η with ht
  have hq : 0 < √(1 + t ^ 2) := sqrt_pos.2 (one_add_sq_pos t)
  have hv : HasDerivAt (fun u => u / η) (1 / η) y := (hasDerivAt_id y).div_const η
  have hd := (hasDerivAt_id' y).add (((((hv.div (((hv.pow 2).const_add 1).sqrt
    (one_add_sq_pos t).ne') hq.ne')).const_mul 2).sub (hasDerivAt_id' y)).const_mul σ)
  have hd' : HasDerivAt (squash η σ) _ y := hd
  rw [hd'.deriv]
  set D := 2 / η / √(1 + t ^ 2) ^ 3 with hD
  have hsq := sq_sqrt (one_add_sq_pos t).le
  have hDpos : 0 < D := by positivity
  refine lt_of_lt_of_eq (b := 1 + σ * (D - 1)) ?_ ?_
  swap
  · rw [hD]
    simp [← ht]
    field_simp
    exact .inl (by linarith)
  rcases hσ.1.eq_or_lt with h | h
  · simp [← h]
  · nlinarith [mul_pos h hDpos, hσ.2]

private theorem squash_one (y : ℝ) : squash η 1 y = 2 * (y / η / √(1 + (y / η) ^ 2)) := by
  simp [squash]

private theorem squash_neg (y : ℝ) : squash η σ (-y) = -squash η σ y := by
  simp only [squash, neg_div, neg_sq]
  ring

private theorem abs_squash_one_lt (y : ℝ) : |squash η 1 y| < 2 := by
  have hq : 0 < √(1 + (y / η) ^ 2) := sqrt_pos.2 (one_add_sq_pos _)
  rw [squash_one, abs_mul, abs_div, abs_of_pos hq, abs_two]
  have : |y / η| < √(1 + (y / η) ^ 2) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_lt_sqrt (sq_nonneg _) (lt_one_add _)
  have := (div_lt_one hq).2 this
  linarith

private theorem one_lt_abs_squash_one (hη : 0 < η) {y : ℝ} (hy : η ≤ |y|) :
    1 < |squash η 1 y| := by
  have hq : 0 < √(1 + (y / η) ^ 2) := sqrt_pos.2 (one_add_sq_pos _)
  rw [squash_one, abs_mul, abs_div, abs_of_pos hq, abs_two, ← mul_div_assoc, lt_div_iff₀ hq,
    one_mul]
  have h1 : 1 ≤ |y / η| := by rw [abs_div, abs_of_pos hη, le_div_iff₀ hη, one_mul]; exact hy
  rw [sqrt_lt' (by linarith)]
  nlinarith [sq_abs (y / η)]

private theorem contDiff_squash_right (σ : ℝ) : ContDiff ℝ ∞ (squash η σ) :=
  contDiff_squash.comp (contDiff_const.prodMk contDiff_id)

private theorem transition_mem (s : ℝ) : smoothTransition s ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩

private theorem contMDiff_motion (hη : 0 < η) (hs : Small U η) :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × E => motion U d η e L p.1 p.2 := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  refine ContDiff.contMDiff ?_
  have hσ : ContDiff ℝ ∞ fun p : ℝ × E => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have ht : ContDiff ℝ ∞ fun p : ℝ × E => tilt U d η e L (smoothTransition p.1) p.2 :=
    (contDiff_tilt hη hs).comp (hσ.prodMk contDiff_snd)
  have hk : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : ℝ × E =>
      tilt U d η e L (smoothTransition p.1) p.2 k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp ht
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · simpa [motion, heightChange] using hk 0
  · simp [motion, heightChange]
    exact contDiff_squash.comp (hσ.prodMk (hk 1))
  · simpa [motion, heightChange] using hk 2

private theorem motion_injective (hη : 0 < η) (hs : Small U η) (hL : 0 < L) (s : ℝ) :
    Injective (motion U d η e L s) :=
  (Skein.heightChange_injective (deriv_squash_pos hη (transition_mem s))).comp
    (LeftInverse.injective (untilt_tilt hη hs hL (transition_mem s)))

private theorem injective_mfderiv_motion (hη : 0 < η) (hs : Small U η) (hL : 0 < L) (s : ℝ)
    (z : E) : Injective (mfderiv (𝓡 3) (𝓡 3) (motion U d η e L s) z) := by
  set f := tilt U d η e L (smoothTransition s)
  set h := untilt U d η e L (smoothTransition s)
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f :=
    ((contDiff_tilt hη hs).comp (contDiff_const.prodMk contDiff_id)).contMDiff
  have hh : ContMDiff (𝓡 3) (𝓡 3) ∞ h := (contDiff_untilt hη hs (transition_mem s)).contMDiff
  have hg : ContMDiff (𝓡 3) (𝓡 3) ∞ (heightChange (squash η (smoothTransition s))) :=
    (Skein.contDiff_heightChange (contDiff_squash_right _)).contMDiff
  rw [show motion U d η e L s = _ ∘ f from rfl,
    mfderiv_comp z (hg.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _)]
  refine (Skein.injective_mfderiv_heightChange (contDiff_squash_right _)
    (deriv_squash_pos hη (transition_mem s)) _).comp
    (LeftInverse.injective (g := mfderiv (𝓡 3) (𝓡 3) h (f z)) fun v => ?_)
  have e1 := mfderiv_comp z (hh.mdifferentiable (by simp) (f z)) (hf.mdifferentiable (by simp) z)
  rw [show h ∘ f = id from funext (untilt_tilt hη hs hL (transition_mem s)), mfderiv_id] at e1
  exact (DFunLike.congr_fun e1 v).symm

private theorem motion_zero (z : E) : motion U d η e L 0 z = z := by
  ext k
  fin_cases k <;> simp [motion, heightChange, tilt, place, depth, squash]

private theorem motion_one (z : E) :
    motion U d η e L 1 z = !₂[L * place U d η e 1 z, squash η 1 (z 1),
      L * (depth U d η 1 z + shear U d e (place U d η e 1 z))] := by
  ext k
  fin_cases k <;> simp [motion, heightChange, tilt]

private theorem motion_one_cutReflection (z : E) :
    motion U d η e L 1 (cutReflection z) = cutReflection (motion U d η e L 1 z) := by
  have hstretch : ∀ x y, stretch U d η x (-y) = stretch U d η x y := fun x y => by
    simp [stretch, evenCutoff]
  have hd : depth U d η 1 (cutReflection z) = depth U d η 1 z := by
    simp [depth, cutReflection, hstretch]
  have hp : place U d η e 1 (cutReflection z) = place U d η e 1 z := by
    simp [place, hd]
    simp [cutReflection]
  rw [motion_one, motion_one, hd, hp]
  ext k
  fin_cases k <;> simp [cutReflection, squash_neg]

private theorem motion_one_pos_iff (hη : 0 < η) (z : E) :
    0 < z 1 ↔ 0 < motion U d η e L 1 z 1 := by
  have h := strictMono_of_deriv_pos (deriv_squash_pos (σ := 1) hη ⟨zero_le_one, le_rfl⟩)
  have h0 : squash η 1 0 = 0 := by simp [squash]
  conv_rhs => rw [motion_one]
  simpa [h0] using (h.lt_iff_lt (a := 0) (b := z 1)).symm

/-- The hypotheses on the parameters of the motion. -/
structure IsFine (U : CutAxis g) (d η e : ℝ) : Prop where
  /-- The gap is positive. -/
  gap_pos : 0 < d
  /-- The gap separates the planes. -/
  gap_le : ∀ i j, i ≠ j → d ≤ |U.centre i - U.centre j|
  /-- The cut-off height is positive. -/
  height_pos : 0 < η
  /-- The cut-off height is small. -/
  small : Small U η
  /-- The tilt is positive. -/
  tilt_pos : 0 < e
  /-- The tilt keeps the planes apart. -/
  tilt_le : ∀ i, 8 * (e * U.radius i) ≤ d

variable (hP : IsFine U d η e)
include hP

private theorem cutoff_eq_zero {u : ℝ} {i j : Fin g} (hu : |u - U.centre i| ≤ d / 4)
    (hij : j ≠ i) : evenCutoff (d / 4) (d / 2) (u - U.centre j) = 0 := by
  refine Skein.evenCutoff_of_le_abs (by linarith [hP.gap_pos]) (by linarith [hP.gap_pos]) ?_
  have h := hP.gap_le i j hij.symm
  have := abs_sub_le (U.centre i) u (U.centre j)
  rw [abs_sub_comm (U.centre i) u] at this
  linarith [hP.gap_pos]

private theorem stretch_centre (i : Fin g) (y : ℝ) : stretch U d η (U.centre i) y =
    U.radius i / √(U.radius i ^ 2 - evenCutoff η (2 * η) y * y ^ 2) := by
  have h0 : |U.centre i - U.centre i| ≤ d / 4 := by simp; linarith [hP.gap_pos]
  rw [stretch, Finset.sum_eq_single i (fun j _ hj => by rw [cutoff_eq_zero hP h0 hj, zero_mul])
    (by simp), Skein.evenCutoff_of_abs_le (by linarith [hP.gap_pos]) (by linarith [hP.gap_pos]) h0]
  ring

/-- Near a circle in its plane the motion ends in the plane of the drawing. -/
private theorem motion_one_plane (i : Fin g) {z : E} (h0 : z 0 = U.centre i) (hy : |z 1| < η)
    (hz : |e * (U.radius i / √(U.radius i ^ 2 - z 1 ^ 2) * z 2)| ≤ d / 4) :
    motion U d η e L 1 z =
      !₂[L * (U.centre i - e * (U.radius i / √(U.radius i ^ 2 - z 1 ^ 2) * z 2)),
        squash η 1 (z 1), 0] := by
  have hd : depth U d η 1 z = U.radius i / √(U.radius i ^ 2 - z 1 ^ 2) * z 2 := by
    rw [depth, h0, stretch_centre hP,
      Skein.evenCutoff_of_abs_le hP.height_pos.le (by linarith [hP.height_pos]) hy.le]
    simp
  have hp : place U d η e 1 z =
      U.centre i - e * (U.radius i / √(U.radius i ^ 2 - z 1 ^ 2) * z 2) := by
    rw [place, hd, h0, one_mul]
  have hu : |place U d η e 1 z - U.centre i| ≤ d / 4 := by
    rw [hp, sub_sub_cancel_left, abs_neg]
    exact hz
  have hsh : shear U d e (place U d η e 1 z) = -(depth U d η 1 z) := by
    rw [shear, Finset.sum_eq_single i (fun j _ hj => by rw [cutoff_eq_zero hP hu hj, zero_mul])
      (by simp), Skein.evenCutoff_of_abs_le (by linarith [hP.gap_pos]) (by linarith [hP.gap_pos])
      hu, one_mul, hp, hd]
    field_simp [hP.tilt_pos.ne']
    ring
  rw [motion_one, hsh, add_neg_cancel, mul_zero, hp]

/-- The end place of a circle: left if it runs up there, right if it runs down. -/
private theorem ratio_mul_height (i : Fin g) {t : ℝ}
    (hy : |U.radius i * sin (2 * π * t)| < η) :
    cos (2 * π * t) ≠ 0 ∧
      U.radius i / √(U.radius i ^ 2 - (-(U.radius i * sin (2 * π * t))) ^ 2) *
          -(U.radius i * cos (2 * π * t)) =
        if 0 < cos (2 * π * t) then -U.radius i else U.radius i := by
  have hr := U.radius_pos i
  have hC : cos (2 * π * t) ≠ 0 := by
    intro h
    have h1 := sin_sq_add_cos_sq (2 * π * t)
    rw [h] at h1
    have h2 : |sin (2 * π * t)| = 1 :=
      (pow_left_inj₀ (abs_nonneg _) zero_le_one two_ne_zero).1 (by rw [sq_abs]; linarith)
    rw [abs_mul, abs_of_pos hr, h2] at hy
    linarith [hP.small i, hP.height_pos]
  have hq : √(U.radius i ^ 2 - (-(U.radius i * sin (2 * π * t))) ^ 2) =
      U.radius i * |cos (2 * π * t)| := by
    rw [show U.radius i ^ 2 - (-(U.radius i * sin (2 * π * t))) ^ 2 =
        (U.radius i * |cos (2 * π * t)|) ^ 2 by
      rw [mul_pow (U.radius i), sq_abs]
      linear_combination -U.radius i ^ 2 * sin_sq_add_cos_sq (2 * π * t)]
    exact sqrt_sq (by positivity)
  refine ⟨hC, ?_⟩
  rw [hq]
  have := hr.ne'
  split_ifs with h
  · rw [abs_of_pos h]; field_simp
  · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 h) hC)]; field_simp

/-- Where a circle goes near the cut. -/
private theorem motion_one_cutCircle (i : Fin g) (t : ℝ)
    (hy : |U.radius i * sin (2 * π * t)| < η) :
    motion U d η e L 1 ((cutCircles U).curve i t) =
      !₂[L * (U.centre i +
          if 0 < cos (2 * π * t) then e * U.radius i else -(e * U.radius i)),
        squash η 1 (-(U.radius i * sin (2 * π * t))), 0] := by
  have h := (ratio_mul_height hP i hy).2
  have h0 : (cutCircles U).curve i t 0 = U.centre i := by simp [cutCircles, cutCircle]
  have h1 : (cutCircles U).curve i t 1 = -(U.radius i * sin (2 * π * t)) := by
    simp [cutCircles, cutCircle]
  have h2 : (cutCircles U).curve i t 2 = -(U.radius i * cos (2 * π * t)) := by
    simp [cutCircles, cutCircle]
  rw [motion_one_plane hP i h0 (by rwa [h1, abs_neg]) ?_, h1, h2, h]
  · congr 3
    split_ifs <;> ring
  · rw [h1, h2, h]
    have := hP.tilt_le i
    have := mul_pos hP.tilt_pos (U.radius_pos i)
    split_ifs <;> simp [abs_of_pos hP.tilt_pos, abs_of_pos (U.radius_pos i)] <;>
      linarith [hP.gap_pos]

/-- The differential of the end of the motion on vectors of the plane of a circle. -/
private theorem fderiv_motion_one (i : Fin g) (t : ℝ)
    (hy : |U.radius i * sin (2 * π * t)| < η) {w : E} (hw : w 0 = 0) :
    fderiv ℝ (motion U d η e L 1) ((cutCircles U).curve i t) w =
      !₂[L * -(e * (U.radius i /
            √(U.radius i ^ 2 - (-(U.radius i * sin (2 * π * t))) ^ 2) ^ 3 *
          (-(U.radius i * sin (2 * π * t)) * -(U.radius i * cos (2 * π * t)) * w 1 +
            (U.radius i ^ 2 - (-(U.radius i * sin (2 * π * t))) ^ 2) * w 2))),
        deriv (squash η 1) (-(U.radius i * sin (2 * π * t))) * w 1, 0] := by
  set r := U.radius i
  set y := -(r * sin (2 * π * t)) with hy'
  set z := -(r * cos (2 * π * t))
  set p := (cutCircles U).curve i t
  have hp : p 0 = U.centre i ∧ p 1 = y ∧ p 2 = z := by
    simp [p, cutCircles, cutCircle, y, z, r]
  have hyη : |y| < η := by rwa [hy', abs_neg]
  have hr := U.radius_pos i
  have hQ : 0 < r ^ 2 - y ^ 2 := by
    have h1 : y ^ 2 < η ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ hyη (abs_nonneg _) two_ne_zero
    nlinarith [hP.small i, hP.height_pos]
  set F : ℝ → E := fun h => !₂[L * (U.centre i - e * (r / √(r ^ 2 - (y + h * w 1) ^ 2) *
    (z + h * w 2))), squash η 1 (y + h * w 1), 0]
  have hev : (fun h : ℝ => motion U d η e L 1 (p + h • w)) =ᶠ[𝓝 0] F := by
    have hbound : |e * (r / √(r ^ 2 - (y + 0 * w 1) ^ 2) * (z + 0 * w 2))| < d / 4 := by
      simp only [zero_mul, add_zero]
      rw [(ratio_mul_height hP i hy).2]
      have := hP.tilt_le i
      have := mul_pos hP.tilt_pos hr
      split_ifs <;> simp [abs_of_pos hP.tilt_pos, abs_of_pos hr] <;> linarith
    have hQ0 : √(r ^ 2 - (y + 0 * w 1) ^ 2) ≠ 0 := by simpa using (sqrt_pos.2 hQ).ne'
    have hc : ContinuousAt (fun h : ℝ => |e * (r / √(r ^ 2 - (y + h * w 1) ^ 2) *
        (z + h * w 2))|) 0 := by
      fun_prop (disch := assumption)
    filter_upwards [hc.eventually_lt continuousAt_const hbound,
      (show ContinuousAt (fun h : ℝ => |y + h * w 1|) 0 by fun_prop).eventually_lt
        continuousAt_const (show |y + 0 * w 1| < η by simpa using hyη)] with h h1 h2
    have e0 : (p + h • w) 0 = U.centre i := by simp [hw, hp.1]
    have e1 : (p + h • w) 1 = y + h * w 1 := by simp [hp.2.1]
    have e2 : (p + h • w) 2 = z + h * w 2 := by simp [hp.2.2]
    rw [motion_one_plane hP i e0 (by rwa [e1]) (by rw [e1, e2]; exact h1.le), e1, e2]
  have hu : HasDerivAt (fun h : ℝ => y + h * w 1) (w 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w 1)).const_add y
  have hv : HasDerivAt (fun h : ℝ => z + h * w 2) (w 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w 2)).const_add z
  have hpath : HasDerivAt (fun h : ℝ => p + h • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have hm : DifferentiableAt ℝ (motion U d η e L 1) p :=
    (((contMDiff_motion (d := d) (e := e) (L := L) hP.height_pos hP.small).comp
      (contMDiff_const (c := (1 : ℝ)).prodMk contMDiff_id)).mdifferentiableAt
        (by simp)).differentiableAt
  have hd := hm.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp)
  replace hd := hd.congr_of_eventuallyEq hev.symm
  ext k
  refine ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt 0 hd).unique ?_
  fin_cases k
  · have hq := (((hu.pow 2).const_sub (r ^ 2)).sqrt (by simpa using hQ.ne'))
    have h := (((((hasDerivAt_const (0 : ℝ) r).div hq
      (by simpa using (sqrt_pos.2 hQ).ne')).mul hv).const_mul e).const_sub
        (U.centre i)).const_mul L
    have hsq := sq_sqrt hQ.le
    simp [F, Function.comp_def]
    refine h.congr_deriv ?_
    simp
    field_simp
    rw [hsq]
    ring_nf
    simp
  · simpa [F, Function.comp_def] using
      (((contDiff_squash_right (η := η) 1).differentiable (by simp) _).hasDerivAt.comp
        (0 : ℝ) hu)
  · simpa [F, Function.comp_def] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

/-- The straight row of the flattened circles. -/
private theorem isStraightRow (hL : 0 < L)
    (hlt : ∀ i, ∀ σ : Bool, |L * (U.centre i +
      bif σ then -(e * U.radius i) else e * U.radius i)| < 1)
    {κ : Type*} (col : Fin g → κ)
    (hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ (motion U d η e L 1))
    (hinj : Injective (motion U d η e L 1))
    (himm : ∀ z, Injective (mfderiv (𝓡 3) (𝓡 3) (motion U d η e L 1) z)) :
    ∃ x, StrictMono x ∧ IsStraightRow (RibbonPicture.ofGraph
      (((cutCircles U).toFramedLink.toRibbonGraph (Coupon := NoCoupon κ) col).map hsm hinj himm).1)
      (cutPairEnds (List.ofFn col)) x (-1) 1 := by
  have hlen : (cutPairEnds (List.ofFn col)).length = 2 * g := by
    simp [SlicedTangle.length_pairEnds]
  set idx : Fin (cutPairEnds (List.ofFn col)).length → Fin g := fun j => ⟨j.1 / 2, by omega⟩
  set up : Fin (cutPairEnds (List.ofFn col)).length → Bool := fun j => decide (j.1 % 2 = 0)
  have hget : ∀ j, (cutPairEnds (List.ofFn col)).get j = (col (idx j), up j) := fun j => by
    rw [List.get_eq_getElem, SlicedTangle.getElem_pairEnds]
    simp [idx, up]
  set x : Fin (cutPairEnds (List.ofFn col)).length → ℝ := fun j => L * (U.centre (idx j) +
    bif up j then -(e * U.radius (idx j)) else e * U.radius (idx j)) with hx
  have hmono : StrictMono x := by
    intro a b hab
    refine mul_lt_mul_of_pos_left ?_ hL
    have hab' : a.1 < b.1 := hab
    rcases (show a.1 / 2 ≤ b.1 / 2 by omega).eq_or_lt with h | h
    · have hi : idx a = idx b := Fin.ext h
      have ha : up a = true := by simp [up]; omega
      have hb : up b = false := by simp [up]; omega
      rw [hi, ha, hb]
      have := mul_pos hP.tilt_pos (U.radius_pos (idx b))
      simp
      linarith
    · have hlt' : U.centre (idx a) < U.centre (idx b) := U.strictMono h
      have hne : idx b ≠ idx a := fun h' => hlt'.ne (by rw [h'])
      have hgap := hP.gap_le _ _ hne
      rw [abs_of_pos (sub_pos.2 hlt')] at hgap
      have := hP.tilt_le (idx a)
      have := hP.tilt_le (idx b)
      have := mul_pos hP.tilt_pos (U.radius_pos (idx a))
      have := mul_pos hP.tilt_pos (U.radius_pos (idx b))
      cases up a <;> cases up b <;> simp <;> linarith [hP.gap_pos]
  refine ⟨x, hmono, ?_⟩
  rw [show RibbonPicture.ofGraph (((cutCircles U).toFramedLink.toRibbonGraph
      (Coupon := NoCoupon κ) col).map hsm hinj himm).1 = _ from
    EmbeddedRibbonGraph.ofGraph_map _ hsm hinj himm]
  refine ⟨hmono, fun j => hlt (idx j) (up j),
    eq_empty_of_forall_notMem fun c _ => c.2.box.elim, fun j y hy => ?_, ?_⟩
  · -- every height of the row is reached
    have hη := hP.height_pos
    have hq : 0 < √((1 : ℝ) + 1) := by positivity
    have hq2 : √((1 : ℝ) + 1) < 2 := by rw [sqrt_lt' two_pos]; norm_num
    have h1 : 1 < squash η 1 η := by
      rw [squash_one, div_self hη.ne', one_pow, mul_one_div, lt_div_iff₀ hq]
      linarith
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (by linarith : -η ≤ η)
      (contDiff_squash_right 1).continuous.continuousOn
      (show y ∈ Icc (squash η 1 (-η)) (squash η 1 η) by
        rw [squash_neg]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    have huη : |u| < η := by
      rcases (abs_le.2 hu).eq_or_lt with h | h
      · exact absurd (one_lt_abs_squash_one hη h.ge) (not_lt.2 (abs_le.2 hy))
      · exact h
    set r := U.radius (idx j)
    have hr : 0 < r := U.radius_pos _
    have hur : |u / r| < 1 := by
      rw [abs_div, abs_of_pos hr, div_lt_one hr]
      linarith [hP.small (idx j)]
    obtain ⟨hlo, hhi⟩ := abs_lt.1 hur
    have hsq : 0 < √(1 - (u / r) ^ 2) := sqrt_pos.2 (by nlinarith)
    set θ := if up j then π + arcsin (u / r) else -arcsin (u / r)
    set t := θ / (2 * π)
    have hθ : 2 * π * t = θ := mul_div_cancel₀ _ (by positivity)
    have hsin : r * sin (2 * π * t) = -u := by
      rw [hθ]
      cases h : up j <;> simp [θ, h, sin_arcsin hlo.le hhi.le, sin_add] <;> field_simp
    have hcos : (0 < cos (2 * π * t)) ↔ up j = false := by
      rw [hθ]
      cases h : up j <;> simp [θ, h, cos_arcsin, cos_add, hsq, hsq.le]
    refine ⟨_, mem_image_of_mem _
      ⟨.inl (idx j), t, mem_univ _, 1, one_pos, rfl⟩, ?_⟩
    show motion U d η e L 1 ((cutCircles U).curve (idx j) t) = _
    rw [motion_one_cutCircle hP (idx j) t (by rw [hsin, abs_neg]; exact huη), hsin, neg_neg]
    cases h : up j <;> simp [hx, h, hcos]
  · rintro _ ⟨d', ⟨i | i, t, -, q, hq, rfl⟩, rfl⟩ hm
    swap; · exact i.elim0
    change motion U d η e L 1 ((cutCircles U).curve i t) ∈ _ at hm
    have hy : |U.radius i * sin (2 * π * t)| < η := by
      by_contra hle
      have h1 := one_lt_abs_squash_one hP.height_pos
        (show η ≤ |-(U.radius i * sin (2 * π * t))| by rw [abs_neg]; exact not_lt.1 hle)
      have h2 : |motion U d η e L 1 ((cutCircles U).curve i t) 1| ≤ 1 := abs_le.2 hm.2.2
      rw [motion_one] at h2
      simp [cutCircles, cutCircle] at h2
      linarith
    obtain ⟨hC, -⟩ := ratio_mul_height hP i hy
    have hi := i.2
    change i.1 < g at hi
    set b : Bool := decide (cos (2 * π * t) < 0) with hb
    set j : Fin (cutPairEnds (List.ofFn col)).length :=
      ⟨2 * i.1 + bif b then 0 else 1, by rw [hlen]; cases b <;> simp <;> omega⟩
    have hidx : idx j = i := Fin.ext (by simp [idx, j]; cases b <;> simp; omega)
    have hup : up j = b := by simp [up, j]; cases b <;> simp
    have hpt : motion U d η e L 1 ((cutCircles U).curve i t) =
        !₂[x j, squash η 1 (-(U.radius i * sin (2 * π * t))), 0] := by
      rw [motion_one_cutCircle hP i t hy]
      rcases hC.lt_or_gt with h | h <;>
        simp [hx, hidx, hup, hb, h, h.le, not_lt.2]
    set p := (cutCircles U).curve i t
    have hco : ∀ (v : E) (k : Fin 3), coord k (tangentMap (𝓡 3) (𝓡 3) (motion U d η e L 1) ⟨p, v⟩)
        = fderiv ℝ (motion U d η e L 1) p v k := fun v k => by
      have h : (mfderiv (𝓡 3) (𝓡 3) (motion U d η e L 1) p v : E) =
          fderiv ℝ (motion U d η e L 1) p v := by
        rw [mfderiv_eq_fderiv]
        rfl
      exact congrArg (fun q : E => q k) h
    have hvel : (mfderivWithin 𝓘(ℝ) (𝓡 3) ((cutCircles U).curve i) univ t (1 : ℝ) : E) =
        deriv ((cutCircles U).curve i) t := by
      rw [mfderivWithin_univ, mfderiv_eq_fderiv]
      rfl
    set r := U.radius i
    have hr : 0 < r := U.radius_pos i
    set v : E := q • deriv ((cutCircles U).curve i) t with hv
    have hv' : v 0 = 0 ∧ v 1 = q * -(r * (2 * π) * cos (2 * π * t)) ∧
        v 2 = q * (r * (2 * π) * sin (2 * π * t)) := by
      simp [hv, cutCircles, deriv_cutCircle, r]
    have hD := deriv_squash_pos (σ := 1) hP.height_pos ⟨zero_le_one, le_rfl⟩
      (-(r * sin (2 * π * t)))
    have hsc := sin_sq_add_cos_sq (2 * π * t)
    set Q := √(r ^ 2 - (-(r * sin (2 * π * t))) ^ 2) with hQdef
    have hQ : 0 < Q := by
      rw [hQdef, sqrt_pos]
      nlinarith [mul_pos (pow_pos hr 2) (sq_pos_of_ne_zero hC)]
    set wf : E := (cutCircles U).framing i t
    have hwf : wf 0 = 0 ∧ wf 1 = -sin (2 * π * t) ∧ wf 2 = -cos (2 * π * t) := by
      simp [wf, cutCircles]
    have hd0 : fderiv ℝ (motion U d η e L 1) p v 0 = 0 := by
      rw [fderiv_motion_one hP i t hy hv'.1]
      simp [hv'.2.1, hv'.2.2]
      refine .inr (.inr (.inr ?_))
      linear_combination -(q * r ^ 3 * (2 * π) * sin (2 * π * t)) * hsc
    have hd1 : fderiv ℝ (motion U d η e L 1) p v 1 =
        -(deriv (squash η 1) (-(r * sin (2 * π * t))) * (q * (r * (2 * π))) *
          cos (2 * π * t)) := by
      rw [fderiv_motion_one hP i t hy hv'.1]
      simp [hv'.2.1]
      ring
    have hf0 : fderiv ℝ (motion U d η e L 1) p wf 0 =
        L * e * r ^ 3 / Q ^ 3 * cos (2 * π * t) := by
      rw [fderiv_motion_one hP i t hy hwf.1,
        ← show Q = √(U.radius i ^ 2 - (-(U.radius i * sin (2 * π * t))) ^ 2) from rfl]
      simp [hwf.2.1, hwf.2.2]
      field_simp
      simp only [r]
      ring
    have hdir : ∀ k, coord k (tangentMap (𝓡 3) (𝓡 3) (motion U d η e L 1)
        ⟨((cutCircles U).toFramedLink.toRibbonGraph (Coupon := NoCoupon κ) col).1.curve (.inl i) t,
          q • ((cutCircles U).toFramedLink.toRibbonGraph (Coupon := NoCoupon κ) col).1.velocity
            (.inl i) t⟩) = fderiv ℝ (motion U d η e L 1) p v k := fun k => by
      refine Eq.trans ?_ (hco v k)
      exact congrArg (fun u : E => coord k (tangentMap (𝓡 3) (𝓡 3) (motion U d η e L 1)
        ⟨p, u⟩)) (congrArg (fun u : E => q • u) hvel)
    refine ⟨j, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · show motion U d η e L 1 p 0 = _
      rw [hpt]; simp
    · show motion U d η e L 1 p 2 = _
      rw [hpt]; simp
    · refine (hco wf 2).trans ?_
      rw [fderiv_motion_one hP i t hy hwf.1]; simp
    · have hneg : fderiv ℝ (motion U d η e L 1) p v 1 *
          fderiv ℝ (motion U d η e L 1) p wf 0 < 0 := by
        rw [hd1, hf0]
        have := mul_pos (mul_pos (mul_pos (mul_pos hD (mul_pos hq (mul_pos hr
          (mul_pos two_pos pi_pos)))) (mul_pos hL hP.tilt_pos)) (div_pos (pow_pos hr 3)
            (pow_pos hQ 3))) (sq_pos_of_ne_zero hC)
        linarith [show -(deriv (squash η 1) (-(r * sin (2 * π * t))) * (q * (r * (2 * π))) *
            cos (2 * π * t)) * (L * e * r ^ 3 / Q ^ 3 * cos (2 * π * t)) =
          -(deriv (squash η 1) (-(r * sin (2 * π * t))) * (q * (r * (2 * π))) * (L * e) *
            (r ^ 3 / Q ^ 3) * cos (2 * π * t) ^ 2) by ring]
      simp only [Skein.RibbonPoint.direction, Skein.RibbonPoint.framed]
      erw [hdir 0, hdir 1, hco wf 0, hco wf 1]
      rw [hd0]
      linarith
    · rw [hget, hidx]; rfl
    · simp only [hget, hup, Skein.RibbonPoint.direction]
      erw [hdir 1]
      rw [hd1]
      have hpos := mul_pos hD (mul_pos hq (mul_pos hr (mul_pos two_pos pi_pos)))
      rcases hC.lt_or_gt with h | h
      · simp [hb, h]; nlinarith
      · simp [hb, not_lt.2 h.le]; nlinarith
    · exact (hdir 0).trans hd0
    · refine (hdir 2).trans ?_
      rw [fderiv_motion_one hP i t hy hv'.1]; simp

end CutFlattening

open CutFlattening in
/-- **Laying the cut circles flat.**  For a compact set off the cut and off the circles there is a
motion of space whose end commutes with the reflection in the cut, keeps its sides, puts the set
and the circles into a box, pushes the set beyond the heights `±1` and shows the circles there as
a straight row of pairs of ends in the order of their places. -/
theorem exists_cutFlattening {g : ℕ} (U : CutAxis g) {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsCompact S) (hS0 : ∀ z ∈ S, z 1 ≠ 0) :
    ∃ (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (hsm : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
        fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Φ p.1 p.2)
      (hinj : ∀ s, Injective (Φ s))
      (himm : ∀ s z, Injective (mfderiv (𝓡 3) (𝓡 3) (Φ s) z)),
      (∀ z, Φ 0 z = z) ∧ (∀ z, Φ 1 (cutReflection z) = cutReflection (Φ 1 z)) ∧
      (∀ z, 0 < z 1 ↔ 0 < Φ 1 z 1) ∧
      (∀ z ∈ S ∪ (cutCircles U).toLink.image,
        |Φ 1 z 0| < 1 ∧ |Φ 1 z 1| < 5 / 2 ∧ |Φ 1 z 2| < 1) ∧
      (∀ z ∈ S, 1 < |Φ 1 z 1|) ∧
      ∀ {κ : Type*} (col : Fin g → κ), ∃ x, StrictMono x ∧ IsStraightRow (RibbonPicture.ofGraph
        (((cutCircles U).toFramedLink.toRibbonGraph (Coupon := NoCoupon κ) col).map
          (hsm.comp (contMDiff_const (c := (1 : ℝ)).prodMk contMDiff_id)) (hinj 1) (himm 1)).1)
        (cutPairEnds (List.ofFn col)) x (-1) 1 := by
  obtain ⟨d, hgap, hd⟩ : ∃ d : ℝ, (∀ i j, i ≠ j → d ≤ |U.centre i - U.centre j|) ∧ 0 < d := by
    have h : ∀ i j : Fin g, ∀ᶠ d in 𝓝[>] (0 : ℝ), i ≠ j → d ≤ |U.centre i - U.centre j| :=
      fun i j => by
        by_cases hij : i = j
        · exact .of_forall fun d h => absurd hij h
        · exact nhdsWithin_le_nhds ((eventually_le_nhds (abs_pos.2 (sub_ne_zero.2 fun h =>
            hij (U.strictMono.injective h)))).mono fun d h _ => h)
    exact ((eventually_all.2 fun i => eventually_all.2 (h i)).and self_mem_nhdsWithin).exists
  obtain ⟨δ, hδ, hδS⟩ : ∃ δ > (0 : ℝ), ∀ z ∈ S, δ ≤ |z 1| :=
    hS.exists_forall_le' ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs.continuousOn)
      fun z hz => abs_pos.2 (hS0 z hz)
  obtain ⟨η, ⟨hη₁, hη₂⟩, hη⟩ : ∃ η : ℝ, (Small U η ∧ η ≤ δ) ∧ 0 < η := by
    have h1 : ∀ i, ∀ᶠ η in 𝓝[>] (0 : ℝ), 4 * η ≤ U.radius i := fun i =>
      nhdsWithin_le_nhds ((eventually_le_nhds (div_pos (U.radius_pos i) four_pos)).mono
        fun η h => by linarith)
    exact (((eventually_all.2 h1).and (nhdsWithin_le_nhds (eventually_le_nhds hδ))).and
      self_mem_nhdsWithin).exists
  set R := 1 + ∑ i, U.radius i
  have hsum : 0 ≤ ∑ i, U.radius i := Finset.sum_nonneg fun i _ => (U.radius_pos i).le
  have hR : 0 < R := by positivity
  set e := d / (8 * R)
  have hP : IsFine U d η e := ⟨hd, hgap, hη, hη₁, by positivity, fun i => by
    have : U.radius i ≤ R := le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (fun j _ => (U.radius_pos j).le) (Finset.mem_univ i))
    calc 8 * (e * U.radius i) ≤ 8 * (e * R) := by gcongr
      _ = d := by simp only [e]; field_simp⟩
  obtain ⟨B, hB0, hB⟩ : ∃ B, 0 ≤ B ∧ (∀ z ∈ S ∪ (cutCircles U).toLink.image,
      |place U d η e 1 z| ≤ B ∧ |depth U d η 1 z + shear U d e (place U d η e 1 z)| ≤ B) ∧
      ∀ i, |U.centre i| + e * U.radius i ≤ B := by
    have hK : IsCompact (S ∪ (cutCircles U).toLink.image) :=
      hS.union (isCompact_iUnion fun i => Periodic.compact_of_continuous
        ((cutCircles U).periodic i) one_ne_zero ((cutCircles U).smooth i).continuous)
    obtain ⟨B, hB⟩ := (hK.image ((contDiff_tilt (d := d) (e := e) (L := 1) hη hη₁).comp
      (contDiff_const (c := (1 : ℝ)).prodMk contDiff_id)).continuous).isBounded.exists_norm_le
    refine ⟨|B| + ∑ i, (|U.centre i| + e * U.radius i), ?_, fun z hz => ?_, fun i => ?_⟩
    · exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ =>
        add_nonneg (abs_nonneg _) (mul_nonneg hP.tilt_pos.le (U.radius_pos i).le))
    · have hn := hB _ (mem_image_of_mem _ hz)
      have hle : ∀ k, |(tilt U d η e 1 1 z) k| ≤ |B| := fun k =>
        ((PiLp.norm_apply_le _ k).trans hn).trans (le_abs_self B)
      have hnn : 0 ≤ ∑ i, (|U.centre i| + e * U.radius i) := Finset.sum_nonneg fun i _ =>
        add_nonneg (abs_nonneg _) (mul_nonneg hP.tilt_pos.le (U.radius_pos i).le)
      have h0 := hle 0
      have h2 := hle 2
      simp [tilt] at h0 h2
      exact ⟨by linarith, by linarith⟩
    · exact le_add_of_nonneg_of_le (abs_nonneg _) (Finset.single_le_sum
        (f := fun i => |U.centre i| + e * U.radius i) (fun i _ =>
          add_nonneg (abs_nonneg _) (mul_nonneg hP.tilt_pos.le (U.radius_pos i).le))
        (Finset.mem_univ i))
  set L := 1 / (B + 1)
  have hL : 0 < L := by positivity
  have hscale : ∀ a, |a| ≤ B → |L * a| < 1 := fun a ha => by
    rw [abs_mul, abs_of_pos hL, div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]
    linarith
  refine ⟨motion U d η e L, contMDiff_motion hη hη₁, motion_injective hη hη₁ hL,
    injective_mfderiv_motion hη hη₁ hL, motion_zero, motion_one_cutReflection,
    motion_one_pos_iff hη, fun z hz => ?_, fun z hz => ?_, fun col => ?_⟩
  · obtain ⟨h0, h2⟩ := hB.1 z hz
    rw [motion_one]
    refine ⟨by simpa using hscale _ h0, ?_, by simpa using hscale _ h2⟩
    have := abs_squash_one_lt (η := η) (z 1)
    simp
    linarith
  · have := one_lt_abs_squash_one hη ((hη₂.trans (hδS z hz)))
    rw [motion_one]
    simpa using this
  · refine isStraightRow hP hL (fun i σ => hscale _ ((abs_add_le _ _).trans ?_)) col _ _ _
    have := hB.2 i
    cases σ <;> simp [abs_of_pos hP.tilt_pos, abs_of_pos (U.radius_pos i)] <;> linarith

end Canon

end
