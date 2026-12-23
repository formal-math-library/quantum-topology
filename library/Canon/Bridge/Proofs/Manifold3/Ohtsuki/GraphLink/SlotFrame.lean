/-
The coordinates of one slot carried into space among stacked circles.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.SlotSqueeze
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.Placing
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Basic

/-!
# A slot among stacked circles

Around the vertical axis the circles of radius `1` at the heights `-(p + 1)` stand for the strands
`p`; a turn about the axis is a period of `d` slots.  The coordinates of the slot `v` are
squeezed, spread to three positions and run in the middle of the unit of time of the slot, forwards
or backwards: the time turns about the axis, the position becomes the depth and the other
coordinate goes towards the axis.

## Main definitions

* `GraphLink.dirSign`, `GraphLink.slotClock`: the time of a slot, in turns.
* `GraphLink.turnPlane`: the plane of a strand system turned a quarter.
* `GraphLink.frameSpace`: the coordinates of a slot in space.

## Main results

* `GraphLink.frameSpace_eq_frameSpace`: points of slots meet only as the same point of one slot.
* `GraphLink.det_fderiv_frameSpace`: the sign of the orientation is the direction of the time.
-/

noncomputable section

open Set Function Module
open scoped ContDiff Real

namespace Manifold3.GraphLink

open Canon.UnknotTube (V contDiff_coord)
open Canon.StrandSystem (sweep sweep_eq_sweep contDiff_sweep spread contDiff_spread)

/-- The sign of a direction of the time. -/
def dirSign (fw : Bool) : ℝ := if fw then 1 else -1

theorem dirSign_ne_zero (fw : Bool) : dirSign fw ≠ 0 := by cases fw <;> simp [dirSign]

theorem abs_dirSign (fw : Bool) : |dirSign fw| = 1 := by cases fw <;> simp [dirSign]

/-- The time of the slot `v` of `d`, in turns, the time in the slot given and run with the
direction `fw` and the speed `c` about the middle of the slot. -/
def slotClock (d : ℕ) (v : Fin d) (fw : Bool) (c s : ℝ) : ℝ :=
  ((v : ℕ) + 1 / 2 + dirSign fw * (c * (s - 1 / 2))) / d

/-- The plane of a strand system turned a quarter: the second coordinate goes towards the axis and
the position becomes the depth. -/
def turnPlane (v : ℝ × ℝ) : ℝ × ℝ := (v.2, -v.1)

theorem injective_turnPlane : Injective turnPlane := fun v w h => by
  simp only [turnPlane, Prod.ext_iff, neg_inj] at h
  exact Prod.ext h.2 h.1

variable {N d : ℕ}

/-- The coordinates of the slot `v` in space. -/
def frameSpace (t : Fin 3 → Fin N) (d : ℕ) (v : Fin d) (fw : Bool) (c : ℝ) (p : V) : V :=
  sweep (slotClock d v fw c (slotMap p 2))
    (turnPlane (spread t (squeezePoint (slotMap p 0, slotMap p 1)).1,
      (squeezePoint (slotMap p 0, slotMap p 1)).2))

theorem contDiff_frameSpace (t : Fin 3 → Fin N) (v : Fin d) (fw : Bool) (c : ℝ) :
    ContDiff ℝ ∞ (frameSpace t d v fw c) := by
  have hs := contDiff_slotMap
  have h₀ := (contDiff_coord 0).comp hs
  have h₁ := (contDiff_coord 1).comp hs
  have h₂ := (contDiff_coord 2).comp hs
  have hq := contDiff_squeezePoint.comp (h₀.prodMk h₁)
  exact contDiff_sweep (f := fun p => slotClock d v fw c (slotMap p 2))
    ((contDiff_const.add (contDiff_const.mul
      (contDiff_const.mul (h₂.sub contDiff_const)))).div_const _)
    ((contDiff_snd.comp hq).prodMk ((contDiff_spread t).comp (contDiff_fst.comp hq)).neg)

/-- Two clocks in the insides of their units of time show times a whole number of turns apart
only in one slot. -/
theorem eq_of_slotClock_eq {v v' : Fin d} {fw fw' : Bool} {c c' s s' : ℝ} {k : ℤ}
    (hs : |c * (s - 1 / 2)| < 1 / 2) (hs' : |c' * (s' - 1 / 2)| < 1 / 2)
    (h : slotClock d v' fw' c' s' = slotClock d v fw c s + k) : v = v' ∧ k = 0 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast v.pos
  have hb : |dirSign fw * (c * (s - 1 / 2))| < 1 / 2 := by rwa [abs_mul, abs_dirSign, one_mul]
  have hb' : |dirSign fw' * (c' * (s' - 1 / 2))| < 1 / 2 := by
    rwa [abs_mul, abs_dirSign, one_mul]
  simp only [slotClock] at h
  field_simp at h
  have hz : |(((v' : ℕ) : ℤ) - ((v : ℕ) : ℤ) - (d : ℤ) * k : ℝ)| < 1 := by
    rw [abs_lt] at hb hb' ⊢
    push_cast
    constructor <;> nlinarith
  have hk : ((v' : ℕ) : ℤ) - ((v : ℕ) : ℤ) - (d : ℤ) * k = 0 := by
    have : |((v' : ℕ) : ℤ) - ((v : ℕ) : ℤ) - (d : ℤ) * k| < 1 := by exact_mod_cast hz
    simpa using this
  have hv := v.isLt
  have hv' := v'.isLt
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with hk' | hk' | hk'
    · nlinarith
    · exact hk'
    · nlinarith
  subst hk0
  exact ⟨Fin.ext (by omega), rfl⟩

/-- Points of slots, in the insides of their units of time, meet in space only as one point of
one slot. -/
theorem frameSpace_eq_frameSpace {t : Fin d → Fin 3 → Fin N} (ht : ∀ v, StrictMono (t v))
    {fw : Fin d → Bool} {c : ℝ} (hc : c ≠ 0) {v v' : Fin d} {p p' : V}
    (hp : |c * (slotMap p 2 - 1 / 2)| < 1 / 2) (hp' : |c * (slotMap p' 2 - 1 / 2)| < 1 / 2)
    (h : frameSpace (t v) d v (fw v) c p = frameSpace (t v') d v' (fw v') c p') :
    v = v' ∧ p = p' := by
  obtain ⟨hq, k, hk⟩ := sweep_eq_sweep h
  obtain ⟨rfl, rfl⟩ := eq_of_slotClock_eq hp hp' hk
  have hd : (0 : ℝ) < d := by exact_mod_cast v.pos
  have h2 : slotMap p' 2 = slotMap p 2 := by
    simp only [slotClock, Int.cast_zero, add_zero, div_left_inj' hd.ne', add_right_inj] at hk
    have := mul_left_cancel₀ hc (mul_left_cancel₀ (dirSign_ne_zero _) hk)
    linarith
  simp only [turnPlane, Prod.ext_iff, neg_inj] at hq
  have h1 : slotMap p 1 = slotMap p' 1 :=
    (Clasper.ModelBridge.strictMono_of_exists_hasDerivAt fun x =>
      Canon.ClaspModel.exists_hasDerivAt_clamp zero_le_two (by norm_num) x).injective hq.1
  have h0 : slotMap p 0 = slotMap p' 0 :=
    strictMono_rankMap.injective ((Canon.StrandSystem.strictMono_spread (ht v)).injective hq.2)
  refine ⟨rfl, injective_slotMap ?_⟩
  ext i
  fin_cases i <;> simp [h0, h1, h2]

/-- A map of space given by its three coordinates has the determinant of their derivatives. -/
theorem det_of_hasFDerivAt_coords {f : V → V} {L : V →L[ℝ] V} {p : V} (hL : HasFDerivAt f L p) :
    (fderiv ℝ f p).toLinearMap.det =
      (Matrix.of fun i j => L (EuclideanSpace.single j 1) i : Matrix (Fin 3) (Fin 3) ℝ).det := by
  rw [hL.fderiv, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  congr 1

/-- The sweep as a map of space. -/
def sweepSpace (q : V) : V := sweep (q 0) (q 1, q 2)

theorem det_fderiv_sweepSpace (q : V) :
    (fderiv ℝ sweepSpace q).toLinearMap.det = 2 * π * Real.exp (-q 1) ^ 2 := by
  have hc : ∀ i : Fin 3, HasFDerivAt (fun x : V => x i)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i) q := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt
  have hr := (hc 1).fun_neg.exp
  have hθ := (hc 0).const_mul (2 * π)
  obtain ⟨L, hL, hv⟩ : ∃ L : V →L[ℝ] V, HasFDerivAt sweepSpace L q ∧ ∀ u : V,
      L u = !₂[Real.exp (-q 1) * (-(Real.cos (2 * π * q 0) * u 1) -
          Real.sin (2 * π * q 0) * (2 * π * u 0)),
        Real.exp (-q 1) * (-(Real.sin (2 * π * q 0) * u 1) +
          Real.cos (2 * π * q 0) * (2 * π * u 0)), u 2] := by
    refine ⟨LinearMap.toContinuousLinearMap
      { toFun := fun u => !₂[Real.exp (-q 1) * (-(Real.cos (2 * π * q 0) * u 1) -
            Real.sin (2 * π * q 0) * (2 * π * u 0)),
          Real.exp (-q 1) * (-(Real.sin (2 * π * q 0) * u 1) +
            Real.cos (2 * π * q 0) * (2 * π * u 0)), u 2]
        map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun a v => by ext i; fin_cases i <;> simp <;> ring },
      hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun i => ?_), fun u => rfl⟩
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · refine ((hr.mul hθ.cos).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by simp [sweepSpace, sweep])).congr_fderiv ?_
      ext u
      simp
      ring
    · refine ((hr.mul hθ.sin).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by simp [sweepSpace, sweep])).congr_fderiv ?_
      ext u
      simp
      ring
    · refine ((hc 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by simp [sweepSpace, sweep])).congr_fderiv ?_
      ext u
      simp
  rw [det_of_hasFDerivAt_coords hL, Matrix.det_fin_three]
  simp [hv]
  linear_combination 2 * π * Real.exp (-q 1) ^ 2 * Real.sin_sq_add_cos_sq (2 * π * q 0)

/-- For increasing positions the spreading map has a positive derivative. -/
theorem exists_hasDerivAt_spread {t : Fin 3 → Fin N} (ht : StrictMono t) (x : ℝ) :
    ∃ e, 0 < e ∧ HasDerivAt (spread t) e x := by
  have h₁ : ((t 0 : ℕ) : ℝ) + 1 ≤ (t 1 : ℕ) := by
    exact_mod_cast ht (show (0 : Fin 3) < 1 by decide)
  have h₂ : ((t 1 : ℕ) : ℝ) + 1 ≤ (t 2 : ℕ) := by
    exact_mod_cast ht (show (1 : Fin 3) < 2 by decide)
  have hs : ∀ a : ℝ, ∃ e, 0 ≤ e ∧ HasDerivAt (fun y => Real.smoothTransition (y - a)) e x :=
    fun a => ⟨deriv Real.smoothTransition (x - a), Real.smoothTransition.monotone.deriv_nonneg,
      HasDerivAt.comp_sub_const x a
        ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) (x - a)).hasDerivAt⟩
  obtain ⟨e₁, he₁, hd₁⟩ := hs 1
  obtain ⟨e₂, he₂, hd₂⟩ := hs 2
  refine ⟨1 + (((t 1 : ℕ) : ℝ) - (t 0 : ℕ) - 1) * e₁ + (((t 2 : ℕ) : ℝ) - (t 1 : ℕ) - 1) * e₂,
    ?_, (((hasDerivAt_id x).add_const _).add (hd₁.const_mul _)).add (hd₂.const_mul _)⟩
  have := mul_nonneg (show (0 : ℝ) ≤ ((t 1 : ℕ) : ℝ) - (t 0 : ℕ) - 1 by linarith) he₁
  have := mul_nonneg (show (0 : ℝ) ≤ ((t 2 : ℕ) : ℝ) - (t 1 : ℕ) - 1 by linarith) he₂
  linarith

/-- The coordinates of a slot have the orientation of the direction of their time. -/
theorem det_fderiv_frameSpace {t : Fin 3 → Fin N} (ht : StrictMono t) (v : Fin d) (fw : Bool)
    {c : ℝ} (hc : 0 < c) (p : V) :
    0 < dirSign fw * (fderiv ℝ (frameSpace t d v fw c) p).toLinearMap.det := by
  have hd : (0 : ℝ) < d := by exact_mod_cast v.pos
  let S : V → V := fun r => !₂[slotClock d v fw c (r 2),
    Canon.ClaspModel.clamp 2 (5 / 2) (r 1), -spread t (rankMap (r 0))]
  set r := slotMap p
  obtain ⟨a, ha, hρ⟩ := exists_hasDerivAt_rankMap (r 0)
  obtain ⟨e, he, hsp⟩ := exists_hasDerivAt_spread ht (rankMap (r 0))
  obtain ⟨g, hg, hcl⟩ :=
    Canon.ClaspModel.exists_hasDerivAt_clamp zero_le_two (by norm_num : (2 : ℝ) < 5 / 2) (r 1)
  have hc' : ∀ i : Fin 3, HasFDerivAt (fun x : V => x i)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i) r := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := fun u => !₂[dirSign fw * c / d * u 2, g * u 1, -(e * (a * u 0))]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun x v => by ext i; fin_cases i <;> simp <;> ring }
  have hL : HasFDerivAt S L r := by
    refine hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun i => ?_)
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · refine ((((((hc' 2).sub_const (1 / 2)).const_mul c).const_mul (dirSign fw)).const_add
        ((v : ℕ) + 1 / 2 : ℝ)).const_mul ((d : ℝ)⁻¹)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by simp [S, slotClock]; ring) |>.congr_fderiv ?_
      ext u
      simp [L]
      ring
    · refine ((hcl.comp_hasFDerivAt r (hc' 1)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by simp [S])).congr_fderiv ?_
      ext u
      simp [L]
    · refine ((hsp.comp_hasFDerivAt r (hρ.comp_hasFDerivAt r (hc' 0))).neg.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by simp [S])).congr_fderiv ?_
      ext u
      simp [L]
  have hS : (fderiv ℝ S r).toLinearMap.det = dirSign fw * c / d * g * e * a := by
    rw [det_of_hasFDerivAt_coords hL, Matrix.det_fin_three]
    simp [L]
    ring
  have e₀ : frameSpace t d v fw c = sweepSpace ∘ S ∘ slotMap := funext fun x => by
    simp [frameSpace, sweepSpace, S, squeezePoint, turnPlane]
  have hsw : DifferentiableAt ℝ sweepSpace (S r) :=
    ((contDiff_sweep (contDiff_coord 0) ((contDiff_coord 1).prodMk (contDiff_coord 2))).differentiable
      (by simp)) _
  rw [e₀, fderiv_comp p hsw (hL.differentiableAt.comp p
      (contDiff_slotMap.differentiable (by simp) p)),
    fderiv_comp p hL.differentiableAt (contDiff_slotMap.differentiable (by simp) p),
    ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, LinearMap.det_comp, hS]
  have h1 : (0 : ℝ) < (fderiv ℝ sweepSpace (S r)).toLinearMap.det := by
    rw [det_fderiv_sweepSpace]; positivity
  have h3 := det_fderiv_slotMap_pos p
  have hh : dirSign fw * dirSign fw = 1 := by cases fw <;> simp [dirSign]
  rw [show (S ∘ slotMap) p = S r from rfl]
  calc (0 : ℝ) < (fderiv ℝ sweepSpace (S r)).toLinearMap.det * (c / d * g * e * a) *
        (fderiv ℝ slotMap p).toLinearMap.det := by positivity
    _ = _ := by linear_combination -((fderiv ℝ sweepSpace (S r)).toLinearMap.det *
        (c / d * g * e * a) * (fderiv ℝ slotMap p).toLinearMap.det) * hh

end Manifold3.GraphLink
