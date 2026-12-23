/-
Circle valued maps off a whole strand which wind round it.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineTurn
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.UntwistedLines
import Canon.Lemmas.Knot.GaussLinking

/-!
# Turns round a strand

Squeezing space into a box carries what lies off a strand, extended vertically, to what lies off
the strand closed by the oval.  So the solid angle of the closed strand gives a circle valued map
on the whole complement of the strand, which winds once round it.  After a map of space which
carries the line onto the strand and fixes what is far, this map does not turn along the line
when the image of the line pushed to the side does not link the closed strand.

## Main definitions and results

* `FiniteTypeFoundations.Slots.squeezeBox`: space squeezed into a box.
* `FiniteTypeFoundations.Slots.exists_strandTurn`: the map round a strand.
* `FiniteTypeFoundations.Slots.turns_eq_zero_of_loopLinking`: no turn along an unlinked line.
-/

open Set Function Filter Topology
open Canon (SlabTangle)
open Canon.SlabTangle (straight)
open Knot.CircleField (re_exp im_exp)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.Slots

variable {m : ℕ} {R t : ℝ} {X : SlabTangle m 0}

/-- The real line squeezed into `(-2R, 2R)`, with `[-R, R]` fixed. -/
def squeeze (R t : ℝ) : ℝ :=
  max (-R) (min R t) + R * (t - max (-R) (min R t)) / (R + |t - max (-R) (min R t)|)

/-- Space squeezed in its last two coordinates into a box of width `4R`. -/
def squeezeBox (R : ℝ) (v : Space) : Space := !₂[v 0, squeeze R (v 1), squeeze R (v 2)]

theorem squeeze_eq_self (h : |t| ≤ R) : squeeze R t = t := by
  rw [squeeze, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]
  simp

theorem squeeze_mem_Ico (hR : 0 < R) (h : R ≤ t) : squeeze R t ∈ Ico R (2 * R) := by
  rw [squeeze, min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (sub_nonneg.2 h)]
  have h0 : 0 ≤ R * (t - R) / (R + (t - R)) :=
    div_nonneg (mul_nonneg hR.le (sub_nonneg.2 h)) (by linarith)
  have h1 : R * (t - R) / (R + (t - R)) < R := (div_lt_iff₀ (by linarith)).2 (by nlinarith)
  exact ⟨by linarith, by linarith⟩

theorem squeeze_neg (hR : 0 < R) : squeeze R (-t) = -squeeze R t := by
  have e : max (-R) (min R (-t)) = -max (-R) (min R t) := by
    rcases le_total t R with h | h <;> rcases le_total (-R) t with h' | h' <;>
      simp only [min_def, max_def] <;> split_ifs <;> linarith
  rw [squeeze, squeeze, e, show -t - -max (-R) (min R t) = -(t - max (-R) (min R t)) by ring,
    abs_neg]
  ring

theorem abs_squeeze_lt (hR : 0 < R) : |squeeze R t| < 2 * R := by
  rcases le_total |t| R with h | h
  · rw [squeeze_eq_self h]
    linarith
  rcases le_abs.1 h with h | h
  · have := squeeze_mem_Ico hR h
    rw [abs_of_pos (by linarith [this.1])]
    exact this.2
  · have := squeeze_mem_Ico hR h
    rw [squeeze_neg hR] at this
    rw [abs_of_neg (by linarith [this.1])]
    exact this.2

theorem le_abs_squeeze (hR : 0 < R) (h : R ≤ |t|) : R ≤ |squeeze R t| := by
  rcases le_abs.1 h with h | h
  · exact le_abs.2 (.inl (squeeze_mem_Ico hR h).1)
  · have := (squeeze_mem_Ico hR h).1
    rw [squeeze_neg hR] at this
    exact le_abs.2 (.inr this)

theorem eq_squeeze_of_abs_lt (hR : 0 < R) (h : |squeeze R t| < R) : squeeze R t = t :=
  squeeze_eq_self (not_lt.1 fun ht => absurd (le_abs_squeeze hR ht.le) (not_le.2 h))

theorem continuous_squeeze (hR : 0 < R) : Continuous (squeeze R) := by
  unfold squeeze
  exact (by fun_prop : Continuous fun t => max (-R) (min R t)).add
    (Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity)

theorem continuous_squeezeBox (hR : 0 < R) : Continuous (squeezeBox R) := by
  have := continuous_squeeze hR
  unfold squeezeBox
  fun_prop

theorem squeezeBox_eq_self {v : Space} (h1 : |v 1| ≤ R) (h2 : |v 2| ≤ R) : squeezeBox R v = v := by
  ext k
  fin_cases k <;> simp [squeezeBox, squeeze_eq_self h1, squeeze_eq_self h2]

/-- Off a strand space is squeezed off the closed strand. -/
theorem squeezeBox_notMem (hR : 1 < R) (hXR : ∀ i t, |X.toFun i t 1| < R) (i : Fin m) {v : Space}
    (hv : v ∉ range (X.toFun i)) :
    squeezeBox R v ∉ range fun θ => closedStrand X R i (Circle.exp θ) := by
  have hR0 : 0 < R := by linarith
  rintro ⟨θ, hθ⟩
  set z := Circle.exp θ
  have e1 : squeeze R (v 1) = closedStrand X R i z 1 := by
    simpa [squeezeBox] using (congrArg (fun w : Space => w 1) hθ).symm
  have e2 : squeeze R (v 2) = closedStrand X R i z 2 := by
    simpa [squeezeBox] using (congrArg (fun w : Space => w 2) hθ).symm
  have e0 : v 0 = closedStrand X R i z 0 := by
    simpa [squeezeBox] using (congrArg (fun w : Space => w 0) hθ).symm
  rcases le_or_gt (z : ℂ).re (-(2 / 3)) with hc | hc
  · simp only [closedStrand, if_pos hc] at e0 e1 e2
    set s := 4 * R * (z : ℂ).im
    have h1 : squeeze R (v 1) = v 1 := eq_squeeze_of_abs_lt hR0 (e1 ▸ hXR i s)
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · have hs2 : X.toFun i s 2 ∈ Icc (0 : ℝ) 1 := by simpa using X.toFun_mem_slab i hs
      have hlt : |squeeze R (v 2)| < R := by
        rw [e2, abs_of_nonneg hs2.1]
        linarith [hs2.2]
      refine hv ⟨s, ?_⟩
      ext k
      fin_cases k
      exacts [e0.symm, (h1 ▸ e1).symm, ((eq_squeeze_of_abs_lt hR0 hlt) ▸ e2).symm]
    · have hs' : s ≤ 0 ∨ 1 ≤ s :=
        (not_and_or.1 hs).imp (fun h => (not_le.1 h).le) fun h => (not_le.1 h).le
      rw [toFun_eq_line X i hs'] at e0 e1 e2
      simp at e0 e1 e2
      have hv2 : v 2 ∉ Ioo (0 : ℝ) 1 := fun h => by
        rw [squeeze_eq_self (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩)] at e2
        exact hs (e2 ▸ Ioo_subset_Icc_self h)
      refine hv ⟨v 2, ?_⟩
      rw [toFun_eq_line X i ((not_and_or.1 hv2).imp not_lt.1 not_lt.1)]
      ext k
      fin_cases k
      exacts [e0.symm, (h1 ▸ e1).symm, rfl]
  · simp only [closedStrand, if_neg (not_le.2 hc)] at e1 e2
    rcases ovalPoint_far (R := R) hR0.le i z hc with h | h
    · linarith [(le_abs_self _).trans_lt (abs_squeeze_lt (t := v 1) hR0), e1]
    · linarith [abs_squeeze_lt (t := v 2) hR0, congrArg abs e2]

/-- A circle round the line in a plane beyond the slab links the closed strand once. -/
theorem linkingIntegral_closedStrand (hR : 2 ≤ R) (hXR : ∀ i t, |X.toFun i t 1| < R) (i : Fin m) :
    Knot.linkingIntegral (fun s => closedStrand X R i (Circle.exp s))
      (fun φ => !₂[(i : ℝ) + 1 + 3 * R * Real.cos φ, 3 * R * Real.sin φ, R]) =
        -(4 * Real.pi) := by
  have hR0 : 0 < R := by linarith
  have hu : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  let γ : ℝ → Space := fun φ => !₂[(i : ℝ) + 1 + 3 * R * Real.cos φ, 3 * R * Real.sin φ, R]
  let E : ℝ → Space := fun s => !₂[(i : ℝ) + 1, 6 * R * (1 + Real.cos s), 4 * R * Real.sin s]
  have hγ : ContDiff ℝ 2 γ := contDiff_euclidean.2 fun k => by fin_cases k <;> simp [γ] <;> fun_prop
  have hE : ContDiff ℝ 2 E := contDiff_euclidean.2 fun k => by fin_cases k <;> simp [E] <;> fun_prop
  have hγp : Periodic γ (2 * Real.pi) := fun φ => by simp [γ]
  -- the strand is pulled onto the ellipse
  have step₁ := Knot.linkingIntegral_eq_of_contDiff_family
    (g₁ := fun a s => (1 - Real.smoothTransition a) • closedStrand X R i (Circle.exp s) +
      Real.smoothTransition a • E s) (g₂ := fun _ => γ)
    (((contDiff_const.sub hu).smul (((contDiff_closedStrand (by linarith) hXR i).of_le
      ENat.LEInfty.out).comp contDiff_snd)).add (hu.smul (hE.comp contDiff_snd)))
    (hγ.comp contDiff_snd) (fun a s => by simp [Circle.periodic_exp s, E]) (fun _ => hγp) ?_ 0 1
  rotate_left
  · intro a s φ h
    set u := Real.smoothTransition a
    have hu0 : 0 ≤ u := Real.smoothTransition.nonneg a
    have hu1 : u ≤ 1 := Real.smoothTransition.le_one a
    have e : ∀ k, (1 - u) * closedStrand X R i (Circle.exp s) k + u * E s k = γ φ k := fun k => by
      simpa using congrArg (fun v : Space => v k) h
    have h0 := e 0
    have h1 := e 1
    have h2 := e 2
    simp only [E, γ, closedStrand, re_exp, im_exp, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have hφ := Real.sin_sq_add_cos_sq φ
    have hs := Real.sin_sq_add_cos_sq s
    split_ifs at h0 h1 h2 with hc
    · set z := 4 * R * Real.sin s
      by_cases hz : z ∈ Icc (0 : ℝ) 1
      · have hz2 : X.toFun i z 2 ∈ Icc (0 : ℝ) 1 := by simpa using X.toFun_mem_slab i hz
        nlinarith [hz.2, hz2.2, mul_le_mul_of_nonneg_left hz2.2 (sub_nonneg.2 hu1),
          mul_le_mul_of_nonneg_left hz.2 hu0]
      · rw [toFun_eq_line X i ((not_and_or.1 hz).imp (fun h => (not_le.1 h).le)
          fun h => (not_le.1 h).le)] at h0 h1 h2
        simp at h0 h1 h2
        have hz' : z = R := by linarith
        have hc0 : Real.cos φ = 0 := by
          have : 3 * R * Real.cos φ = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_left (by positivity)
        have hy : (u * (6 * R * (1 + Real.cos s))) ^ 2 = (3 * R) ^ 2 := by
          rw [h1]; rw [hc0] at hφ; linear_combination (3 * R) ^ 2 * hφ
        have hsin : Real.sin s = 1 / 4 := by
          rw [← mul_left_cancel_iff_of_pos (show 0 < 4 * R by linarith)]
          linarith
        have hc' : 1 + Real.cos s ≤ 1 / 4 := by nlinarith
        have hpos : 0 ≤ 1 + Real.cos s := by linarith [Real.neg_one_le_cos s]
        have : u * (6 * R * (1 + Real.cos s)) ≤ 2 * R := by
          nlinarith [mul_le_mul hu1 hc' hpos zero_le_one]
        nlinarith [mul_nonneg hu0 (mul_nonneg (by linarith : 0 ≤ 6 * R) hpos)]
    · simp only [ovalPoint, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
      have hc0 : Real.cos φ = 0 := by
        have : 3 * R * Real.cos φ = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left (by positivity)
      have hsin : Real.sin s = 1 / 4 := by
        rw [← mul_left_cancel_iff_of_pos (show 0 < 4 * R by linarith)]
        linarith
      have hpos : 2 / 3 ≤ Real.cos s := by nlinarith
      rw [ovalWeight_of_le (by linarith)] at h1
      nlinarith [Real.abs_sin_le_one φ, le_abs_self (Real.sin φ)]
  -- the ellipse and the circle become the Hopf link
  let rot : ℝ → ℝ → Space := fun u r => !₂[r * Real.sin (u * (Real.pi / 2)),
    r * Real.cos (u * (Real.pi / 2)), 0]
  let g₁ : ℝ → ℝ → Space := fun a s =>
    (1 - Real.smoothTransition a) • !₂[(i : ℝ) + 1, 0, 0] +
      rot (Real.smoothTransition a) (((1 - Real.smoothTransition a) * (6 * R) +
        Real.smoothTransition a) * (1 + Real.cos s)) +
      !₂[0, 0, ((1 - Real.smoothTransition a) * (4 * R) + Real.smoothTransition a) * Real.sin s]
  let g₂ : ℝ → ℝ → Space := fun a φ =>
    (1 - Real.smoothTransition a) • !₂[(i : ℝ) + 1, 0, 0] +
      !₂[((1 - Real.smoothTransition a) * (3 * R) + Real.smoothTransition a) * Real.cos φ,
        ((1 - Real.smoothTransition a) * (3 * R) + Real.smoothTransition a) * Real.sin φ,
        (1 - Real.smoothTransition a) * R]
  have step₂ := Knot.linkingIntegral_eq_of_contDiff_family (g₁ := g₁) (g₂ := g₂)
    (contDiff_euclidean.2 fun k => by fin_cases k <;> simp [g₁, rot] <;> fun_prop)
    (contDiff_euclidean.2 fun k => by fin_cases k <;> simp [g₂] <;> fun_prop)
    (fun a s => by simp [g₁]) (fun a φ => by simp [g₂]) ?_ 0 1
  rotate_left
  · intro a s φ h
    set u := Real.smoothTransition a with hu'
    have hu0 : 0 ≤ u := Real.smoothTransition.nonneg a
    have hu1 : u ≤ 1 := Real.smoothTransition.le_one a
    have e : ∀ k, g₁ a s k = g₂ a φ k := fun k => congrArg (fun v : Space => v k) h
    have h0 := e 0
    have h1 := e 1
    have h2 := e 2
    simp [g₁, g₂, rot, ← hu'] at h0 h1 h2
    set b := (1 - u) * R with hb'
    have hb : 0 ≤ b := by positivity
    rw [show (1 - u) * (6 * R) = 6 * b by rw [hb']; ring,
      show (1 - u) * (3 * R) = 3 * b by rw [hb']; ring] at h0 h1
    rw [show (1 - u) * (4 * R) = 4 * b by rw [hb']; ring] at h2
    have hr : ((6 * b + u) * (1 + Real.cos s)) ^ 2 = (3 * b + u) ^ 2 := by
      linear_combination
        ((6 * b + u) * (1 + Real.cos s) * Real.sin (u * (Real.pi / 2)) +
          (3 * b + u) * Real.cos φ) * h0 +
        ((6 * b + u) * (1 + Real.cos s) * Real.cos (u * (Real.pi / 2)) +
          (3 * b + u) * Real.sin φ) * h1 -
        ((6 * b + u) * (1 + Real.cos s)) ^ 2 * Real.sin_sq_add_cos_sq (u * (Real.pi / 2)) +
        (3 * b + u) ^ 2 * Real.sin_sq_add_cos_sq φ
    have h6 : 0 < 3 * b + u := by
      rcases hu0.eq_or_lt with h | h
      · simp only [b, ← h]; linarith
      · linarith
    have hpos : 0 ≤ (6 * b + u) * (1 + Real.cos s) :=
      mul_nonneg (by linarith) (by linarith [Real.neg_one_le_cos s])
    rw [sq_eq_sq₀ hpos h6.le] at hr
    have hc0 : Real.cos s ≤ 0 := by nlinarith
    have hc1 : -(1 / 2) ≤ Real.cos s := by nlinarith
    have h4 : 0 < 4 * b + u := by linarith
    have hs : |Real.sin s| ≤ 1 / 4 := by
      rw [abs_le]
      constructor <;> nlinarith
    nlinarith [Real.sin_sq_add_cos_sq s, sq_abs (Real.sin s), abs_nonneg (Real.sin s)]
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, one_smul, zero_smul,
    add_zero, sub_self, zero_add] at step₁
  have h1 : g₁ 1 = Knot.hopfCurve 1 := funext fun s => by
    ext k; fin_cases k <;> simp [g₁, rot, Knot.hopfCurve]
  have h2 : g₂ 1 = Knot.hopfCurve 0 := funext fun s => by
    ext k; fin_cases k <;> simp [g₂, Knot.hopfCurve]
  have h3 : g₁ 0 = E := funext fun s => by ext k; fin_cases k <;> simp [g₁, rot, E]
  have h4 : g₂ 0 = γ := funext fun s => by ext k; fin_cases k <;> simp [g₂, γ]
  rw [h1, h2, h3, h4] at step₂
  exact step₁.trans (step₂.trans (Knot.linkingIntegral_hopfCurve (by decide)))


/-- **The turn round a strand.**  The solid angle of the closed strand, after the squeeze, is a
circle valued map off the whole strand, and it winds once round it. -/
theorem exists_strandTurn (hR : 2 ≤ R) (hXR : ∀ i t, |X.toFun i t 1| < R) (i : Fin m) :
    ∃ G : Space → Circle, ContinuousOn G (range (X.toFun i))ᶜ ∧ Winds G i (-1) ∧
      ∀ (hK : ContDiff ℝ 1 fun θ => closedStrand X R i (Circle.exp θ))
        (hp : Periodic (fun θ => closedStrand X R i (Circle.exp θ)) (2 * Real.pi)) (v : Space)
        (h : squeezeBox R v ∈ (range fun θ => closedStrand X R i (Circle.exp θ))ᶜ),
        G v = Knot.solidAngleCircle hK hp ⟨squeezeBox R v, h⟩ := by
  classical
  have hR0 : 0 < R := by linarith
  have hR1 : 1 < R := by linarith
  set K : ℝ → Space := fun θ => closedStrand X R i (Circle.exp θ) with hKdef
  have hK : ContDiff ℝ 1 K := (contDiff_closedStrand hR1.le hXR i).of_le ENat.LEInfty.out
  have hp : Periodic K (2 * Real.pi) := fun θ => by simp [hKdef, Circle.periodic_exp θ]
  let G : Space → Circle := fun v =>
    if h : squeezeBox R v ∈ range K then 1 else Knot.solidAngleCircle hK hp ⟨squeezeBox R v, h⟩
  have hG : ∀ v (h : squeezeBox R v ∈ (range K)ᶜ),
      G v = Knot.solidAngleCircle hK hp ⟨squeezeBox R v, h⟩ := fun v h => dif_neg h
  refine ⟨G, ?_, ?_, fun _ _ => hG⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine ((Knot.solidAngleCircle hK hp).continuous.comp
      (((continuous_squeezeBox hR0).comp continuous_subtype_val).subtype_mk
        fun v => squeezeBox_notMem hR1 hXR i v.2)).congr fun v => ?_
    exact (hG v (squeezeBox_notMem hR1 hXR i v.2)).symm
  filter_upwards [eventually_ge_atTop R] with t ht
  filter_upwards [Ioc_mem_nhdsGT hR0] with δ hδ
  obtain ⟨hτ₀, hτ₁⟩ := squeeze_mem_Ico hR0 ht
  let H : unitInterval × Circle → Space := fun x =>
    !₂[(i : ℝ) + 1 + ((1 - (x.1 : ℝ)) * δ + x.1 * (3 * R)) * (x.2 : ℂ).re,
      ((1 - (x.1 : ℝ)) * δ + x.1 * (3 * R)) * (x.2 : ℂ).im,
      (1 - (x.1 : ℝ)) * squeeze R t + x.1 * R]
  have hH : ∀ x, H x ∈ (range K)ᶜ := by
    rintro ⟨⟨u, hu0, hu1⟩, z⟩ ⟨θ, hθ⟩
    set ρ := (1 - u) * δ + u * (3 * R)
    set τ := (1 - u) * squeeze R t + u * R
    have hρ : 0 < ρ ∧ ρ ≤ 3 * R := by
      refine ⟨?_, by nlinarith [hδ.2, mul_le_mul_of_nonneg_left hδ.2 (sub_nonneg.2 hu1)]⟩
      rcases hu0.eq_or_lt with h | h
      · simp only [ρ, ← h]; linarith [hδ.1]
      · nlinarith [mul_pos h hR0, mul_nonneg (sub_nonneg.2 hu1) hδ.1.le]
    have hτ : R ≤ τ ∧ τ < 2 * R := ⟨by nlinarith, by
      rcases hu1.eq_or_lt with h | h
      · simp only [τ, h]; linarith
      · nlinarith [mul_lt_mul_of_pos_left hτ₁ (sub_pos.2 h)]⟩
    have e : ∀ k, closedStrand X R i (Circle.exp θ) k = H (⟨u, hu0, hu1⟩, z) k := fun k =>
      congrArg (fun v : Space => v k) hθ
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    simp only [H, closedStrand, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at e0 e1 e2
    have hz := sq_re_add_sq_im z
    split_ifs at e0 e1 e2 with hc
    · set s := 4 * R * ((Circle.exp θ : Circle) : ℂ).im
      have hline : X.toFun i s = !₂[(i : ℝ) + 1, 0, s] := by
        refine toFun_eq_line X i (not_and_or.1 (fun h => ?_) |>.imp (fun h => (not_le.1 h).le)
          fun h => (not_le.1 h).le : s ≤ 0 ∨ 1 ≤ s)
        have : X.toFun i s 2 ∈ Icc (0 : ℝ) 1 := by
          simpa using X.toFun_mem_slab i (show s ∈ Icc (0 : ℝ) 1 from h)
        linarith [this.2, hτ.1]
      rw [hline] at e0 e1
      simp at e0 e1
      rcases e1 with h | h
      · exact hρ.1.ne' h
      rcases e0 with h' | h'
      · exact hρ.1.ne' h'
      · rw [h, h'] at hz
        norm_num at hz
    · rcases ovalPoint_far (R := R) hR0.le i (Circle.exp θ) (not_le.1 hc) with h | h
      · rw [e1] at h
        nlinarith [mul_le_of_le_one_right hρ.1.le
          ((le_abs_self _).trans ((Complex.abs_im_le_norm (z : ℂ)).trans (Circle.norm_coe z).le)),
          hρ.2]
      · rw [e2, abs_of_pos (by linarith)] at h
        linarith
  have hHc : Continuous H := by fun_prop
  let F : C(unitInterval × Circle, Circle) :=
    (Knot.solidAngleCircle hK hp).comp ⟨fun x => ⟨H x, hH x⟩, hHc.subtype_mk _⟩
  let ℓ : C(Circle, ↥(range K)ᶜ) :=
    ⟨fun z => ⟨H (1, z), hH _⟩, (hHc.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨F.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id _)), fun z => ?_, ?_⟩
  · have e : squeezeBox R ((straight m 0).toFun i t + planeVec ((δ : ℂ) * z)) = H (0, z) := by
      have h1 : |δ * (z : ℂ).im| ≤ R := by
        rw [abs_mul, abs_of_pos hδ.1]
        exact (mul_le_of_le_one_right hδ.1.le
          ((Complex.abs_im_le_norm _).trans (Circle.norm_coe z).le)).trans hδ.2
      ext k
      fin_cases k <;> simp [squeezeBox, H, planeVec, squeeze_eq_self h1]
    rw [hG _ (e ▸ hH (0, z))]
    exact congrArg (Knot.solidAngleCircle hK hp) (Subtype.ext e.symm)
  rw [show Circle.degree (F.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id _))) =
    Knot.loopLinking hK hp ℓ from Circle.degree_eq_of_homotopic ⟨⟨F, fun _ => rfl, fun _ => rfl⟩⟩]
  let γ : ℝ → Space := fun φ => !₂[(i : ℝ) + 1 + 3 * R * Real.cos φ, 3 * R * Real.sin φ, R]
  have hne : ∀ u φ, K u ≠ γ φ := fun u φ h =>
    hH (1, Circle.exp φ) ⟨u, h.trans (by simp only [H, γ, re_exp, im_exp, Icc.coe_one]; simp)⟩
  have h := Knot.loopLinking_mul_eq_linkingIntegral hK hp
    (γ := γ) (contDiff_euclidean.2 fun k => by fin_cases k <;> simp [γ] <;> fun_prop) hne ℓ
    fun s => by
      simp only [ℓ, H, γ, ContinuousMap.coe_mk, re_exp, im_exp, Icc.coe_one]
      simp
  rw [linkingIntegral_closedStrand hR hXR i] at h
  have h' : (Knot.loopLinking hK hp ℓ : ℝ) = -1 :=
    mul_right_cancel₀ (by positivity : (4 * Real.pi) ≠ 0) (h.trans (by ring))
  exact_mod_cast h'

variable {f : Space → Space} {L : Set Space}

/-- Between the pushed line and the squeezed larger one all points keep off the line and off what
keeps off the pushed line and lies in the box. -/
theorem comb_pushedSquare_mem {ε δ R' u : ℝ} (hR : 2 ≤ R) (hεR : ε ≤ R) (hR' : R ≤ R')
    (hfar : ∀ v : Space, R ≤ |v 1| ∨ R ≤ |v 2| → v ∉ L) {i : Fin m}
    (hoff : ∀ δ ∈ Ioc 0 ε, ∀ z, pushedSquare R δ i z ∉ L) (hδ : δ ∈ Ioc 0 ε)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (z : Circle) :
    (1 - u) • pushedSquare R δ i z + u • squeezeBox R (pushedSquare R' δ i z) ∈
      {v : Space | |v 1| < 2 * R ∧ |v 2| < 2 * R} \ ({v | lineCoord i v = 0} ∪ L) := by
  have hR0 : 0 < R := by linarith
  have hδR : δ ≤ R := hδ.2.trans hεR
  set y := max δ (min R (δ + 4 * R * (z : ℂ).re))
  set y' := max δ (min R' (δ + 4 * R' * (z : ℂ).re))
  set τ := max (-R) (min R (4 * R * (z : ℂ).im))
  set τ' := max (-R') (min R' (4 * R' * (z : ℂ).im))
  set q : Space :=
    (1 - u) • pushedSquare R δ i z + u • squeezeBox R (pushedSquare R' δ i z)
  have q0 : q 0 = (i : ℝ) + 1 := by
    show (1 - u) * ((i : ℝ) + 1) + u * ((i : ℝ) + 1) = _
    ring
  have q1 : q 1 = (1 - u) * y + u * squeeze R y' := rfl
  have q2 : q 2 = (1 - u) * τ + u * squeeze R τ' := rfl
  clear_value q
  have hy : δ ≤ y ∧ y ≤ R := ⟨le_max_left _ _, max_le hδR (min_le_left _ _)⟩
  have hy' : δ ≤ squeeze R y' := by
    rcases le_total y' R with h | h
    · rw [squeeze_eq_self (abs_le.2 ⟨by linarith [le_max_left δ (min R' (δ + 4 * R' * (z : ℂ).re)),
        hδ.1], h⟩)]
      exact le_max_left _ _
    · exact hδR.trans (squeeze_mem_Ico hR0 h).1
  have hτ : |τ| ≤ R := abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hs := fun t => abs_lt.1 (abs_squeeze_lt (t := t) hR0)
  have q1pos : 0 < q 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hy.1 (sub_nonneg.2 hu1),
      mul_le_mul_of_nonneg_left hy' hu0, hδ.1]
  refine ⟨⟨abs_lt.2 ⟨by linarith, ?_⟩, abs_lt.2 ⟨?_, ?_⟩⟩, fun h => ?_⟩
  · rcases hu0.eq_or_lt with h | h
    · rw [q1, ← h]; linarith
    · nlinarith [mul_lt_mul_of_pos_left (hs y').2 h,
        mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.2 hu1)]
  · rcases hu0.eq_or_lt with h | h
    · rw [q2, ← h]; linarith [(abs_le.1 hτ).1]
    · nlinarith [mul_lt_mul_of_pos_left (hs τ').1 h,
        mul_le_mul_of_nonneg_left (abs_le.1 hτ).1 (sub_nonneg.2 hu1)]
  · rcases hu0.eq_or_lt with h | h
    · rw [q2, ← h]; linarith [(abs_le.1 hτ).2]
    · nlinarith [mul_lt_mul_of_pos_left (hs τ').2 h,
        mul_le_mul_of_nonneg_left (abs_le.1 hτ).2 (sub_nonneg.2 hu1)]
  rcases h with h | h
  · have := congrArg Complex.im h
    simp [lineCoord] at this
    linarith
  rcases le_or_gt (z : ℂ).re 0 with hre | hre
  · by_cases hfr : R ≤ |q 2|
    · exact hfar q (.inr hfr) h
    have ey : ∀ (S : ℝ) (w : Circle), (w : ℂ).re ≤ 0 → 0 ≤ S →
        max δ (min S (δ + 4 * S * (w : ℂ).re)) = δ := fun S w hw hS =>
      max_eq_left ((min_le_right _ _).trans (by nlinarith))
    rw [not_le] at hfr
    set w := Circle.exp (Real.pi - Real.arcsin (q 2 / (4 * R)))
    have hb : |q 2 / (4 * R)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 4 * R), div_le_one (by linarith)]
      linarith
    have hwre : (w : ℂ).re ≤ 0 := by
      rw [re_exp, Real.cos_pi_sub, neg_nonpos, Real.cos_arcsin]
      exact Real.sqrt_nonneg _
    have hwim : 4 * R * (w : ℂ).im = q 2 := by
      rw [im_exp, Real.sin_pi_sub, Real.sin_arcsin (abs_le.1 hb).1 (abs_le.1 hb).2]
      field_simp
    refine hoff δ hδ w ?_
    convert h using 1
    ext k
    fin_cases k
    · simpa [pushedSquare] using q0.symm
    · simp only [pushedSquare, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [ey R w hwre hR0.le, q1, show y = δ from ey R z hre hR0.le,
        show y' = δ from ey R' z hre (by linarith),
        squeeze_eq_self (abs_le.2 ⟨by linarith [hδ.1], hδR⟩)]
      ring
    · simp only [pushedSquare, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
      rw [hwim, min_eq_right (abs_le.1 hfr.le).2, max_eq_right (abs_le.1 hfr.le).1]
  · have hz := sq_re_add_sq_im z
    rcases le_or_gt (1 / 4) |(z : ℂ).im| with him | him
    · refine hfar q (.inr ?_) h
      rcases le_abs.1 him with h4 | h4
      · have e : τ = R := by
          simp only [τ]; rw [min_eq_left (by nlinarith), max_eq_right (by linarith)]
        have e' : τ' = R' := by
          simp only [τ']; rw [min_eq_left (by nlinarith), max_eq_right (by linarith)]
        refine le_abs.2 (.inl ?_)
        rw [q2, e, e']
        linarith [mul_le_mul_of_nonneg_left (squeeze_mem_Ico hR0 hR').1 hu0]
      · have e : τ = -R := by
          simp only [τ]
          rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith)]
        have e' : τ' = -R' := by
          simp only [τ']
          rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith)]
        refine le_abs.2 (.inr ?_)
        rw [q2, e, e', squeeze_neg hR0]
        linarith [mul_le_mul_of_nonneg_left (squeeze_mem_Ico hR0 hR').1 hu0]
    · refine hfar q (.inl ?_) h
      have h2 : 1 / 2 ≤ (z : ℂ).re := by nlinarith [sq_abs (z : ℂ).im, abs_nonneg (z : ℂ).im]
      have e : y = R := by
        simp only [y]; rw [min_eq_left (by nlinarith [hδ.1]), max_eq_right hδR]
      have e' : y' = R' := by
        simp only [y']; rw [min_eq_left (by nlinarith [hδ.1]), max_eq_right (by linarith)]
      refine le_abs.2 (.inl ?_)
      rw [q1, e, e']
      linarith [mul_le_mul_of_nonneg_left (squeeze_mem_Ico hR0 hR').1 hu0]

/-- **No turn along an unlinked line.**  When the image of the line pushed to the side does not
link the closed strand, the turn round the strand after the map does not turn along the line. -/
theorem turns_eq_zero_of_loopLinking {ε : ℝ} (hR : 2 ≤ R) (hε : 0 < ε) (hεR : ε ≤ R)
    (hXR : ∀ i t, |X.toFun i t 1| < R)
    (hline : ∀ (i : Fin m) v, lineCoord i v = 0 → v ∉ L) (hf : ContinuousOn f Lᶜ)
    (hfi : InjOn f Lᶜ) (hfar : ∀ v : Space, R ≤ |v 1| ∨ R ≤ |v 2| → v ∉ L ∧ f v = v)
    (hfpt : ∀ (i : Fin m) t,
      (t ∈ Icc (0 : ℝ) 1 → f !₂[(i : ℝ) + 1, 0, t] ∈ X.toFun i '' Icc 0 1) ∧
      (t ∉ Ioo (0 : ℝ) 1 → f !₂[(i : ℝ) + 1, 0, t] = X.toFun i t))
    (himg : ∀ i, X.toFun i '' Icc 0 1 = f '' ((straight m 0).toFun i '' Icc 0 1)) {i : Fin m}
    {G : Space → Circle}
    (hG : ∀ (hK : ContDiff ℝ 1 fun θ => closedStrand X R i (Circle.exp θ))
        (hp : Periodic (fun θ => closedStrand X R i (Circle.exp θ)) (2 * Real.pi)) (v : Space)
        (h : squeezeBox R v ∈ (range fun θ => closedStrand X R i (Circle.exp θ))ᶜ),
        G v = Knot.solidAngleCircle hK hp ⟨squeezeBox R v, h⟩)
    (hoff : ∀ δ ∈ Ioc 0 ε, ∀ z, pushedSquare R δ i z ∉ L)
    (hlk : ∀ δ ∈ Ioc 0 ε, ∀ (hK : ContDiff ℝ 1 fun θ => closedStrand X R i (Circle.exp θ))
      (hp : Periodic (fun θ => closedStrand X R i (Circle.exp θ)) (2 * Real.pi))
      (ℓ : C(Circle, ↥(range fun θ => closedStrand X R i (Circle.exp θ))ᶜ)),
      (∀ z, (ℓ z : Space) = f (pushedSquare R δ i z)) → Knot.loopLinking hK hp ℓ = 0) :
    Turns (G ∘ f) i 0 := by
  have hR0 : 0 < R := by linarith
  have hfar' : ∀ v : Space, R ≤ v 1 ∨ R ≤ |v 2| → v ∉ L ∧ f v = v :=
    fun v hv => hfar v (hv.imp_left fun h => h.trans (le_abs_self _))
  have hK : ContDiff ℝ 1 fun θ => closedStrand X R i (Circle.exp θ) :=
    (contDiff_closedStrand (by linarith) hXR i).of_le ENat.LEInfty.out
  have hp : Periodic (fun θ => closedStrand X R i (Circle.exp θ)) (2 * Real.pi) :=
    fun θ => by simp [Circle.periodic_exp θ]
  -- the squeeze commutes with the map
  have hsq : ∀ v ∉ L, squeezeBox R (f v) = f (squeezeBox R v) := fun v hv => by
    by_cases hb : R ≤ |v 1| ∨ R ≤ |v 2|
    · rw [(hfar v hb).2]
      exact ((hfar (squeezeBox R v) (hb.imp
        (fun h => by simpa [squeezeBox] using le_abs_squeeze hR0 h)
        fun h => by simpa [squeezeBox] using le_abs_squeeze hR0 h)).2).symm
    · rw [not_or, not_le, not_le] at hb
      rw [squeezeBox_eq_self hb.1.le hb.2.le]
      by_cases hb' : R ≤ |f v 1| ∨ R ≤ |f v 2|
      · have e := hfi hv (hfar _ hb').1 (hfar _ hb').2.symm
        rw [← e] at hb'
        exact absurd hb' (by simp [hb.1, hb.2])
      · rw [not_or, not_le, not_le] at hb'
        exact squeezeBox_eq_self hb'.1.le hb'.2.le
  filter_upwards [eventually_ge_atTop R] with R' hR'
  filter_upwards [Ioc_mem_nhdsGT hε] with δ hδ
  have hδR : δ ≤ R := hδ.2.trans hεR
  let Q : unitInterval × Circle → Space := fun x =>
    (1 - (x.1 : ℝ)) • pushedSquare R δ i x.2 + (x.1 : ℝ) • squeezeBox R (pushedSquare R' δ i x.2)
  have hQ : ∀ x, Q x ∈ {v : Space | |v 1| < 2 * R ∧ |v 2| < 2 * R} \
      ({v | lineCoord i v = 0} ∪ L) := fun x =>
    comb_pushedSquare_mem hR hεR hR' (fun v hv => (hfar v hv).1) hoff hδ x.1.2.1 x.1.2.2 x.2
  have hQc : Continuous Q := by
    have hpc : ∀ S : ℝ, Continuous fun z : Circle => pushedSquare S δ i z := fun S =>
      (continuous_pushedSquare S i).comp (by fun_prop : Continuous fun z : Circle => (δ, z))
    exact ((by fun_prop : Continuous fun x : unitInterval × Circle => 1 - (x.1 : ℝ)).smul
      ((hpc R).comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul
        ((continuous_squeezeBox hR0).comp ((hpc R').comp continuous_snd)))
  have hQK : ∀ x, f (Q x) ∈ (range fun θ => closedStrand X R i (Circle.exp θ))ᶜ := fun x =>
    notMem_range_closedStrand hline hfar' hfpt (by linarith) hfi himg i (hQ x)
  have hQL : ∀ x, Q x ∉ L := fun x h => (hQ x).2 (.inr h)
  let F : C(unitInterval × Circle, ↥(range fun θ => closedStrand X R i (Circle.exp θ))ᶜ) :=
    ⟨fun x => ⟨f (Q x), hQK x⟩, (hf.comp_continuous hQc hQL).subtype_mk _⟩
  let c : unitInterval → C(Circle, Circle) := fun u =>
    (Knot.solidAngleCircle hK hp).comp
      (F.comp ((ContinuousMap.const _ u).prodMk (ContinuousMap.id _)))
  refine ⟨c 1, fun z => ?_, ?_⟩
  · have hpL : pushedSquare R' δ i z ∉ L := by
      by_cases hb : R ≤ |pushedSquare R' δ i z 1| ∨ R ≤ |pushedSquare R' δ i z 2|
      · exact (hfar _ hb).1
      · rw [not_or, not_le, not_le] at hb
        simpa [Q, squeezeBox_eq_self hb.1.le hb.2.le] using hQL (1, z)
    have e : squeezeBox R (f (pushedSquare R' δ i z)) = f (Q (1, z)) := by
      rw [hsq _ hpL]
      simp [Q]
    rw [comp_apply, hG hK hp _ (e ▸ hQK (1, z))]
    exact congrArg (Knot.solidAngleCircle hK hp) (Subtype.ext e.symm)
  · refine (Circle.degree_eq_of_homotopic ⟨⟨(Knot.solidAngleCircle hK hp).comp F, fun _ => rfl,
      fun _ => rfl⟩⟩ : Circle.degree (c 0) = _).symm.trans ?_
    exact hlk δ hδ hK hp (F.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id _)))
      fun z => by simp [F, Q]

end FiniteTypeFoundations.Slots

end
