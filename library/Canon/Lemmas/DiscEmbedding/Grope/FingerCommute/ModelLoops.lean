/-
The loops beside the two planes of the finger model.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.UnionGeneration
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.SimplyConnectedFour.Position.FingerCommute

/-!
# Loops beside either plane of the finger model

In the coordinates `(x, y, z, w)` of the finger model the half space `x < 1` less the plane
`x = y = 0`, and the half space `0 < x` less the plane `x = 1, z = 0`, are punctured planes times a
plane: their groups at the corner are the powers of the two meridians.  Their meet contains the
convex slab `0 < x < 1`.

## Main definitions

* `SimplyConnectedFour.Finger.fstSide`, `SimplyConnectedFour.Finger.sndSide`: the two sets.
* `SimplyConnectedFour.Finger.fstLoop`, `SimplyConnectedFour.Finger.sndLoop`: the meridians there.

## Main results

* `SimplyConnectedFour.Finger.mem_zpowers_fstLoop`, `…mem_zpowers_sndLoop`: the loops.
-/

open Set Topology unitInterval
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)

noncomputable section

namespace SimplyConnectedFour.Finger

/-- The half space `x < 1` less the first plane. -/
def fstSide : Set (ℂ × ℂ) := {q | q.1 ≠ 0 ∧ q.1.re < 1}

/-- The half space `0 < x` less the second plane. -/
def sndSide : Set (ℂ × ℂ) := {q | 0 < q.1.re ∧ ¬(q.2.re = 0 ∧ q.1.re = 1)}

/-- The corner lies beside both planes. -/
theorem corner_mem_sides : pt (1 / 2) 0 1 5 ∈ fstSide ∧ pt (1 / 2) 0 1 5 ∈ sndSide :=
  ⟨⟨by simp [pt, Complex.ext_iff], by norm_num [pt]⟩, by norm_num [pt, sndSide]⟩

/-- The slab between the planes is convex and lies beside both. -/
theorem convex_slab : Convex ℝ {q : ℂ × ℂ | 0 < q.1.re ∧ q.1.re < 1} ∧
    {q : ℂ × ℂ | 0 < q.1.re ∧ q.1.re < 1} ⊆ fstSide ∩ sndSide :=
  ⟨(convex_Ioo (0 : ℝ) 1).linear_preimage (Complex.reLm.comp (LinearMap.fst ℝ ℂ ℂ)),
    fun _ hq => ⟨⟨fun h => by simp [h] at hq, hq.2⟩, hq.1, fun h => hq.2.ne h.2⟩⟩

/-- The meridian of the first plane, beside it. -/
def fstLoop : Path (⟨_, corner_mem_sides.1⟩ : fstSide) ⟨_, corner_mem_sides.1⟩ where
  toFun t := ⟨(meridianFst t : ℂ × ℂ), (meridianFst t).2.1.1, by
    show ((1 / 2 : ℂ) * Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I)).re < 1
    refine ((Complex.re_le_norm _).trans_eq ?_).trans_lt one_half_lt_one
    rw [norm_mul, show (2 * Real.pi * (t : ℝ) * Complex.I : ℂ) =
      ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; rfl,
      Complex.norm_exp_ofReal_mul_I]
    norm_num⟩
  continuous_toFun := (continuous_subtype_val.comp meridianFst.continuous).subtype_mk _
  source' := Subtype.ext (congrArg Subtype.val meridianFst.source :)
  target' := Subtype.ext (congrArg Subtype.val meridianFst.target :)

/-- The meridian of the second plane, beside it. -/
def sndLoop : Path (⟨_, corner_mem_sides.2⟩ : sndSide) ⟨_, corner_mem_sides.2⟩ where
  toFun t := ⟨(meridianSnd t : ℂ × ℂ), by
    show 0 < 1 / 2 + edgeU t * (5 - 1 / 2)
    have : 0 ≤ edgeU t := le_max_left _ _
    positivity, fun h => (meridianSnd t).2.1.2 h.1 h.2⟩
  continuous_toFun := (continuous_subtype_val.comp meridianSnd.continuous).subtype_mk _
  source' := Subtype.ext (congrArg Subtype.val meridianSnd.source :)
  target' := Subtype.ext (congrArg Subtype.val meridianSnd.target :)

/-- A set which retracts by segments onto the image of a punctured plane has as loops the powers
of the image of the unit circle. -/
private theorem mem_zpowers_of_segments {U : Set (ℂ × ℂ)} {c : U} (f : C(ℂˣ, U)) (g : C(U, ℂˣ))
    (hg : g c = 1) (hf : f 1 = c) (hseg : ∀ q : U, segment ℝ (q : ℂ × ℂ) (f (g q)) ⊆ U)
    (ν : Path c c)
    (hν : ∀ t : I, f (Units.mk0 (Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I))
      (Complex.exp_ne_zero _)) = ν t)
    (a : FundamentalGroup U c) :
    a ∈ Subgroup.zpowers (fromPath (Path.Homotopic.Quotient.mk ν)) := by
  induction a using Quotient.inductionOn with | h l => ?_
  let q' : Path (1 : ℂˣ) 1 :=
    { toFun := fun t => g (l t)
      continuous_toFun := g.continuous.comp l.continuous
      source' := by rw [l.source, hg]
      target' := by rw [l.target, hg] }
  let q : Path c c :=
    { toFun := fun t => f (g (l t))
      continuous_toFun := f.continuous.comp (g.continuous.comp l.continuous)
      source' := by rw [l.source, hg, hf]
      target' := by rw [l.target, hg, hf] }
  have hlq : l.Homotopic q := Path.homotopic_of_segment_subset l q fun t => hseg (l t)
  show fromPath (Path.Homotopic.Quotient.mk l) ∈ _
  rw [Path.Homotopic.Quotient.eq.2 hlq]
  let μ : Path (1 : ℂˣ) 1 :=
    { toFun := fun t => Units.mk0 (Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I))
        (Complex.exp_ne_zero _)
      continuous_toFun := Units.isEmbedding_val₀.continuous_iff.2
        (show Continuous fun t : I => Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I) by fun_prop)
      source' := Units.ext (by simp)
      target' := Units.ext (by simp [Complex.exp_two_pi_mul_I]) }
  refine FundamentalGroup.mem_zpowers_of_lift f μ ?_ ν hν q q' fun t => rfl
  refine FundamentalGroup.forall_mem_zpowers_of_homotopyEquiv_circle
    Manifold.PuncturedTangentBundle.unitsDirectionHomotopyEquiv μ
    ⟨fun t => 2 * Real.pi * t, by fun_prop⟩ (fun t => Circle.ext ?_) (by simp)
  show (Circle.exp (2 * Real.pi * t) : ℂ) = ((μ t : ℂˣ) : ℂ) / ((‖((μ t : ℂˣ) : ℂ)‖ : ℝ) : ℂ)
  have h : ((μ t : ℂˣ) : ℂ) = Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) := by
    show Complex.exp _ = _
    push_cast
    rfl
  rw [h, Circle.coe_exp, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one]

/-- **Loops beside the first plane** are powers of its meridian. -/
theorem mem_zpowers_fstLoop (a : FundamentalGroup fstSide ⟨_, corner_mem_sides.1⟩) :
    a ∈ Subgroup.zpowers (fromPath (Path.Homotopic.Quotient.mk fstLoop)) := by
  set r : ℂ → ℝ := fun ζ => 1 / (2 * max 1 ζ.re) with hr
  have hr0 : ∀ ζ, 0 < r ζ := fun ζ => div_pos one_pos (by positivity)
  let f : C(ℂˣ, fstSide) := ⟨fun ζ => ⟨((r ζ : ℂ) * ζ, ⟨1, 5⟩),
      mul_ne_zero (Complex.ofReal_ne_zero.2 (hr0 _).ne') ζ.ne_zero, by
        show ((r ζ : ℂ) * (ζ : ℂ)).re < 1
        rw [Complex.re_ofReal_mul, hr]
        rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
        linarith [le_max_right (1 : ℝ) (ζ : ℂ).re, le_max_left (1 : ℝ) (ζ : ℂ).re]⟩,
    ((Continuous.mul (Complex.continuous_ofReal.comp (continuous_const.div
      (continuous_const.mul
        (continuous_const.max (Complex.continuous_re.comp Units.continuous_val)))
        fun ζ => (by positivity : (0 : ℝ) < 2 * max 1 ((ζ : ℂˣ) : ℂ).re).ne'))
      Units.continuous_val).prodMk continuous_const).subtype_mk _⟩
  let g : C(fstSide, ℂˣ) := ⟨fun q => Units.mk0 (2 * (q : ℂ × ℂ).1) (mul_ne_zero two_ne_zero q.2.1),
    Units.isEmbedding_val₀.continuous_iff.2
      (continuous_const.mul (continuous_fst.comp continuous_subtype_val))⟩
  refine mem_zpowers_of_segments f g (Units.ext ?_) (Subtype.ext ?_) (fun q => ?_) fstLoop
    (fun t => Subtype.ext ?_) a
  · simp [g, pt, Complex.ext_iff]
  · simp [f, r, pt, Complex.ext_iff]
  · rintro _ ⟨s, t, hs, ht, hst, rfl⟩
    have hf := (f (g q)).2
    have e : (f (g q) : ℂ × ℂ).1 = ((2 * r (2 * (q : ℂ × ℂ).1) : ℝ) : ℂ) * (q : ℂ × ℂ).1 := by
      show ((r (2 * (q : ℂ × ℂ).1) : ℝ) : ℂ) * (2 * (q : ℂ × ℂ).1) = _
      push_cast
      ring
    refine ⟨?_, ?_⟩
    · show s • (q : ℂ × ℂ).1 + t • (f (g q) : ℂ × ℂ).1 ≠ 0
      rw [e, ← Complex.real_smul, smul_smul, ← add_smul]
      refine smul_ne_zero ?_ q.2.1
      rcases hs.eq_or_lt with rfl | hs
      · rw [zero_add] at hst ⊢
        rw [hst, one_mul]
        exact (mul_pos two_pos (hr0 _)).ne'
      · exact (add_pos_of_pos_of_nonneg hs (mul_nonneg ht (mul_pos two_pos (hr0 _)).le)).ne'
    · show (s • (q : ℂ × ℂ).1 + t • (f (g q) : ℂ × ℂ).1).re < 1
      have h := convex_Iio (1 : ℝ) q.2.2 hf.2 hs ht hst
      simpa [Complex.add_re] using h
  · show ((r _ : ℂ) * Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I), (⟨1, 5⟩ : ℂ)) =
      ((1 / 2 : ℂ) * Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I), (⟨1, 5⟩ : ℂ))
    have h : (Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I)).re ≤ 1 := by
      refine (Complex.re_le_norm _).trans_eq ?_
      rw [show (2 * Real.pi * (t : ℝ) * Complex.I : ℂ) =
        ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; rfl]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hr]
    simp [max_eq_left h]

/-- The direction of the corner seen from the second plane, in `(x - 1, z)`. -/
private def dir : ℂ := ⟨-1 / 2, 1⟩

private theorem dir_ne_zero : dir ≠ 0 := fun h => by simpa [dir] using congrArg Complex.im h

/-- The point beside the second plane with direction `c` of `(x - 1, z)`, at most `1/2` from
`x = 1`, with `y = 0` and `w = 5`. -/
private def sndPoint (c : ℂ) : ℂ × ℂ :=
  pt (1 + c.re / max 1 (2 * |c.re|)) 0 (c.im / max 1 (2 * |c.re|)) 5

private theorem continuous_sndPoint : Continuous sndPoint := by
  have hd : ∀ c : ℂ, max 1 (2 * |c.re|) ≠ 0 := fun c => (lt_max_of_lt_left one_pos).ne'
  have h : Continuous fun c : ℂ => max 1 (2 * |c.re|) :=
    continuous_const.max (continuous_const.mul (continuous_abs.comp Complex.continuous_re))
  exact (continuous_mk (continuous_const.add (Complex.continuous_re.div h hd))
    continuous_const).prodMk (continuous_mk (Complex.continuous_im.div h hd) continuous_const)

private theorem sndPoint_mem {c : ℂ} (hc : c ≠ 0) : sndPoint c ∈ sndSide := by
  have hd : 0 < max 1 (2 * |c.re|) := lt_max_of_lt_left one_pos
  refine ⟨?_, fun h => hc (Complex.ext ?_ ?_)⟩
  · show 0 < 1 + c.re / max 1 (2 * |c.re|)
    rw [← sub_neg_eq_add, sub_pos, ← neg_div, div_lt_one hd]
    linarith [neg_le_abs c.re, le_max_left (1 : ℝ) (2 * |c.re|), le_max_right (1 : ℝ) (2 * |c.re|),
      abs_nonneg c.re]
  · simpa [sndPoint, pt, hd.ne'] using h.2
  · simpa [sndPoint, pt, hd.ne'] using h.1

/-- Segments beside the second plane along which a positive functional of `(x - 1, z)` stays
positive. -/
private theorem segment_subset_sndSide {p q : ℂ × ℂ} (hp : 0 < p.1.re) (hq : 0 < q.1.re)
    (A B : ℝ) (hp' : 0 < A * (p.1.re - 1) + B * p.2.re) (hq' : 0 < A * (q.1.re - 1) + B * q.2.re) :
    segment ℝ p q ⊆ sndSide := by
  rintro _ ⟨s, t, hs, ht, hst, rfl⟩
  refine ⟨?_, fun h => ?_⟩
  · simpa using convex_Ioi (0 : ℝ) hp hq hs ht hst
  · have h1 := convex_Ioi (0 : ℝ) hp' hq' hs ht hst
    simp only [mem_Ioi, smul_eq_mul] at h1
    obtain ⟨hz, hx⟩ := h
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Complex.add_re,
      Complex.smul_re, smul_eq_mul] at hz hx
    have h0 : s * (A * (p.1.re - 1) + B * p.2.re) + t * (A * (q.1.re - 1) + B * q.2.re) = 0 := by
      linear_combination A * hx + B * hz - A * hst
    linarith

/-- The model of the meridian of the second plane, a turned circle. -/
private def sndCircle : Path (⟨_, corner_mem_sides.2⟩ : sndSide) ⟨_, corner_mem_sides.2⟩ where
  toFun t := ⟨sndPoint (Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I) * dir),
    sndPoint_mem (mul_ne_zero (Complex.exp_ne_zero _) dir_ne_zero)⟩
  continuous_toFun := (continuous_sndPoint.comp (by fun_prop)).subtype_mk _
  source' := Subtype.ext (by norm_num [sndPoint, pt, dir, Complex.ext_iff, abs_of_neg])
  target' := Subtype.ext (by
    norm_num [sndPoint, pt, dir, Complex.ext_iff, abs_of_neg, Complex.exp_two_pi_mul_I])

/-- The square is the circle run backwards: on each of its sides both lie in one half plane. -/
private theorem sndLoop_homotopic : sndLoop.Homotopic sndCircle.symm := by
  refine Path.homotopic_of_segment_subset sndLoop sndCircle.symm fun t => ?_
  obtain ⟨t, ht0, ht1⟩ := t
  set θ := 2 * Real.pi * t with hθ
  have hc : Complex.exp (2 * Real.pi * ((1 - t : ℝ) : ℂ) * Complex.I) * dir =
      ⟨Real.cos θ * (-1 / 2) + Real.sin θ, Real.cos θ + Real.sin θ / 2⟩ := by
    rw [show (2 * Real.pi * ((1 - t : ℝ) : ℂ) * Complex.I : ℂ) =
      ((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I by rw [hθ]; push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
    apply Complex.ext <;> simp [dir, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    all_goals ring
  have hsc := Real.sin_sq_add_cos_sq θ
  set c : ℂ := ⟨Real.cos θ * (-1 / 2) + Real.sin θ, Real.cos θ + Real.sin θ / 2⟩ with hcdef
  set d := max 1 (2 * |c.re|) with hd
  have hd0 : 0 < d := lt_max_of_lt_left one_pos
  have hp : (sndLoop ⟨t, ht0, ht1⟩ : ℂ × ℂ) = square 5 5 (edgeU t) (edgeV t) := rfl
  have hq : (sndCircle.symm ⟨t, ht0, ht1⟩ : ℂ × ℂ) = sndPoint c := by
    show sndPoint _ = _
    rw [coe_symm_eq, hc]
  rw [hp, hq]
  have key : ∀ A B : ℝ, 0 < A * (1 / 2 + edgeU t * (5 - 1 / 2) - 1) + B * (1 - 2 * edgeV t) →
      0 < A * c.re + B * c.im →
      segment ℝ (square 5 5 (edgeU t) (edgeV t)) (sndPoint c) ⊆ sndSide := fun A B h1 h2 => by
    refine segment_subset_sndSide (sndLoop ⟨t, ht0, ht1⟩).2.1
      (sndPoint_mem (c := c) fun h => by simp [h] at h2).1 A B h1 ?_
    show 0 < A * (1 + c.re / d - 1) + B * (c.im / d)
    rw [show A * (1 + c.re / d - 1) + B * (c.im / d) = (A * c.re + B * c.im) / d by ring]
    exact div_pos h2 hd0
  have hπ := Real.pi_pos
  rcases le_total (4 * t) 2 with h2 | h2
  · have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (by rw [hθ]; positivity)
      (by rw [hθ]; nlinarith)
    rcases le_total (4 * t) 1 with h1 | h1
    · have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
        ⟨by rw [hθ]; nlinarith, by rw [hθ]; nlinarith⟩
      refine key 0 1 ?_ ?_
      · rw [show edgeV t = 0 from max_eq_left ((min_le_right _ _).trans
          ((min_le_left _ _).trans (by linarith)))]
        norm_num
      · show 0 < 0 * _ + 1 * (Real.cos θ + Real.sin θ / 2)
        nlinarith
    · have hcos : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
        (by rw [hθ]; nlinarith) (by rw [hθ]; nlinarith)
      refine key 1 0 ?_ ?_
      · rw [show edgeU t = 1 by
          rw [edgeU, min_eq_left (le_min h1 (by linarith)), max_eq_right zero_le_one]]
        norm_num
      · show 0 < 1 * (Real.cos θ * (-1 / 2) + Real.sin θ) + 0 * _
        nlinarith
  · have hsin : Real.sin θ ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - Real.pi) (by rw [hθ]; nlinarith)
        (by rw [hθ]; nlinarith)
      rw [Real.sin_sub_pi] at this
      linarith
    rcases le_total (4 * t) 3 with h3 | h3
    · have hcos : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
        (by rw [hθ]; nlinarith) (by rw [hθ]; nlinarith)
      refine key 0 (-1) ?_ ?_
      · rw [show edgeV t = 1 by
          rw [edgeV, min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]]
        norm_num
      · show 0 < 0 * _ + -1 * (Real.cos θ + Real.sin θ / 2)
        nlinarith
    · have hcos : 0 ≤ Real.cos θ := by
        rw [← Real.cos_two_pi_sub]
        exact Real.cos_nonneg_of_mem_Icc ⟨by rw [hθ]; nlinarith, by rw [hθ]; nlinarith⟩
      refine key (-1) 0 ?_ ?_
      · rw [show edgeU t = 0 from max_eq_left ((min_le_right _ _).trans
          ((min_le_right _ _).trans (by linarith)))]
        norm_num
      · show 0 < -1 * (Real.cos θ * (-1 / 2) + Real.sin θ) + 0 * _
        nlinarith

/-- **Loops beside the second plane** are powers of its meridian. -/
theorem mem_zpowers_sndLoop (a : FundamentalGroup sndSide ⟨_, corner_mem_sides.2⟩) :
    a ∈ Subgroup.zpowers (fromPath (Path.Homotopic.Quotient.mk sndLoop)) := by
  let f : C(ℂˣ, sndSide) :=
    ⟨fun ζ => ⟨sndPoint ((ζ : ℂ) * dir), sndPoint_mem (mul_ne_zero ζ.ne_zero dir_ne_zero)⟩,
      (continuous_sndPoint.comp (Units.continuous_val.mul continuous_const)).subtype_mk _⟩
  have hne : ∀ q : sndSide, (⟨(q : ℂ × ℂ).1.re - 1, (q : ℂ × ℂ).2.re⟩ : ℂ) ≠ 0 := fun q h =>
    q.2.2 ⟨congrArg Complex.im h, sub_eq_zero.1 (congrArg Complex.re h)⟩
  let g : C(sndSide, ℂˣ) :=
    ⟨fun q => Units.mk0 (⟨(q : ℂ × ℂ).1.re - 1, (q : ℂ × ℂ).2.re⟩ / dir)
        (div_ne_zero (hne q) dir_ne_zero),
      Units.isEmbedding_val₀.continuous_iff.2 ((continuous_mk
        ((Complex.continuous_re.comp (continuous_fst.comp continuous_subtype_val)).sub
          continuous_const)
        (Complex.continuous_re.comp (continuous_snd.comp continuous_subtype_val))).div_const _)⟩
  have h := mem_zpowers_of_segments f g (Units.ext (by
      show (⟨(1 / 2 : ℝ) - 1, 1⟩ : ℂ) / dir = 1
      rw [show (⟨(1 / 2 : ℝ) - 1, 1⟩ : ℂ) = dir by norm_num [dir], div_self dir_ne_zero]))
    (Subtype.ext (by norm_num [f, sndPoint, pt, dir, abs_of_neg, Complex.ext_iff])) (fun q => ?_)
    sndCircle (fun t => rfl) a
  · rw [Path.Homotopic.Quotient.eq.2 sndLoop_homotopic, Path.Homotopic.Quotient.mk_symm,
      show fromPath (Path.Homotopic.Quotient.mk sndCircle).symm =
        (fromPath (Path.Homotopic.Quotient.mk sndCircle))⁻¹ from rfl, Subgroup.zpowers_inv]
    exact h
  · set c : ℂ := ⟨(q : ℂ × ℂ).1.re - 1, (q : ℂ × ℂ).2.re⟩ with hcdef
    have hfq : (f (g q) : ℂ × ℂ) = sndPoint c := by
      show sndPoint (c / dir * dir) = _
      rw [div_mul_cancel₀ c dir_ne_zero]
    rw [hfq]
    have hd : 0 < max 1 (2 * |c.re|) := lt_max_of_lt_left one_pos
    refine segment_subset_sndSide q.2.1 (sndPoint_mem (hne q)).1 c.re c.im ?_ ?_
    · show 0 < c.re * c.re + c.im * c.im
      rw [← Complex.normSq_apply]
      exact Complex.normSq_pos.2 (hne q)
    · show 0 < c.re * (1 + c.re / max 1 (2 * |c.re|) - 1) + c.im * (c.im / max 1 (2 * |c.re|))
      rw [show c.re * (1 + c.re / max 1 (2 * |c.re|) - 1) + c.im * (c.im / max 1 (2 * |c.re|)) =
        Complex.normSq c / max 1 (2 * |c.re|) by rw [Complex.normSq_apply]; ring]
      exact div_pos (Complex.normSq_pos.2 (hne q)) hd

end SimplyConnectedFour.Finger
