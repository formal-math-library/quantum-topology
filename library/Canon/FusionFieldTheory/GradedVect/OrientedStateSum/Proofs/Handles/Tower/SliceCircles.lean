/-
The standard surface retracted over the slab of a hole to two circles.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.MeridianSlices
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Profile
import Canon.Lemmas.Surface.StandardFan

/-!
# The circles over a slab

Over an abscissa nearer to the centre of a hole than its radius the standard surface is two
circles, a meridian and its mirror image in `y`.  An abscissa near the centre is pushed to a
chosen one, less and less towards the ends of the hole, and the vertical segments between the two
arcs are carried affinely.  This deforms the identity of the surface into a map which takes each
meridian of the slab, point by point, to the chosen one and commutes with the mirror, so every
colour of the surface is homotopic to one with the same two loops on all slices of the slab.

## Main definitions and results

* `FusionFieldTheory.Handles.carrierConj`: the mirror in `y`.
* `FusionFieldTheory.Handles.slidePoint`: the push of the holed disc.
* `FusionFieldTheory.Handles.exists_slabRetraction`: **the retraction of a slab.**
-/

open Function Manifold3 Surface.StandardModel
open scoped unitInterval ComplexConjugate

noncomputable section

namespace FusionFieldTheory.Handles

variable {g : ℕ}

/-- The mirror of the holed disc in the axis stays in it. -/
theorem conj_mem_planarDomain {w : ℂ} (hw : w ∈ planarDomain g) : conj w ∈ planarDomain g := by
  change 0 ≤ profile g (conj w).re (conj w).im
  rw [Complex.conj_re, Complex.conj_im, Tower.profile_neg]
  exact hw

/-- The mirror of the standard surface in `y`. -/
def carrierConj (g : ℕ) : C(carrier g, carrier g) :=
  ⟨fun q => ⟨!₂[(q : EuclideanSpace ℝ (Fin 3)) 0, -(q : EuclideanSpace ℝ (Fin 3)) 1,
      (q : EuclideanSpace ℝ (Fin 3)) 2], by
    obtain ⟨q, hq⟩ := q
    simpa [carrier, Tower.profile_neg] using hq⟩, by fun_prop⟩

/-- The mirror keeps the upper sheet. -/
theorem carrierConj_carrierUp (w : planarDomain g) :
    carrierConj g (carrierUp g w) = carrierUp g ⟨conj (w : ℂ), conj_mem_planarDomain w.2⟩ := by
  refine Subtype.ext ?_
  ext j
  fin_cases j <;> simp [carrierConj, carrierUp, sheet, Tower.profile_neg]

/-- The mirror keeps the lower sheet. -/
theorem carrierConj_carrierDown (w : planarDomain g) :
    carrierConj g (carrierDown g w) = carrierDown g ⟨conj (w : ℂ), conj_mem_planarDomain w.2⟩ := by
  refine Subtype.ext ?_
  ext j
  fin_cases j <;> simp [carrierConj, carrierDown, sheet, Tower.profile_neg]

/-- The height on the segment over `x₁` in the proportion of the height `t` on that over `x₀`,
each segment being between the two arcs. -/
def carryHeight (g : ℕ) (x₀ x₁ t : ℝ) : ℝ :=
  innerArc g x₁ + (t - innerArc g x₀) / (outerArc x₀ - innerArc g x₀) *
    (outerArc x₁ - innerArc g x₁)

/-- A segment is carried to itself by the identity. -/
theorem carryHeight_self {x : ℝ} (hx : x ^ 2 < 1) (t : ℝ) : carryHeight g x x t = t := by
  rw [carryHeight, div_mul_cancel₀ _ (sub_pos.2 (innerArc_lt_outerArc hx)).ne']
  ring

/-- An affine combination of the two arcs is carried to the same one. -/
theorem carryHeight_combination {x₀ : ℝ} (hx : x₀ ^ 2 < 1) (x₁ τ : ℝ) :
    carryHeight g x₀ x₁ ((1 - τ) * outerArc x₀ + τ * innerArc g x₀) =
      (1 - τ) * outerArc x₁ + τ * innerArc g x₁ := by
  rw [carryHeight, show (1 - τ) * outerArc x₀ + τ * innerArc g x₀ - innerArc g x₀ =
    (1 - τ) * (outerArc x₀ - innerArc g x₀) by ring,
    mul_div_cancel_right₀ _ (sub_pos.2 (innerArc_lt_outerArc hx)).ne']
  ring

/-- An abscissa within `b` of the centre of a hole. -/
def slabClamp (i : Fin g) (b x : ℝ) : ℝ :=
  centre g i + max (-b) (min b (x - centre g i))

/-- An abscissa pushed for the time `u` towards `centre + s`: fully within `a` of the centre, not
at all from the distance `b` on. -/
def slideAbscissa (i : Fin g) (a b s u x : ℝ) : ℝ :=
  x + u * max 0 (min 1 ((b - |x - centre g i|) / (b - a))) * (centre g i + s - x)

/-- The push of the holed disc over the slab of a hole. -/
def slidePoint (i : Fin g) (a b s u : ℝ) (w : ℂ) : ℂ :=
  ⟨slideAbscissa i a b s u w.re,
    w.im + max (-1) (min 1 (w.im / √(radius g ^ 2 - b ^ 2))) *
      (carryHeight g (slabClamp i b w.re) (slideAbscissa i a b s u (slabClamp i b w.re)) |w.im| -
        |w.im|)⟩

variable {i : Fin g} {a b s u x : ℝ}

/-- An abscissa of the slab is over the hole. -/
theorem near_of_abs_le (hb : b ≤ radius g) (hx : |x - centre g i| ≤ b) :
    (x - centre g i) ^ 2 ≤ radius g ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hx.trans hb) 2

/-- A clamped abscissa is within the distance. -/
theorem abs_slabClamp_sub_le (hb : 0 ≤ b) (i : Fin g) (x : ℝ) :
    |slabClamp i b x - centre g i| ≤ b := by
  rw [slabClamp, add_sub_cancel_left, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- An abscissa within the distance is not clamped. -/
theorem slabClamp_of_le (hx : |x - centre g i| ≤ b) : slabClamp i b x = x := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hx
  rw [slabClamp, min_eq_right h₂, max_eq_right h₁]
  ring

/-- From the distance `b` on the push is still. -/
theorem slideAbscissa_of_le (hab : a < b) (hx : b ≤ |x - centre g i|) (s u : ℝ) :
    slideAbscissa i a b s u x = x := by
  have h : (b - |x - centre g i|) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [slideAbscissa, max_eq_left ((min_le_right _ _).trans h), mul_zero, zero_mul, add_zero]

/-- The push stays within the distance `b`. -/
theorem abs_slideAbscissa_sub_le (hs : |s| ≤ b) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hx : |x - centre g i| ≤ b) : |slideAbscissa i a b s u x - centre g i| ≤ b := by
  set β := max 0 (min 1 ((b - |x - centre g i|) / (b - a)))
  have hβ : 0 ≤ β ∧ β ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have h := abs_combination_le hx hs
    ⟨u * β, mul_nonneg hu.1 hβ.1, mul_le_one₀ hu.2 hβ.1 hβ.2⟩
  refine le_of_eq_of_le (congrArg abs ?_) h
  change x + u * β * _ - _ = (1 - u * β) * _ + u * β * s
  ring

/-- The push commutes with the mirror. -/
theorem slidePoint_conj (i : Fin g) (a b s u : ℝ) (w : ℂ) :
    slidePoint i a b s u (conj w) = conj (slidePoint i a b s u w) := by
  have h : ∀ z : ℝ, max (-1) (min 1 (-z)) = -max (-1) (min 1 z) := fun z => by
    simp only [max_def, min_def]
    split_ifs <;> linarith
  refine Complex.ext ?_ ?_ <;> simp only [slidePoint, Complex.conj_re, Complex.conj_im, abs_neg,
    neg_div, h]
  ring

/-- The push over the slab, above the axis. -/
theorem slidePoint_of_nonneg (hb : b < radius g) {w : ℂ} (hw : w ∈ planarDomain g)
    (hx : |w.re - centre g i| ≤ b) (hy : 0 ≤ w.im) :
    slidePoint i a b s u w = ⟨slideAbscissa i a b s u w.re,
      carryHeight g w.re (slideAbscissa i a b s u w.re) w.im⟩ := by
  have hb₀ : 0 ≤ b := (abs_nonneg _).trans hx
  have hin := ((profile_nonneg_iff_between hy).1 hw).2.1
  rw [innerArc_of_near i (near_of_abs_le hb.le hx)] at hin
  have hδ : 0 < √(radius g ^ 2 - b ^ 2) :=
    Real.sqrt_pos.2 (sub_pos.2 (pow_lt_pow_left₀ hb hb₀ two_ne_zero))
  have hle : √(radius g ^ 2 - b ^ 2) ≤ w.im := (Real.sqrt_le_sqrt (sub_le_sub_left
    (by rw [← sq_abs (w.re - _)]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2) _)).trans hin
  have h1 : max (-1) (min 1 (w.im / √(radius g ^ 2 - b ^ 2))) = 1 := by
    rw [min_eq_left ((one_le_div hδ).2 hle), max_eq_right (by norm_num)]
  rw [slidePoint, slabClamp_of_le hx, h1, abs_of_nonneg hy]
  exact Complex.ext rfl (by simp)

/-- From the distance `b` on the push is the identity. -/
theorem slidePoint_of_le (hab : a < b) (hb₀ : 0 ≤ b) (hb : b < radius g) {w : ℂ}
    (hx : b ≤ |w.re - centre g i|) : slidePoint i a b s u w = w := by
  have hc : b ≤ |slabClamp i b w.re - centre g i| := by
    rw [slabClamp, add_sub_cancel_left]
    rcases le_abs.1 hx with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]
      exact le_abs_self b
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_neg]
      exact le_abs_self b
  have h1 := sq_lt_one_of_near i (near_of_abs_le hb.le (abs_slabClamp_sub_le hb₀ i w.re))
  rw [slidePoint, slideAbscissa_of_le hab hx, slideAbscissa_of_le hab hc, carryHeight_self h1]
  exact Complex.ext rfl (by simp)

/-- **The push keeps the holed disc and its boundary.** -/
theorem slidePoint_spec (hab : a < b) (hb₀ : 0 ≤ b) (hb : b < radius g) (hs : |s| ≤ b)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) {w : ℂ} (hw : w ∈ planarDomain g) :
    slidePoint i a b s u w ∈ planarDomain g ∧
      (profile g w.re w.im = 0 →
        profile g (slidePoint i a b s u w).re (slidePoint i a b s u w).im = 0) := by
  wlog hy : 0 ≤ w.im generalizing w
  · have h := this (conj_mem_planarDomain hw) (by simpa using (not_le.1 hy).le)
    simpa [planarDomain, slidePoint_conj, Tower.profile_neg] using h
  rcases le_total b |w.re - centre g i| with hx | hx
  · rw [slidePoint_of_le hab hb₀ hb hx]
    exact ⟨hw, id⟩
  obtain ⟨hw₁, hlo, hhi⟩ := (profile_nonneg_iff_between hy).1 hw
  have hd := innerArc_lt_outerArc (g := g) (sq_lt_one_of_near i (near_of_abs_le hb.le hx))
  rw [slidePoint_of_nonneg hb hw hx hy]
  set x₁ := slideAbscissa i a b s u w.re
  have hn := near_of_abs_le hb.le (abs_slideAbscissa_sub_le (a := a) hs hu hx)
  have hx₁ := sq_lt_one_of_near i hn
  have hd₁ : 0 ≤ outerArc x₁ - innerArc g x₁ := sub_nonneg.2 (innerArc_le_outerArc hx₁.le)
  set τ := (w.im - innerArc g w.re) / (outerArc w.re - innerArc g w.re) with hτ
  have hτ₀ : 0 ≤ τ := div_nonneg (by linarith) (by linarith)
  have hτ₁ : τ ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hlo₁ : innerArc g x₁ ≤ carryHeight g w.re x₁ w.im :=
    le_add_of_nonneg_right (mul_nonneg hτ₀ hd₁)
  have hh₀ : 0 ≤ carryHeight g w.re x₁ w.im := (innerArc_nonneg g _).trans hlo₁
  refine ⟨(profile_nonneg_iff_between hh₀).2 ⟨hx₁.le, hlo₁, ?_⟩, fun h => ?_⟩
  · have := mul_le_of_le_one_left hd₁ hτ₁
    simp only [carryHeight, ← hτ]
    linarith
  rw [profile_eq_zero_iff_between hh₀ hx₁.le]
  rcases (profile_eq_zero_iff_between hy hw₁).1 h with e | ⟨e, -⟩
  · refine Or.inl ?_
    have := carryHeight_combination (g := g) (x₀ := w.re)
      (sq_lt_one_of_near i (near_of_abs_le hb.le hx)) x₁ 0
    simpa [e] using this
  · exact Or.inr ⟨by simp [carryHeight, e, x₁], i, hn⟩

/-- The push is continuous in time and point. -/
theorem continuous_slidePoint (hb₀ : 0 ≤ b) (hb : b < radius g) :
    Continuous fun z : ℝ × ℂ => slidePoint i a b s z.1 z.2 := by
  have hre : Continuous fun z : ℝ × ℂ => z.2.re := Complex.continuous_re.comp continuous_snd
  have him : Continuous fun z : ℝ × ℂ => z.2.im := Complex.continuous_im.comp continuous_snd
  have hA : ∀ {f : ℝ × ℂ → ℝ}, Continuous f →
      Continuous fun z => slideAbscissa i a b s z.1 (f z) := fun {f} hf => by
    unfold slideAbscissa
    fun_prop
  have hc : Continuous fun z : ℝ × ℂ => slabClamp i b z.2.re := by
    unfold slabClamp
    fun_prop
  have hi := continuous_innerArc g
  have ho := continuous_outerArc
  have hC : Continuous fun z : ℝ × ℂ => carryHeight g (slabClamp i b z.2.re)
      (slideAbscissa i a b s z.1 (slabClamp i b z.2.re)) |z.2.im| :=
    (hi.comp (hA hc)).add ((((him.abs).sub (hi.comp hc)).div ((ho.comp hc).sub (hi.comp hc))
      fun z => (sub_pos.2 (innerArc_lt_outerArc (sq_lt_one_of_near i
        (near_of_abs_le hb.le (abs_slabClamp_sub_le hb₀ i _))))).ne').mul
      ((ho.comp (hA hc)).sub (hi.comp (hA hc))))
  exact Complex.equivRealProdCLM.symm.continuous.comp ((hA hre).prodMk
    (him.add (((continuous_const.max (continuous_const.min (him.div_const _)))).mul
      (hC.sub him.abs))))

/-- A point of the segment above a hole is the affine combination of the arcs. -/
theorem topSegment_im (hs : |s| ≤ radius g) (t : I) :
    (topSegment i hs t : ℂ).im =
      (1 - (t : ℝ)) * outerArc (centre g i + s) + (t : ℝ) * innerArc g (centre g i + s) := by
  refine (segment_apply_re_im (outerTop i hs : ℂ) (holeTop i hs : ℂ) t).2.trans ?_
  rw [innerArc_of_near i (near_of_abs_le le_rfl (by rwa [add_sub_cancel_left]))]
  simp [outerTop, holeTop, arcPoint, arcHeight, outerArc]

/-- **The retraction of a slab.** A map homotopic to the identity takes each meridian within `a` of
the centre, point by point, to the one over `s`, and commutes with the mirror. -/
theorem exists_slabRetraction (i : Fin g) (ha : a < radius g) (hs : |s| ≤ a) :
    ∃ M : C(carrier g, carrier g), (ContinuousMap.id _).Homotopic M ∧
      (∀ q, M (carrierConj g q) = carrierConj g (M q)) ∧
      ∀ (s' : ℝ) (hs' : |s'| ≤ radius g), |s'| ≤ a → ∀ t,
        M (meridian i hs' t) = meridian i (hs.trans ha.le) t := by
  obtain ⟨b, hab, hb⟩ := exists_between ha
  have hb₀ : 0 ≤ b := ((abs_nonneg s).trans hs).trans hab.le
  have hsb : |s| ≤ b := hs.trans hab.le
  let P : C(I × planarDomain g, planarDomain g) :=
    ⟨fun z => ⟨slidePoint i a b s (z.1 : ℝ) z.2,
      (slidePoint_spec hab hb₀ hb hsb z.1.2 z.2.2).1⟩,
      ((continuous_slidePoint hb₀ hb).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have hP : ∀ u (w : planarDomain g), profile g (w : ℂ).re (w : ℂ).im = 0 →
      profile g (P (u, w) : ℂ).re (P (u, w) : ℂ).im = 0 := fun u w =>
    (slidePoint_spec hab hb₀ hb hsb u.2 w.2).2
  have hh : Continuous fun z : I × carrier g => ((z.2 : EuclideanSpace ℝ (Fin 3)) 2) :=
    (PiLp.continuous_apply 2 _ 2).comp (continuous_subtype_val.comp continuous_snd)
  have hs₀ : Continuous fun z : I × carrier g => P (z.1, carrierShadow g z.2) :=
    P.continuous.comp (continuous_fst.prodMk ((carrierShadow g).continuous.comp continuous_snd))
  let H : C(I × carrier g, carrier g) :=
    ⟨fun z => if 0 ≤ (z.2 : EuclideanSpace ℝ (Fin 3)) 2 then
        carrierUp g (P (z.1, carrierShadow g z.2))
      else carrierDown g (P (z.1, carrierShadow g z.2)),
      continuous_if_le continuous_const hh ((carrierUp g).continuous.comp hs₀).continuousOn
        ((carrierDown g).continuous.comp hs₀).continuousOn fun z hz =>
          carrierUp_eq_carrierDown_iff.2 (hP z.1 _ ((show _ = _ from z.2.2).symm.trans
            (by rw [← hz]; simp)))⟩
  have hup : ∀ u w, H (u, carrierUp g w) = carrierUp g (P (u, w)) := fun u w => by
    refine (if_pos (show 0 ≤ (1 : ℝ) * √_ from mul_nonneg zero_le_one (Real.sqrt_nonneg _))).trans ?_
    rw [carrierShadow_carrierUp]
  have hdown : ∀ u w, H (u, carrierDown g w) = carrierDown g (P (u, w)) := fun u w => by
    by_cases h : profile g (w : ℂ).re (w : ℂ).im = 0
    · rw [← carrierUp_eq_carrierDown_iff.2 h, hup]
      exact carrierUp_eq_carrierDown_iff.2 (hP u w h)
    · have hlt : (-1 : ℝ) * √(profile g (w : ℂ).re (w : ℂ).im) < 0 := by
        linarith [Real.sqrt_pos.2 (lt_of_le_of_ne w.2 (Ne.symm h))]
      refine (if_neg (show ¬ 0 ≤ (-1 : ℝ) * √(profile g (w : ℂ).re (w : ℂ).im) from
        not_le.2 hlt)).trans ?_
      rw [carrierShadow_carrierDown]
  have h0 : ∀ w, P (0, w) = w := fun w => by
    refine Subtype.ext ?_
    change slidePoint i a b s 0 (w : ℂ) = w
    have hz : ∀ x, slideAbscissa i a b s 0 x = x := fun x => by simp [slideAbscissa]
    rw [slidePoint, hz, hz, carryHeight_self (sq_lt_one_of_near i
      (near_of_abs_le hb.le (abs_slabClamp_sub_le hb₀ i _)))]
    exact Complex.ext rfl (by simp)
  refine ⟨⟨fun q => H (1, q), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    ⟨{ toContinuousMap := H, map_zero_left := fun q => ?_, map_one_left := fun q => rfl }⟩,
    fun q => ?_, fun s' hs' hs'a t => ?_⟩
  · change H (0, q) = q
    rcases carrierUp_or_carrierDown q with h | h <;> rw [← h]
    · rw [hup, h0]
    · rw [hdown, h0]
  · change H (1, carrierConj g q) = carrierConj g (H (1, q))
    rcases carrierUp_or_carrierDown q with h | h <;> rw [← h]
    · rw [carrierConj_carrierUp, hup, hup, carrierConj_carrierUp]
      exact congrArg _ (Subtype.ext (slidePoint_conj i a b s _ _))
    · rw [carrierConj_carrierDown, hdown, hdown, carrierConj_carrierDown]
      exact congrArg _ (Subtype.ext (slidePoint_conj i a b s _ _))
  · have hseg : ∀ v : I, P (1, topSegment i hs' v) = topSegment i (hs.trans ha.le) v := fun v => by
      obtain ⟨hre, him⟩ := topSegment_apply i hs' v
      obtain ⟨hre₁, -⟩ := topSegment_apply i (hs.trans ha.le) v
      have hlt : |s'| < radius g := hs'a.trans_lt ha
      refine Subtype.ext ?_
      change slidePoint i a b s ((1 : I) : ℝ) (topSegment i hs' v : ℂ) = _
      have hx : |(topSegment i hs' v : ℂ).re - centre g i| ≤ a := by
        rwa [hre, add_sub_cancel_left]
      rw [slidePoint_of_nonneg hb (topSegment i hs' v).2 (hx.trans hab.le) (him hlt).le]
      have hA : slideAbscissa i a b s ((1 : I) : ℝ) (topSegment i hs' v : ℂ).re =
          centre g i + s := by
        rw [slideAbscissa, min_eq_left ((one_le_div (by linarith)).2 (by linarith)),
          max_eq_right zero_le_one, Set.Icc.coe_one]
        ring
      rw [hA]
      refine Complex.ext hre₁.symm ?_
      change carryHeight g _ _ _ = _
      rw [topSegment_im, topSegment_im, hre]
      exact carryHeight_combination (sq_lt_one_of_near i
        (near_of_abs_le le_rfl (by rwa [add_sub_cancel_left]))) _ _
    change H (1, meridian i hs' t) = _
    rw [meridian, meridian, Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact (hup 1 _).trans (congrArg _ (hseg _))
    · exact (hdown 1 _).trans (congrArg _ (hseg _))

end FusionFieldTheory.Handles
