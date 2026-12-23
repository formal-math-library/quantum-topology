/-
A descending diagram with thin circles is deformed into a link in symmetric position.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.Fold.Band
import Canon.Lemmas.BranchedCover.ThreeFold.Fold.Choice
import Canon.Lemmas.BranchedCover.ThreeFold.Lifted
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# From a descending diagram to symmetric position

The heights of the components are moved to well separated levels, the circles following.  Then
the components are folded about a centre to the right and the circles slide to a centre to the
left.  An affine map carries the result into the fundamental domain.

## Main definitions

* `BranchedCover.DescendingDiagram.FoldChoice.levelling`,
  `BranchedCover.DescendingDiagram.FoldChoice.folding`: the two families.

## Main results

* `BranchedCover.DescendingDiagram.eventually_exists_fold`.
-/

open Set Function Filter
open scoped ContDiff ComplexConjugate Topology

noncomputable section

namespace BranchedCover

/-- The image of a link under a coordinatewise affine bijection is a link. -/
theorem IsLinkCurves.comp_affine {ι : Type*} {c : ι → ℝ → ℂ × ℝ} (hc : IsLinkCurves c) {a : ℂ}
    {b : ℂ} {r : ℝ} (ha : a ≠ 0) (hr : r ≠ 0) :
    IsLinkCurves fun i t => ((a * (c i t).1 + b, r * (c i t).2) : ℂ × ℝ) where
  contDiff i := (contDiff_const.mul (contDiff_fst.comp (hc.contDiff i))).add contDiff_const
    |>.prodMk (contDiff_const.mul (contDiff_snd.comp (hc.contDiff i)))
  periodic i t := by simp only [hc.periodic i t]
  deriv_ne_zero i t h := by
    have hd := ((hc.contDiff i).differentiable (by simp) t).hasDerivAt
    have h1 : HasDerivAt (fun t => (c i t).1) (deriv (c i) t).1 t :=
      (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    have h2 : HasDerivAt (fun t => (c i t).2) (deriv (c i) t).2 t :=
      (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    rw [(((h1.const_mul a).add_const b).prodMk (h2.const_mul r)).deriv] at h
    simp only [Prod.mk_eq_zero, mul_eq_zero, ha, hr, false_or] at h
    exact hc.deriv_ne_zero i t (Prod.ext h.1 h.2)
  eq_imp i j s t h := by
    simp only [Prod.mk.injEq, add_left_inj, mul_eq_mul_left_iff, ha, hr, or_false] at h
    exact hc.eq_imp i j s t (Prod.ext h.1 h.2)

/-- A function of period `1` depends only on the fractional part. -/
theorem eq_fract_of_periodic {α : Type*} {f : ℝ → α} (hf : Periodic f 1) (s : ℝ) :
    f (Int.fract s) = f s := by
  rw [← hf.sub_int_mul_eq (x := s) ⌊s⌋, mul_one, Int.self_sub_floor]

namespace DescendingDiagram

namespace FoldChoice

variable {D : DescendingDiagram} (C : D.FoldChoice)

/-- The circles are thin enough for the choices. -/
structure IsThin (ε : ℝ) : Prop where
  pos : 0 < ε
  le_quarter : ε ≤ 1 / 4
  site : ∀ j k (s v : ℝ), |v| ≤ ε →
    D.shadowCurve k s = D.sitePoint j + (v : ℂ) * D.direction j →
      v = 0 ∧ (SameVisit (D.visit j).1 (k, s) ∨ SameVisit (D.visit j).2 (k, s))
  near : ∀ j, ε * ‖D.direction j‖ ≤ C.radius / 2
  short : ∀ j, ε * ‖D.direction j‖ ≤ 1 / 2
  general : ∀ i j, i ≠ j → ∀ v v' : ℝ, |v| ≤ ε → |v'| ≤ ε →
    ((D.sitePoint i + (v : ℂ) * D.direction i - C.left) *
      conj (D.sitePoint j + (v' : ℂ) * D.direction j - C.left)).im ≠ 0

/-- All small widths are thin. -/
theorem eventually_isThin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C.IsThin ε := by
  have hsmall : ∀ j, ∀ b : ℝ, 0 < b → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * ‖D.direction j‖ ≤ b :=
    fun j b hb => nhdsWithin_le_nhds
      (((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually_le_const hb)
  have hgen : ∀ i j, i ≠ j → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v v' : ℝ, |v| ≤ ε → |v'| ≤ ε →
      ((D.sitePoint i + (v : ℂ) * D.direction i - C.left) *
        conj (D.sitePoint j + (v' : ℂ) * D.direction j - C.left)).im ≠ 0 := fun i j h => by
    refine eventually_forall_abs_le (P := fun v v' : ℝ =>
      ((D.sitePoint i + (v : ℂ) * D.direction i - C.left) *
        conj (D.sitePoint j + (v' : ℂ) * D.direction j - C.left)).im ≠ 0) ?_
    refine ContinuousAt.eventually_ne (Continuous.continuousAt (by fun_prop)) ?_
    simpa using C.left_general i j h
  have hgen' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → ∀ v v' : ℝ, |v| ≤ ε → |v'| ≤ ε →
      ((D.sitePoint i + (v : ℂ) * D.direction i - C.left) *
        conj (D.sitePoint j + (v' : ℂ) * D.direction j - C.left)).im ≠ 0 := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases h : i = j
    · exact .of_forall fun _ h' => absurd h h'
    · exact (hgen i j h).mono fun _ hε _ => hε
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 / 4 by
    norm_num)), D.eventually_site, eventually_all.2 fun j => hsmall j _ (half_pos C.radius_pos),
    eventually_all.2 fun j => hsmall j (1 / 2) (by norm_num), hgen'] with ε h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- The half height of the circles after levelling. -/
def levelHalf (_ : D.FoldChoice) : ℝ :=
  3 * D.numComponents + 2

/-- The band of a site. -/
def band (j : Fin D.numSites) : BandSetting where
  profile := C.profile
  centre := C.left
  point := D.sitePoint j
  dir := D.direction j
  top := 3 * D.numComponents + 4 + 2 * (j : ℕ)
  middle := 0
  half := C.levelHalf
  contDiff_profile := C.contDiff_profile
  profile_neg := C.profile_neg
  deriv_profile_zero := C.deriv_profile_zero
  profile_eq_one := C.profile_eq_one
  profile_mem := C.profile_mem
  half_pos := by unfold levelHalf; positivity
  le_top := by
    have : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    unfold levelHalf
    linarith
  independent := C.left_independent j

/-- Heights move linearly to the levels; the circles follow. -/
def levelling (ε u : ℝ) : Fin D.numComponents ⊕ Fin D.numSites → ℝ → ℂ × ℝ :=
  Sum.elim
    (fun k t => ((C.setting k).base t, (1 - u) * (D.curve k ((C.setting k).time t)).2 +
      u * (3 * (k : ℕ) + Real.cos (2 * Real.pi * t))))
    (fun j t => (D.sitePoint j + (slideWidth ε t : ℂ) * D.direction j,
      (1 - u) * D.middle j -
        ((1 - u) * D.halfHeight j + u * C.levelHalf) * Real.sin (2 * Real.pi * t)))

/-- The components fold and the circles slide. -/
def folding (ε u : ℝ) : Fin D.numComponents ⊕ Fin D.numSites → ℝ → ℂ × ℝ :=
  Sum.elim (fun k => levelCurve (3 * (k : ℕ)) ((C.setting k).shadow u))
    (fun j => (C.band j).slide ε u)

/-- The base curve of a component is its shadow at the parameter. -/
theorem base_eq (k : Fin D.numComponents) (t : ℝ) :
    (C.setting k).base t = D.shadowCurve k ((C.setting k).time t) := by
  rw [FoldSetting.base, C.curve_eq]

/-- The level of a component is at most the number of components. -/
theorem cast_add_one_le (k : Fin D.numComponents) :
    ((k : ℕ) : ℝ) + 1 ≤ D.numComponents := by
  exact_mod_cast k.isLt

/-- A component passes over a site only at the two heights of its visits. -/
theorem abs_sub_middle_lt {ε v : ℝ} (hε : C.IsThin ε) (hv : |v| ≤ ε) {j : Fin D.numSites}
    {k : Fin D.numComponents} {t : ℝ}
    (h : (C.setting k).base t = D.sitePoint j + (v : ℂ) * D.direction j) :
    v = 0 ∧ |(D.curve k ((C.setting k).time t)).2 - D.middle j| < D.halfHeight j := by
  rw [C.base_eq] at h
  obtain ⟨hv0, hvis⟩ := hε.site j k _ v hv h
  refine ⟨hv0, ?_⟩
  rcases hvis with hs | hs
  · rw [show D.curve k ((C.setting k).time t) = _ from D.curve_eq_of_sameVisit hs]
    exact (D.encircles j).1
  · rw [show D.curve k ((C.setting k).time t) = _ from D.curve_eq_of_sameVisit hs]
    exact (D.encircles j).2

/-- A crossing of a component is in the half that is run through in the descending order. -/
theorem fract_mem_of_crossing {k : Fin D.numComponents} {s : ℝ} {q : Fin D.numComponents × ℝ}
    (h : (C.setting k).base s = D.shadowCurve q.1 q.2)
    (hne : ¬SameVisit (k, (C.setting k).time s) q) : Int.fract s ∈ Ioo (0 : ℝ) (1 / 2) := by
  set F := C.setting k
  by_contra hr
  have key : ∀ i : ℤ, |F.time (s + i)| ≤ F.gap → False := fun i hi => by
    refine hne ?_
    have hb : D.shadowCurve k (F.time (s + i)) = D.shadowCurve q.1 q.2 := by
      rw [← C.base_eq, ← h]
      simpa using F.periodic_base.int_mul i s
    obtain ⟨h1, m, h2⟩ := C.free k _ hi q hb
    rw [F.time_add_int] at h2
    exact ⟨h1, i + m, by push_cast; linarith⟩
  have hfr := Int.fract_nonneg s
  rcases eq_or_lt_of_le hfr with h0 | h0
  · refine key (-⌊s⌋) ?_
    rw [show s + ((-⌊s⌋ : ℤ) : ℝ) = 0 by push_cast; linarith [Int.fract_add_floor s], F.time_zero,
      abs_zero]
    exact F.gap_pos.le
  · have h' : 1 / 2 ≤ Int.fract s := not_lt.1 fun h'' => hr ⟨h0, h''⟩
    refine key (-⌊s⌋ - 1) ?_
    rw [show s + ((-⌊s⌋ - 1 : ℤ) : ℝ) = -(1 - Int.fract s) by
      push_cast; linarith [Int.fract_add_floor s]]
    have := (F.time_mem (t := 1 - Int.fract s) ⟨by linarith [Int.fract_lt_one s], by linarith⟩).2
    rw [abs_le]
    exact ⟨this.1, this.2.trans F.gap_pos.le⟩

/-- The levelled heights keep the order at every crossing. -/
theorem levelling_height_ne {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {j k : Fin D.numComponents}
    {s t : ℝ} (h : (C.setting j).base s = (C.setting k).base t)
    (hst : ¬(j = k ∧ ∃ i : ℤ, t = s + i)) :
    (1 - u) * (D.curve j ((C.setting j).time s)).2 +
        u * (3 * (j : ℕ) + Real.cos (2 * Real.pi * s)) ≠
      (1 - u) * (D.curve k ((C.setting k).time t)).2 +
        u * (3 * (k : ℕ) + Real.cos (2 * Real.pi * t)) := by
  have mix : ∀ a a' b b' : ℝ, a < a' → b < b' → (1 - u) * a + u * b < (1 - u) * a' + u * b' :=
    fun a a' b b' ha hb => by
      rcases eq_or_lt_of_le hu.1 with h0 | h0
      · simp [← h0, ha]
      · linarith [mul_le_mul_of_nonneg_left ha.le (sub_nonneg.2 hu.2), mul_lt_mul_of_pos_left hb h0]
  have comps : ∀ (j k : Fin D.numComponents) (s t : ℝ), j < k →
      (C.setting j).base s = (C.setting k).base t →
      (1 - u) * (D.curve j ((C.setting j).time s)).2 +
          u * (3 * (j : ℕ) + Real.cos (2 * Real.pi * s)) <
        (1 - u) * (D.curve k ((C.setting k).time t)).2 +
          u * (3 * (k : ℕ) + Real.cos (2 * Real.pi * t)) := fun j k s t hjk he => by
    rw [C.base_eq, C.base_eq] at he
    refine mix _ _ _ _ (D.lt_of_lt_component j k hjk _ _ he) ?_
    have : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast Fin.lt_def.1 hjk
    linarith [Real.cos_le_one (2 * Real.pi * s), Real.neg_one_le_cos (2 * Real.pi * t)]
  rcases lt_trichotomy j k with hjk | hjk | hjk
  · exact (comps j k s t hjk h).ne
  swap
  · exact (comps k j t s hjk h.symm).ne'
  subst hjk
  simp only [true_and] at hst
  set F := C.setting j with hF
  have hne : ∀ s t : ℝ, (¬∃ i : ℤ, t = s + i) → ¬SameVisit (j, F.time s) (j, F.time t) := by
    rintro s t h' ⟨-, i, hi⟩
    simp only at hi
    rw [← F.time_add_int] at hi
    exact h' ⟨i, F.strictMono_time.injective hi⟩
  have hr := C.fract_mem_of_crossing (k := j) (s := s) (q := (j, F.time t))
    (by rw [h]; exact C.base_eq j t) (hne s t hst)
  have hr' := C.fract_mem_of_crossing (k := j) (s := t) (q := (j, F.time s))
    (by rw [← h]; exact C.base_eq j s)
    (hne t s fun ⟨i, hi⟩ => hst ⟨-i, by push_cast; linarith⟩)
  have hper : Periodic (fun x => (1 - u) * (D.curve j (F.time x)).2 +
      u * (3 * (j : ℕ) + Real.cos (2 * Real.pi * x))) 1 := fun x => by
    simp only [F.time_add_one, D.periodic_curve j (F.time x), mul_add, mul_one,
      Real.cos_add_two_pi]
  rw [← eq_fract_of_periodic hper s, ← eq_fract_of_periodic hper t]
  have he : D.shadowCurve j (F.time (Int.fract s)) = D.shadowCurve j (F.time (Int.fract t)) := by
    rw [← C.base_eq, ← C.base_eq, eq_fract_of_periodic F.periodic_base,
      eq_fract_of_periodic F.periodic_base, h]
  have order : ∀ a b : ℝ, a ∈ Ioo (0 : ℝ) (1 / 2) → b ∈ Ioo (0 : ℝ) (1 / 2) → a < b →
      D.shadowCurve j (F.time a) = D.shadowCurve j (F.time b) →
      (1 - u) * (D.curve j (F.time b)).2 + u * (3 * (j : ℕ) + Real.cos (2 * Real.pi * b)) <
        (1 - u) * (D.curve j (F.time a)).2 +
          u * (3 * (j : ℕ) + Real.cos (2 * Real.pi * a)) := fun a b ha hb hab he => by
    have hmem : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), F.time x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
      constructor
      · rw [← F.time_zero]; exact F.strictMono_time hx.1
      · linarith [(F.time_mem (Ioo_subset_Icc_self hx)).1.2, F.gap_pos]
    refine mix _ _ _ _
      (D.descending j _ (hmem a ha) _ (hmem b hb) (F.strictMono_time hab) he) ?_
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 2 * Real.pi * a) (y := 2 * Real.pi * b)
      (by have := ha.1; positivity) (by nlinarith [Real.pi_pos, hb.2]) (by gcongr)
    linarith
  rcases lt_trichotomy (Int.fract s) (Int.fract t) with hlt | heq | hlt
  · exact (order _ _ hr hr' hlt he).ne'
  · exact absurd ⟨⌊t⌋ - ⌊s⌋, by
      push_cast; linarith [Int.fract_add_floor s, Int.fract_add_floor t]⟩ hst
  · exact (order _ _ hr' hr hlt he.symm).ne

/-- **The levelling is a family of links.** -/
theorem isLinkFamily_levelling {ε : ℝ} (hε : C.IsThin ε) :
    IsLinkFamily fun i u t => C.levelling ε u i t := by
  refine ⟨?_, fun u hu => ?_⟩
  · have hlin : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * Real.pi * p.2 :=
      contDiff_const.mul contDiff_snd
    rintro (k | j)
    · exact ((C.setting k).contDiff_base.comp contDiff_snd).prodMk
        (((contDiff_const.sub contDiff_fst).mul (contDiff_snd.comp ((D.contDiff_curve k).comp
          ((C.setting k).contDiff_time.comp contDiff_snd)))).add
          (contDiff_fst.mul (contDiff_const.add (Real.contDiff_cos.comp hlin))))
    · exact (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (Real.contDiff_cos.comp hlin)).neg).mul contDiff_const)).prodMk
          (((contDiff_const.sub contDiff_fst).mul contDiff_const).sub
            ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
              (contDiff_fst.mul contDiff_const)).mul (Real.contDiff_sin.comp hlin)))
  have hH : ∀ j, 0 < (1 - u) * D.halfHeight j + u * C.levelHalf := fun j => by
    have h1 := (abs_nonneg _).trans_lt (D.encircles j).1
    have h2 : 0 < C.levelHalf := by unfold levelHalf; positivity
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · simpa [← h0] using h1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) h1.le) (mul_pos h0 h2)
  refine IsLinkCurves.sum_elim (c := fun k t => _) (d := fun j t => _) ?_ ?_ ?_
  · constructor
    · exact fun k => (C.setting k).contDiff_base.prodMk ((contDiff_const.mul
        (contDiff_snd.comp ((D.contDiff_curve k).comp (C.setting k).contDiff_time))).add
        (contDiff_const.mul (contDiff_const.add (Real.contDiff_cos.comp
          (contDiff_const.mul contDiff_id)))))
    · intro k t
      simp only [(C.setting k).periodic_base t, (C.setting k).time_add_one,
        D.periodic_curve k ((C.setting k).time t), mul_add, mul_one, Real.cos_add_two_pi]
    · intro k t h
      set F := C.setting k
      have hb : HasDerivAt F.base (deriv F.time t • deriv F.curve (F.time t)) t :=
        ((F.contDiff_curve.differentiable (by simp) _).hasDerivAt).scomp t
          (F.contDiff_time.differentiable (by simp) t).hasDerivAt
      have hh : DifferentiableAt ℝ (fun t => (1 - u) * (D.curve k (F.time t)).2 +
          u * (3 * (k : ℕ) + Real.cos (2 * Real.pi * t))) t := by
        have := ((contDiff_snd.comp ((D.contDiff_curve k).comp F.contDiff_time)).differentiable
          (by simp) t)
        exact (this.const_mul _).add
          (((differentiableAt_id.const_mul _).cos.const_add _).const_mul _)
      rw [(hb.prodMk hh.hasDerivAt).deriv, Prod.mk_eq_zero, smul_eq_zero] at h
      rcases h.1 with h1 | h1
      · exact (F.deriv_time_pos t).ne' h1
      · rw [C.curve_eq] at h1
        exact D.deriv_shadow_ne_zero k _ h1
    · intro i j s t h
      rw [Prod.mk.injEq] at h
      exact Classical.not_not.1 fun hst => C.levelling_height_ne hu h.1 hst h.2
  · constructor
    · exact fun j => (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).neg).mul
          contDiff_const)).prodMk (contDiff_const.sub
            (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))
    · intro j t
      simp only [slideWidth, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
    · intro j t h
      have hl : HasDerivAt (fun t => 2 * Real.pi * t) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have hv : HasDerivAt (slideWidth ε)
          (-(ε * (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)))) t :=
        (hl.cos.const_mul ε).fun_neg
      rw [((hv.ofReal_comp.mul_const (D.direction j)).const_add (D.sitePoint j) |>.prodMk
        ((hl.sin.const_mul ((1 - u) * D.halfHeight j + u * C.levelHalf)).const_sub
          ((1 - u) * D.middle j))).deriv] at h
      have hw : D.direction j ≠ 0 := fun hw => (D.direction_transverse j).1 (by simp [hw])
      simp only [Prod.mk_eq_zero, mul_eq_zero, Complex.ofReal_eq_zero, neg_eq_zero, hε.pos.ne',
        Real.two_pi_pos.ne', (hH j).ne', hw, or_false, false_or] at h
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      rw [h.1, h.2] at this
      norm_num at this
    · intro i j s t h
      rw [Prod.mk.injEq] at h
      have hv := abs_slideWidth_le hε.pos.le s
      have hij : i = j := by
        by_contra hne
        refine hε.general i j hne _ _ hv (abs_slideWidth_le hε.pos.le t) ?_
        rw [h.1, Complex.mul_conj, Complex.ofReal_im]
      subst hij
      refine ⟨rfl, ?_⟩
      have hw : D.direction i ≠ 0 := fun hw => (D.direction_transverse i).1 (by simp [hw])
      have h1 : slideWidth ε s = slideWidth ε t :=
        Complex.ofReal_injective (mul_right_cancel₀ hw (add_left_cancel h.1))
      simp only [slideWidth, neg_inj] at h1
      rcases eq_add_int_or_eq_neg_add_int_of_cos_eq (mul_left_cancel₀ hε.pos.ne' h1)
        with hk | ⟨k, rfl⟩
      · exact hk
      have h2 := mul_left_cancel₀ (hH i).ne' (sub_right_inj.1 h.2)
      rw [mul_add, show 2 * Real.pi * (k : ℝ) = k * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi, mul_neg, Real.sin_neg] at h2
      obtain ⟨m, hm⟩ := exists_int_of_sin_eq_zero (t := s) (by linarith)
      exact ⟨k - m, by push_cast; linarith⟩
  · intro k j s t h
    rw [Prod.mk.injEq] at h
    obtain ⟨hv0, hlt⟩ := C.abs_sub_middle_lt hε (abs_slideWidth_le hε.pos.le t) h.1
    have hcos : Real.cos (2 * Real.pi * t) = 0 := by simpa [slideWidth, hε.pos.ne'] using hv0
    have hsin : Real.sin (2 * Real.pi * t) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      rw [hcos] at this
      linarith
    have hlev : |3 * ((k : ℕ) : ℝ) + Real.cos (2 * Real.pi * s)| < C.levelHalf := by
      have := cast_add_one_le k
      have : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
      rw [abs_lt, levelHalf]
      constructor <;>
        linarith [Real.cos_le_one (2 * Real.pi * s), Real.neg_one_le_cos (2 * Real.pi * s)]
    rw [abs_lt] at hlt hlev
    have hu' := sub_nonneg.2 hu.2
    rcases sq_eq_one_iff.1 hsin with hs | hs <;>
      · rw [hs] at h
        rcases eq_or_lt_of_le hu.1 with h0 | h0
        · subst h0
          linarith [h.2]
        · linarith [h.2, mul_le_mul_of_nonneg_left hlt.1.le hu', mul_lt_mul_of_pos_left hlev.1 h0,
            mul_le_mul_of_nonneg_left hlt.2.le hu', mul_lt_mul_of_pos_left hlev.2 h0]

/-- The folding starts where the levelling ends. -/
theorem levelling_one {ε : ℝ} (hε : C.IsThin ε) : C.levelling ε 1 = C.folding ε 0 := by
  funext i t
  rcases i with k | j
  · simp [levelling, folding, levelCurve, FoldSetting.shadow_zero]
  · simp only [levelling, folding, Sum.elim_inr,
      (C.band j).slide_zero hε.pos.le (by linarith [hε.le_quarter])]
    simp [band]

/-- The levelling starts at the diagram with its circles, reparametrised. -/
theorem levelling_zero (ε t : ℝ) :
    (∀ k, C.levelling ε 0 (.inl k) t = D.curve k ((C.setting k).time t)) ∧
      ∀ j, C.levelling ε 0 (.inr j) t = D.siteCircle ε j (t + 1 / 2) := by
  refine ⟨fun k => ?_, fun j => ?_⟩
  · simp [levelling, C.base_eq, shadowCurve]
  · have e : 2 * Real.pi * (t + 1 / 2) = 2 * Real.pi * t + Real.pi := by ring
    simp only [levelling, Sum.elim_inr, siteCircle, slideWidth, e, Real.cos_add_pi,
      Real.sin_add_pi]
    simp [sub_eq_add_neg]

/-- **The folding is a family of links.** -/
theorem isLinkFamily_folding {ε : ℝ} (hε : C.IsThin ε) :
    IsLinkFamily fun i u t => C.folding ε u i t := by
  have hε1 : ε ≤ 1 := by linarith [hε.le_quarter]
  refine ⟨?_, fun u hu => ?_⟩
  · rintro (k | j)
    · exact ((C.setting k).contDiff_shadow).prodMk (contDiff_const.add
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)))
    · exact (C.band j).contDiff_slide hε.pos.le hε1
  refine IsLinkCurves.sum_elim ?_ ?_ ?_
  · exact isLinkCurves_levelCurve
      (fun k => (C.setting k).contDiff_shadow.comp (contDiff_const.prodMk contDiff_id))
      (fun k => (C.setting k).periodic_shadow u) (fun k t ht => (C.setting k).shadow_ne_neg u ht)
      (fun k => (C.setting k).deriv_shadow_zero_ne_zero u)
      fun k => (C.setting k).deriv_shadow_half_ne_zero u
  · refine isLinkCurves_slide (c := C.left) (fun _ => rfl) hε.pos hε1 hu (fun i j hij => ?_)
      hε.general
    have : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
      have : ((i : ℕ) : ℤ) ≠ (j : ℕ) := by exact_mod_cast Fin.val_ne_of_ne hij
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 this)
    rw [show (C.band i).top - (C.band j).top = 2 * (((i : ℕ) : ℝ) - (j : ℕ)) by
      simp [band]; ring, abs_mul, abs_two]
    linarith [hε.le_quarter]
  intro k j s t h
  refine (C.band j).slide_ne hε.pos hε1 hu (z := (C.setting k).shadow u s)
    (h := 3 * (k : ℕ) + Real.cos (2 * Real.pi * s)) ?_ ?_ ?_ ?_ t h.symm
  · show _ ≤ 3 * (D.numComponents : ℝ) + 4 + 2 * (j : ℕ)
    have := cast_add_one_le k
    linarith [Real.cos_le_one (2 * Real.pi * s),
      show (0 : ℝ) ≤ (j : ℕ) from Nat.cast_nonneg _]
  · have := (C.setting k).neg_le_re_shadow u s
    rw [C.bound_eq, C.radius_eq] at this
    exact lt_of_lt_of_le C.left_re this
  · intro v hv
    show C.left.re < (D.sitePoint j + (v : ℂ) * D.direction j).re
    have h1 := (abs_le.1 (Complex.abs_re_le_norm (D.sitePoint j))).1
    have h2 := (abs_le.1 (Complex.abs_re_le_norm ((v : ℂ) * D.direction j))).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h2
    rw [Complex.add_re]
    linarith [C.sitePoint_le j, C.left_re, C.radius_pos,
      (mul_le_mul_of_nonneg_right hv (norm_nonneg (D.direction j))).trans (hε.short j)]
  intro v hv hz
  change (C.setting k).shadow u s = D.sitePoint j + (v : ℂ) * D.direction j at hz
  have hvw : ‖(v : ℂ) * D.direction j‖ ≤ C.radius / 2 ∧
      ‖(v : ℂ) * D.direction j‖ ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact ⟨(mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans (hε.near j),
      (mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans (hε.short j)⟩
  rcases (C.setting k).shadow_cases u s with hb | ⟨r, hr, hb⟩ | hb
  · obtain ⟨hv0, -⟩ := C.abs_sub_middle_lt hε hv (hb ▸ hz)
    refine ⟨hv0, ?_⟩
    show |_ - (0 : ℝ)| < C.levelHalf
    have := cast_add_one_le k
    have : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    rw [sub_zero, abs_lt, levelHalf]
    constructor <;>
      linarith [Real.cos_le_one (2 * Real.pi * s), Real.neg_one_le_cos (2 * Real.pi * s)]
  · exfalso
    rw [hz, C.radius_eq, C.curve_eq,
      show D.sitePoint j + (v : ℂ) * D.direction j -
        (D.shadowCurve k 0 + (r : ℂ) * (C.setting k).dir) =
        (D.sitePoint j - (D.shadowCurve k 0 + (r : ℂ) * (C.setting k).dir)) +
          (v : ℂ) * D.direction j by ring] at hb
    have := norm_sub_norm_le (D.sitePoint j - (D.shadowCurve k 0 + (r : ℂ) * (C.setting k).dir))
      (-((v : ℂ) * D.direction j))
    rw [norm_neg, sub_neg_eq_add] at this
    linarith [C.far k j r hr, C.radius_pos, hvw.1]
  · exfalso
    rw [hz, C.bound_eq, Complex.add_re] at hb
    linarith [(abs_le.1 (Complex.abs_re_le_norm (D.sitePoint j))).2, C.sitePoint_le j,
      (abs_le.1 (Complex.abs_re_le_norm ((v : ℂ) * D.direction j))).2, hvw.2]

/-- **The last stage, moved affinely into the fundamental domain, is in symmetric position.** -/
theorem exists_liftedLink {ε : ℝ} (hε : C.IsThin ε) :
    ∃ (L : LiftedLink) (e : Fin D.numComponents ⊕ Fin D.numSites ≃ Fin L.numComponents) (a r : ℝ)
      (b : ℂ), 0 < a ∧ 0 < r ∧
        ∀ i t, L.curve (e i) t = ((a : ℂ) * (C.folding ε 1 i t).1 + b,
          r * (C.folding ε 1 i t).2) := by
  have hwidth : 0 < C.right.re - C.left.re := by
    linarith [C.right_re, C.left_re, C.radius_pos, C.bound_nonneg]
  set a := Real.pi / 3 / (C.right.re - C.left.re) with hadef
  have ha : 0 < a := by positivity
  set b : ℂ := ((Real.pi / 3 : ℝ) : ℂ) - (a : ℂ) * C.left
  set K : ℝ := 9 * D.numComponents + 4 * D.numSites + 12 with hK
  have hK0 : 0 < K := by positivity
  set r := K⁻¹ with hrdef
  have hr : 0 < r := inv_pos.2 hK0
  set c : Fin D.numComponents ⊕ Fin D.numSites → ℝ → ℂ × ℝ :=
    fun i t => ((a : ℂ) * (C.folding ε 1 i t).1 + b, r * (C.folding ε 1 i t).2) with hc
  have hlink : IsLinkCurves c :=
    ((C.isLinkFamily_folding hε).2 1 (by simp)).comp_affine
      (Complex.ofReal_ne_zero.2 ha.ne') hr.ne'
  have hright : (a : ℂ) * C.right + b = ((2 * Real.pi / 3 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [b, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul,
      Complex.ofReal_re, Complex.add_im, Complex.sub_im, Complex.im_ofReal_mul, Complex.ofReal_im,
      C.right_im]
    · have : a * (C.right.re - C.left.re) = Real.pi / 3 := div_mul_cancel₀ _ hwidth.ne'
      linarith
    · ring
  have hre : ∀ z : ℂ, C.left.re < z.re → z.re < C.right.re →
      ((a : ℂ) * z + b).re ∈ Ioo (Real.pi / 3) (2 * Real.pi / 3) := fun z h1 h2 => by
    simp only [b, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    have : a * (C.right.re - C.left.re) = Real.pi / 3 := div_mul_cancel₀ _ hwidth.ne'
    constructor <;> linarith [mul_lt_mul_of_pos_left h1 ha, mul_lt_mul_of_pos_left h2 ha]
  have him : ∀ z : ℂ, C.left.im < z.im → 0 < ((a : ℂ) * z + b).im := fun z h => by
    simp only [b, Complex.add_im, Complex.sub_im, Complex.im_ofReal_mul, Complex.ofReal_im]
    linarith [mul_lt_mul_of_pos_left h ha]
  have hdomain : ∀ i, ∀ t ∈ Ioo (0 : ℝ) (1 / 2), C.left.re < (C.folding ε 1 i t).1.re ∧
      (C.folding ε 1 i t).1.re < C.right.re ∧ C.left.im < (C.folding ε 1 i t).1.im := by
    rintro (k | j) t ht
    · simp only [folding, Sum.elim_inl, levelCurve]
      obtain ⟨h1, h2⟩ := (C.setting k).shadow_one_mem ht
      rw [C.centre_eq] at h1 h2
      have := (C.setting k).neg_le_re_shadow 1 t
      rw [C.bound_eq, C.radius_eq] at this
      exact ⟨C.left_re.trans_le this, h1, C.right_im ▸ h2⟩
    · obtain ⟨g, hg, he⟩ := (C.band j).slide_one_mem (ε := ε) ht
      simp only [folding, Sum.elim_inr]
      rw [he]
      set v := slideWidth ε t
      have h0 : ‖(v : ℂ) * D.direction j‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (abs_slideWidth_le hε.pos.le t)
          (norm_nonneg _)).trans (hε.short j)
      have h1 := abs_le.1 (Complex.abs_re_le_norm (D.sitePoint j + (v : ℂ) * D.direction j))
      have h2 := abs_le.1 (Complex.abs_im_le_norm (D.sitePoint j + (v : ℂ) * D.direction j))
      have h3 := (norm_add_le (D.sitePoint j) ((v : ℂ) * D.direction j)).trans
        (add_le_add (show ‖D.sitePoint j‖ ≤ C.bound - 1 by linarith [C.sitePoint_le j]) h0)
      simp only [band, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im] at h1 h2 ⊢
      have hρ := C.radius_pos
      refine ⟨?_, ?_, ?_⟩
      · nlinarith [hg.1, C.left_re]
      · nlinarith [hg.1, hg.2, C.left_re, C.right_re]
      · nlinarith [hg.1, C.left_im]
  refine ⟨{
    numComponents := D.numComponents + D.numSites
    side := fun i => (finSumFinEquiv.symm i).isLeft
    curve := fun i => c (finSumFinEquiv.symm i)
    contDiff_curve := fun i => hlink.contDiff _
    periodic_curve := fun i => hlink.periodic _
    deriv_curve_ne_zero := fun i => hlink.deriv_ne_zero _
    curve_neg := fun i t => ?_
    im_pos := fun i t ht => him _ (hdomain _ t ht).2.2
    re_mem := fun i t ht => hre _ (hdomain _ t ht).1 (hdomain _ t ht).2.1
    height_mem := fun i t => ?_
    eq_imp := fun i j t ht u hu h => ?_
    ends_injective := ?_ }, finSumFinEquiv, a, r, b, ha, hr, fun i t => by simp [hc]⟩
  · rcases finSumFinEquiv.symm i with k | j <;> simp only [hc, folding, Sum.elim_inl,
      Sum.elim_inr, Sum.isLeft_inl, Sum.isLeft_inr, reflectCentre, if_true, Bool.false_eq_true,
      if_false]
    · simp only [levelCurve, (C.setting k).shadow_one_neg, C.centre_eq, mul_neg, Real.cos_neg]
      rw [← hright]
      refine Prod.ext ?_ rfl
      simp only
      ring
    · rw [(C.band j).slide_one_neg]
      refine Prod.ext ?_ rfl
      simp only [b, band]
      ring
  · have hbound : |(C.folding ε 1 (finSumFinEquiv.symm i) t).2| ≤ K := by
      have hn : (0 : ℝ) ≤ D.numComponents := Nat.cast_nonneg _
      have hm : (0 : ℝ) ≤ D.numSites := Nat.cast_nonneg _
      rcases finSumFinEquiv.symm i with k | j <;> simp only [folding, Sum.elim_inl, Sum.elim_inr]
      · have := cast_add_one_le k
        have : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
        rw [levelCurve, abs_le, hK]
        constructor <;>
          linarith [Real.cos_le_one (2 * Real.pi * t), Real.neg_one_le_cos (2 * Real.pi * t)]
      · have hj : ((j : ℕ) : ℝ) + 1 ≤ D.numSites := by exact_mod_cast j.isLt
        have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
        simp only [BandSetting.slide, BandSetting.band, BandSetting.position, sub_self, zero_mul,
          zero_add, one_mul]
        simp only [band, levelHalf]
        have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 * (D.numComponents : ℝ) + 4 + 2 * (j : ℕ) - 0 +
          (3 * (D.numComponents : ℝ) + 2) by linarith)
        rw [mul_pow, hs2, abs_le, hK]
        have hv := abs_le.1 ((abs_slideWidth_le hε.pos.le t).trans hε.le_quarter)
        have hs := Real.sin_sq_le_one (2 * Real.pi * t)
        have hp := mul_le_of_le_one_right (show (0 : ℝ) ≤ 3 * (D.numComponents : ℝ) + 4 +
          2 * (j : ℕ) - 0 + (3 * (D.numComponents : ℝ) + 2) by linarith) hs
        have hp0 := mul_nonneg (show (0 : ℝ) ≤ 3 * (D.numComponents : ℝ) + 4 + 2 * (j : ℕ) - 0 +
          (3 * (D.numComponents : ℝ) + 2) by linarith) (sq_nonneg (Real.sin (2 * Real.pi * t)))
        constructor <;> linarith
    have h1 : |r * (C.folding ε 1 (finSumFinEquiv.symm i) t).2| ≤ 1 := by
      rw [abs_mul, abs_of_pos hr, hrdef, ← div_eq_inv_mul, div_le_one hK0]
      exact hbound
    rw [abs_le] at h1
    constructor <;> linarith [h1.1, h1.2, Real.pi_gt_three]
  · obtain ⟨hij, k, hk⟩ := hlink.eq_imp _ _ _ _ h
    refine ⟨finSumFinEquiv.symm.injective hij, ?_⟩
    have h1 : (-1 : ℝ) < k := by linarith [ht.2, hu.1]
    have h2 : (k : ℝ) < 1 := by linarith [ht.1, hu.2]
    have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < (1 : ℤ) := by exact_mod_cast h2
    rw [show k = 0 by omega] at hk
    simpa using hk.symm
  · rintro ⟨i, p⟩ ⟨i', p'⟩ h
    simp only [hc, mul_eq_mul_left_iff, hr.ne', or_false] at h
    have key : ∀ (x : Fin D.numComponents ⊕ Fin D.numSites) (q : Bool),
        (C.folding ε 1 x (if q then 0 else 1 / 2)).2 = Sum.elim
          (fun k : Fin D.numComponents => 3 * ((k : ℕ) : ℝ) + if q then 1 else -1)
          (fun j : Fin D.numSites => 3 * (D.numComponents : ℝ) + 4 + 2 * (j : ℕ) +
            if q then -ε else ε) x := by
      rintro (k | j) q
      · have hπ : 2 * Real.pi * (1 / 2) = Real.pi := by ring
        cases q <;> simp only [folding, levelCurve, Sum.elim_inl, if_true, Bool.false_eq_true,
          if_false, hπ, mul_zero, Real.cos_zero, Real.cos_pi]
      · obtain ⟨h1, h2⟩ := (C.band j).slide_one_ends ε
        cases q <;> simp only [folding, Sum.elim_inr, if_true, Bool.false_eq_true, if_false, h1,
          h2] <;> simp [band, sub_eq_add_neg]
    rw [key, key] at h
    have hε0 := hε.pos
    have hε4 := hε.le_quarter
    have heq : finSumFinEquiv.symm i = finSumFinEquiv.symm i' ∧ p = p' := by
      generalize finSumFinEquiv.symm i = x at h ⊢
      generalize finSumFinEquiv.symm i' = x' at h ⊢
      rcases x with k | j <;> rcases x' with k' | j' <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at h
      · obtain rfl | hne := eq_or_ne k k'
        · cases p <;> cases p' <;> simp only [if_true, Bool.false_eq_true, if_false] at h <;>
            first | exact ⟨rfl, rfl⟩ | linarith
        · exfalso
          have : (1 : ℝ) ≤ |((k : ℕ) : ℝ) - (k' : ℕ)| := by
            have : ((k : ℕ) : ℤ) ≠ (k' : ℕ) := by exact_mod_cast Fin.val_ne_of_ne hne
            exact_mod_cast Int.one_le_abs (sub_ne_zero.2 this)
          rcases le_abs.1 this with h' | h' <;> cases p <;> cases p' <;>
            simp only [if_true, Bool.false_eq_true, if_false] at h <;> linarith
      · exfalso
        have := cast_add_one_le k
        have : (0 : ℝ) ≤ (j' : ℕ) := Nat.cast_nonneg _
        cases p <;> cases p' <;> simp only [if_true, Bool.false_eq_true, if_false] at h <;> linarith
      · exfalso
        have := cast_add_one_le k'
        have : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
        cases p <;> cases p' <;> simp only [if_true, Bool.false_eq_true, if_false] at h <;> linarith
      · obtain rfl | hne := eq_or_ne j j'
        · cases p <;> cases p' <;> simp only [if_true, Bool.false_eq_true, if_false] at h <;>
            first | exact ⟨rfl, rfl⟩ | linarith
        · exfalso
          have : (1 : ℝ) ≤ |((j : ℕ) : ℝ) - (j' : ℕ)| := by
            have : ((j : ℕ) : ℤ) ≠ (j' : ℕ) := by exact_mod_cast Fin.val_ne_of_ne hne
            exact_mod_cast Int.one_le_abs (sub_ne_zero.2 this)
          rcases le_abs.1 this with h' | h' <;> cases p <;> cases p' <;>
            simp only [if_true, Bool.false_eq_true, if_false] at h <;> linarith
    exact Prod.ext (finSumFinEquiv.symm.injective heq.1) heq.2

end FoldChoice

/-- **A descending diagram with thin circles folds to symmetric position**: two families of links
lead from the diagram with its circles, reparametrised, to an affine image of a lifted link. -/
theorem eventually_exists_fold (D : DescendingDiagram) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ (H₁ H₂ : Fin D.numComponents ⊕ Fin D.numSites → ℝ → ℝ → ℂ × ℝ)
        (τ : Fin D.numComponents → ℝ → ℝ) (L : LiftedLink)
        (e : Fin D.numComponents ⊕ Fin D.numSites ≃ Fin L.numComponents) (a r : ℝ) (b : ℂ),
        IsLinkFamily H₁ ∧ IsLinkFamily H₂ ∧ (∀ i, H₁ i 1 = H₂ i 0) ∧
        (∀ k, ContDiff ℝ ∞ (τ k) ∧ (∀ t, 0 < deriv (τ k) t) ∧ ∀ t, τ k (t + 1) = τ k t + 1) ∧
        (∀ k t, H₁ (.inl k) 0 t = D.curve k (τ k t)) ∧
        (∀ j t, H₁ (.inr j) 0 t = D.siteCircle ε j (t + 1 / 2)) ∧
        0 < a ∧ 0 < r ∧
        ∀ i t, L.curve (e i) t = ((a : ℂ) * (H₂ i 1 t).1 + b, r * (H₂ i 1 t).2) := by
  obtain ⟨C⟩ := D.nonempty_foldChoice
  filter_upwards [C.eventually_isThin] with ε hε
  obtain ⟨L, e, a, r, b, ha, hr, hL⟩ := C.exists_liftedLink hε
  exact ⟨fun i u t => C.levelling ε u i t, fun i u t => C.folding ε u i t,
    fun k => (C.setting k).time, L, e, a, r, b, C.isLinkFamily_levelling hε,
    C.isLinkFamily_folding hε,
    fun i => by show C.levelling ε 1 i = C.folding ε 0 i; rw [C.levelling_one hε],
    fun k => ⟨(C.setting k).contDiff_time, (C.setting k).deriv_time_pos,
      (C.setting k).time_add_one⟩,
    fun k t => (C.levelling_zero ε t).1 k, fun j t => (C.levelling_zero ε t).2 j, ha, hr, hL⟩

end DescendingDiagram

end BranchedCover
