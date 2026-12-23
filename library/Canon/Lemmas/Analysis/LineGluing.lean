/-
The line as two lines glued along rays.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Gluing two lines along rays

Two lines glued along the ray `(a, ∞)` of the first and the ray `(-∞, b)` of the second, `b < a`,
by any increasing diffeomorphism of these rays, are a line, so that the other two rays keep
their coordinates.

## Main results

* `Real.exists_squash`
* `Real.exists_lineGluing`
* `Real.exists_contDiff_range_eq_Iio`
* `Real.exists_contDiff_mix`, `Real.exists_contDiff_continue`
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Real

/-- A bounded increasing function which is the identity on `(-∞, 0]`. -/
private def squash (y : ℝ) : ℝ :=
  y + smoothTransition (4 * y) * (1 - exp (-y) / 2 - y)

private theorem squash_of_nonpos {y : ℝ} (hy : y ≤ 0) : squash y = y := by
  simp [squash, smoothTransition.zero_of_nonpos (by linarith : 4 * y ≤ 0)]

private theorem le_bound {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) : y ≤ 1 - exp (-y) / 2 := by
  have : exp (-y) ≤ 1 := exp_le_one_iff.2 (by linarith)
  linarith

private theorem squash_lt_one (y : ℝ) : squash y < 1 := by
  rcases le_or_gt (1 / 4) y with hy | hy
  · rw [squash, smoothTransition.one_of_one_le (by linarith)]
    linarith [exp_pos (-y)]
  rcases le_or_gt y 0 with hy0 | hy0
  · linarith [squash_of_nonpos hy0]
  · have h₁ := smoothTransition.le_one (4 * y)
    have h₂ := le_bound hy0.le hy.le
    have h₃ : smoothTransition (4 * y) * (1 - exp (-y) / 2 - y) ≤ 1 - exp (-y) / 2 - y :=
      mul_le_of_le_one_left (by linarith) h₁
    have h₄ := exp_pos (-y)
    rw [squash]
    linarith

private theorem contDiff_squash : ContDiff ℝ ∞ squash :=
  contDiff_id.add ((smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    ((contDiff_const.sub ((Real.contDiff_exp.comp contDiff_id.neg).div_const 2)).sub contDiff_id))

private theorem deriv_smoothTransition_eq_zero {x : ℝ} (hx : x < 0 ∨ 1 < x) :
    deriv smoothTransition x = 0 := by
  rcases hx with hx | hx
  · rw [(EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_), deriv_const]
    filter_upwards [Iio_mem_nhds hx] with z hz
    exact smoothTransition.zero_of_nonpos hz.le
  · rw [(EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) ?_), deriv_const]
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact smoothTransition.one_of_one_le hz.le

/-- Mixing increasing functions, the upper one taking over, gives an increasing function. -/
private theorem deriv_mix_pos {A B : ℝ → ℝ} {c : ℝ} (hc : 0 < c) {t : ℝ}
    (hA : DifferentiableAt ℝ A t) (hB : DifferentiableAt ℝ B t) (hA' : 0 < deriv A t)
    (hB' : 0 < deriv B t) (hle : 0 ≤ c * t → c * t ≤ 1 → A t ≤ B t) :
    0 < deriv (fun s => A s + smoothTransition (c * s) * (B s - A s)) t := by
  have hχ : HasDerivAt (fun s => smoothTransition (c * s))
      (deriv smoothTransition (c * t) * c) t :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp t
      (by simpa using (hasDerivAt_id t).const_mul c)
  have h := hA.hasDerivAt.add (hχ.mul (hB.hasDerivAt.sub hA.hasDerivAt))
  rw [show (fun s => A s + smoothTransition (c * s) * (B s - A s)) =
    A + (fun s => smoothTransition (c * s)) * (B - A) from rfl, h.deriv]
  have h₀ := smoothTransition.nonneg (c * t)
  have h₁ := smoothTransition.le_one (c * t)
  have hd : 0 ≤ deriv smoothTransition (c * t) * c * (B t - A t) := by
    by_cases hw : 0 ≤ c * t ∧ c * t ≤ 1
    · exact mul_nonneg (mul_nonneg smoothTransition.monotone.deriv_nonneg hc.le)
        (sub_nonneg.2 (hle hw.1 hw.2))
    · rw [deriv_smoothTransition_eq_zero (by by_contra h'; push Not at h'; exact hw h'),
        zero_mul, zero_mul]
  have hpos : 0 < (1 - smoothTransition (c * t)) * deriv A t +
      smoothTransition (c * t) * deriv B t := by
    rcases h₁.lt_or_eq with h₁ | h₁
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h₁) hA') (mul_nonneg h₀ hB'.le)
    · rw [h₁]
      simpa using hB'
  simp only [Pi.sub_apply]
  nlinarith

private theorem deriv_squash_pos (y : ℝ) : 0 < deriv squash y := by
  have hd : HasDerivAt (fun s : ℝ => 1 - exp (-s) / 2) (exp (-y) / 2) y := by
    simpa [neg_div] using ((hasDerivAt_id y).neg.exp.div_const 2).const_sub 1
  refine deriv_mix_pos (A := fun s => s) (B := fun s => 1 - exp (-s) / 2) (by norm_num)
    differentiableAt_id hd.differentiableAt (by simp) ?_ fun h0 h1 => ?_
  · rw [hd.deriv]
    positivity
  · exact le_bound (by linarith) (by linarith)

/-- An increasing function below `m` which is the identity on `(-∞, b]`. -/
theorem exists_squash {b m : ℝ} (h : b < m) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < deriv f x) ∧ (∀ x ≤ b, f x = x) ∧ ∀ x, f x < m := by
  have hd : 0 < m - b := sub_pos.2 h
  refine ⟨fun x => b + (m - b) * squash ((x - b) / (m - b)),
    contDiff_const.add (contDiff_const.mul
      (contDiff_squash.comp ((contDiff_id.sub contDiff_const).div_const _))),
    fun x => ?_, fun x hx => ?_, fun x => ?_⟩
  · have h1 : HasDerivAt (fun x => (x - b) / (m - b)) (1 / (m - b)) x :=
      ((hasDerivAt_id x).sub_const b).div_const _
    have h2 : HasDerivAt (fun x => b + (m - b) * squash ((x - b) / (m - b)))
        ((m - b) * (deriv squash ((x - b) / (m - b)) * (1 / (m - b)))) x :=
      ((((contDiff_squash.differentiable (by simp)) _).hasDerivAt.comp x h1).const_mul
        (m - b)).const_add b
    rw [h2.deriv]
    have := deriv_squash_pos ((x - b) / (m - b))
    positivity
  · show b + (m - b) * squash ((x - b) / (m - b)) = x
    rw [squash_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) hd.le)]
    field_simp
    ring
  · nlinarith [squash_lt_one ((x - b) / (m - b))]

/-- An increasing diffeomorphism of the line onto a ray below `m` which is the identity on
`(-∞, b]`. -/
theorem exists_contDiff_range_eq_Iio {b m : ℝ} (h : b < m) :
    ∃ (f : ℝ → ℝ) (c : ℝ), b < c ∧ c ≤ m ∧ ContDiff ℝ ∞ f ∧ (∀ x, 0 < deriv f x) ∧
      (∀ x ≤ b, f x = x) ∧ range f = Iio c := by
  obtain ⟨f, hf, hf', hfid, hflt⟩ := exists_squash h
  have hm := strictMono_of_deriv_pos hf'
  have hbdd : BddAbove (range f) := ⟨m, forall_mem_range.2 fun x => (hflt x).le⟩
  have hlt : ∀ x, f x < sSup (range f) := fun x =>
    (hm (lt_add_one x)).trans_le (le_csSup hbdd (mem_range_self _))
  refine ⟨f, sSup (range f), hfid b le_rfl ▸ hlt b,
    csSup_le (range_nonempty f) (forall_mem_range.2 fun x => (hflt x).le), hf, hf', hfid,
    Subset.antisymm (range_subset_iff.2 hlt) fun y hy => ?_⟩
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (range_nonempty f) (mem_Iio.1 hy)
  rcases le_or_gt y b with hb | hb
  · exact ⟨y, hfid y hb⟩
  · exact mem_range_of_exists_le_of_exists_ge hf.continuous
      ⟨b, (hfid b le_rfl).trans_le hb.le⟩ ⟨x, hx.le⟩

/-- An increasing function above `m` which is the identity on `[a, ∞)`. -/
private theorem exists_squash_above {m a : ℝ} (h : m < a) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 < deriv g x) ∧ (∀ x, a ≤ x → g x = x) ∧
      ∀ x, m < g x := by
  obtain ⟨f, hf, hf', hfid, hflt⟩ := exists_squash (neg_lt_neg h)
  refine ⟨fun x => -f (-x), (hf.comp contDiff_id.neg).neg, fun x => ?_, fun x hx => ?_,
    fun x => by linarith [hflt (-x)]⟩
  · rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    exact hf' _
  · show -f (-x) = x
    rw [hfid _ (neg_le_neg hx), neg_neg]

/-- The inverse of an increasing diffeomorphism onto its image is smooth there. -/
private theorem contDiffAt_invFun {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hu' : ∀ t, 0 < deriv u t)
    (t : ℝ) : ContDiffAt ℝ ∞ (Function.invFun u) (u t) := by
  have hd : HasFDerivAt u
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (hu' t).ne') : ℝ →L[ℝ] ℝ) t := by
    have := ((hu.differentiable (by simp)) t).hasDerivAt.hasFDerivAt
    refine this.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    simp
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine (hu.contDiffAt.to_localInverse hd hn).congr_of_eventuallyEq ?_
  exact (hu.contDiffAt.hasStrictFDerivAt' hd hn).localInverse_unique
    (Eventually.of_forall (Function.leftInverse_invFun (strictMono_of_deriv_pos hu').injective))

/-- A function continued along the inverse of an increasing diffeomorphism onto an open set. -/
private theorem contDiffAt_and_deriv_pos {u F i : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hu' : ∀ t, 0 < deriv u t) (hF : ContDiff ℝ ∞ F) (hF' : ∀ t, 0 < deriv F t)
    (hi : ∀ t, i (u t) = F t) (hopen : IsOpen (range u)) (t : ℝ) :
    ContDiffAt ℝ ∞ i (u t) ∧ 0 < deriv i (u t) := by
  have h : ContDiffAt ℝ ∞ i (u t) := by
    refine (hF.contDiffAt.comp (u t) (contDiffAt_invFun hu hu' t)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds (mem_range_self t)] with x hx
    obtain ⟨s, rfl⟩ := hx
    rw [hi, Function.comp_apply,
      Function.leftInverse_invFun (strictMono_of_deriv_pos hu').injective]
  refine ⟨h, ?_⟩
  have hc := ((h.differentiableAt (by simp)).hasDerivAt.comp t
    ((hu.differentiable (by simp)) t).hasDerivAt).deriv
  rw [show i ∘ u = F from funext hi] at hc
  exact pos_of_mul_pos_left (hc ▸ hF' t) (hu' t).le

/-- Of two increasing functions, one not above the other on an interval, an increasing function
which is the lower one before the interval and the upper one after it. -/
theorem exists_contDiff_mix {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hA' : ∀ t, 0 < deriv A t)
    (hB : ContDiff ℝ ∞ B) (hB' : ∀ t, 0 < deriv B t) {b c : ℝ} (hbc : b < c)
    (hle : ∀ t ∈ Icc b c, A t ≤ B t) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ (∀ t ≤ b, f t = A t) ∧
      ∀ t, c ≤ t → f t = B t := by
  have hd : 0 < c - b := sub_pos.2 hbc
  have hshift : ∀ {q : ℝ → ℝ}, ContDiff ℝ ∞ q → ContDiff ℝ ∞ fun t => q (t + b) :=
    fun hq => hq.comp (contDiff_id.add contDiff_const)
  let F : ℝ → ℝ := fun t =>
    A (t + b) + smoothTransition ((c - b)⁻¹ * t) * (B (t + b) - A (t + b))
  have hF : ContDiff ℝ ∞ F := (hshift hA).add
    ((smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      ((hshift hB).sub (hshift hA)))
  refine ⟨fun t => F (t - b), hF.comp (contDiff_id.sub contDiff_const), fun t => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · rw [deriv_comp_sub_const]
    refine deriv_mix_pos (inv_pos.2 hd) ((hshift hA).differentiable (by simp) _)
      ((hshift hB).differentiable (by simp) _) (by rw [deriv_comp_add_const]; exact hA' _)
      (by rw [deriv_comp_add_const]; exact hB' _) fun h0 h1 => ?_
    rw [mul_nonneg_iff_of_pos_left (inv_pos.2 hd)] at h0
    rw [inv_mul_le_one₀ hd] at h1
    exact hle _ ⟨by linarith, by linarith⟩
  · have h : (c - b)⁻¹ * (t - b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hd.le) (sub_nonpos.2 ht)
    simp [F, smoothTransition.zero_of_nonpos h]
  · have h : 1 ≤ (c - b)⁻¹ * (t - b) := by
      rw [le_inv_mul_iff₀ hd]
      linarith
    simp [F, smoothTransition.one_of_one_le h]

/-- An increasing function continued beyond a point along a parametrised ray, so that from the
parameter `0` on it takes prescribed increasing values. -/
theorem exists_contDiff_continue {A u F : ℝ → ℝ} (hA : ContDiff ℝ ∞ A)
    (hA' : ∀ t, 0 < deriv A t) (hu : ContDiff ℝ ∞ u) (hu' : ∀ t, 0 < deriv u t) {a : ℝ}
    (hr : range u = Ioi a) (hF : ContDiff ℝ ∞ F) (hF' : ∀ t, 0 < deriv F t)
    (hle : ∀ s ∈ Icc (-1 : ℝ) 0, A (u s) ≤ F s) :
    ∃ i : ℝ → ℝ, ContDiff ℝ ∞ i ∧ (∀ x, 0 < deriv i x) ∧ (∀ x ≤ a, i x = A x) ∧
      ∀ s, 0 ≤ s → i (u s) = F s := by
  have hAu' : ∀ t, 0 < deriv (A ∘ u) t := fun t => by
    rw [deriv_comp t (hA.differentiable (by simp) _) (hu.differentiable (by simp) _)]
    exact mul_pos (hA' _) (hu' _)
  obtain ⟨G, hG, hG', hG0, hG1⟩ :=
    exists_contDiff_mix (hA.comp hu) hAu' hF hF' (by norm_num : (-1 : ℝ) < 0) hle
  have hum := strictMono_of_deriv_pos hu'
  let i : ℝ → ℝ := fun x => if x ≤ u (-1) then A x else G (Function.invFun u x)
  have hi : ∀ t, i (u t) = G t := fun t => by
    simp only [i, hum.le_iff_le, Function.leftInverse_invFun hum.injective t]
    split_ifs with ht
    · exact (hG0 t ht).symm
    · rfl
  have ha : a < u (-1) := hr.le (mem_range_self _)
  have hiC : ∀ x, ContDiffAt ℝ ∞ i x ∧ 0 < deriv i x := fun x => by
    rcases lt_or_ge a x with hx | hx
    · obtain ⟨t, rfl⟩ := hr.ge hx
      exact contDiffAt_and_deriv_pos hu hu' hG hG' hi (hr ▸ isOpen_Ioi) t
    · have h : i =ᶠ[𝓝 x] A := by
        filter_upwards [Iio_mem_nhds (hx.trans_lt ha)] with z hz
        exact if_pos hz.le
      exact ⟨hA.contDiffAt.congr_of_eventuallyEq h, h.deriv_eq ▸ hA' x⟩
  exact ⟨i, contDiff_iff_contDiffAt.2 fun x => (hiC x).1, fun x => (hiC x).2,
    fun x hx => if_pos (hx.trans ha.le), fun s hs => (hi s).trans (hG1 s hs)⟩

/-- **Two lines glued along rays are a line.**  Here `u` and `w` are the parametrisations of the
rays by which they are glued; the two other rays keep their coordinates. -/
theorem exists_lineGluing {a b : ℝ} (hab : b < a) {u w : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hu' : ∀ t, 0 < deriv u t) (hu_range : range u = Ioi a) (hw : ContDiff ℝ ∞ w)
    (hw' : ∀ t, 0 < deriv w t) (hw_range : range w = Iio b) :
    ∃ i j : ℝ → ℝ, ContDiff ℝ ∞ i ∧ (∀ x, 0 < deriv i x) ∧ ContDiff ℝ ∞ j ∧
      (∀ x, 0 < deriv j x) ∧ (∀ x < b, i x = x) ∧ (∀ x, a < x → j x = x) ∧
      (∀ t, i (u t) = j (w t)) ∧ range i ∪ range j = univ ∧
      range i ∩ range j = i '' Ioi a := by
  obtain ⟨f, hf, hf', hfid, hflt⟩ := exists_squash (show b < (a + b) / 2 by linarith)
  obtain ⟨g, hg, hg', hgid, hglt⟩ := exists_squash_above (show (a + b) / 2 < a by linarith)
  set G : ℝ → ℝ := fun t => f (u t) + smoothTransition (1 * t) * (g (w t) - f (u t))
  have hG : ContDiff ℝ ∞ G := (hf.comp hu).add
    ((smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      ((hg.comp hw).sub (hf.comp hu)))
  have hcomp : ∀ {p q : ℝ → ℝ}, ContDiff ℝ ∞ p → ContDiff ℝ ∞ q → (∀ x, 0 < deriv p x) →
      (∀ x, 0 < deriv q x) → ∀ t, 0 < deriv (p ∘ q) t := by
    intro p q hp hq hp' hq' t
    rw [deriv_comp t ((hp.differentiable (by simp)) _) ((hq.differentiable (by simp)) _)]
    exact mul_pos (hp' _) (hq' _)
  have hG' : ∀ t, 0 < deriv G t := fun t =>
    deriv_mix_pos one_pos ((hf.comp hu).differentiable (by simp) t)
      ((hg.comp hw).differentiable (by simp) t) (hcomp hf hu hf' hu' t) (hcomp hg hw hg' hw' t)
      fun _ _ => ((hflt _).trans (hglt _)).le
  have hG0 : ∀ {t}, t ≤ 0 → G t = f (u t) := fun {t} ht => by
    simp [G, smoothTransition.zero_of_nonpos ht]
  have hG1 : ∀ {t}, 1 ≤ t → G t = g (w t) := fun {t} ht => by
    simp [G, smoothTransition.one_of_one_le ht]
  have hum := strictMono_of_deriv_pos hu'
  have hwm := strictMono_of_deriv_pos hw'
  let i : ℝ → ℝ := fun x => if x ≤ u 0 then f x else G (Function.invFun u x)
  let j : ℝ → ℝ := fun x => if w 1 ≤ x then g x else G (Function.invFun w x)
  have hi : ∀ t, i (u t) = G t := fun t => by
    simp only [i, hum.le_iff_le, Function.leftInverse_invFun hum.injective t]
    split_ifs with ht
    · exact (hG0 ht).symm
    · rfl
  have hj : ∀ t, j (w t) = G t := fun t => by
    simp only [j, hwm.le_iff_le, Function.leftInverse_invFun hwm.injective t]
    split_ifs with ht
    · exact (hG1 ht).symm
    · rfl
  have hau : a < u 0 := hu_range.le (mem_range_self 0)
  have hwb : w 1 < b := hw_range.le (mem_range_self 1)
  have hiC : ∀ x, ContDiffAt ℝ ∞ i x ∧ 0 < deriv i x := fun x => by
    rcases lt_or_ge a x with hx | hx
    · obtain ⟨t, rfl⟩ := hu_range.ge hx
      exact contDiffAt_and_deriv_pos hu hu' hG hG' hi (hu_range ▸ isOpen_Ioi) t
    · have h : i =ᶠ[𝓝 x] f := by
        filter_upwards [Iio_mem_nhds (hx.trans_lt hau)] with z hz
        exact if_pos hz.le
      exact ⟨hf.contDiffAt.congr_of_eventuallyEq h, h.deriv_eq ▸ hf' x⟩
  have hjC : ∀ x, ContDiffAt ℝ ∞ j x ∧ 0 < deriv j x := fun x => by
    rcases lt_or_ge x b with hx | hx
    · obtain ⟨t, rfl⟩ := hw_range.ge hx
      exact contDiffAt_and_deriv_pos hw hw' hG hG' hj (hw_range ▸ isOpen_Iio) t
    · have h : j =ᶠ[𝓝 x] g := by
        filter_upwards [Ioi_mem_nhds (hwb.trans_le hx)] with z hz
        exact if_pos hz.le
      exact ⟨hg.contDiffAt.congr_of_eventuallyEq h, h.deriv_eq ▸ hg' x⟩
  have hiid : ∀ x < b, i x = x := fun x hx => by
    rw [show i x = f x from if_pos (by linarith), hfid x hx.le]
  have hjid : ∀ x, a < x → j x = x := fun x hx => by
    rw [show j x = g x from if_pos (by linarith), hgid x hx.le]
  have him := strictMono_of_deriv_pos fun x => (hiC x).2
  have hjm := strictMono_of_deriv_pos fun x => (hjC x).2
  have hic : Continuous i := (contDiff_iff_contDiffAt.2 fun x => (hiC x).1).continuous
  have hjc : Continuous j := (contDiff_iff_contDiffAt.2 fun x => (hjC x).1).continuous
  refine ⟨i, j, contDiff_iff_contDiffAt.2 fun x => (hiC x).1, fun x => (hiC x).2,
    contDiff_iff_contDiffAt.2 fun x => (hjC x).1, fun x => (hjC x).2, hiid, hjid,
    fun t => (hi t).trans (hj t).symm, eq_univ_of_forall fun y => ?_, ?_⟩
  · rcases le_total y (G 0) with hy | hy
    · refine Or.inl ?_
      obtain ⟨x, -, hx⟩ := intermediate_value_Icc (min_le_right (min y (b - 1)) (u 0))
        hic.continuousOn
        (show y ∈ Icc (i (min (min y (b - 1)) (u 0))) (i (u 0)) by
          rw [hi, hiid _ (by
            linarith [min_le_left (min y (b - 1)) (u 0), min_le_right y (b - 1)])]
          exact ⟨(min_le_left _ _).trans (min_le_left _ _), hy⟩)
      exact ⟨x, hx⟩
    · refine Or.inr ?_
      obtain ⟨x, -, hx⟩ := intermediate_value_Icc (le_max_right (max y (a + 1)) (w 0))
        hjc.continuousOn
        (show y ∈ Icc (j (w 0)) (j (max (max y (a + 1)) (w 0))) by
          rw [hj, hjid _ (by
            linarith [le_max_left (max y (a + 1)) (w 0), le_max_right y (a + 1)])]
          exact ⟨hy, (le_max_left _ _).trans (le_max_left _ _)⟩)
      exact ⟨x, hx⟩
  · refine Subset.antisymm ?_ ?_
    · rintro y ⟨⟨x, rfl⟩, z, hz⟩
      rcases lt_or_ge a x with hx | hx
      · exact mem_image_of_mem i hx
      rcases lt_or_ge z b with hzb | hzb
      · obtain ⟨t, rfl⟩ := hw_range.ge hzb
        rw [hj, ← hi] at hz
        exact absurd (him.injective hz) (hx.trans_lt (hu_range.le (mem_range_self t))).ne'
      · have h1 : i x < G 0 := hi 0 ▸ him (hx.trans_lt hau)
        have h2 : G 0 < j z := hj 0 ▸ hjm ((hw_range.le (mem_range_self 0)).trans_le hzb)
        exact absurd hz (h1.trans h2).ne'
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨t, rfl⟩ := hu_range.ge hx
      exact ⟨mem_range_self _, w t, (hj t).trans (hi t).symm⟩

end Real

end
