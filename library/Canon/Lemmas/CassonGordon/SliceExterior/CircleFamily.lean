import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue

/-!
# Straightening a family of injective self-maps of the circle

A family `V u` of injective self-maps of the circle, parametrised by the circle, whose values at
`1` wind zero times, is straightened by a family of bijections `A s u` that is the identity at
`s = 1` and makes `V u ∘ A 0 u` independent of `u`: in lifted coordinates one interpolates.

## Main results

* `CassonGordon.exists_circleFamily_straightening`: the straightening.
-/

open Set Topology
open scoped unitInterval Real

noncomputable section

namespace CassonGordon

variable {W : C(Circle × Circle, Circle)}

/-- A lift of an injective family of circle maps fixing `1`: over `[0, 2π]` every member runs
once around, in the same direction. -/
theorem exists_monotone_lift (hW1 : ∀ u, W (u, 1) = 1)
    (hW : ∀ u, Function.Injective fun v => W (u, v)) :
    ∃ (e : ℝ) (M : C(ℝ × ℝ, ℝ)), (e = 1 ∨ e = -1) ∧
      (∀ a t, Circle.exp (e * M (a, t)) = W (Circle.exp a, Circle.exp t)) ∧
      (∀ a t, M (a + 2 * π, t) = M (a, t)) ∧ (∀ a, M (a, 0) = 0) ∧
      (∀ a, M (a, 2 * π) = 2 * π) ∧ ∀ a, StrictMonoOn (fun t => M (a, t)) (Icc 0 (2 * π)) := by
  let F : C(ℝ × ℝ, Circle) :=
    W.comp ⟨fun q => (Circle.exp q.1, Circle.exp q.2), by fun_prop⟩
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F
    ((0, 0) : ℝ × ℝ) (0 : ℝ) (by simp [F, hW1])
  have hval : ∀ a t, Circle.exp (L (a, t)) = W (Circle.exp a, Circle.exp t) := fun a t =>
    congrFun hL (a, t)
  have hzero : ∀ a, L (a, 0) = 0 := fun a => (congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
    (g₁ := fun b : ℝ => L (b, 0)) (g₂ := fun _ => L (0, 0)) (by fun_prop) (by fun_prop)
    (funext fun b => by simp [hval, hW1]) 0 rfl) a).trans hL0
  have hper : ∀ a t, L (a + 2 * π, t) = L (a, t) := fun a t => congrFun
    (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun q : ℝ => L (a + 2 * π, q))
      (g₂ := fun q => L (a, q)) (by fun_prop) (by fun_prop)
      (funext fun q => by simp [hval, Circle.exp_add, Circle.exp_two_pi]) 0
      ((hzero _).trans (hzero a).symm)) t
  have hpi := Real.two_pi_pos
  -- only the end points have the value `1`
  have hinj : ∀ a, ∀ s ∈ Icc 0 (2 * π), ∀ t ∈ Icc 0 (2 * π),
      Circle.exp (L (a, s)) = Circle.exp (L (a, t)) →
        s = t ∨ (s = 0 ∧ t = 2 * π) ∨ (s = 2 * π ∧ t = 0) := by
    intro a s hs t ht h
    rw [hval, hval] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hW _ h)
    rcases lt_trichotomy m 0 with hm0 | rfl | hm0
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
      refine Or.inr (Or.inl ?_)
      constructor <;> nlinarith [hs.1, ht.2]
    · exact Or.inl (by simpa using hm)
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      refine Or.inr (Or.inr ?_)
      constructor <;> nlinarith [hs.2, ht.1]
  have hint : ∀ a, ∀ t ∈ Ioo 0 (2 * π), ∀ j : ℤ, L (a, t) ≠ j * (2 * π) := fun a t ht j h => by
    rcases hinj a t (Ioo_subset_Icc_self ht) 0 ⟨le_rfl, hpi.le⟩
      (Circle.exp_eq_exp.2 ⟨j, by rw [h, hzero, zero_add]⟩) with h | ⟨h, -⟩ | ⟨h, -⟩
    all_goals linarith [ht.1, ht.2]
  have hinjOn : ∀ a, L (a, 2 * π) ≠ 0 := by
    intro a hend
    have hc : Continuous fun t => L (a, t) := by fun_prop
    have hmid : L (a, π) ≠ 0 := fun h =>
      hint a π ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ 0 (by simpa using h)
    have hy : L (a, π) / 2 ∈ uIcc (L (a, 0)) (L (a, π)) ∧
        L (a, π) / 2 ∈ uIcc (L (a, π)) (L (a, 2 * π)) := by
      rw [hzero, hend, mem_uIcc, mem_uIcc]
      rcases lt_or_gt_of_ne hmid with h | h <;> constructor <;>
        first
          | exact Or.inl ⟨by linarith, by linarith⟩
          | exact Or.inr ⟨by linarith, by linarith⟩
    obtain ⟨s, hs, hs'⟩ := intermediate_value_uIcc hc.continuousOn hy.1
    obtain ⟨t, ht, ht'⟩ := intermediate_value_uIcc hc.continuousOn hy.2
    rw [uIcc_of_le Real.pi_pos.le] at hs
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
    have hne : s ≠ t := fun h => by
      have : s = π := le_antisymm hs.2 (h ▸ ht.1)
      rw [this] at hs'
      exact hmid (by linarith)
    rcases hinj a s ⟨hs.1, by linarith [hs.2, Real.pi_pos]⟩ t
      ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩ (congrArg Circle.exp (hs'.trans ht'.symm))
      with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact hne h
    · simp only [h, hend] at ht'
      exact hmid (by linarith)
    · linarith [hs.2, Real.pi_pos]
  have hdeg : ∀ a, L (a, 2 * π) = 2 * π ∨ L (a, 2 * π) = -(2 * π) := by
    intro a
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1
      (show Circle.exp (L (a, 2 * π)) = Circle.exp (L (a, 0)) by simp [hval, Circle.exp_two_pi])
    rw [hzero, zero_add] at hj
    have hc : ContinuousOn (fun t => L (a, t)) (Icc 0 (2 * π)) := by fun_prop
    by_contra hne
    rw [not_or] at hne
    have h2 : 2 ≤ j ∨ j ≤ -2 := by
      by_contra h'
      rw [not_or, not_le, not_le] at h'
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = -1) with rfl | rfl | rfl
      · exact hinjOn a (by simpa using hj)
      · exact hne.1 (by simpa using hj)
      · exact hne.2 (by simpa using hj)
    rcases h2 with h2 | h2
    · have : (2 : ℝ) ≤ j := by exact_mod_cast h2
      obtain ⟨t, ht, ht'⟩ := intermediate_value_Ioo hpi.le hc
        (show 2 * π ∈ Ioo (L (a, 0)) (L (a, 2 * π)) by
          rw [hzero, hj]; exact ⟨hpi, by nlinarith⟩)
      exact hint a t ht 1 (by simpa using ht')
    · have : (j : ℝ) ≤ -2 := by exact_mod_cast h2
      obtain ⟨t, ht, ht'⟩ := intermediate_value_Ioo' hpi.le hc
        (show -(2 * π) ∈ Ioo (L (a, 2 * π)) (L (a, 0)) by
          rw [hzero, hj]; exact ⟨by nlinarith, by linarith⟩)
      exact hint a t ht (-1) (by simpa using ht')
  -- the direction is that of the member at `1`
  have hconst : ∀ a, L (a, 2 * π) = L (0, 2 * π) := fun a =>
    congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun b : ℝ => L (b, 2 * π))
      (g₂ := fun _ => L (0, 2 * π)) (by fun_prop) (by fun_prop)
      (funext fun b => by simp [hval, hW1, Circle.exp_two_pi]) 0 rfl) a
  obtain ⟨e, he, heL⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ e * L (0, 2 * π) = 2 * π := by
    rcases hdeg 0 with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  refine ⟨e, ⟨fun q => e * L q, by fun_prop⟩, he, fun a t => ?_,
    fun a t => congrArg (e * ·) (hper a t), fun a => by simp [hzero],
    fun a => (congrArg (e * ·) (hconst a)).trans heL, fun a => ?_⟩
  · change Circle.exp (e * (e * L (a, t))) = _
    rw [← mul_assoc, hee, one_mul, hval]
  · refine (ContinuousOn.strictMonoOn_of_injOn_Icc hpi.le (by simp [hzero, hconst a, heL, hpi.le])
      (by fun_prop) fun s hs t ht hst => ?_)
    have hst' : L (a, s) = L (a, t) := mul_left_cancel₀ (fun h0 => by simp [h0] at hee) hst
    rcases hinj a s hs t ht (congrArg Circle.exp hst') with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact absurd (hst'.symm.trans (hzero a)) (hinjOn a)
    · exact absurd (hst'.trans (hzero a)) (hinjOn a)

/-- A continuous strictly increasing map of `[0, 2π]` onto itself gives a bijection of the
circle. -/
theorem bijective_of_monotone_lift {g : Circle → Circle} {M : ℝ → ℝ} {c : Circle} {e : ℝ}
    (he : e = 1 ∨ e = -1) (hg : ∀ t ∈ Icc 0 (2 * π), g (Circle.exp t) = c * Circle.exp (e * M t))
    (hc : ContinuousOn M (Icc 0 (2 * π))) (h0 : M 0 = 0) (h1 : M (2 * π) = 2 * π)
    (hmono : StrictMonoOn M (Icc 0 (2 * π))) : Function.Bijective g := by
  have hpi := Real.two_pi_pos
  have hrep : ∀ w : Circle, ∃ t ∈ Ico 0 (2 * π), Circle.exp t = w := fun w =>
    ⟨toIcoMod hpi 0 (Complex.arg w), by simpa using toIcoMod_mem_Ico hpi 0 (Complex.arg (w : ℂ)),
      (Circle.exp_eq_exp.2 ⟨-toIcoDiv hpi 0 (Complex.arg w), by
        rw [toIcoMod, zsmul_eq_mul]; push_cast; ring⟩).trans (Circle.exp_arg w)⟩
  refine ⟨fun v v' h => ?_, fun w => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := hrep v
    obtain ⟨t, ht, rfl⟩ := hrep v'
    rw [hg s (Ico_subset_Icc_self hs), hg t (Ico_subset_Icc_self ht)] at h
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (mul_left_cancel h)
    have hb : ∀ r ∈ Ico 0 (2 * π), 0 ≤ M r ∧ M r < 2 * π := fun r hr =>
      ⟨h0 ▸ hmono.monotoneOn ⟨le_rfl, hpi.le⟩ (Ico_subset_Icc_self hr) hr.1,
        h1 ▸ hmono (Ico_subset_Icc_self hr) ⟨hpi.le, le_rfl⟩ hr.2⟩
    obtain ⟨hs0, hs1⟩ := hb s hs
    obtain ⟨ht0, ht1⟩ := hb t ht
    have hj0 : j = 0 := by
      by_contra hne
      rcases Int.lt_or_gt_of_ne hne with h | h
      · have : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        rcases he with rfl | rfl <;> nlinarith
      · have : (1 : ℝ) ≤ j := by exact_mod_cast h
        rcases he with rfl | rfl <;> nlinarith
    subst hj0
    have hM : M s = M t := by rcases he with rfl | rfl <;> simp at hj <;> linarith
    rw [hmono.injOn (Ico_subset_Icc_self hs) (Ico_subset_Icc_self ht) hM]
  · obtain ⟨r, hr, hrw⟩ := hrep (c⁻¹ * w)
    obtain ⟨y, hy, hyw⟩ : ∃ y ∈ Icc 0 (2 * π), Circle.exp (e * y) = c⁻¹ * w := by
      rcases he with rfl | rfl
      · exact ⟨r, Ico_subset_Icc_self hr, by rw [one_mul, hrw]⟩
      · exact ⟨2 * π - r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, by
          rw [← hrw]; exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩⟩
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hpi.le hc (by rwa [h0, h1])
    exact ⟨Circle.exp t, by rw [hg t ht, hyw, mul_inv_cancel_left]⟩

/-- **Straightening.** -/
theorem exists_circleFamily_straightening (V : C(Circle × Circle, Circle))
    (hV : ∀ u, Function.Injective fun v => V (u, v)) (ℓ : C(Circle, ℝ))
    (hℓ : ∀ u, Circle.exp (ℓ u) = V (u, 1)) :
    ∃ A : C(I × Circle × Circle, Circle),
      (∀ s u, Function.Bijective fun v => A (s, u, v)) ∧ (∀ u v, A (1, u, v) = v) ∧
        Function.Bijective (fun v => V (1, v)) ∧ ∀ u v, V (u, A (0, u, v)) = V (1, v) := by
  let W : C(Circle × Circle, Circle) := ⟨fun q => V q / V (q.1, 1), by fun_prop⟩
  obtain ⟨e, M, he, hM, hMper, hM0, hM1, hMmono⟩ := exists_monotone_lift (W := W)
    (fun u => div_self' _) fun u v v' h => hV u (div_left_injective h)
  -- the interpolation, in lifted coordinates
  let g : C(I × ℝ × ℝ, Circle) := ⟨fun q =>
    Circle.exp ((1 - (q.1 : ℝ)) * ℓ (Circle.exp q.2.1) + q.1 * ℓ 1) *
      Circle.exp (e * ((1 - (q.1 : ℝ)) * M q.2 + q.1 * M (0, q.2.2))), by fun_prop⟩
  let π₂ : I × ℝ × ℝ → I × Circle × Circle :=
    Prod.map id (Prod.map Circle.exp Circle.exp)
  let B : I × Circle × Circle → Circle := fun q =>
    g (q.1, Complex.arg (q.2.1 : ℂ), toIcoMod Real.two_pi_pos 0 (Complex.arg (q.2.2 : ℂ)))
  have hper : ∀ a (j : ℤ) t, M (a + j * (2 * π), t) = M (a, t) := fun a j t => by
    induction j using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [show a + ((i + 1 : ℤ) : ℝ) * (2 * π) = a + (i : ℤ) * (2 * π) + 2 * π by
        push_cast; ring, hMper, ih]
    | pred i ih =>
      rw [← hMper (a + ((-i - 1 : ℤ) : ℝ) * (2 * π)), ← ih]
      push_cast
      ring_nf
  have hper' : ∀ a (j : ℤ) t, t ∈ Icc 0 (2 * π) → t + j * (2 * π) ∈ Icc 0 (2 * π) →
      ∀ s : I, g (s, a, t + j * (2 * π)) = g (s, a, t) := by
    intro a j t ht htj s
    have hpi := Real.two_pi_pos
    have hj : j = 0 ∨ (t = 0 ∧ t + j * (2 * π) = 2 * π) ∨
        (t = 2 * π ∧ t + j * (2 * π) = 0) := by
      rcases lt_trichotomy j 0 with h | h | h
      · have : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        exact Or.inr (Or.inr ⟨by nlinarith [ht.2, htj.1], by nlinarith [ht.2, htj.1]⟩)
      · exact Or.inl h
      · have : (1 : ℝ) ≤ j := by exact_mod_cast h
        exact Or.inr (Or.inl ⟨by nlinarith [ht.1, htj.2], by nlinarith [ht.1, htj.2]⟩)
    have hz : Circle.exp (e * (2 * π)) = 1 := by
      rcases he with rfl | rfl <;> simp [Circle.exp_two_pi, Circle.exp_neg]
    rcases hj with rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · simp
    all_goals
      rw [h]
      simp only [g, ContinuousMap.coe_mk, hM0, hM1]
      rw [show (1 - (s : ℝ)) * (2 * π) + s * (2 * π) = 2 * π by ring, hz]
      simp
  have hBg : ∀ s a t, t ∈ Icc 0 (2 * π) → B (s, Circle.exp a, Circle.exp t) = g (s, a, t) := by
    intro s a t ht
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp a))
    obtain ⟨j', hj'⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    set r := toIcoMod Real.two_pi_pos 0 (Complex.arg (Circle.exp t : ℂ)) with hr
    set d := toIcoDiv Real.two_pi_pos 0 (Complex.arg (Circle.exp t : ℂ)) with hd
    have hr' : r = t + ((j' - d : ℤ) : ℝ) * (2 * π) := by
      rw [hr, toIcoMod, zsmul_eq_mul, ← hd, hj', Int.cast_sub]
      ring
    have hmem : r ∈ Icc 0 (2 * π) := by
      have h := toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg (Circle.exp t : ℂ))
      rw [← hr, zero_add] at h
      exact Ico_subset_Icc_self h
    change g (s, Complex.arg (Circle.exp a : ℂ), r) = _
    have hga : g (s, Complex.arg (Circle.exp a : ℂ), r) = g (s, a, r) := by
      simp only [g, ContinuousMap.coe_mk, Circle.exp_arg]
      rw [show Complex.arg (Circle.exp a : ℂ) = a + j * (2 * π) by linarith, hper]
    rw [hga, hr']
    exact hper' a _ t ht (hr' ▸ hmem) s
  -- continuity, on the compact fundamental domain
  have hBc : Continuous B := by
    let D : Set (I × ℝ × ℝ) := univ ×ˢ Icc 0 (2 * π) ×ˢ Icc 0 (2 * π)
    have : CompactSpace D := isCompact_iff_compactSpace.1
      (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc))
    have hrep : ∀ w : Circle, ∃ t ∈ Icc 0 (2 * π), Circle.exp t = w := fun w =>
      ⟨toIcoMod Real.two_pi_pos 0 (Complex.arg w), Ico_subset_Icc_self (by
        simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg (w : ℂ))),
        (Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos 0 (Complex.arg w), by
          rw [toIcoMod, zsmul_eq_mul]; push_cast; ring⟩).trans (Circle.exp_arg w)⟩
    have hq : IsQuotientMap fun q : D => π₂ q.1 :=
      Topology.IsQuotientMap.of_surjective_continuous (fun q => by
        obtain ⟨a, ha, hau⟩ := hrep q.2.1
        obtain ⟨t, ht, htv⟩ := hrep q.2.2
        exact ⟨⟨(q.1, a, t), mem_univ _, ha, ht⟩, Prod.ext rfl (Prod.ext hau htv)⟩)
        (by simp only [π₂]; fun_prop)
    refine hq.continuous_iff.2 ((g.continuous.comp continuous_subtype_val).congr fun q => ?_)
    exact (hBg q.1.1 q.1.2.1 q.1.2.2 q.2.2.2).symm
  have hBbij : ∀ s u, Function.Bijective fun v => B (s, u, v) := by
    intro s u
    obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = u := ⟨_, Circle.exp_arg u⟩
    let Ms : ℝ → ℝ := fun t => (1 - (s : ℝ)) * M (a, t) + s * M (0, t)
    have hmono : StrictMonoOn Ms (Icc 0 (2 * π)) := fun x hx y hy hxy => by
      have h1 := hMmono a hx hy hxy
      have h2 := hMmono 0 hx hy hxy
      dsimp only at h1 h2
      rcases s.2.1.eq_or_lt with h | h
      · simp only [Ms, ← h]
        linarith
      · exact add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 s.2.2)) (mul_lt_mul_of_pos_left h2 h)
    refine bijective_of_monotone_lift (M := Ms) (e := e)
      (c := Circle.exp ((1 - (s : ℝ)) * ℓ (Circle.exp a) + s * ℓ 1)) he (fun t ht => ?_) ?_ ?_ ?_
      hmono
    · exact (hBg s a t ht).trans rfl
    · exact Continuous.continuousOn (by fun_prop)
    · simp [Ms, hM0]
    · simp only [Ms, hM1]
      ring
  have hB0 : ∀ u v, B (0, u, v) = V (u, v) := fun u v => by
    change Circle.exp _ * Circle.exp _ = _
    simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, Circle.exp_arg]
    rw [hℓ, hM, Circle.exp_arg, Circle.exp_eq_exp.2
      (⟨-toIcoDiv Real.two_pi_pos 0 (Complex.arg (v : ℂ)), by
        rw [toIcoMod, zsmul_eq_mul]; push_cast; ring⟩ :
        ∃ m : ℤ, toIcoMod Real.two_pi_pos 0 (Complex.arg (v : ℂ)) =
          Complex.arg (v : ℂ) + m * (2 * π)), Circle.exp_arg]
    exact mul_div_cancel _ _
  have hB1 : ∀ u v, B (1, u, v) = V (1, v) := fun u v => by
    change Circle.exp _ * Circle.exp _ = _
    simp only [Set.Icc.coe_one, sub_self, one_mul, zero_mul, zero_add]
    rw [hℓ, hM, Circle.exp_zero, Circle.exp_eq_exp.2
      (⟨-toIcoDiv Real.two_pi_pos 0 (Complex.arg (v : ℂ)), by
        rw [toIcoMod, zsmul_eq_mul]; push_cast; ring⟩ :
        ∃ m : ℤ, toIcoMod Real.two_pi_pos 0 (Complex.arg (v : ℂ)) =
          Complex.arg (v : ℂ) + m * (2 * π)), Circle.exp_arg]
    exact mul_div_cancel _ _
  -- the inverse family
  let Φ : I × Circle × Circle → I × Circle × Circle := fun q => (q.1, q.2.1, B q)
  have hΦ : Function.Bijective Φ := by
    refine ⟨fun q q' h => ?_, fun q => ?_⟩
    · obtain ⟨s, u, v⟩ := q
      obtain ⟨s', u', v'⟩ := q'
      obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 h
      obtain ⟨rfl, h''⟩ := Prod.ext_iff.1 h'
      exact Prod.ext rfl (Prod.ext rfl ((hBbij s u).1 h''))
    · obtain ⟨v, hv⟩ := (hBbij q.1 q.2.1).2 q.2.2
      exact ⟨(q.1, q.2.1, v), Prod.ext rfl (Prod.ext rfl hv)⟩
  let e' := (show Continuous (Equiv.ofBijective Φ hΦ) from
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk hBc)).homeoOfEquivCompactToT2
  let A : C(I × Circle × Circle, Circle) :=
    ⟨fun q => (e'.symm (q.1, q.2.1, V (1, q.2.2))).2.2, by fun_prop⟩
  have hA : ∀ s u v, B (s, u, A (s, u, v)) = V (1, v) := fun s u v => by
    have h := e'.apply_symm_apply (s, u, V (1, v))
    obtain ⟨hs, h'⟩ := Prod.ext_iff.1 h
    obtain ⟨hu, hb⟩ := Prod.ext_iff.1 h'
    have hq : ((s, u, A (s, u, v)) : I × Circle × Circle) = e'.symm (s, u, V (1, v)) :=
      Prod.ext hs.symm (Prod.ext hu.symm rfl)
    exact (congrArg B hq).trans hb
  have hVbij : Function.Bijective fun v => V (1, v) := by
    simpa only [hB0] using hBbij 0 1
  refine ⟨A, fun s u => ?_, fun u v => hVbij.1 ((hB1 u _).symm.trans (hA 1 u v)), hVbij,
    fun u v => (hB0 u _).symm.trans (hA 0 u v)⟩
  refine ⟨fun v v' h => hVbij.1 ?_, fun w => ?_⟩
  · dsimp only at h ⊢
    rw [← hA s u v, h, hA]
  · obtain ⟨v, hv⟩ := hVbij.2 (B (s, u, w))
    exact ⟨v, (hBbij s u).1 ((hA s u v).trans hv)⟩

end CassonGordon
