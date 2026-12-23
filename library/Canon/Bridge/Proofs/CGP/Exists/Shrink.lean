import Canon.Bridge.Proofs.CGP.Exists.Moves
import Canon.Lemmas.RibbonGraph.Tail.Cross
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Shrinking a moving square

An embedded square that moves with the time has, uniformly in the time, coordinates on a
neighbourhood in which it is the standard square. A map of the coordinates that shrinks the
standard square towards its centre and is the identity outside a box gives a move of space that
shrinks the square and moves nothing of a given closed set away from it.

## Main results

* `RibbonGraphB.Exists.exists_shrinkMove`
-/

open Set Function Filter
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB.Exists

/-- The centre of the unit square. -/
def mid : ℝ × ℝ :=
  (1 / 2, 1 / 2)

section Profile

variable {η : ℝ}

/-- A bump that is `1` on the unit interval and `0` from the distance `η` from it on. -/
def intervalBump (η x : ℝ) : ℝ :=
  Real.smoothTransition (((1 / 2 + η) ^ 2 - (x - 1 / 2) ^ 2) / ((1 / 2 + η) ^ 2 - 1 / 4))

theorem intervalBump_den_pos (hη : 0 < η) : 0 < (1 / 2 + η) ^ 2 - 1 / 4 := by nlinarith

theorem intervalBump_mem (x : ℝ) : intervalBump η x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem intervalBump_one (hη : 0 < η) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : intervalBump η x = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div (intervalBump_den_pos hη)).2 (by nlinarith [hx.1, hx.2]))

theorem intervalBump_zero (hη : 0 < η) {x : ℝ} (hx : x ∉ Ioo (-η) (1 + η)) :
    intervalBump η x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg ?_ (intervalBump_den_pos hη).le)
  rcases not_and_or.1 hx with h | h <;> nlinarith [not_lt.1 h]

theorem contDiff_intervalBump : ContDiff ℝ ∞ (intervalBump η) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)).div_const _)

/-- The displacement that a full shrinking gives to a coordinate. -/
def pull (η x : ℝ) : ℝ :=
  (x - 1 / 2) * intervalBump η x

theorem contDiff_pull : ContDiff ℝ ∞ (pull η) :=
  (contDiff_id.sub contDiff_const).mul contDiff_intervalBump

/-- The displacement grows at most as fast as the coordinate. -/
theorem deriv_pull_le (hη : 0 < η) (x : ℝ) : deriv (pull η) x ≤ 1 := by
  have hd : HasDerivAt (intervalBump η) (deriv Real.smoothTransition
      (((1 / 2 + η) ^ 2 - (x - 1 / 2) ^ 2) / ((1 / 2 + η) ^ 2 - 1 / 4)) *
      (-(2 * (x - 1 / 2)) / ((1 / 2 + η) ^ 2 - 1 / 4))) x := by
    refine ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      _).hasDerivAt.comp x ?_
    exact (((((hasDerivAt_id x).sub_const (1 / 2)).pow 2).const_sub
      ((1 / 2 + η) ^ 2)).div_const ((1 / 2 + η) ^ 2 - 1 / 4)).congr_deriv (by simp)
  have h := ((hasDerivAt_id x).sub_const (1 / 2)).mul hd
  rw [show pull η = _ from rfl, show deriv (pull η) x = _ from h.deriv]
  have h0 := (intervalBump_mem (η := η) x).2
  have h1 : 0 ≤ deriv Real.smoothTransition
      (((1 / 2 + η) ^ 2 - (x - 1 / 2) ^ 2) / ((1 / 2 + η) ^ 2 - 1 / 4)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h2 : (id x - 1 / 2) * (-(2 * (x - 1 / 2)) / ((1 / 2 + η) ^ 2 - 1 / 4)) ≤ 0 := by
    rw [id, mul_div_assoc']
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_self_nonneg (x - 1 / 2)])
      (intervalBump_den_pos hη).le
  simp only [one_mul, id] at h2 ⊢
  nlinarith [mul_nonpos_of_nonneg_of_nonpos h1 h2]

/-- A bump in the third coordinate. -/
def flatBump (η z : ℝ) : ℝ :=
  Real.smoothTransition ((η ^ 2 - z ^ 2) / η ^ 2)

theorem flatBump_mem (z : ℝ) : flatBump η z ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem contDiff_flatBump : ContDiff ℝ ∞ (flatBump η) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

/-- The shrinking in the first coordinate. -/
def shrinkFst (η α : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.1 - α * intervalBump η x.2.1 * flatBump η x.2.2 * pull η x.1, x.2.1, x.2.2)

/-- The shrinking in the second coordinate. -/
def shrinkSnd (η α : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.1, x.2.1 - α * intervalBump η x.1 * flatBump η x.2.2 * pull η x.2.1, x.2.2)

/-- The shrinking of the standard square. -/
def shrink (η α : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  shrinkSnd η α (shrinkFst η α x)

theorem contDiff_shrink {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a : X → ℝ}
    {f : X → ℝ × ℝ × ℝ} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun p => shrink η (a p) (f p) := by
  have h1 : ContDiff ℝ ∞ fun p => shrinkFst η (a p) (f p) :=
    (hf.fst.sub (((ha.mul (contDiff_intervalBump.comp hf.snd.fst)).mul
      (contDiff_flatBump.comp hf.snd.snd)).mul (contDiff_pull.comp hf.fst))).prodMk
      (hf.snd.fst.prodMk hf.snd.snd)
  exact h1.fst.prodMk ((h1.snd.fst.sub (((ha.mul (contDiff_intervalBump.comp h1.fst)).mul
    (contDiff_flatBump.comp h1.snd.snd)).mul (contDiff_pull.comp h1.snd.fst))).prodMk h1.snd.snd)

/-- A coordinate less a fraction below `1` of its displacement is increasing. -/
theorem strictMono_sub_pull (hη : 0 < η) {β : ℝ} (hβ : β ∈ Ico (0 : ℝ) 1) :
    (∀ x, 0 < deriv (fun x => x - β * pull η x) x) ∧ StrictMono fun x => x - β * pull η x := by
  have h : ∀ x, 0 < deriv (fun x => x - β * pull η x) x := fun x => by
    have hd : HasDerivAt (fun x => x - β * pull η x) (1 - β * deriv (pull η) x) x :=
      (hasDerivAt_id x).sub ((contDiff_pull.differentiable (by simp) x).hasDerivAt.const_mul β)
    rw [hd.deriv]
    nlinarith [deriv_pull_le hη x, hβ.1, hβ.2]
  exact ⟨h, strictMono_of_deriv_pos h⟩

theorem factor_mem {α a b : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : α * a * b ∈ Ico (0 : ℝ) 1 :=
  ⟨mul_nonneg (mul_nonneg hα.1 ha.1) hb.1,
    lt_of_le_of_lt (by
      calc α * a * b ≤ α * a := mul_le_of_le_one_right (mul_nonneg hα.1 ha.1) hb.2
        _ ≤ α := mul_le_of_le_one_right hα.1 ha.2) hα.2⟩

/-- The two steps of the shrinking are injective immersions. -/
theorem injective_shrinkStep (hη : 0 < η) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) :
    (Injective (shrinkFst η α) ∧ ∀ x, Injective (fderiv ℝ (shrinkFst η α) x)) ∧
      Injective (shrinkSnd η α) ∧ ∀ x, Injective (fderiv ℝ (shrinkSnd η α) x) := by
  refine ⟨⟨fun x y h => ?_, fun x => ?_⟩, fun x y h => ?_, fun x => ?_⟩
  · simp only [shrinkFst, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [h2, h3] at h1
    exact Prod.ext ((strictMono_sub_pull hη (factor_mem hα (intervalBump_mem _)
      (flatBump_mem _))).2.injective h1) (Prod.ext h2 h3)
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hd : ContDiff ℝ ∞ (shrinkFst η α) :=
      (contDiff_fst.sub (((contDiff_const.mul (contDiff_intervalBump.comp contDiff_snd.fst)).mul
        (contDiff_flatBump.comp contDiff_snd.snd)).mul (contDiff_pull.comp contDiff_fst))).prodMk
        (contDiff_snd.fst.prodMk contDiff_snd.snd)
    have hD := (hd.differentiable (by simp) x).hasFDerivAt
    have h2 : (fderiv ℝ (shrinkFst η α) x v).2 = v.2 := by
      have e := ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp x hD).unique
        (show HasFDerivAt (fun y => (shrinkFst η α y).2) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) x
          from (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt)
      exact DFunLike.congr_fun e v
    rw [hv] at h2
    obtain ⟨v1, v2⟩ := v
    obtain rfl : v2 = 0 := h2.symm
    have hl : HasDerivAt (fun t => (t, x.2)) ((1 : ℝ), (0 : ℝ × ℝ)) x.1 :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have e := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp x hD).comp_hasDerivAt
      x.1 hl
    have hpos := (strictMono_sub_pull hη (factor_mem hα (intervalBump_mem (η := η) x.2.1)
      (flatBump_mem (η := η) x.2.2))).1 x.1
    have e' : HasDerivAt (fun t => t - α * intervalBump η x.2.1 * flatBump η x.2.2 * pull η t) _
        x.1 := e
    rw [e'.deriv] at hpos
    rw [show ((v1, 0) : ℝ × ℝ × ℝ) = v1 • (1, 0) by simp, map_smul] at hv
    have h0 := congrArg Prod.fst hv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst'] at hpos
    simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at h0
    rcases mul_eq_zero.1 h0 with rfl | h0
    · rfl
    · exact absurd h0 hpos.ne'
  · simp only [shrinkSnd, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [h1, h3] at h2
    exact Prod.ext h1 (Prod.ext ((strictMono_sub_pull hη (factor_mem hα (intervalBump_mem _)
      (flatBump_mem _))).2.injective h2) h3)
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hd : ContDiff ℝ ∞ (shrinkSnd η α) :=
      contDiff_fst.prodMk ((contDiff_snd.fst.sub (((contDiff_const.mul
        (contDiff_intervalBump.comp contDiff_fst)).mul (contDiff_flatBump.comp
          contDiff_snd.snd)).mul (contDiff_pull.comp contDiff_snd.fst))).prodMk contDiff_snd.snd)
    have hD := (hd.differentiable (by simp) x).hasFDerivAt
    have h1 : (fderiv ℝ (shrinkSnd η α) x v).1 = v.1 := by
      have e := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp x hD).unique
        (show HasFDerivAt (fun y => (shrinkSnd η α y).1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) x
          from (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt)
      exact DFunLike.congr_fun e v
    have h3 : (fderiv ℝ (shrinkSnd η α) x v).2.2 = v.2.2 := by
      have e := (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp x hD).unique
        (show HasFDerivAt (fun y => (shrinkSnd η α y).2.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x
          from ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt)
      exact DFunLike.congr_fun e v
    rw [hv] at h1 h3
    obtain ⟨v1, v2, v3⟩ := v
    obtain rfl : v1 = 0 := h1.symm
    obtain rfl : v3 = 0 := h3.symm
    have hl : HasDerivAt (fun t => (x.1, t, x.2.2)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) x.2.1 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
    have e := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp x hD).comp_hasDerivAt x.2.1 hl
    have hpos := (strictMono_sub_pull hη (factor_mem hα (intervalBump_mem (η := η) x.1)
      (flatBump_mem (η := η) x.2.2))).1 x.2.1
    have e' : HasDerivAt (fun t => t - α * intervalBump η x.1 * flatBump η x.2.2 * pull η t) _
        x.2.1 := e
    rw [e'.deriv] at hpos
    rw [show ((0, v2, 0) : ℝ × ℝ × ℝ) = v2 • (0, 1, 0) by simp, map_smul] at hv
    have h0 := congrArg (fun w : ℝ × ℝ × ℝ => w.2.1) hv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd'] at hpos
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h0
    rcases mul_eq_zero.1 h0 with rfl | h0
    · rfl
    · exact absurd h0 hpos.ne'

theorem injective_shrink (hη : 0 < η) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) :
    Injective (shrink η α) ∧ ∀ x, Injective (fderiv ℝ (shrink η α) x) := by
  obtain ⟨⟨h1, d1⟩, h2, d2⟩ := injective_shrinkStep hη hα
  refine ⟨h2.comp h1, fun x => ?_⟩
  have s1 : DifferentiableAt ℝ (shrinkFst η α) x := by
    refine ContDiff.differentiable (n := ∞) ?_ (by simp) x
    exact (contDiff_fst.sub (((contDiff_const.mul
      (contDiff_intervalBump.comp contDiff_snd.fst)).mul (contDiff_flatBump.comp
        contDiff_snd.snd)).mul (contDiff_pull.comp contDiff_fst))).prodMk
      (contDiff_snd.fst.prodMk contDiff_snd.snd)
  have s2 : DifferentiableAt ℝ (shrinkSnd η α) (shrinkFst η α x) := by
    refine ContDiff.differentiable (n := ∞) ?_ (by simp) _
    exact contDiff_fst.prodMk ((contDiff_snd.fst.sub (((contDiff_const.mul
      (contDiff_intervalBump.comp contDiff_fst)).mul (contDiff_flatBump.comp
        contDiff_snd.snd)).mul (contDiff_pull.comp contDiff_snd.fst))).prodMk contDiff_snd.snd)
  rw [show shrink η α = shrinkSnd η α ∘ shrinkFst η α from rfl, fderiv_comp x s2 s1,
    ContinuousLinearMap.coe_comp]
  exact (d2 _).comp (d1 _)

/-- Outside the box nothing moves. -/
theorem shrink_eq_self (hη : 0 < η) (α : ℝ) {x : ℝ × ℝ × ℝ}
    (hx : x ∉ Ioo (-η) (1 + η) ×ˢ (Ioo (-η) (1 + η) ×ˢ Ioo (-η) η)) : shrink η α x = x := by
  simp only [mem_prod, not_and_or] at hx
  obtain ⟨a, b, z⟩ := x
  rcases hx with h | h | h
  · have h0 := intervalBump_zero hη h
    simp [shrink, shrinkFst, shrinkSnd, pull, h0]
  · have h0 := intervalBump_zero hη h
    simp [shrink, shrinkFst, shrinkSnd, pull, h0]
  · have h0 : flatBump η z = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg
        (by rcases not_and_or.1 h with h | h <;> nlinarith [not_lt.1 h]) (sq_nonneg _))
    simp [shrink, shrinkFst, shrinkSnd, h0]

/-- On the standard square the shrinking is the homothety about the centre. -/
theorem shrink_square (hη : 0 < η) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    shrink η α (q.1, q.2, 0) =
      ((mid + (1 - α) • (q - mid)).1, (mid + (1 - α) • (q - mid)).2, 0) := by
  have hf : flatBump η 0 = 1 :=
    Real.smoothTransition.one_of_one_le (by simp [div_self (pow_ne_zero 2 hη.ne')])
  have h1 : q.1 - α * pull η q.1 ∈ Icc (0 : ℝ) 1 := by
    simp only [pull, intervalBump_one hη hq.1, mul_one]
    constructor <;> nlinarith [hq.1.1, hq.1.2, hα.1, hα.2]
  simp only [shrink, shrinkFst, shrinkSnd, intervalBump_one hη hq.2, hf, mul_one]
  rw [intervalBump_one hη h1]
  simp only [pull, intervalBump_one hη hq.1, intervalBump_one hη hq.2, mul_one, mid, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul,
    Prod.mk.injEq, and_true]
  constructor <;> ring

end Profile

/-- The derivative in the plane of a moving square. -/
theorem fderiv_slice {κ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ) (s : ℝ) (q v : ℝ × ℝ) :
    fderiv ℝ (fun q => κ (s, q)) q v = fderiv ℝ κ (s, q) (0, v) := by
  have h := ((hκ.differentiable (by simp) (s, q)).hasFDerivAt).comp q
    (hasFDerivAt_prodMk_right s q)
  rw [show fderiv ℝ (fun q => κ (s, q)) q = _ from h.fderiv]
  rfl

variable {κ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **Shrinking a moving square.** -/
theorem exists_shrinkMove (hκ : ContDiff ℝ ∞ κ)
    (himm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
      Injective (fderiv ℝ (fun q => κ (s, q)) q))
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun q => κ (s, q)) unitSquare)
    {K : Set (ℝ × ℝ × ℝ × ℝ)} (hK : IsClosed K)
    (hdisj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, (s, κ (s, q)) ∉ K) {μ : ℝ}
    (hμ : μ ∈ Ioc (0 : ℝ) 1) :
    ∃ G, IsMove G ∧ (∀ τ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (s, x) ∈ K → G τ s x = x) ∧
      ∀ τ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, G τ s (κ (s, q)) =
        κ (s, mid + (1 - Real.smoothTransition τ * (1 - μ)) • (q - mid)) := by
  -- the coordinates
  set N : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    cross3 (fderiv ℝ κ p (0, (1, 0))) (fderiv ℝ κ p (0, (0, 1))) with hN
  have hdκ : ∀ v, ContDiff ℝ ∞ fun p => fderiv ℝ κ p v := fun v =>
    (hκ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hNs : ContDiff ℝ ∞ N := by
    have a := hdκ (0, (1, 0))
    have b := hdκ (0, (0, 1))
    exact ((a.snd.fst.mul b.snd.snd).sub (a.snd.snd.mul b.snd.fst)).prodMk
      (((a.snd.snd.mul b.fst).sub (a.fst.mul b.snd.snd)).prodMk
        ((a.fst.mul b.snd.fst).sub (a.snd.fst.mul b.fst)))
  set π : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, p.2.1, p.2.2.1) with hπ
  set E : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun p => (p.1, κ (π p) + p.2.2.2 • N (π p)) with hE
  let P : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))))
  have hP : π = P := rfl
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.2 := contDiff_snd.snd.snd
  have hEs : ContDiff ℝ ∞ E := by
    refine contDiff_fst.prodMk ((hκ.comp ?_).add (hz.smul (hNs.comp ?_))) <;>
      exact hP ▸ P.contDiff
  -- at the standard square the derivative is invertible
  set C : Set (ℝ × ℝ × ℝ × ℝ) :=
    (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2, (0 : ℝ))) '' (Icc 0 1 ×ˢ unitSquare) with hC
  have hCc : IsCompact C :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image (by fun_prop)
  have hCinv : ∀ p ∈ C, Injective (fderiv ℝ E p) := by
    rintro _ ⟨⟨s, q⟩, ⟨hs, hq⟩, rfl⟩
    set p : ℝ × ℝ × ℝ × ℝ := (s, q.1, q.2, 0) with hp
    let Z : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))
    have hPd : HasFDerivAt π P p := hP ▸ P.hasFDerivAt
    have h1 : HasFDerivAt (fun r => κ (π r)) ((fderiv ℝ κ (π p)).comp P) p :=
      (hκ.differentiable (by simp) (π p)).hasFDerivAt.comp p hPd
    have h2 : HasFDerivAt (fun r => N (π r)) ((fderiv ℝ N (π p)).comp P) p :=
      (hNs.differentiable (by simp) (π p)).hasFDerivAt.comp p hPd
    have h3 := h1.add (Z.hasFDerivAt.smul h2)
    have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk h3
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [show fderiv ℝ E p = _ from hd.fderiv] at hv
    obtain ⟨vs, va, vb, vz⟩ := v
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.mk_eq_zero] at hv
    obtain ⟨rfl, hv⟩ := hv
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, Z, P, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hp, zero_smul, zero_add, hπ]
      at hv
    have hi := himm s hs q hq
    have hind := linearIndependent_partials hi
    rw [fderiv_slice hκ, fderiv_slice hκ] at hind
    have hlin : fderiv ℝ κ (s, q) (0, va, vb) =
        va • fderiv ℝ κ (s, q) (0, 1, 0) + vb • fderiv ℝ κ (s, q) (0, 0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    have hvz : vz = 0 := by
      have e := congrArg (det3Last (fderiv ℝ κ (s, q) (0, 1, 0))
        (fderiv ℝ κ (s, q) (0, 0, 1))) hv
      simp only [hN, hlin, map_add, map_smul, det3Last_apply, det3_self_outer, det3_self_right,
        smul_eq_mul, mul_zero, zero_add, add_zero, map_zero] at e
      exact (mul_eq_zero.1 e).resolve_right (det3_cross3_pos hind).ne'
    rw [hvz, zero_smul, add_zero, ← fderiv_slice hκ] at hv
    have := hi (hv.trans (map_zero _).symm)
    simp only [Prod.mk_eq_zero] at this
    simp [this.1, this.2, hvz]
  -- a neighbourhood with coordinates
  have hstrict : ∀ p, Injective (fderiv ℝ E p) →
      ∃ f' : (ℝ × ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ × ℝ, HasFDerivAt E (f' : _ →L[ℝ] _) p ∧
        HasStrictFDerivAt E (f' : _ →L[ℝ] _) p := fun p hp => by
    refine ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ E p).toLinearMap hp).toContinuousLinearEquiv,
      ?_, ?_⟩
    · exact (hEs.differentiable (by simp) p).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun v => rfl)
    · exact (hEs.contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv
        (ContinuousLinearMap.ext fun v => rfl)
  have hCinj : InjOn E C := by
    rintro _ ⟨⟨s, q⟩, ⟨hs, hq⟩, rfl⟩ _ ⟨⟨s', q'⟩, ⟨hs', hq'⟩, rfl⟩ h
    simp only [hE, hπ, zero_smul, add_zero, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain rfl : q = q' := hinj s hs hq hq' h
    rfl
  obtain ⟨U₀, hU₀, hU₀inj⟩ := hCinj.exists_mem_nhdsSet hCc
    (fun p _ => hEs.continuous.continuousAt) fun p hp => by
      obtain ⟨f', -, hf'⟩ := hstrict p (hCinv p hp)
      exact ⟨_, (hf'.toOpenPartialHomeomorph E).open_source.mem_nhds
        hf'.mem_toOpenPartialHomeomorph_source, (hf'.toOpenPartialHomeomorph E).injOn⟩
  set U := interior U₀ ∩ E ⁻¹' Kᶜ ∩ {p | Injective (fderiv ℝ E p)} with hU
  have hUo : IsOpen U := by
    refine (isOpen_interior.inter (hK.isOpen_compl.preimage hEs.continuous)).inter ?_
    have e : {p | Injective (fderiv ℝ E p)} = (fderiv ℝ E) ⁻¹'
        range (fun f : (ℝ × ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ × ℝ =>
          (f : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ × ℝ)) := by
      ext p
      refine ⟨fun hp => ?_, fun ⟨f, hf⟩ => ?_⟩
      · obtain ⟨f', hf', -⟩ := hstrict p hp
        exact ⟨f', hf'.fderiv.symm⟩
      · show Injective (fderiv ℝ E p)
        rw [← hf]
        exact f.injective
    rw [e]
    exact ContinuousLinearEquiv.isOpen.preimage (hEs.continuous_fderiv (by simp))
  have hCU : C ⊆ U := by
    intro p hp
    refine ⟨⟨(mem_nhdsSet_iff_forall.1 hU₀ p hp |> mem_interior_iff_mem_nhds.2), ?_⟩, hCinv p hp⟩
    obtain ⟨⟨s, q⟩, ⟨hs, hq⟩, rfl⟩ := hp
    simpa [hE, hπ] using hdisj s hs q hq
  have hUinj : InjOn E U := hU₀inj.mono fun p hp => interior_subset hp.1.1
  -- a box inside
  obtain ⟨ε, hε, hεU⟩ := hCc.exists_cthickening_subset_open hUo hCU
  set η := min ε 1
  have hη : 0 < η := lt_min hε one_pos
  set W : Set (ℝ × ℝ × ℝ) := Icc (-η) (1 + η) ×ˢ (Icc (-η) (1 + η) ×ˢ Icc (-η) η) with hW
  have hbox : ∀ s ∈ Icc (-η) (1 + η), ∀ x ∈ W, ((s, x) : ℝ × ℝ × ℝ × ℝ) ∈ U := by
    intro s hs x hx
    have hclamp : ∀ t ∈ Icc (-η) (1 + η), ∃ t' ∈ Icc (0 : ℝ) 1, |t - t'| ≤ η := fun t ht => by
      refine ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
      rw [abs_le]
      rcases le_total t 0 with h | h <;> rcases le_total 1 t with h' | h' <;>
        constructor <;> simp [h, h'] <;> linarith [ht.1, ht.2]
    obtain ⟨s', hs', h1⟩ := hclamp s hs
    obtain ⟨a', ha', h2⟩ := hclamp _ hx.1
    obtain ⟨b', hb', h3⟩ := hclamp _ hx.2.1
    refine hεU (Metric.mem_cthickening_of_dist_le _ (s', a', b', 0) _ _
      ⟨(s', a', b'), ⟨hs', ha', hb'⟩, rfl⟩ (le_trans ?_ (min_le_left ε 1)))
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_le_iff]
    exact ⟨h1, h2, h3, abs_le.2 hx.2.2⟩
  have hWc : IsCompact (E '' (Icc (-η) (1 + η) ×ˢ W)) :=
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).image
      hEs.continuous
  have hEo : IsOpen (E '' U) := isOpen_iff_mem_nhds.2 fun y ⟨p, hp, hy⟩ => by
    obtain ⟨f', -, hf'⟩ := hstrict p hp.2
    rw [← hy, ← hf'.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map (hUo.mem_nhds hp)
  set g := invFunOn E U with hg
  have hgE : ∀ p ∈ U, g (E p) = p := fun p hp => hUinj.leftInvOn_invFunOn hp
  have hgs : ∀ y ∈ E '' U, ContDiffAt ℝ ∞ g y := fun y ⟨p, hp, hy⟩ => by
    obtain ⟨f', hf', hfs⟩ := hstrict p hp.2
    rw [← hy]
    have hloc : ContDiffAt ℝ ∞ (hEs.contDiffAt.localInverse hf' (by simp)) (E p) :=
      hEs.contDiffAt.to_localInverse hf' (by simp)
    refine hloc.congr_of_eventuallyEq ?_
    have h0 : hEs.contDiffAt.localInverse hf' (by simp) (E p) = p :=
      hEs.contDiffAt.localInverse_apply_image hf' (by simp)
    filter_upwards [hloc.continuousAt.preimage_mem_nhds (h0.symm ▸ hUo.mem_nhds hp),
      (hEs.contDiffAt.hasStrictFDerivAt' hf' (by simp)).eventually_right_inverse] with z hz hz'
    have e := hgE _ hz
    exact (congrArg g hz').symm.trans e
  -- the move of the graph of the time
  set α : ℝ → ℝ := fun τ => Real.smoothTransition τ * (1 - μ) with hα
  have hαm : ∀ τ, α τ ∈ Ico (0 : ℝ) 1 := fun τ =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (by linarith [hμ.2]),
      lt_of_le_of_lt (mul_le_of_le_one_left (by linarith [hμ.2]) (Real.smoothTransition.le_one _))
        (by linarith [hμ.1])⟩
  set T : ℝ → ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun τ p => (p.1, shrink η (α τ) p.2) with hT
  have hTs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ × ℝ => T p.1 p.2 :=
    contDiff_snd.fst.prodMk (contDiff_shrink
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const) contDiff_snd.snd)
  have hTU : ∀ τ p, p ∈ U → p.1 ∈ Icc (-η) (1 + η) → T τ p ∈ U := fun τ p hp hs => by
    by_cases hx : p.2 ∈ Ioo (-η) (1 + η) ×ˢ (Ioo (-η) (1 + η) ×ˢ Ioo (-η) η)
    · refine hbox _ hs _ ?_
      by_contra hout
      have hout' : shrink η (α τ) p.2 ∉ Ioo (-η) (1 + η) ×ˢ (Ioo (-η) (1 + η) ×ˢ Ioo (-η) η) :=
        fun h => hout (Set.prod_mono Ioo_subset_Icc_self
          (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) h)
      have e := (injective_shrink hη (hαm τ)).1 (shrink_eq_self hη (α τ) hout')
      exact hout' (e.symm ▸ hx)
    · simpa [hT, shrink_eq_self hη _ hx] using hp
  open scoped Classical in
  set Ψ : ℝ → ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun τ p =>
    if p ∈ E '' U then E (T τ (g p)) else p with hΨ
  have hΨin : ∀ τ, ∀ p ∈ E '' U, Ψ τ p = E (T τ (g p)) := fun τ p hp => by
    simp only [hΨ, if_pos hp]
  have hΨout : ∀ τ p, p ∉ E '' U → Ψ τ p = p := fun τ p hp => by
    simp only [hΨ, if_neg hp]
  have hfst : ∀ τ p, (Ψ τ p).1 = p.1 := fun τ p => by
    by_cases hp : p ∈ E '' U
    · rw [hΨin τ p hp]
      obtain ⟨r, hr, rfl⟩ := hp
      rw [hgE r hr]
    · rw [hΨout τ p hp]
  have hΨid : ∀ τ p, p.1 ∈ Icc (-η) (1 + η) → p ∉ E '' (Icc (-η) (1 + η) ×ˢ W) → Ψ τ p = p :=
    fun τ p hs hp => by
      by_cases hU' : p ∈ E '' U
      · rw [hΨin τ p hU']
        obtain ⟨r, hr, rfl⟩ := hU'
        rw [hgE r hr]
        have hx : r.2 ∉ W := fun hx => hp ⟨r, ⟨hs, hx⟩, rfl⟩
        show E (r.1, shrink η (α τ) r.2) = E r
        rw [show shrink η (α τ) r.2 = r.2 from shrink_eq_self hη _ fun h =>
          hx (Set.prod_mono Ioo_subset_Icc_self (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) h)]
      · exact hΨout τ p hU'
  have hΨs : ∀ τ p, p.1 ∈ Ioo (-η) (1 + η) →
      ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ × ℝ => Ψ q.1 q.2) (τ, p) := by
    intro τ p hs
    by_cases hU' : p ∈ E '' U
    · have hg2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ × ℝ => g q.2) (τ, p) :=
        (hgs p hU').comp (τ, p) contDiffAt_snd
      have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ × ℝ => E (T q.1 (g q.2))) (τ, p) :=
        ContDiffAt.comp (f := fun q : ℝ × ℝ × ℝ × ℝ × ℝ => (q.1, g q.2))
          (g := fun q => E (T q.1 q.2)) (τ, p) (hEs.comp hTs).contDiffAt
          (contDiffAt_fst.prodMk hg2)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (hEo.mem_nhds hU')] with q hq
      exact hΨin q.1 q.2 hq
    · have hp : p ∉ E '' (Icc (-η) (1 + η) ×ˢ W) := fun ⟨r, hr, e⟩ =>
        hU' ⟨r, hbox _ hr.1 _ hr.2, e⟩
      refine contDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (hWc.isClosed.isOpen_compl.mem_nhds hp),
        (continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds hs)] with q hq hq'
      exact hΨid q.1 q.2 (Ioo_subset_Icc_self hq') hq
  -- clamping the time
  set σ : ℝ → ℝ := fun s => s * intervalBump η s with hσ
  have hσm : ∀ s, σ s ∈ Ioo (-η) (1 + η) := fun s => by
    by_cases h : s ∈ Ioo (-η) (1 + η)
    · obtain ⟨b0, b1⟩ := intervalBump_mem (η := η) s
      rcases le_total 0 s with h' | h'
      · exact ⟨lt_of_lt_of_le (neg_neg_of_pos hη) (mul_nonneg h' b0),
          lt_of_le_of_lt (mul_le_of_le_one_right h' b1) h.2⟩
      · exact ⟨lt_of_lt_of_le h.1 (by
            simpa using mul_le_mul_of_nonpos_left b1 h'),
          lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h' b0) (by linarith)⟩
    · simp only [hσ, intervalBump_zero hη h, mul_zero]
      exact ⟨neg_neg_of_pos hη, by linarith⟩
  have hσs : ∀ s ∈ Icc (0 : ℝ) 1, σ s = s := fun s hs => by
    simp [hσ, intervalBump_one hη hs]
  refine ⟨fun τ s x => (Ψ τ (σ s, x)).2, ⟨?_, fun τ hτ s x => ?_, fun τ s x y h => ?_,
    fun τ s x => ?_⟩, fun τ s hs x hx => ?_, fun τ s hs q hq => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun q => ?_
    refine ContDiffAt.snd ?_
    exact (hΨs q.1 (σ q.2.1, q.2.2) (hσm _)).comp q
      (contDiffAt_fst.prodMk (((contDiff_id.mul contDiff_intervalBump).comp
        contDiff_snd.fst).contDiffAt.prodMk contDiff_snd.snd.contDiffAt))
  · by_cases hp : (σ s, x) ∈ E '' U
    · obtain ⟨r, hr, e⟩ := hp
      have h0 : α τ = 0 := by simp [hα, Real.smoothTransition.zero_of_nonpos hτ]
      have hsh : shrink η (α τ) r.2 = r.2 := by simp [h0, shrink, shrinkFst, shrinkSnd]
      rw [← e, hΨin τ _ ⟨r, hr, rfl⟩, hgE r hr, show T τ r = r from Prod.ext rfl hsh]
      exact congrArg Prod.snd e
    · rw [hΨout τ _ hp]
  · have hxy : Ψ τ (σ s, x) = Ψ τ (σ s, y) := Prod.ext (by rw [hfst, hfst]) h
    have hin : ∀ p ∈ E '' U, p.1 = σ s → Ψ τ p ∈ E '' U := fun p hp hs' => by
      rw [hΨin τ p hp]
      obtain ⟨r, hr, rfl⟩ := hp
      exact ⟨_, hTU τ _ (by rwa [hgE r hr]) (by
        rw [hgE r hr]
        exact Ioo_subset_Icc_self (hs' ▸ hσm s)), rfl⟩
    by_cases hx : (σ s, x) ∈ E '' U <;> by_cases hy : (σ s, y) ∈ E '' U
    · rw [hΨin τ _ hx, hΨin τ _ hy] at hxy
      obtain ⟨r, hr, e⟩ := hx
      obtain ⟨r', hr', e'⟩ := hy
      have er : r.1 = σ s := congrArg Prod.fst e
      have er' : r'.1 = σ s := congrArg Prod.fst e'
      rw [← e, ← e', hgE r hr, hgE r' hr'] at hxy
      have eT := hUinj (hTU τ r hr (er ▸ Ioo_subset_Icc_self (hσm s)))
        (hTU τ r' hr' (er' ▸ Ioo_subset_Icc_self (hσm s))) hxy
      have : r = r' := Prod.ext (er.trans er'.symm)
        ((injective_shrink hη (hαm τ)).1 (congrArg Prod.snd eT))
      rw [this, e'] at e
      exact (congrArg Prod.snd e).symm
    · have := hin _ hx rfl
      rw [hxy, hΨout τ _ hy] at this
      exact absurd this hy
    · have := hin _ hy rfl
      rw [← hxy, hΨout τ _ hx] at this
      exact absurd this hx
    · rw [hΨout τ _ hx, hΨout τ _ hy] at hxy
      exact congrArg Prod.snd hxy
  · -- the derivative
    have hd : DifferentiableAt ℝ (Ψ τ) (σ s, x) :=
      ((hΨs τ (σ s, x) (hσm s)).comp (σ s, x)
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hDinj : Injective (fderiv ℝ (Ψ τ) (σ s, x)) := by
      by_cases hp : (σ s, x) ∈ E '' U
      · have hgd : DifferentiableAt ℝ g (σ s, x) := (hgs _ hp).differentiableAt (by simp)
        obtain ⟨r, hr, e⟩ := hp
        have hrs : r.1 ∈ Icc (-η) (1 + η) :=
          (congrArg Prod.fst e).symm ▸ Ioo_subset_Icc_self (hσm s)
        have hev : Ψ τ =ᶠ[𝓝 (σ s, x)] fun p => E (T τ (g p)) := by
          filter_upwards [hEo.mem_nhds ⟨r, hr, e⟩] with p hp using hΨin τ p hp
        have hTd : DifferentiableAt ℝ (T τ) (g (σ s, x)) :=
          ((hTs.comp ((contDiff_const (c := τ)).prodMk contDiff_id)).differentiable (by simp) _)
        have hinjg : Injective (fderiv ℝ g (σ s, x)) := by
          have hid : (fun p => E (g p)) =ᶠ[𝓝 (σ s, x)] id := by
            filter_upwards [hEo.mem_nhds ⟨r, hr, e⟩] with p hp
            obtain ⟨p', hp', rfl⟩ := hp
            simp [hgE p' hp']
          have h1 := hid.fderiv_eq (𝕜 := ℝ)
          rw [fderiv_fun_comp (σ s, x) (hEs.differentiable (by simp) _) hgd, fderiv_id] at h1
          intro u v huv
          have := DFunLike.congr_fun h1 u
          simp only [ContinuousLinearMap.comp_apply, huv] at this
          have hv := DFunLike.congr_fun h1 v
          simp only [ContinuousLinearMap.comp_apply] at hv
          exact this.symm.trans hv
        have hgr : g (σ s, x) = r := by rw [← e, hgE r hr]
        have hinjT : Injective (fderiv ℝ (T τ) r) := by
          have hsd : DifferentiableAt ℝ (shrink η (α τ)) r.2 :=
            (contDiff_shrink contDiff_const contDiff_id).differentiable (by simp) r.2
          have hD : HasFDerivAt (T τ) ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
              ((fderiv ℝ (shrink η (α τ)) r.2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))) r :=
            hasFDerivAt_fst.prodMk (hsd.hasFDerivAt.comp r hasFDerivAt_snd)
          rw [hD.fderiv]
          intro u v huv
          simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at huv
          exact Prod.ext huv.1 ((injective_shrink hη (hαm τ)).2 _ huv.2)
        rw [hev.fderiv_eq,
          fderiv_fun_comp (σ s, x) (hEs.differentiable (by simp) _) (show DifferentiableAt ℝ (fun p => T τ (g p)) (σ s, x) from
            hTd.comp (σ s, x) hgd),
          fderiv_fun_comp (σ s, x) hTd hgd, hgr, ContinuousLinearMap.coe_comp,
          ContinuousLinearMap.coe_comp]
        exact ((hTU τ r hr hrs).2).comp (hinjT.comp hinjg)
      · have hp' : (σ s, x) ∉ E '' (Icc (-η) (1 + η) ×ˢ W) := fun ⟨r, hr, e⟩ =>
          hp ⟨r, hbox _ hr.1 _ hr.2, e⟩
        have hev : Ψ τ =ᶠ[𝓝 (σ s, x)] id := by
          filter_upwards [hWc.isClosed.isOpen_compl.mem_nhds hp',
            continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hσm s))] with p h h'
          exact hΨid τ p (Ioo_subset_Icc_self h') h
        rw [hev.fderiv_eq, fderiv_id]
        exact injective_id
    have hc : HasFDerivAt (fun y : ℝ × ℝ × ℝ => Ψ τ (σ s, y))
        ((fderiv ℝ (Ψ τ) (σ s, x)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ))) x :=
      hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (σ s) x)
    have hs2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp x hc
    have h1 := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp x hc).unique
      ((hasFDerivAt_const (σ s) x).congr_of_eventuallyEq
        (Eventually.of_forall fun y => hfst τ (σ s, y)))
    rw [show fderiv ℝ (fun y => (Ψ τ (σ s, y)).2) x = _ from hs2.fderiv]
    intro u v huv
    have hu := DFunLike.congr_fun h1 u
    have hv := DFunLike.congr_fun h1 v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', zero_apply, ContinuousLinearMap.inr_apply] at hu hv huv
    have := hDinj (Prod.ext (hu.trans hv.symm) huv)
    exact congrArg Prod.snd this
  · show (Ψ τ (σ s, x)).2 = x
    rw [hσs s hs, hΨout τ _ fun ⟨r, hr, e⟩ => hr.1.2 (e.symm ▸ hx)]
  · show (Ψ τ (σ s, κ (s, q))).2 = _
    have hr : ((s, q.1, q.2, 0) : ℝ × ℝ × ℝ × ℝ) ∈ U := hCU ⟨(s, q), ⟨hs, hq⟩, rfl⟩
    have e : E (s, q.1, q.2, 0) = (s, κ (s, q)) := by simp [hE, hπ]
    rw [hσs s hs, ← e, hΨin τ _ ⟨_, hr, rfl⟩, hgE _ hr, hT]
    simp only [shrink_square hη (Ico_subset_Icc_self (hαm τ)) hq, hE, hπ, zero_smul, add_zero]
    rfl

end RibbonGraphB.Exists

end
