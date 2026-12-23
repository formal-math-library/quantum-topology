/-
The change of height that presses a band of heights onto a level varying over the plane.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.MotionDeformable
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The squash of a band of heights

Over a point `x` of the plane of the depth and the place across, the heights of a band are moved
linearly, by the small factor `ε`, about a level `τ x` inside the band, in the proportion `κ x`;
in two margins of the band this is blended with the identity.  The new height increases with the
old one, so this is a change of the height alone: curves in the band follow the graph of `τ`.

## Main definitions

* `FieldTheoryResults.Orbifold.bandWeight`: one on the middle of a band, zero off it.
* `FieldTheoryResults.Orbifold.bandSquash`: the new height.

## Main results

* `FieldTheoryResults.Orbifold.hasDerivAt_bandSquash_pos`: it increases with the old height.
* `FieldTheoryResults.Orbifold.bandSquash_mem`: it keeps the band.
* `FieldTheoryResults.Orbifold.exists_stairProfile`: a level that climbs in steps to one maximum.
* `FieldTheoryResults.Orbifold.exists_heightMotion`: a change of the height as a motion of the cube.
-/

open Set Filter Topology RibbonGraphB
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- **The weight of a band**: one between `a` and `b`, zero outside `p` and `q`. -/
def bandWeight (p a b q T : ℝ) : ℝ :=
  Real.smoothTransition ((T - p) / (a - p)) * Real.smoothTransition ((q - T) / (q - b))

/-- **The squash of a band** onto the level `τ` with the factor `ε`, in the proportion `κ`. -/
def bandSquash (p a b q ε : ℝ) (κ τ : ℝ × ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  x.2.2 + κ (x.1, x.2.1) * bandWeight p a b q x.2.2 *
    (τ (x.1, x.2.1) + ε * (x.2.2 - (p + q) / 2) - x.2.2)

variable {p a b q ε : ℝ} {κ τ : ℝ × ℝ → ℝ}

/-- The weight is between zero and one. -/
theorem bandWeight_mem (T : ℝ) : bandWeight p a b q T ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- The weight is one in the middle of the band. -/
theorem bandWeight_eq_one (hpa : p < a) (hbq : b < q) {T : ℝ} (hT : T ∈ Icc a b) :
    bandWeight p a b q T = 1 := by
  rw [bandWeight, Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.2 hpa)).2 (by linarith [hT.1])),
    Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hbq)).2 (by linarith [hT.2])),
    one_mul]

/-- The weight is zero off the band. -/
theorem bandWeight_eq_zero (hpa : p < a) (hbq : b < q) {T : ℝ} (hT : T ∉ Ioo p q) :
    bandWeight p a b q T = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hT
  rcases hT with h | h
  · rw [bandWeight, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
  · rw [bandWeight, Real.smoothTransition.zero_of_nonpos (x := (q - T) / (q - b))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]

/-- The weight is smooth. -/
theorem contDiff_bandWeight (p a b q : ℝ) : ContDiff ℝ ∞ (bandWeight p a b q) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

/-- The squash is smooth. -/
theorem contDiff_bandSquash (hκ : ContDiff ℝ ∞ κ) (hτ : ContDiff ℝ ∞ τ) :
    ContDiff ℝ ∞ (bandSquash p a b q ε κ τ) :=
  have hT : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.2.2 := contDiff_snd.comp contDiff_snd
  have hx : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => (x.1, x.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  hT.add (((hκ.comp hx).mul ((contDiff_bandWeight p a b q).comp hT)).mul
    (((hτ.comp hx).add (contDiff_const.mul (hT.sub contDiff_const))).sub hT))

/-- The squash does nothing off the band or where the proportion is zero. -/
theorem bandSquash_eq_self (hpa : p < a) (hbq : b < q) {x : ℝ × ℝ × ℝ}
    (h : x.2.2 ∉ Ioo p q ∨ κ (x.1, x.2.1) = 0) : bandSquash p a b q ε κ τ x = x.2.2 := by
  rcases h with h | h
  · simp [bandSquash, bandWeight_eq_zero hpa hbq h]
  · simp [bandSquash, h]

/-- In the middle of the band at full proportion it is linear about the level. -/
theorem bandSquash_eq_level (hpa : p < a) (hbq : b < q) {x : ℝ × ℝ × ℝ}
    (hT : x.2.2 ∈ Icc a b) (hk : κ (x.1, x.2.1) = 1) :
    bandSquash p a b q ε κ τ x = τ (x.1, x.2.1) + ε * (x.2.2 - (p + q) / 2) := by
  rw [bandSquash, bandWeight_eq_one hpa hbq hT, hk]
  ring

/-- A monotone step has no derivative outside the unit interval. -/
theorem deriv_smoothTransition_eq_zero {y : ℝ} (h : y < 0 ∨ 1 < y) :
    deriv Real.smoothTransition y = 0 := by
  rcases h with h | h
  · refine ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [eventually_lt_nhds h] with z hz
    exact Real.smoothTransition.zero_of_nonpos hz.le
  · refine ((hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [eventually_gt_nhds h] with z hz
    exact Real.smoothTransition.one_of_one_le hz.le

/-- **The squash increases with the height** when the level keeps a margin from the ends of the
middle of the band. -/
theorem hasDerivAt_bandSquash_pos (hpa : p < a) (hab : a ≤ b) (hbq : b < q) (hε : 0 < ε)
    (hε' : ε ≤ 1) (hκ : ∀ y, κ y ∈ Icc (0 : ℝ) 1)
    (hτ : ∀ y, κ y ≠ 0 → τ y ∈ Icc (a + ε * (q - p)) (b - ε * (q - p))) (d u T : ℝ) :
    ∃ D, 0 < D ∧ HasDerivAt (fun s => bandSquash p a b q ε κ τ (d, u, s)) D T := by
  set k := κ (d, u)
  set t := τ (d, u)
  have hs : ∀ y, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition y) y := fun y =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero y).hasDerivAt
  set A := deriv Real.smoothTransition ((T - p) / (a - p))
  set B := deriv Real.smoothTransition ((q - T) / (q - b))
  set f := Real.smoothTransition ((T - p) / (a - p)) with hf
  set f' := Real.smoothTransition ((q - T) / (q - b)) with hf'
  have hw : HasDerivAt (bandWeight p a b q) (A * (1 / (a - p)) * f' + f * (B * (-1 / (q - b)))) T :=
    ((hs _).comp T (((hasDerivAt_id T).sub_const p).div_const _)).mul
      ((hs _).comp T (((hasDerivAt_id T).const_sub q).div_const _))
  have hl : HasDerivAt (fun s => t + ε * (s - (p + q) / 2) - s) (ε * 1 - 1) T :=
    ((((hasDerivAt_id T).sub_const _).const_mul ε).const_add t).sub (hasDerivAt_id T)
  have hS := (hasDerivAt_id T).add ((hw.const_mul k).mul hl)
  refine ⟨_, ?_, hS⟩
  have hwm := bandWeight_mem (p := p) (a := a) (b := b) (q := q) T
  set w := bandWeight p a b q T
  set l := t + ε * (T - (p + q) / 2) - T with hl'
  have hA : 0 ≤ A := Real.smoothTransition.monotone.deriv_nonneg
  have hB : 0 ≤ B := Real.smoothTransition.monotone.deriv_nonneg
  have hk := hκ (d, u)
  have hkey : k ≠ 0 → 0 ≤ A * l ∧ B * l ≤ 0 := fun hk0 => by
    obtain ⟨ht, ht'⟩ := hτ (d, u) hk0
    have hqp : 0 < q - p := by linarith
    constructor
    · rcases em (T ∈ Icc p a) with ⟨h₁, h₂⟩ | h
      · refine mul_nonneg hA ?_
        nlinarith
      · rw [show A = 0 from deriv_smoothTransition_eq_zero ?_, zero_mul]
        rw [mem_Icc, not_and_or, not_le, not_le] at h
        exact h.imp (fun h => div_neg_of_neg_of_pos (by linarith) (by linarith))
          fun h => (one_lt_div (by linarith)).2 (by linarith)
    · rcases em (T ∈ Icc b q) with ⟨h₁, h₂⟩ | h
      · refine mul_nonpos_of_nonneg_of_nonpos hB ?_
        nlinarith
      · rw [show B = 0 from deriv_smoothTransition_eq_zero ?_, zero_mul]
        rw [mem_Icc, not_and_or, not_le, not_le] at h
        exact h.symm.imp (fun h => div_neg_of_neg_of_pos (by linarith) (by linarith))
          fun h => (one_lt_div (by linarith)).2 (by linarith)
  have hmain : 0 < 1 + k * w * (ε * 1 - 1) := by
    nlinarith [mul_le_one₀ hk.2 hwm.1 hwm.2, mul_nonneg hk.1 hwm.1]
  have hrest : 0 ≤ k * (A * (1 / (a - p)) * f' + f * (B * (-1 / (q - b)))) * l := by
    rcases eq_or_ne k 0 with h0 | h0
    · simp [h0]
    obtain ⟨h₁, h₂⟩ := hkey h0
    have e : k * (A * (1 / (a - p)) * f' + f * (B * (-1 / (q - b)))) * l =
        k * f' / (a - p) * (A * l) + k * f / (q - b) * (-(B * l)) := by ring
    rw [e]
    exact add_nonneg (mul_nonneg (div_nonneg (mul_nonneg hk.1 (Real.smoothTransition.nonneg _))
      (by linarith)) h₁) (mul_nonneg (div_nonneg (mul_nonneg hk.1
        (Real.smoothTransition.nonneg _)) (by linarith)) (by linarith))
  linarith

/-- The squash is strictly increasing in the height. -/
theorem strictMono_bandSquash (hpa : p < a) (hab : a ≤ b) (hbq : b < q) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hκ : ∀ y, κ y ∈ Icc (0 : ℝ) 1)
    (hτ : ∀ y, κ y ≠ 0 → τ y ∈ Icc (a + ε * (q - p)) (b - ε * (q - p))) (d u : ℝ) :
    StrictMono fun s => bandSquash p a b q ε κ τ (d, u, s) :=
  strictMono_of_deriv_pos fun T => by
    obtain ⟨D, hD, h⟩ := hasDerivAt_bandSquash_pos hpa hab hbq hε hε' hκ hτ d u T
    exact h.deriv.symm ▸ hD

/-- **The squash keeps the band.** -/
theorem bandSquash_mem (hpa : p < a) (hab : a ≤ b) (hbq : b < q) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hκ : ∀ y, κ y ∈ Icc (0 : ℝ) 1)
    (hτ : ∀ y, κ y ≠ 0 → τ y ∈ Icc (a + ε * (q - p)) (b - ε * (q - p))) {x : ℝ × ℝ × ℝ}
    (hx : x.2.2 ∈ Ioo p q) : bandSquash p a b q ε κ τ x ∈ Ioo p q := by
  have hm := strictMono_bandSquash hpa hab hbq hε hε' hκ hτ x.1 x.2.1
  have hend : ∀ T, T ∉ Ioo p q → bandSquash p a b q ε κ τ (x.1, x.2.1, T) = T := fun T hT =>
    bandSquash_eq_self hpa hbq (x := (x.1, x.2.1, T)) (.inl hT)
  exact ⟨(hend p (by simp)).symm.trans_lt (hm hx.1), (hm hx.2).trans_eq (hend q (by simp))⟩

/-- **The profile of a staircase**: it climbs from `lo` to its maximum at `m`, resting about the
places `c i`, falls to `hi`, and is constant outside. -/
theorem exists_stairProfile {ι : Type*} [Fintype ι] (c : ι → ℝ) {lo m hi r r' : ℝ} (hlo : lo < m)
    (hhi : m < hi) (hr : 0 < r) (hr' : r < r') (hc : ∀ i, r' ≤ |m - c i|) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ u, φ u ∈ Icc (-1 : ℝ) 1) ∧
      (∀ i, ∀ u, |u - c i| ≤ r → deriv φ u = 0) ∧
      (∀ u, u ≤ lo ∨ hi ≤ u → deriv φ u = 0) ∧
      (∀ u ∈ Icc lo m, 0 ≤ deriv φ u) ∧ (∀ u ∈ Icc m hi, deriv φ u ≤ 0) ∧
      (∀ u ∈ Ioo lo m, (∀ i, r' ≤ |u - c i|) → 0 < deriv φ u) ∧
      (∀ u ∈ Ioo m hi, (∀ i, r' ≤ |u - c i|) → deriv φ u < 0) ∧
      deriv φ m = 0 ∧ deriv (deriv φ) m < 0 := by
  set st := Real.smoothTransition
  have hd : 0 < r' ^ 2 - r ^ 2 := by nlinarith
  set q : ℝ → ℝ := fun u => ∏ i, st (((u - c i) ^ 2 - r ^ 2) / (r' ^ 2 - r ^ 2))
  set e : ℝ → ℝ := fun u => st ((u - lo) / (m - lo)) * st ((hi - u) / (hi - m))
  set ψ : ℝ → ℝ := fun u => (m - u) * (q u * e u) with hψ
  have hq : ContDiff ℝ ∞ q := contDiff_prod fun i _ => Real.smoothTransition.contDiff.comp
    ((((contDiff_id.sub contDiff_const).pow 2).sub contDiff_const).div_const _)
  have he : ContDiff ℝ ∞ e :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hψs : ContDiff ℝ ∞ ψ := (contDiff_const.sub contDiff_id).mul (hq.mul he)
  have hq0 : ∀ u, 0 ≤ q u := fun u => Finset.prod_nonneg fun i _ => Real.smoothTransition.nonneg _
  have he0 : ∀ u, 0 ≤ e u := fun u =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hqp : ∀ u, (∀ i, r' ≤ |u - c i|) → 0 < q u := fun u hu => Finset.prod_pos fun i _ => by
    refine Real.smoothTransition.pos_of_pos (div_pos ?_ hd)
    nlinarith [hu i, sq_abs (u - c i)]
  have hep : ∀ u ∈ Ioo lo hi, 0 < e u := fun u hu => mul_pos
    (Real.smoothTransition.pos_of_pos (div_pos (by linarith [hu.1]) (by linarith)))
    (Real.smoothTransition.pos_of_pos (div_pos (by linarith [hu.2]) (by linarith)))
  set F : ℝ → ℝ := fun u => ∫ v in lo..u, ψ v
  have hF : ∀ u, HasDerivAt F (ψ u) u := fun u =>
    (hψs.continuous.integral_hasStrictDerivAt lo u).hasDerivAt
  have hFd : deriv F = ψ := funext fun u => (hF u).deriv
  have hFs : ContDiff ℝ ∞ F :=
    contDiff_infty_iff_deriv.2 ⟨fun u => (hF u).differentiableAt, hFd ▸ hψs⟩
  have hout : ∀ u, u ≤ lo ∨ hi ≤ u → ψ u = 0 := fun u hu => by
    simp only [hψ, e, st]
    rcases hu with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (x := (u - lo) / (m - lo))
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
      ring
    · rw [Real.smoothTransition.zero_of_nonpos (x := (hi - u) / (hi - m))
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
      ring
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := lo) (b := hi)).exists_bound_of_continuousOn
    hFs.continuous.continuousOn
  have hlh : lo ≤ hi := by linarith
  have hbound : ∀ u, |F u| ≤ M := fun u => by
    rcases le_or_gt u lo with h | h
    · refine le_trans (le_of_eq ?_) (hM lo (left_mem_Icc.2 hlh))
      have e₀ : F u = 0 := (intervalIntegral.integral_congr fun v hv => hout v (.inl
        ((uIcc_of_ge h).subset hv).2)).trans intervalIntegral.integral_zero
      have e₁ : F lo = 0 := intervalIntegral.integral_same
      simp [e₀, e₁]
    rcases le_or_gt u hi with h' | h'
    · exact hM u ⟨h.le, h'⟩
    · refine le_trans (le_of_eq ?_) (hM hi (right_mem_Icc.2 hlh))
      have hi' : ∀ x y, IntervalIntegrable ψ MeasureTheory.volume x y :=
        hψs.continuous.intervalIntegrable
      have e₀ : ∫ v in hi..u, ψ v = 0 := (intervalIntegral.integral_congr fun v hv => hout v (.inr
        ((uIcc_of_le h'.le).subset hv).1)).trans intervalIntegral.integral_zero
      rw [Real.norm_eq_abs, show F u = F hi + ∫ v in hi..u, ψ v from
        (intervalIntegral.integral_add_adjacent_intervals (hi' _ _) (hi' _ _)).symm, e₀, add_zero]
  have hM1 : 0 < M + 1 := by linarith [abs_nonneg (F lo), hbound lo]
  refine ⟨fun u => F u / (M + 1), hFs.div_const _, fun u => ?_, ?_⟩
  · rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hM1, div_le_one hM1]
    linarith [hbound u]
  have hderiv : deriv (fun u => F u / (M + 1)) = fun u => ψ u / (M + 1) :=
    funext fun u => ((hF u).div_const _).deriv
  simp only [hderiv]
  refine ⟨fun i u hu => ?_, fun u hu => by rw [hout u hu, zero_div], fun u hu => ?_, fun u hu => ?_,
    fun u hu hu' => ?_, fun u hu hu' => ?_, by simp [hψ], ?_⟩
  · have : q u = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs (u - c i), abs_nonneg (u - c i)])
        hd.le))
    simp [hψ, this]
  · exact div_nonneg (mul_nonneg (by linarith [hu.2]) (mul_nonneg (hq0 u) (he0 u))) hM1.le
  · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [hu.1])
      (mul_nonneg (hq0 u) (he0 u))) hM1.le
  · exact div_pos (mul_pos (by linarith [hu.2])
      (mul_pos (hqp u hu') (hep u ⟨hu.1, hu.2.trans hhi⟩))) hM1
  · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [hu.1])
      (mul_pos (hqp u hu') (hep u ⟨hlo.trans hu.1, hu.2⟩))) hM1
  · have hg : DifferentiableAt ℝ (fun u => q u * e u) m :=
      (hq.mul he).differentiable (by simp) m
    have h : HasDerivAt ψ ((-1) * (q m * e m) + (m - m) * deriv (fun u => q u * e u) m) m :=
      ((hasDerivAt_id m).const_sub m).mul hg.hasDerivAt
    rw [(h.div_const _).deriv, sub_self, zero_mul, add_zero, neg_one_mul]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (hqp m hc) (hep m ⟨hlo, hhi⟩))) hM1

/-- **A change of the height is a motion of the cube**: a height that increases with the old one
is reached by linear blending, through diffeomorphisms that keep depth and place across and rest
where the height does not change. -/
theorem exists_heightMotion {S : ℝ × ℝ × ℝ → ℝ} (hS : ContDiff ℝ ∞ S)
    (hpos : ∀ d u T, ∃ D, 0 < D ∧ HasDerivAt (fun s => S (d, u, s)) D T) {K : Set (ℝ × ℝ × ℝ)}
    (hid : ∀ x ∉ K, S x = x.2.2) :
    ∃ G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧
      (∀ x, G 0 x = x) ∧ (∀ t, ∀ x ∉ K, G t x = x) ∧ (∀ t, Function.Injective (G t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
        (fderiv ℝ (G t) x (0, 0, 1))) ∧
      (∀ x, G 1 x = (x.1, x.2.1, S x)) ∧
      ∀ x v, (fderiv ℝ (G 1) x v).2.2 = fderiv ℝ S x v := by
  set lam : ℝ → ℝ := fun t => Real.smoothTransition t with hl
  set H : ℝ → ℝ × ℝ × ℝ → ℝ := fun t x => (1 - lam t) * x.2.2 + lam t * S x with hH
  have hT : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.2.2 := contDiff_snd.comp contDiff_snd
  have hHs : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2 :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      (hT.comp contDiff_snd)).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (hS.comp contDiff_snd))
  have hHt : ∀ t, ContDiff ℝ ∞ (H t) := fun t => (contDiff_const.mul hT).add (contDiff_const.mul hS)
  have hd : ∀ t d u T, ∃ D, 0 < D ∧ HasDerivAt (fun s => H t (d, u, s)) D T := fun t d u T => by
    obtain ⟨D, hD, h⟩ := hpos d u T
    refine ⟨(1 - lam t) * 1 + lam t * D, ?_, ((hasDerivAt_id T).const_mul _).add (h.const_mul _)⟩
    rcases (Real.smoothTransition.le_one t).lt_or_eq with ht | ht
    · nlinarith [Real.smoothTransition.nonneg t]
    · simp [hl, ht, hD]
  have hder : ∀ t x v, fderiv ℝ (fun x : ℝ × ℝ × ℝ => (x.1, x.2.1, H t x)) x v =
      (v.1, v.2.1, fderiv ℝ (H t) x v) := fun t x v => by
    rw [(hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp x hasFDerivAt_snd).prodMk
      ((hHt t).differentiable (by simp) x).hasFDerivAt)).fderiv
      (f := fun x : ℝ × ℝ × ℝ => (x.1, x.2.1, H t x))]
    rfl
  refine ⟨fun t x => (x.1, x.2.1, H t x),
    (contDiff_fst.comp contDiff_snd).prodMk ((contDiff_fst.comp
      (contDiff_snd.comp contDiff_snd)).prodMk hHs),
    fun x => by simp [hH, hl], fun t x hx => ?_, fun t x y e => ?_, fun t x => ?_,
    fun x => by simp [hH, hl], fun x v => ?_⟩
  · simp [hH, hid x hx, ← add_mul]
  · simp only [Prod.mk.injEq] at e
    obtain ⟨e₁, e₂, e₃⟩ := e
    have hm : StrictMono fun s => H t (x.1, x.2.1, s) := strictMono_of_deriv_pos fun T => by
      obtain ⟨D, hD, h⟩ := hd t x.1 x.2.1 T
      exact h.deriv.symm ▸ hD
    refine Prod.ext e₁ (Prod.ext e₂ (hm.injective (show H t (x.1, x.2.1, x.2.2) =
      H t (x.1, x.2.1, y.2.2) from ?_)))
    conv_rhs => rw [e₁, e₂]
    exact e₃
  · obtain ⟨D, hD, h⟩ := hd t x.1 x.2.1 x.2.2
    have hu : fderiv ℝ (H t) x (0, 0, 1) = D := by
      refine HasDerivAt.unique (f := fun s => H t (x.1, x.2.1, s)) ?_ h
      exact (((hHt t).differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt x.2.2
        ((hasDerivAt_const x.2.2 x.1).prodMk
          ((hasDerivAt_const x.2.2 x.2.1).prodMk (hasDerivAt_id x.2.2)))
    rw [hder, hder, hder, hu]
    simp [det3, hD]
  · rw [hder]
    exact congrArg (fun f => fderiv ℝ f x v) (funext fun y => by simp [hH, hl])

end FieldTheoryResults.Orbifold

end
