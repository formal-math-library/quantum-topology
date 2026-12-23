/-
Turns of a framing along a line traded for kinks, in tube coordinates.
-/
import Canon.Bridge.Proofs.Skein.Marked.Frames
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Reversal
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Kinks in place of turns, in tube coordinates

In the coordinates `(t, x, y)` of a tube about an arc, `y` being the height, a strip along the
middle line is given by a direction across it.  Any number of full turns of this direction about
the line is deformed, in small windows and with everything else fixed, to curls with horizontal
direction.  Each window carries the family of the line kink.

## Main results

* `Skein.MarkedBridge.exists_kinks`: the deformation.
-/

noncomputable section

open Set Filter Function Canon.Skein
open Canon.Skein.LineKink (Space axis IsLocalFamily oneTurn turnSign twistFrame)
open scoped ContDiff Topology Real

namespace Skein.MarkedBridge

/-- The tube coordinates of a point of the window space. -/
def tubeVec (p : Space) : ℝ × ℝ × ℝ := (p 1, p 0, p 2)

/-- The cross product of two vectors of the window space, in tube coordinates. -/
def tubeCross (d v : Space) : ℝ × ℝ × ℝ :=
  (d 2 * v 0 - d 0 * v 2, d 1 * v 2 - d 2 * v 1, d 0 * v 1 - d 1 * v 0)

/-- A vector and its cross product with an independent one are independent. -/
theorem linearIndependent_tubeCross {d v : Space} (h : LinearIndependent ℝ ![d, v]) :
    LinearIndependent ℝ ![tubeVec d, tubeCross d v] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro a b e
  simp only [tubeVec, tubeCross, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero] at e
  obtain ⟨e1, e0, e2⟩ := e
  have hd : d ≠ 0 := fun hd => one_ne_zero (h 1 0 (by simp [hd])).1
  have hc : tubeCross d v ≠ 0 := fun hc => hd <| by
    simp only [tubeCross, Prod.mk_eq_zero] at hc
    obtain ⟨h1, h0, h2⟩ := hc
    ext i
    have := (h (v i) (-d i) (by
      ext j
      fin_cases i <;> fin_cases j <;> simp <;> linarith)).2
    simpa using this
  have hb : b = 0 := by
    have : b * ((d 2 * v 0 - d 0 * v 2) ^ 2 + (d 1 * v 2 - d 2 * v 1) ^ 2 +
        (d 0 * v 1 - d 1 * v 0) ^ 2) = 0 := by
      linear_combination (d 2 * v 0 - d 0 * v 2) * e1 + (d 1 * v 2 - d 2 * v 1) * e0 +
        (d 0 * v 1 - d 1 * v 0) * e2
    refine (mul_eq_zero.1 this).resolve_right fun hsum => hc ?_
    have s1 := sq_nonneg (d 2 * v 0 - d 0 * v 2)
    have s0 := sq_nonneg (d 1 * v 2 - d 2 * v 1)
    have s2 := sq_nonneg (d 0 * v 1 - d 1 * v 0)
    have z1 : (d 2 * v 0 - d 0 * v 2) ^ 2 = 0 := by linarith
    have z0 : (d 1 * v 2 - d 2 * v 1) ^ 2 = 0 := by linarith
    have z2 : (d 0 * v 1 - d 1 * v 0) ^ 2 = 0 := by linarith
    simp only [tubeCross, sq_eq_zero_iff] at z1 z0 z2 ⊢
    simp [z1, z0, z2]
  subst hb
  refine ⟨?_, rfl⟩
  by_contra ha
  refine hd ?_
  ext i
  fin_cases i <;> simp only [zero_mul, add_zero, mul_eq_zero, ha, false_or] at e1 e0 e2 <;>
    simp [e1, e0, e2]

/-- The positions of the windows. -/
def windowCentre (a r : ℝ) {N : ℕ} (i : Fin N) : ℝ := a + (2 * i + 1) * r

/-- **Turns traded for kinks.**  For a number `k` of turns, an interval `(a, b)` and `η > 0`:
an angle `T` which is `0` before the interval and `k` turns after it, and a family of curves `C`
with fields `M`, independent of the velocities, which is the line with direction turned by `T`
at the first stage, has horizontal independent shadows at the last, is fixed outside the
interval and `η`-near the line. -/
theorem exists_kinks {a b η : ℝ} (hab : a < b) (hη : 0 < η) (k : ℤ) :
    ∃ (C M : ℝ × ℝ → ℝ × ℝ × ℝ) (T : ℝ → ℝ),
      ContDiff ℝ ∞ C ∧ ContDiff ℝ ∞ M ∧ ContDiff ℝ ∞ T ∧
      (∀ t ≤ a, T t = 0) ∧ (∀ t, b ≤ t → T t = k * (2 * π)) ∧
      (∀ t, C (0, t) = (t, 0, 0) ∧ M (0, t) = (0, Real.cos (T t), Real.sin (T t))) ∧
      (∀ s t, t ∉ Ioo a b → C (s, t) = (t, 0, 0) ∧ M (s, t) = (0, 1, 0)) ∧
      (∀ s t, t ∈ Ioo a b → (C (s, t)).1 ∈ Ioo a b) ∧
      (∀ s t, |(C (s, t)).2.1| < η ∧ |(C (s, t)).2.2| < η) ∧
      (∀ s, Injective fun t => C (s, t)) ∧
      (∀ s t, LinearIndependent ℝ ![deriv (fun u => C (s, u)) t, M (s, t)]) ∧
      ∀ t, (M (1, t)).2.2 = 0 ∧ (deriv (fun u => C (1, u)) t).1 * (M (1, t)).2.1 -
        (deriv (fun u => C (1, u)) t).2.1 * (M (1, t)).1 ≠ 0 := by
  obtain ⟨β, hβ, hβ0, hβ1⟩ := LineKink.exists_turn_family (decide (k < 0))
  set N := k.natAbs
  set r := min η ((b - a) / (2 * N + 2)) with hrdef
  have hr : 0 < r := lt_min hη (div_pos (by linarith) (by positivity))
  set c : Fin N → ℝ := windowCentre a r
  set σ : Fin N → ℝ → ℝ := fun i t => (t - c i) / r
  have hσs : ∀ i, ContDiff ℝ ∞ (σ i) := fun i => (contDiff_id.sub contDiff_const).div_const r
  have hσeq : ∀ i t, t = c i + r * σ i t := fun i t => by
    simp only [σ]; field_simp; ring
  have hwin : ∀ i t, |σ i t| < 1 ↔ t ∈ Ioo (c i - r) (c i + r) := fun i t => by
    simp only [σ, abs_div, abs_of_pos hr, div_lt_one hr, abs_lt, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hsub : ∀ i, Ioo (c i - r) (c i + r) ⊆ Ioo a b := fun i t ht => by
    have hi : (i : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have hrb : r * (2 * N + 2) ≤ b - a :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    simp only [c, windowCentre, mem_Ioo] at ht
    constructor <;> nlinarith [mul_nonneg hi0 hr.le, mul_le_mul_of_nonneg_left hi hr.le]
  have huniq : ∀ i j t, |σ i t| < 1 → |σ j t| < 1 → i = j := by
    intro i j t hi hj
    rw [hwin] at hi hj
    simp only [c, windowCentre, mem_Ioo] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_left h' hr.le]
    · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_left h' hr.le]
  have hβs : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (fun u => (β (p.1, u)).1) p.2 := by
    have hd : ∀ p : ℝ × ℝ, deriv (fun u => (β (p.1, u)).1) p.2 =
        fderiv ℝ (fun q => (β q).1) p (0, 1) := fun p => by
      have hl : HasDerivAt (fun u : ℝ => ((p.1, u) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) p.2 :=
        HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2)
      exact ((hβ.smooth.fst.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hl).deriv
    simp only [hd]
    exact (hβ.smooth.fst.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let dβ : ℝ → ℝ → Space := fun s x => deriv (fun u => (β (s, u)).1) x
  let Ct : Fin N → ℝ × ℝ → ℝ × ℝ × ℝ := fun i p =>
    r • tubeVec ((β (p.1, σ i p.2)).1 - axis (σ i p.2))
  let Mt : Fin N → ℝ × ℝ → ℝ × ℝ × ℝ := fun i p =>
    tubeCross (dβ p.1 (σ i p.2)) (β (p.1, σ i p.2)).2 - (0, 1, 0)
  let C : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.2, 0, 0) + ∑ i, Ct i p
  let M : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (0, 1, 0) + ∑ i, Mt i p
  let T : ℝ → ℝ := fun t => ∑ i, -turnSign (decide (k < 0)) * oneTurn (σ i t)
  have haxis : ∀ x, deriv (fun u => axis u) x = (EuclideanSpace.single 1 1 : Space) := fun x => by
    refine HasDerivAt.deriv (LineKink.hasDerivAt_of_coords fun j => ?_)
    fin_cases j <;> simp [axis, hasDerivAt_const, hasDerivAt_id']
  -- away from its middle half a window changes nothing
  have hfarC : ∀ i s t, 1 / 2 ≤ |σ i t| → Ct i (s, t) = 0 := fun i s t h => by
    simp [Ct, hβ.standard s _ h, tubeVec]
  have hfarM : ∀ i s t, 1 / 2 < |σ i t| → Mt i (s, t) = 0 := fun i s t h => by
    have hd : dβ s (σ i t) = EuclideanSpace.single 1 1 := by
      rw [← haxis (σ i t)]
      refine EventuallyEq.deriv_eq ?_
      filter_upwards [(continuous_abs.tendsto _).eventually (eventually_gt_nhds h)] with u hu
      exact congrArg Prod.fst (hβ.standard s u hu.le)
    simp [Mt, hd, hβ.standard s _ h.le, tubeCross, LineKink.axis, vertical]
  have hone : ∀ i s t, |σ i t| < 1 → C (s, t) = (c i, 0, 0) + r • tubeVec (β (s, σ i t)).1 ∧
      M (s, t) = tubeCross (dβ s (σ i t)) (β (s, σ i t)).2 := by
    intro i s t ht
    have hoff : ∀ j, j ≠ i → 1 ≤ |σ j t| := fun j hj =>
      not_lt.1 fun h => hj (huniq j i t h ht)
    simp only [C, M]
    rw [Finset.sum_eq_single i (fun j _ hj => hfarC j s t (by linarith [hoff j hj]))
      (fun h => absurd (Finset.mem_univ i) h),
      Finset.sum_eq_single i (fun j _ hj => hfarM j s t (by linarith [hoff j hj]))
      (fun h => absurd (Finset.mem_univ i) h)]
    refine ⟨?_, add_sub_cancel _ _⟩
    have := hσeq i t
    simp [Ct, tubeVec, axis, Prod.ext_iff]
    linarith
  have hnone : ∀ s t, (∀ i, 1 ≤ |σ i t|) → C (s, t) = (t, 0, 0) ∧ M (s, t) = (0, 1, 0) := by
    intro s t h
    simp only [C, M]
    rw [Finset.sum_eq_zero fun i _ => hfarC i s t (by linarith [h i]),
      Finset.sum_eq_zero fun i _ => hfarM i s t (by linarith [h i])]
    simp
  have hcases : ∀ t, (∃ i, |σ i t| < 1) ∨ ∀ i, 1 ≤ |σ i t| := fun t =>
    (em _).imp_right fun h i => not_lt.1 fun h' => h ⟨i, h'⟩
  have hbox : ∀ i s t, |σ i t| < 1 → ∀ j, |(β (s, σ i t)).1 j| < 1 := fun i s t h =>
    (hβ.mem_box_iff s _).2 h
  have hfirst : ∀ i s t, |σ i t| < 1 → (C (s, t)).1 ∈ Ioo (c i - r) (c i + r) := by
    intro i s t h
    rw [(hone i s t h).1]
    obtain ⟨h1, h2⟩ := abs_lt.1 (hbox i s t h 1)
    simp only [tubeVec, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_Ioo]
    constructor <;> nlinarith
  have hderiv : ∀ i s t, |σ i t| < 1 →
      deriv (fun u => C (s, u)) t = tubeVec (dβ s (σ i t)) := by
    intro i s t h
    have e : (fun u => C (s, u)) =ᶠ[𝓝 t] fun u => (c i, 0, 0) + r • tubeVec (β (s, σ i u)).1 := by
      filter_upwards [((hσs i).continuous.abs.tendsto t).eventually (eventually_lt_nhds h)]
        with u hu
      exact (hone i s u hu).1
    rw [e.deriv_eq]
    have hb : HasDerivAt (fun u => (β (s, u)).1) (dβ s (σ i t)) (σ i t) :=
      ((hβ.smooth.fst.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
        _).hasDerivAt
    have hσd : HasDerivAt (σ i) r⁻¹ t := by
      simpa [σ, div_eq_mul_inv] using ((hasDerivAt_id t).sub_const (c i)).mul_const r⁻¹
    have hj : ∀ j : Fin 3, HasDerivAt (fun u => (β (s, σ i u)).1 j)
        (dβ s (σ i t) j * r⁻¹) t := fun j =>
      (((EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ hb).comp t hσd)
    refine ((HasDerivAt.prodMk (hj 1) (HasDerivAt.prodMk (hj 0) (hj 2))).const_smul r
      |>.const_add (c i, 0, 0)).deriv.trans ?_
    simp [tubeVec]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  have hderiv0 : ∀ s t, (∀ i, 1 ≤ |σ i t|) → deriv (fun u => C (s, u)) t = (1, 0, 0) := by
    intro s t h
    have e : (fun u => C (s, u)) =ᶠ[𝓝 t] fun u => (u, 0, 0) := by
      filter_upwards [eventually_all.2 fun i => ((hσs i).continuous.abs.tendsto t).eventually
        (eventually_gt_nhds (show (1 : ℝ) / 2 < |σ i t| by linarith [h i]))] with u hu
      show (u, (0 : ℝ), (0 : ℝ)) + ∑ i, Ct i (s, u) = _
      rw [Finset.sum_eq_zero fun i _ => hfarC i s u (hu i).le, add_zero]
    rw [e.deriv_eq]
    exact (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t ((0 : ℝ), (0 : ℝ)))).deriv
  have hTfar : ∀ i t, 1 ≤ |σ i t| → ∃ m : ℤ,
      -turnSign (decide (k < 0)) * oneTurn (σ i t) = m * (2 * π) := by
    intro i t h
    have hs : ∃ m : ℤ, -turnSign (decide (k < 0)) = (m : ℝ) := by
      cases decide (k < 0)
      exacts [⟨1, by simp [turnSign]⟩, ⟨-1, by simp [turnSign]⟩]
    obtain ⟨m, hm⟩ := hs
    rcases le_abs'.1 h with h | h
    · exact ⟨0, by simp [LineKink.oneTurn_of_le (show σ i t ≤ -(1 / 2) by linarith)]⟩
    · exact ⟨m, by rw [hm, LineKink.oneTurn_of_ge (by linarith)]⟩
  refine ⟨C, M, T, ?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_, fun t => ?_, fun s t ht => ?_,
    fun s t ht => ?_, fun s t => ?_, fun s x y e => ?_, fun s t => ?_, fun t => ?_⟩
  · refine (contDiff_snd.prodMk contDiff_const).add (ContDiff.sum fun i _ => ?_)
    have h1 : ∀ j : Fin 3, ContDiff ℝ ∞
        fun p : ℝ × ℝ => ((β (p.1, σ i p.2)).1 - axis (σ i p.2)) j := fun j => by
      have := (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp
        (hβ.smooth.fst.comp (contDiff_fst.prodMk ((hσs i).comp contDiff_snd)))
      refine this.sub ?_
      fin_cases j <;> simp [axis] <;> first | exact contDiff_const | exact (hσs i).comp contDiff_snd
    exact ((h1 1).prodMk ((h1 0).prodMk (h1 2))).const_smul r
  · refine contDiff_const.add (ContDiff.sum fun i _ => ?_)
    have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, σ i p.2) :=
      contDiff_fst.prodMk ((hσs i).comp contDiff_snd)
    have hd : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : ℝ × ℝ => dβ p.1 (σ i p.2) j := fun j =>
      (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp (hβs.comp hp)
    have hv : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : ℝ × ℝ => (β (p.1, σ i p.2)).2 j := fun j =>
      (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp (hβ.smooth.snd.comp hp)
    exact ((((hd 2).mul (hv 0)).sub ((hd 0).mul (hv 2))).prodMk
      ((((hd 1).mul (hv 2)).sub ((hd 2).mul (hv 1))).prodMk
        (((hd 0).mul (hv 1)).sub ((hd 1).mul (hv 0))))).sub contDiff_const
  · exact ContDiff.sum fun i _ => contDiff_const.mul (LineKink.contDiff_oneTurn.comp (hσs i))
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [LineKink.oneTurn_of_le, mul_zero]
    have hc : a + r ≤ c i := by
      simp only [c, windowCentre]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hr.le]
    simp only [σ]
    rw [div_le_iff₀ hr]
    linarith
  · have e : ∀ i : Fin N, oneTurn (σ i t) = 2 * π := fun i => LineKink.oneTurn_of_ge <| by
      have hi : (i : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
      have hrb : r * (2 * N + 2) ≤ b - a := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      simp only [σ, c, windowCentre]
      rw [le_div_iff₀ hr]
      nlinarith [mul_le_mul_of_nonneg_left hi hr.le]
    simp only [T, e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc]
    congr 1
    rcases lt_or_ge k 0 with h | h
    · simp only [h, decide_true, turnSign, cond_true]
      rw [show (N : ℝ) = ((k.natAbs : ℤ) : ℝ) by simp [N], Int.ofNat_natAbs_of_nonpos h.le]
      push_cast; ring
    · simp only [not_lt.2 h, decide_false, turnSign, cond_false]
      rw [show (N : ℝ) = ((k.natAbs : ℤ) : ℝ) by simp [N], Int.natAbs_of_nonneg h]
      ring
  · rcases hcases t with ⟨i, hi⟩ | hall
    · obtain ⟨hC, hM⟩ := hone i 0 t hi
      have hd : dβ 0 (σ i t) = EuclideanSpace.single 1 1 := by
        rw [← haxis (σ i t)]
        exact congrArg (fun f : ℝ → Space => deriv f (σ i t))
          (funext fun u => congrArg Prod.fst (hβ0 u))
      refine ⟨?_, ?_⟩
      · rw [hC, hβ0]
        have := hσeq i t
        simp [tubeVec, axis]
        linarith
      · obtain ⟨m, hm⟩ : ∃ m : ℤ,
            T t = -turnSign (decide (k < 0)) * oneTurn (σ i t) + m * (2 * π) := by
          choose m hm using fun j (hj : j ≠ i) =>
            hTfar j t (not_lt.1 fun h => hj (huniq j i t h hi))
          refine ⟨∑ j : Fin N, if hj : j ≠ i then m j hj else 0, ?_⟩
          rw [Int.cast_sum, Finset.sum_mul]
          simp only [T]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          congr 1
          rw [← Finset.sum_erase (s := Finset.univ) (a := i)]
          · exact Finset.sum_congr rfl fun j hj => by
              rw [dif_pos (Finset.ne_of_mem_erase hj), hm]
          · simp
        rw [hM, hd, hβ0, hm, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
        simp [tubeCross, twistFrame, neg_mul]
    · refine ⟨(hnone 0 t hall).1, ?_⟩
      obtain ⟨m, hm⟩ : ∃ m : ℤ, T t = m * (2 * π) := by
        choose m hm using fun i => hTfar i t (hall i)
        refine ⟨∑ i, m i, ?_⟩
        rw [Int.cast_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => hm i
      rw [(hnone 0 t hall).2, hm, Real.cos_int_mul_two_pi,
        show (m : ℝ) * (2 * π) = ((2 * m : ℤ) : ℝ) * π by push_cast; ring, Real.sin_int_mul_pi]
  · exact hnone s t fun i => not_lt.1 fun h => ht (hsub i ((hwin i t).1 h))
  · rcases hcases t with ⟨i, hi⟩ | hall
    · exact hsub i (hfirst i s t hi)
    · rw [(hnone s t hall).1]
      exact ht
  · rcases hcases t with ⟨i, hi⟩ | hall
    · rw [(hone i s t hi).1]
      simp only [tubeVec, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, zero_add, abs_mul,
        abs_of_pos hr]
      exact ⟨(mul_lt_of_lt_one_right hr (hbox i s t hi 0)).trans_le (min_le_left _ _),
        (mul_lt_of_lt_one_right hr (hbox i s t hi 2)).trans_le (min_le_left _ _)⟩
    · simp [(hnone s t hall).1, hη]
  · have key : ∀ x y, C (s, x) = C (s, y) → ∀ i, |σ i x| < 1 → x = y := by
      intro x y e i hi
      have hy : |σ i y| < 1 := by
        rcases hcases y with ⟨j, hj⟩ | hall
        · have h1 := hfirst i s x hi
          have h2 := hfirst j s y hj
          rw [← e, ← hwin] at h2
          rw [← hwin] at h1
          rwa [huniq i j _ h1 h2]
        · have h1 := hfirst i s x hi
          rw [e, (hnone s y hall).1, ← hwin] at h1
          exact h1
      rw [(hone i s x hi).1, (hone i s y hy).1, add_right_inj] at e
      have e' := smul_right_injective (ℝ × ℝ × ℝ) hr.ne' e
      have h12 : (β (s, σ i x)).1 = (β (s, σ i y)).1 := by
        simp only [tubeVec, Prod.mk.injEq] at e'
        ext j
        fin_cases j
        exacts [e'.2.1, e'.1, e'.2.2]
      have := hβ.injective s _ _ h12
      rw [hσeq i x, hσeq i y, this]
    rcases hcases x with ⟨i, hi⟩ | hallx
    · exact key x y e i hi
    rcases hcases y with ⟨i, hi⟩ | hally
    · exact (key y x e.symm i hi).symm
    · simpa [(hnone s x hallx).1, (hnone s y hally).1] using e
  · rcases hcases t with ⟨i, hi⟩ | hall
    · rw [hderiv i s t hi, (hone i s t hi).2]
      exact linearIndependent_tubeCross (hβ.independent s _)
    · rw [hderiv0 s t hall, (hnone s t hall).2, LinearIndependent.pair_iff]
      intro x y hxy
      simpa [Prod.ext_iff] using hxy
  · rcases hcases t with ⟨i, hi⟩ | hall
    · rw [hderiv i 1 t hi, (hone i 1 t hi).2, hβ1]
      have hli := hβ.independent 1 (σ i t)
      rw [hβ1, LinearIndependent.pair_iff] at hli
      refine ⟨by simp [tubeCross, vertical], fun h => ?_⟩
      simp [tubeVec, tubeCross, vertical] at h
      have h0 : dβ 1 (σ i t) 0 = 0 ∧ dβ 1 (σ i t) 1 = 0 := by
        have := sq_nonneg (dβ 1 (σ i t) 0)
        have := sq_nonneg (dβ 1 (σ i t) 1)
        constructor <;> (refine pow_eq_zero_iff two_ne_zero |>.1 ?_ ; nlinarith)
      refine one_ne_zero (hli 1 (-dβ 1 (σ i t) 2) ?_).1
      ext j
      fin_cases j <;> simp [vertical, dβ]
      exacts [h0.1, h0.2]
    · rw [hderiv0 1 t hall, (hnone 1 t hall).2]
      simp

end Skein.MarkedBridge
