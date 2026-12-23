/-
Shears that move lines across the bases of a square onto given curves.
-/
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.Witness
import Canon.Lemmas.Analysis.SmoothTransitionBound
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Shears next to the bases of a square

Lines that leave the bases of the unit square in its plane are moved, from the distance `2 e`
on, onto given curves by a shear of space that keeps the height in the square and fixes
everything up to the distance `e`.  Around the foot of every line the shear adds to the ordinate
an affine function of the third coordinate and to the third coordinate a constant, at each
height.  It is an embedding where these data are small.

## Main definitions

* `FieldTheoryResults.Orbifold.Germs.gate e`: the cut-off in the distance from a base.
* `FieldTheoryResults.Orbifold.Germs.plateau a r`: the cut-off around a foot.
* `FieldTheoryResults.Orbifold.Germs.shear`: the shear.

## Main results

* `FieldTheoryResults.Orbifold.Germs.shear_at`: the shear next to a foot.
* `FieldTheoryResults.Orbifold.Germs.IsSmallShear.injOn`, `FieldTheoryResults.Orbifold.Germs.IsSmallShear.det_pos`:
  a small shear is an embedding.
-/

open RibbonGraphB Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Germs

/-- The cut-off in the distance from a base: zero up to `e`, one from `2 e` on. -/
def gate (e s : ℝ) : ℝ :=
  Real.smoothTransition ((s - e) / e)

/-- The cut-off is smooth. -/
theorem contDiff_gate (e : ℝ) : ContDiff ℝ ∞ (gate e) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const e)

/-- The cut-off takes values in the unit interval. -/
theorem gate_mem (e s : ℝ) : gate e s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Up to `e` the cut-off is zero. -/
theorem gate_of_le {e s : ℝ} (he : 0 < e) (h : s ≤ e) : gate e s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le)

/-- From `2 e` on the cut-off is one. -/
theorem gate_of_ge {e s : ℝ} (he : 0 < e) (h : 2 * e ≤ s) : gate e s = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div he).2 (by linarith))

/-- The slope of the cut-off. -/
theorem abs_deriv_gate_le {e : ℝ} (he : 0 < e) (s : ℝ) : |deriv (gate e) s| ≤ 22 / e := by
  have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    ((s - e) / e)).hasDerivAt.comp s (((hasDerivAt_id s).sub_const e).div_const e)
  change |deriv (gate e) s| ≤ _
  rw [show deriv (gate e) s = _ from h.deriv, abs_mul,
    abs_of_nonneg Real.smoothTransition.monotone.deriv_nonneg, abs_of_pos (by positivity),
    div_eq_mul_inv (22 : ℝ), one_div]
  exact mul_le_mul_of_nonneg_right (Real.smoothTransition.deriv_le _) (by positivity)

/-- The cut-off around a foot: one up to the distance `r`, zero from `2 r` on. -/
def plateau (a r q : ℝ) : ℝ :=
  Real.smoothTransition ((q - (a - 2 * r)) / r) * Real.smoothTransition ((a + 2 * r - q) / r)

/-- The cut-off around a foot is smooth. -/
theorem contDiff_plateau (a r : ℝ) : ContDiff ℝ ∞ (plateau a r) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const r)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const r))

/-- The cut-off around a foot takes values in the unit interval. -/
theorem plateau_mem (a r q : ℝ) : plateau a r q ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- Next to the foot the cut-off is one. -/
theorem plateau_of_le {a r q : ℝ} (hr : 0 < r) (h : |q - a| ≤ r) : plateau a r q = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [plateau, Real.smoothTransition.one_of_one_le ((one_le_div hr).2 (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div hr).2 (by linarith)), mul_one]

/-- Away from the foot the cut-off is zero. -/
theorem plateau_of_ge {a r q : ℝ} (hr : 0 < r) (h : 2 * r ≤ |q - a|) : plateau a r q = 0 := by
  rcases le_abs.1 h with h | h
  · rw [plateau, Real.smoothTransition.zero_of_nonpos (x := (a + 2 * r - q) / r)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le), mul_zero]
  · rw [plateau, Real.smoothTransition.zero_of_nonpos (x := (q - (a - 2 * r)) / r)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le), zero_mul]

/-- The slope of the cut-off around a foot. -/
theorem abs_deriv_plateau_le {a r : ℝ} (hr : 0 < r) (q : ℝ) :
    |deriv (plateau a r) q| ≤ 44 / r := by
  have hd : ∀ x, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x := fun x =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) x).hasDerivAt
  have h1 := (hd ((q - (a - 2 * r)) / r)).comp q
    (((hasDerivAt_id q).sub_const (a - 2 * r)).div_const r)
  have h2 := (hd ((a + 2 * r - q) / r)).comp q
    (((hasDerivAt_id q).const_sub (a + 2 * r)).div_const r)
  change |deriv (plateau a r) q| ≤ _
  rw [show deriv (plateau a r) q = _ from (h1.mul h2).deriv]
  have b : ∀ x y c : ℝ, |c| = 1 / r →
      |deriv Real.smoothTransition x * c * Real.smoothTransition y| ≤ 22 / r := fun x y c hc => by
    rw [abs_mul, abs_mul, hc, abs_of_nonneg Real.smoothTransition.monotone.deriv_nonneg,
      abs_of_nonneg (Real.smoothTransition.nonneg y)]
    calc deriv Real.smoothTransition x * (1 / r) * Real.smoothTransition y
        ≤ 22 * (1 / r) * 1 := by
          gcongr
          · exact Real.smoothTransition.nonneg y
          · exact Real.smoothTransition.deriv_le x
          · exact Real.smoothTransition.le_one y
      _ = 22 / r := by ring
  refine (abs_add_le _ _).trans ?_
  rw [Function.comp_apply, Function.comp_apply, mul_comm (Real.smoothTransition _) (_ * _)]
  have e : (44 : ℝ) / r = 22 / r + 22 / r := by ring
  rw [e]
  exact add_le_add (b _ _ _ (by simp [abs_of_pos hr]))
    (b _ _ _ (by simp [abs_div, abs_of_pos hr]))

variable {ι : Type*} [Fintype ι]

/-- The weight of the line `i` in the shear. -/
def shearWeight (e r : ℝ) (side : ι → Bool) (a : ι → ℝ) (i : ι) (x : ℝ × ℝ × ℝ) : ℝ :=
  gate e (toEnd (side i) x.2.1) * plateau (a i) r x.1

/-- The shear: around the foot `a i` on the base `side i`, at the distance `s`, the ordinate
moves by `A i s + B i s * ζ` and the third coordinate `ζ` by `C i s`. -/
def shear (e r : ℝ) (side : ι → Bool) (a : ι → ℝ) (A B C : ι → ℝ → ℝ) (x : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ :=
  (x.1 + ∑ i, shearWeight e r side a i x *
      (A i (toEnd (side i) x.2.1) + B i (toEnd (side i) x.2.1) * x.2.2),
    x.2.1, x.2.2 + ∑ i, shearWeight e r side a i x * C i (toEnd (side i) x.2.1))

variable {e r : ℝ} {side : ι → Bool} {a : ι → ℝ} {A B C : ι → ℝ → ℝ}

/-- The shear is smooth. -/
theorem contDiff_shear (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hC : ∀ i, ContDiff ℝ ∞ (C i)) : ContDiff ℝ ∞ (shear e r side a A B C) := by
  have hs : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => toEnd (side i) x.2.1 := fun i => by
    unfold toEnd
    fun_prop
  have hw : ∀ i, ContDiff ℝ ∞ (shearWeight e r side a i) := fun i =>
    ((contDiff_gate e).comp (hs i)).mul ((contDiff_plateau (a i) r).comp contDiff_fst)
  exact (contDiff_fst.add (ContDiff.sum fun i _ => (hw i).mul (((hA i).comp (hs i)).add
    (((hB i).comp (hs i)).mul contDiff_snd.snd)))).prodMk (contDiff_snd.fst.prodMk
      (contDiff_snd.snd.add (ContDiff.sum fun i _ => (hw i).mul ((hC i).comp (hs i)))))

/-- Where no distance exceeds `e` the shear rests. -/
theorem shear_eq_self (he : 0 < e) {x : ℝ × ℝ × ℝ} (hx : ∀ i, toEnd (side i) x.2.1 ≤ e) :
    shear e r side a A B C x = x := by
  simp [shear, shearWeight, gate_of_le he (hx _)]

/-- The distances from the two bases are together minus one. -/
theorem toEnd_add (t : Bool) (q : ℝ) : toEnd (!t) q = -1 - toEnd t q := by
  cases t <;> simp [toEnd, level, outward] <;> ring

/-- **The shear next to a foot** only sees the line of that foot. -/
theorem shear_at (he : 0 < e) (hr : 0 < r)
    (hsep : ∀ i i', i ≠ i' → side i = side i' → 3 * r ≤ |a i - a i'|) {i : ι} {x : ℝ × ℝ × ℝ}
    (hs : -1 ≤ toEnd (side i) x.2.1) (hq : |x.1 - a i| ≤ r) :
    shear e r side a A B C x =
      (x.1 + gate e (toEnd (side i) x.2.1) *
          (A i (toEnd (side i) x.2.1) + B i (toEnd (side i) x.2.1) * x.2.2),
        x.2.1, x.2.2 + gate e (toEnd (side i) x.2.1) * C i (toEnd (side i) x.2.1)) := by
  have hz : ∀ i', i' ≠ i → shearWeight e r side a i' x = 0 := fun i' hne => by
    by_cases hside : side i' = side i
    · have := hsep i' i hne hside
      rw [shearWeight, plateau_of_ge hr, mul_zero]
      linarith [abs_sub_le (a i') x.1 (a i), abs_sub_comm x.1 (a i')]
    · have hn : side i' = !side i := by cases h1 : side i' <;> cases h2 : side i <;> simp_all
      rw [shearWeight, gate_of_le he, zero_mul]
      rw [hn, toEnd_add]
      linarith
  have hw : shearWeight e r side a i x = gate e (toEnd (side i) x.2.1) := by
    rw [shearWeight, plateau_of_le hr hq, mul_one]
  simp only [shear]
  rw [Fintype.sum_eq_single i fun i' h => by rw [hz i' h, zero_mul],
    Fintype.sum_eq_single i fun i' h => by rw [hz i' h, zero_mul], hw]

/-- The data of a shear are small on a box `|ζ| ≤ z` of distances up to `l`. -/
structure IsSmallShear (r : ℝ) (A B C : ι → ℝ → ℝ) (l z μ M : ℝ) : Prop where
  radius : 0 < r
  bound : ∀ i s, s ≤ l → -2 ≤ s → |A i s| + |B i s| * z ≤ μ ∧ |C i s| ≤ μ ∧ |B i s| ≤ M
  small : Fintype.card ι * (44 / r) * μ * (1 + Fintype.card ι * M) < 1

/-- The box of a small shear. -/
def shearBox (side : ι → Bool) (l z : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | |x.2.2| ≤ z ∧ ∀ i, toEnd (side i) x.2.1 ≤ l ∧ -2 ≤ toEnd (side i) x.2.1}

variable {l z μ M : ℝ}

/-- **A small shear is injective.** -/
theorem IsSmallShear.injOn (h : IsSmallShear r A B C l z μ M) :
    InjOn (shear e r side a A B C) (shearBox side l z) := by
  rintro ⟨q, t, ζ⟩ ⟨hz, hl⟩ ⟨q', t', ζ'⟩ ⟨hz', -⟩ he
  simp only [shear, Prod.mk.injEq] at he
  obtain ⟨h1, rfl, h3⟩ := he
  have hg : ∀ i, |gate e (toEnd (side i) t)| ≤ 1 := fun i => by
    rw [abs_of_nonneg (gate_mem e _).1]
    exact (gate_mem e _).2
  have hdw : ∀ i, |shearWeight e r side a i (q, t, ζ) - shearWeight e r side a i (q', t, ζ')| ≤
      44 / r * |q - q'| := fun i => by
    rw [shearWeight, shearWeight, ← mul_sub, abs_mul]
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (hg i)) ?_
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (contDiff_plateau (a i) r).differentiable (by simp) x)
      (fun x _ => by simpa [Real.norm_eq_abs] using abs_deriv_plateau_le h.radius x)
      (mem_univ q') (mem_univ q)
  have hw' : ∀ i, |shearWeight e r side a i (q', t, ζ')| ≤ 1 := fun i => by
    rw [shearWeight, abs_mul, abs_of_nonneg (plateau_mem (a i) r q').1]
    exact mul_le_one₀ (hg i) (plateau_mem _ _ _).1 (plateau_mem _ _ _).2
  have hζ : |ζ - ζ'| ≤ Fintype.card ι * (44 / r * |q - q'| * μ) := by
    have e3 : ζ - ζ' = -∑ i, (shearWeight e r side a i (q, t, ζ) -
        shearWeight e r side a i (q', t, ζ')) * C i (toEnd (side i) t) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      linarith
    rw [e3, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (nsmul_eq_mul _ _))
    rw [abs_mul]
    exact mul_le_mul (hdw i) (h.bound i _ (hl i).1 (hl i).2).2.1 (abs_nonneg _)
      (mul_nonneg (div_nonneg (by norm_num) h.radius.le) (abs_nonneg _))
  have hq : |q - q'| ≤ Fintype.card ι * (44 / r * |q - q'| * μ + M * |ζ - ζ'|) := by
    have e1 : q - q' = -∑ i, ((shearWeight e r side a i (q, t, ζ) -
        shearWeight e r side a i (q', t, ζ')) *
          (A i (toEnd (side i) t) + B i (toEnd (side i) t) * ζ) +
        shearWeight e r side a i (q', t, ζ') * (B i (toEnd (side i) t) * (ζ - ζ'))) := by
      have key : ∀ i, (shearWeight e r side a i (q, t, ζ) -
          shearWeight e r side a i (q', t, ζ')) *
            (A i (toEnd (side i) t) + B i (toEnd (side i) t) * ζ) +
          shearWeight e r side a i (q', t, ζ') * (B i (toEnd (side i) t) * (ζ - ζ')) =
          shearWeight e r side a i (q, t, ζ) *
            (A i (toEnd (side i) t) + B i (toEnd (side i) t) * ζ) -
          shearWeight e r side a i (q', t, ζ') *
            (A i (toEnd (side i) t) + B i (toEnd (side i) t) * ζ') := fun i => by ring
      simp only [key, Finset.sum_sub_distrib]
      linarith
    refine (congrArg abs e1).trans_le ?_
    rw [abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (abs_add_le _ _).trans ?_).trans_eq
        (by rw [nsmul_eq_mul]; rfl))
    obtain ⟨b1, -, b3⟩ := h.bound i _ (hl i).1 (hl i).2
    refine add_le_add ?_ ?_
    · rw [abs_mul]
      refine mul_le_mul (hdw i) ?_ (abs_nonneg _)
        (mul_nonneg (div_nonneg (by norm_num) h.radius.le) (abs_nonneg _))
      refine (abs_add_le _ _).trans (le_trans ?_ b1)
      rw [abs_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (abs_nonneg _))
    · rw [abs_mul, abs_mul]
      calc |shearWeight e r side a i (q', t, ζ')| * (|B i (toEnd (side i) t)| * |ζ - ζ'|)
          ≤ 1 * (M * |ζ - ζ'|) := by
            gcongr
            exact hw' i
        _ = M * |ζ - ζ'| := one_mul _
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul] at hq hζ
    obtain rfl : q = q' := sub_eq_zero.1 (abs_nonpos_iff.1 hq)
    obtain rfl : ζ = ζ' := sub_eq_zero.1 (abs_nonpos_iff.1 hζ)
    rfl
  have hM : 0 ≤ M := (abs_nonneg _).trans (h.bound i₀ _ (hl i₀).1 (hl i₀).2).2.2
  have hN : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hqq : |q - q'| ≤
      Fintype.card ι * (44 / r) * μ * (1 + Fintype.card ι * M) * |q - q'| := by
    calc |q - q'| ≤ _ := hq
      _ ≤ Fintype.card ι * (44 / r * |q - q'| * μ +
          M * (Fintype.card ι * (44 / r * |q - q'| * μ))) := by gcongr
      _ = _ := by ring
  have h0 : |q - q'| ≤ 0 := by nlinarith [h.small, abs_nonneg (q - q')]
  obtain rfl : q = q' := sub_eq_zero.1 (abs_nonpos_iff.1 h0)
  rw [sub_self, abs_zero, mul_zero, zero_mul, mul_zero] at hζ
  obtain rfl : ζ = ζ' := sub_eq_zero.1 (abs_nonpos_iff.1 hζ)
  rfl

/-- **A small shear keeps the orientation.** -/
theorem IsSmallShear.det_pos (h : IsSmallShear r A B C l z μ M) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hC : ∀ i, ContDiff ℝ ∞ (C i)) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ shearBox side l z) :
    0 < det3 (fderiv ℝ (shear e r side a A B C) x (1, 0, 0))
      (fderiv ℝ (shear e r side a A B C) x (0, 1, 0))
      (fderiv ℝ (shear e r side a A B C) x (0, 0, 1)) := by
  set S := shear e r side a A B C
  have hd : HasFDerivAt S (fderiv ℝ S x) x :=
    ((contDiff_shear hA hB hC).differentiable (by simp) x).hasFDerivAt
  set α := ∑ i, gate e (toEnd (side i) x.2.1) * deriv (plateau (a i) r) x.1 *
    (A i (toEnd (side i) x.2.1) + B i (toEnd (side i) x.2.1) * x.2.2)
  set γ := ∑ i, gate e (toEnd (side i) x.2.1) * deriv (plateau (a i) r) x.1 *
    C i (toEnd (side i) x.2.1)
  set β := ∑ i, shearWeight e r side a i x * B i (toEnd (side i) x.2.1)
  have e1 : fderiv ℝ S x (1, 0, 0) = (1 + α, 0, γ) := by
    refine (hd.hasLineDerivAt _).unique ?_
    have hp : ∀ i, HasDerivAt (fun t : ℝ => shearWeight e r side a i (x.1 + t, x.2.1, x.2.2))
        (gate e (toEnd (side i) x.2.1) * deriv (plateau (a i) r) x.1) 0 := fun i => by
      have := ((contDiff_plateau (a i) r).differentiable (by simp) (x.1 + 0)).hasDerivAt.comp
        (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add x.1)
      simpa [shearWeight, Function.comp_def] using this.const_mul (gate e (toEnd (side i) x.2.1))
    show HasDerivAt (fun t : ℝ => S (x + t • (1, 0, 0))) _ 0
    have hx' : (fun t : ℝ => S (x + t • (1, 0, 0))) =
        fun t : ℝ => S (x.1 + t, x.2.1, x.2.2) := by
      funext t
      congr 1
      ext <;> simp
    rw [hx']
    refine HasDerivAt.prodMk ?_ ((hasDerivAt_const _ _).prodMk ?_)
    · simpa [α, Finset.sum_apply] using ((hasDerivAt_id (0 : ℝ)).const_add x.1).fun_add
        (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hp i).mul_const
          (A i (toEnd (side i) x.2.1) + B i (toEnd (side i) x.2.1) * x.2.2))
    · simpa [γ] using (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        (hp i).mul_const (C i (toEnd (side i) x.2.1))).const_add x.2.2
  have e3 : fderiv ℝ S x (0, 0, 1) = (β, 0, 1) := by
    refine (hd.hasLineDerivAt _).unique ?_
    show HasDerivAt (fun t : ℝ => S (x + t • (0, 0, 1))) _ 0
    have hx' : (fun t : ℝ => S (x + t • (0, 0, 1))) =
        fun t : ℝ => S (x.1, x.2.1, x.2.2 + t) := by
      funext t
      congr 1
      ext <;> simp
    rw [hx']
    refine HasDerivAt.prodMk ?_ ((hasDerivAt_const _ _).prodMk ?_)
    · have := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        ((((hasDerivAt_id (0 : ℝ)).const_add x.2.2).const_mul
          (B i (toEnd (side i) x.2.1))).const_add (A i (toEnd (side i) x.2.1))).const_mul
            (shearWeight e r side a i (x.1, x.2.1, x.2.2))).const_add x.1
      simpa [β, shearWeight] using this
    · simpa [shearWeight] using ((hasDerivAt_id (0 : ℝ)).const_add x.2.2).add_const
        (∑ i, shearWeight e r side a i (x.1, x.2.1, x.2.2) * C i (toEnd (side i) x.2.1))
  have e2 : (fderiv ℝ S x (0, 1, 0)).2.1 = 1 := by
    have hl : HasDerivAt (fun t : ℝ => S (x + t • (0, 1, 0))) (fderiv ℝ S x (0, 1, 0)) 0 :=
      hd.hasLineDerivAt _
    have h1 : HasDerivAt (fun t : ℝ => x.2.1 + t) (fderiv ℝ S x (0, 1, 0)).2.1 0 :=
      hl.snd.fst.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [S, shear])
    exact h1.unique ((hasDerivAt_id (0 : ℝ)).const_add x.2.1)
  have hg : ∀ i, |gate e (toEnd (side i) x.2.1) * deriv (plateau (a i) r) x.1| ≤ 44 / r :=
    fun i => by
      rw [abs_mul, abs_of_nonneg (gate_mem e _).1]
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (gate_mem e _).2)
        (abs_deriv_plateau_le h.radius _)
  have hr0 : (0 : ℝ) ≤ 44 / r := div_nonneg (by norm_num) h.radius.le
  have hα : |α| ≤ Fintype.card ι * (44 / r * μ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (nsmul_eq_mul _ _))
    rw [abs_mul]
    refine mul_le_mul (hg i) ((abs_add_le _ _).trans (le_trans ?_ (h.bound i _ (hx.2 i).1
      (hx.2 i).2).1)) (abs_nonneg _) hr0
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx.1 (abs_nonneg _))
  have hγ : |γ| ≤ Fintype.card ι * (44 / r * μ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (nsmul_eq_mul _ _))
    rw [abs_mul]
    exact mul_le_mul (hg i) (h.bound i _ (hx.2 i).1 (hx.2 i).2).2.1 (abs_nonneg _) hr0
  have hβ : |β| ≤ Fintype.card ι * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (nsmul_eq_mul _ _))
    rw [abs_mul, shearWeight, abs_mul, abs_of_nonneg (gate_mem e _).1,
      abs_of_nonneg (plateau_mem _ _ _).1]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _)
      (mul_le_one₀ (gate_mem e _).2 (plateau_mem _ _ _).1 (plateau_mem _ _ _).2))
      (h.bound i _ (hx.2 i).1 (hx.2 i).2).2.2
  have hd3 : det3 (1 + α, 0, γ) (fderiv ℝ S x (0, 1, 0)) (β, 0, 1) = 1 + α - γ * β := by
    simp [det3, e2]
    ring
  rw [e1, e3, hd3]
  have hβγ : |γ * β| ≤ Fintype.card ι * (44 / r * μ) * (Fintype.card ι * M) := by
    rw [abs_mul]
    exact mul_le_mul hγ hβ (abs_nonneg _) ((abs_nonneg _).trans hγ)
  nlinarith [h.small, neg_le_of_abs_le hα, le_of_abs_le hβγ]

end FieldTheoryResults.Orbifold.Germs

end
