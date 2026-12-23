/-
The winding of two strands of a braid about each other, and its vanishing on the commutators of
pure braids.
-/
import Canon.Braid.Pure
import Canon.Braid.Representative
import Canon.Lemmas.Braid.GeometricIsotopy
import Canon.Lemmas.Braid.LabelledExponent
import Mathlib.GroupTheory.Nilpotent

/-!
# The winding of two strands of a braid about each other

The difference of two strands of the geometric braid of a word has a continuous logarithm, whose
imaginary part grows along the word by `-π` times the weighted exponent sum that counts the
crossings of the two strands with each other. The weighted exponent sums are additive on pure
braids, so they vanish on the second term of the lower central series of the pure braid group.
Hence, in a braid of a class in that term, the difference of two strands has a logarithm with
equal values at the top and at the bottom.

## Main results

* `Braid.exists_log_strand_sub`: the logarithm along the geometric braid of a word.
* `Braid.weightedExponent_eq_zero_of_mem_lowerCentralSeries`.
* `Braid.exists_log_sub_of_mem_lowerCentralSeries`: the logarithm with equal end values.
-/

open Set Complex

open scoped unitInterval commutatorElement

namespace Braid

variable {n : ℕ}

/-- The weight that counts the crossings of two marked strands with each other. -/
def pairWeight (x y : Bool) : ℤ := if x && y then 1 else 0

/-- The marking of two slots. -/
def pairLabel (k l x : Fin n) : Bool := decide (x = k ∨ x = l)

/-- Two points that are not exchanged by a letter keep the order of their real parts. -/
theorem halfTurn_re_lt (g : Fin (n - 1) × Bool) {k l : Fin n} (h : k < l)
    (hg : ¬(k.val = g.1.val ∧ l.val = g.1.val + 1)) (t : ℝ) :
    (halfTurn g k t).re < (halfTurn g l t).re := by
  have hkl : k.val < l.val := h
  have cast : ∀ {a b : ℕ}, a + 1 ≤ b → (a : ℝ) + 1 ≤ b := fun h => by exact_mod_cast h
  by_cases hk : k.val = g.1.val ∨ k.val = g.1.val + 1
  · have h1 : (halfTurn g k t).re ≤ g.1.val + 1 := hk.elim
      (fun e => (halfTurn_left_re g e t).2) fun e => (halfTurn_right_re g e t).2
    rw [halfTurn_other g (k := l) (by omega) (by omega), natCast_re]
    have := cast (show g.1.val + 1 + 1 ≤ l.val by omega)
    push_cast at this
    linarith
  · obtain ⟨hk0, hk1⟩ := not_or.1 hk
    rw [halfTurn_other g hk0 hk1, natCast_re]
    by_cases hl : l.val = g.1.val ∨ l.val = g.1.val + 1
    · have h1 : (g.1.val : ℝ) ≤ (halfTurn g l t).re := hl.elim
        (fun e => (halfTurn_left_re g e t).1) fun e => (halfTurn_right_re g e t).1
      have := cast (show k.val + 1 ≤ g.1.val by omega)
      linarith
    · obtain ⟨hl0, hl1⟩ := not_or.1 hl
      rw [halfTurn_other g hl0 hl1, natCast_re]
      exact_mod_cast hkl

/-- During a letter the difference of two points has a continuous logarithm, whose imaginary
part grows by `-π` times the weight of the letter for the two points. -/
theorem exists_log_halfTurn_sub (g : Fin (n - 1) × Bool) {k l : Fin n} (hkl : k ≠ l) :
    ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ (∀ t, exp (ℓ t) = halfTurn g k t - halfTurn g l t) ∧
      (ℓ 1).im - (ℓ 0).im = -Real.pi * (weightedExponent pairWeight [g] (pairLabel k l) : ℝ) := by
  have hd : ((k.val : ℂ) - l.val) ≠ 0 :=
    sub_ne_zero.2 fun h => hkl (Fin.ext (by exact_mod_cast h))
  by_cases hb : (k.val = g.1.val ∧ l.val = g.1.val + 1) ∨ (l.val = g.1.val ∧ k.val = g.1.val + 1)
  · refine ⟨fun t => log ((k.val : ℂ) - l.val) + turnAngle g.2 t * Complex.I, ?_, fun t => ?_, ?_⟩
    · exact continuous_const.add ((continuous_ofReal.comp
        (contDiff_turnAngle g.2).continuous).mul continuous_const)
    · rw [exp_add, exp_log hd]
      rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [halfTurn_left g h1, halfTurn_right g h2, h1, h2]
        push_cast
        ring
      · rw [halfTurn_left g h1, halfTurn_right g h2, h1, h2]
        push_cast
        ring
    · have e : ∀ x : Fin n, x.val = g.1.val ∨ x.val = g.1.val + 1 → pairLabel k l x = true := by
        intro x hx
        simp only [pairLabel, decide_eq_true_eq, Fin.ext_iff]
        omega
      rw [weightedExponent_cons, weightedExponent_nil, add_zero, e ⟨g.1.val, by omega⟩ (.inl rfl),
        e ⟨g.1.val + 1, by omega⟩ (.inr rfl)]
      rcases g with ⟨i, _ | _⟩
      · simp [pairWeight, turnAngle_of_nonpos false le_rfl, turnAngle_false_of_one_le le_rfl]
      · simp [pairWeight, turnAngle_of_nonpos true le_rfl, turnAngle_true_of_one_le le_rfl]
  · -- the quotient of the difference by its first value has positive real part
    let r : ℝ → ℂ := fun t => (halfTurn g k t - halfTurn g l t) / (((k.val : ℝ) - l.val : ℝ) : ℂ)
    have hpos : ∀ t, 0 < (r t).re := fun t => by
      simp only [r, div_ofReal_re, sub_re]
      rcases lt_or_gt_of_ne hkl with h | h
      · have h1 := halfTurn_re_lt g h (fun h' => hb (.inl h')) t
        have h2 : (k.val : ℝ) < l.val := by exact_mod_cast h
        exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · have h1 := halfTurn_re_lt g h (fun h' => hb (.inr h')) t
        have h2 : (l.val : ℝ) < k.val := by exact_mod_cast h
        exact div_pos (by linarith) (by linarith)
    have hsl : ∀ t, r t ∈ slitPlane := fun t => mem_slitPlane_iff.2 (.inl (hpos t))
    have hc : Continuous r := ((contDiff_halfTurn g k).continuous.sub
      (contDiff_halfTurn g l).continuous).div_const _
    have hreal : ∀ t : ℝ, t ≤ 0 ∨ 1 ≤ t → (log (r t)).im = 0 := fun t ht => by
      rw [log_im, arg_eq_zero_iff]
      refine ⟨(hpos t).le, ?_⟩
      simp only [r, div_ofReal_im, sub_im]
      rcases ht with h | h
      · simp [halfTurn_of_nonpos g _ h]
      · simp [halfTurn_of_one_le g _ h]
    refine ⟨fun t => log ((k.val : ℂ) - l.val) + log (r t), ?_, fun t => ?_, ?_⟩
    · exact continuous_const.add (hc.clog hsl)
    · rw [exp_add, exp_log hd, exp_log (slitPlane_ne_zero (hsl t))]
      simp only [r, ofReal_sub, ofReal_natCast]
      field_simp
    · have e : ¬(pairLabel k l ⟨g.1.val, by omega⟩ && pairLabel k l ⟨g.1.val + 1, by omega⟩) := by
        simp only [pairLabel, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]
        omega
      rw [weightedExponent_cons, weightedExponent_nil, add_zero]
      simp only [add_im, hreal 1 (.inr le_rfl), hreal 0 (.inl le_rfl), sub_self]
      rcases g with ⟨i, _ | _⟩ <;> simp_all [pairWeight, and_comm]

/-- The difference of two strands of the geometric braid of a word has a continuous logarithm,
whose imaginary part grows along the word by `-π` times the weighted exponent sum that counts
the crossings of the two strands with each other. -/
theorem exists_log_strand_sub (w : List (Fin (n - 1) × Bool)) {k l : Fin n} (hkl : k ≠ l) :
    ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ (∀ t, exp (ℓ t) = strand w k t - strand w l t) ∧
      (ℓ w.length).im - (ℓ 0).im =
        -Real.pi * (weightedExponent pairWeight w (pairLabel k l) : ℝ) := by
  induction w generalizing k l with
  | nil =>
    exact ⟨fun _ => log ((k.val : ℂ) - l.val), continuous_const,
      fun t => exp_log (sub_ne_zero.2 fun h => hkl (Fin.ext (by exact_mod_cast h))),
      by simp [weightedExponent_nil]⟩
  | cons g w ih =>
    obtain ⟨ℓ₁, hc₁, he₁, hi₁⟩ := exists_log_halfTurn_sub g hkl
    obtain ⟨ℓ₂, hc₂, he₂, hi₂⟩ := ih ((BraidGroup.adjSwap n g.1).injective.ne hkl)
    have hjoin : exp (ℓ₁ 1) = exp (ℓ₂ 0) := by
      rw [he₁, he₂, halfTurn_of_one_le g k le_rfl, halfTurn_of_one_le g l le_rfl, strand_zero,
        strand_zero]
    let ℓ : ℝ → ℂ := fun t => if t ≤ 1 then ℓ₁ t else ℓ₁ 1 + ℓ₂ (t - 1) - ℓ₂ 0
    have hge : ∀ t, 1 ≤ t → ℓ t = ℓ₁ 1 + ℓ₂ (t - 1) - ℓ₂ 0 := fun t ht => by
      by_cases h : t ≤ 1
      · obtain rfl : t = 1 := le_antisymm h ht
        simp [ℓ]
      · simp [ℓ, h]
    refine ⟨ℓ, ?_, fun t => ?_, ?_⟩
    · refine Continuous.if_le hc₁ ((continuous_const.add (hc₂.comp
        (continuous_id.sub continuous_const))).sub continuous_const) continuous_id
        continuous_const fun t ht => ?_
      simp [ht]
    · rcases le_total t 1 with ht | ht
      · simp only [ℓ, if_pos ht, he₁, strand_cons_of_le g w _ ht]
      · rw [hge t ht, exp_sub, exp_add, hjoin, mul_div_assoc, mul_comm,
          div_mul_cancel₀ _ (exp_ne_zero _), he₂, strand_cons_of_one_le g w k ht,
          strand_cons_of_one_le g w l ht]
    · have hl : (((g :: w).length : ℕ) : ℝ) = w.length + 1 := by simp
      have hlab : pairLabel k l ∘ BraidGroup.adjSwap n g.1 =
          pairLabel (BraidGroup.adjSwap n g.1 k) (BraidGroup.adjSwap n g.1 l) := by
        funext x
        simp only [pairLabel, Function.comp_apply, BraidGroup.adjSwap, Equiv.swap_apply_eq_iff]
        exact decide_eq_decide.2 Iff.rfl
      rw [show g :: w = [g] ++ w from rfl, weightedExponent_append]
      rw [show ([g] ++ w : List _) = g :: w from rfl, hl, hge _ (by simp), add_sub_cancel_right]
      have hperm : pairLabel k l ∘ ⇑(strandPerm [g])⁻¹ =
          pairLabel (BraidGroup.adjSwap n g.1 k) (BraidGroup.adjSwap n g.1 l) := by
        rw [← hlab, strandPerm_cons, strandPerm_nil, one_mul, BraidGroup.adjSwap, Equiv.swap_inv]
      have h0 : ℓ 0 = ℓ₁ 0 := if_pos zero_le_one
      simp only [h0, hperm, sub_im, add_im, Int.cast_add]
      linear_combination hi₁ + hi₂

/-- The weighted exponent sums of pure braids with a given labelling vanish on the second and the
later terms of the lower central series of the pure braid group. -/
theorem weightedExponent_eq_zero_of_mem_lowerCentralSeries {ι : Type*} (φ : ι → ι → ℤ)
    (lab : Fin n → ι) {m : ℕ} (hm : 1 ≤ m) {w : List (Fin (n - 1) × Bool)}
    (hw : BraidGroup.mk n (FreeGroup.mk w) ∈ (PureBraidGroup n).lowerCentralSeries m) :
    weightedExponent φ w lab = 0 := by
  let f : BraidGroup n → ℤ := fun x => (MulOpposite.unop (weightHom φ n x) (lab, 0)).2
  have hf : ∀ u, f (BraidGroup.mk n (FreeGroup.mk u)) = weightedExponent φ u lab := fun u => by
    simp only [f, unop_weightHom_mk, zero_add]
  have hmul : ∀ x y : PureBraidGroup n, f (x * y) = f x + f y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨x', rfl⟩ := BraidGroup.mk_surjective n x
    obtain ⟨y', rfl⟩ := BraidGroup.mk_surjective n y
    obtain ⟨u, rfl⟩ : ∃ u, FreeGroup.mk u = x' := Quot.exists_rep x'
    obtain ⟨v, rfl⟩ : ∃ v, FreeGroup.mk v = y' := Quot.exists_rep y'
    have hu : strandPerm u = 1 := by
      rw [strandPerm_eq_toPerm_inv, MonoidHom.mem_ker.1 hx, inv_one]
    rw [← map_mul, FreeGroup.mul_mk, hf, hf, hf, weightedExponent_append, hu, inv_one]
    rfl
  let F : PureBraidGroup n →* Multiplicative ℤ :=
    MonoidHom.mk' (fun x => .ofAdd (f x)) fun x y => by
      rw [← ofAdd_add]
      exact congrArg Multiplicative.ofAdd (hmul x y)
  have hle : (PureBraidGroup n).lowerCentralSeries m ≤
      F.ker.map (PureBraidGroup n).subtype := by
    refine (Subgroup.lowerCentralSeries_antitone _ hm).trans ?_
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero,
      Subgroup.commutator_le]
    intro x hx y hy
    exact ⟨⁅(⟨x, hx⟩ : PureBraidGroup n), (⟨y, hy⟩ : PureBraidGroup n)⁆, by
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _), rfl⟩
  obtain ⟨x, hx, he⟩ := hle hw
  rw [← hf, ← he]
  exact congrArg Multiplicative.toAdd hx

/-- **The logarithm of the difference of two strands of a commutator.** In a braid of a class in
the second or a later term of the lower central series of the pure braid group, given by a
deformation of the geometric braid of a word with fixed end points, the difference of two
strands has a continuous logarithm with the same value at the top and at the bottom. -/
theorem exists_log_sub_of_mem_lowerCentralSeries {m : ℕ} (hm : 1 ≤ m)
    {w : List (Fin (n - 1) × Bool)}
    (hw : BraidGroup.mk n (FreeGroup.mk w) ∈ (PureBraidGroup n).lowerCentralSeries m)
    {Γ : ℝ → Fin n → ℝ → ℂ} (hc : ∀ k, Continuous fun p : ℝ × ℝ => Γ p.1 k p.2)
    (hends : ∀ v ∈ Icc (0:ℝ) 1, ∀ k, Γ v k 0 = (k.val : ℂ) ∧ Γ v k 1 = Γ 0 k 1)
    (hinj : ∀ v ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, Function.Injective fun k => Γ v k s)
    (h0 : geometricBraid w = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      p = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s]})
    {p q : Fin n} (hpq : p ≠ q) :
    ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ ℓ 1 = ℓ 0 ∧
      exp (ℓ 0) = (p.val : ℂ) - q.val ∧
        ∀ s ∈ Icc (0:ℝ) 1, exp (ℓ s) = Γ 1 p s - Γ 1 q s := by
  have hperm : strandPerm w = 1 := by
    rw [strandPerm_eq_toPerm_inv,
      MonoidHom.mem_ker.1 (Subgroup.lowerCentralSeries_antitone _ (Nat.zero_le m) hw), inv_one]
  obtain ⟨ℓ₀, hℓc, hℓe, hℓi⟩ := exists_log_strand_sub w hpq
  rw [weightedExponent_eq_zero_of_mem_lowerCentralSeries _ _ hm hw, Int.cast_zero, mul_zero,
    sub_eq_zero] at hℓi
  have e0 : exp (ℓ₀ 0) = (p.val : ℂ) - q.val := by rw [hℓe, strand_zero, strand_zero]
  have e1 : exp (ℓ₀ w.length) = exp (ℓ₀ 0) := by
    rw [e0, hℓe, strand_length, strand_length, hperm]
    rfl
  have hloop : ℓ₀ w.length = ℓ₀ 0 := by
    refine Complex.ext ?_ hℓi
    have := congrArg (‖·‖) e1
    simpa [norm_exp] using this
  have hstr : ∀ k, ∀ s : I, Γ 0 k s = strand w k (w.length * (s : ℝ)) := fun k s =>
    eq_strand_of_geometricBraid_eq
      (fun j => (hc j).comp (continuous_const.prodMk continuous_id))
      (fun j => (hends 0 ⟨le_rfl, zero_le_one⟩ j).1) h0 k s.2.1 s.2.2
  have hne : ∀ v : I, ∀ s : I, Γ v p s - Γ v q s ≠ 0 := fun v s =>
    sub_ne_zero.2 fun h => hpq (hinj v v.2 s s.2 h)
  let A : C(I × I, {z : ℂ // z ≠ 0}) :=
    ⟨fun x => ⟨Γ x.1 p x.2 - Γ x.1 q x.2, hne x.1 x.2⟩, by
      have hq : Continuous fun x : I × I => ((x.1 : ℝ), (x.2 : ℝ)) :=
        (continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)
      exact Continuous.subtype_mk (((hc p).comp hq).sub ((hc q).comp hq)) _⟩
  let a : I → C(I, {z : ℂ // z ≠ 0}) := fun v =>
    A.comp ((ContinuousMap.const I v).prodMk (ContinuousMap.id I))
  have hΓ0 : ∀ v : I, Γ v p 0 - Γ v q 0 = exp (ℓ₀ 0) := fun v => by
    rw [(hends v v.2 p).1, (hends v v.2 q).1, e0]
  have ha0 : ∀ v, a v 0 = (⟨exp (ℓ₀ 0), exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) := fun v =>
    Subtype.ext (hΓ0 v)
  have hrel : (a 0).HomotopicRel (a 1) {0, 1} := by
    refine ⟨{ toFun := fun x => A x
              continuous_toFun := A.continuous
              map_zero_left := fun v => rfl
              map_one_left := fun v => rfl
              prop' := ?_ }⟩
    intro v s hs
    refine Subtype.ext ?_
    show Γ v p s - Γ v q s = Γ (0 : I) p s - Γ (0 : I) q s
    rcases hs with rfl | rfl
    · exact (hΓ0 v).trans (hΓ0 0).symm
    · rw [Icc.coe_one, (hends v v.2 p).2, (hends v v.2 q).2]
      simp
  have cov := Complex.isCoveringMap_exp
  have hlift : (fun s : I => ℓ₀ (w.length * (s : ℝ))) = cov.liftPath (a 0) (ℓ₀ 0) (ha0 0) := by
    refine (cov.eq_liftPath_iff (ha0 0)).2 ⟨hℓc.comp (by fun_prop), funext fun s =>
      Subtype.ext ?_, by simp⟩
    show exp (ℓ₀ (w.length * (s : ℝ))) = Γ (0 : I) p s - Γ (0 : I) q s
    rw [hℓe, Icc.coe_zero, hstr, hstr]
  refine ⟨fun s => cov.liftPath (a 1) (ℓ₀ 0) (ha0 1) (projIcc 0 1 zero_le_one s),
    (ContinuousMap.continuous _).comp continuous_projIcc, ?_, ?_, fun s hs => ?_⟩
  · simp only [projIcc_left, projIcc_right, Set.Icc.mk_zero, Set.Icc.mk_one]
    rw [← cov.liftPath_apply_one_eq_of_homotopicRel hrel (ℓ₀ 0) (ha0 0) (ha0 1),
      cov.liftPath_zero, ← congrFun hlift 1]
    simp [hloop]
  · simp only [projIcc_left, Set.Icc.mk_zero, cov.liftPath_zero, e0]
  · simp only [projIcc_of_mem zero_le_one hs]
    exact congrArg Subtype.val
      (congrFun (cov.liftPath_lifts (a 1) (ℓ₀ 0) (ha0 1)) ⟨s, hs⟩)

end Braid
