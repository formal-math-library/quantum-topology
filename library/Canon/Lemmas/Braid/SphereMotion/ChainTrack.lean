/-
The motion of the points along a chain of half twists.
-/
import Canon.Lemmas.Braid.DiscMotion.BraidRelation
import Canon.Lemmas.Braid.SphereMotion.Generation
import Canon.Lemmas.Braid.StrandLayer

/-!
# The motion of the points along a chain of half twists

Along the word of the letters `(0, false), …, (n - 2, false)` the point `0` travels to `n - 1`
below all the other points, which keep their order.  Two motions of this kind with the same ends
are homotopic: both are homotopic by straight lines to the motion along which the point `0`
travels on an arc below the real axis and the other points slide along the axis.

## Main definitions

* `Braid.SphereMotion.shift m`: the permutation that moves `0` to the last point and every other
  point one step down.
* `Braid.SphereMotion.Underneath q`: the first point lies below the others, which keep their
  order.

## Main results

* `Braid.SphereMotion.homotopic_of_underneath`: two such motions are homotopic.
* `Braid.SphereMotion.underneath_strand`, `Braid.SphereMotion.strand_chain_end`: the strands of
  the chain are such a motion and end at the shifted configuration.
-/

open Set Filter Topology ConfigurationSpace
open scoped unitInterval

namespace Braid

namespace SphereMotion

variable {n m : ℕ}

/-- The permutation that moves `0` to the last point and every other point one step down. -/
def shift (m : ℕ) : Equiv.Perm (Fin (m + 1)) :=
  (finRotate (m + 1)).symm

/-- The shift moves `0` to the last point. -/
theorem shift_val_of_eq {k : Fin (m + 1)} (hk : k.val = 0) : (shift m k).val = m := by
  have h : shift m k = Fin.last m := by
    rw [shift, Equiv.symm_apply_eq, finRotate_last]
    exact Fin.ext hk
  rw [h, Fin.val_last]

/-- The shift moves every other point one step down. -/
theorem shift_val_of_ne {k : Fin (m + 1)} (hk : k.val ≠ 0) :
    (shift m k).val = k.val - 1 := by
  have hlt : k.val - 1 < m := by omega
  have h : shift m k = ⟨k.val - 1, by omega⟩ := by
    rw [shift, Equiv.symm_apply_eq, finRotate_of_lt hlt]
    exact Fin.ext (by show k.val = k.val - 1 + 1; omega)
  rw [h]

/-- The point with the label `0` lies below the others, and of two others at the same height the
one with the larger label is on the right. -/
def Underneath (q : Fin n → ℂ) : Prop :=
  (∀ j k : Fin n, j.val = 0 → (q j).im ≤ (q k).im) ∧
    ∀ j k : Fin n, 0 < j.val → j < k → (q j).im = (q k).im → (q j).re < (q k).re

/-- A number of negative imaginary part is not opposite to a non-zero number of imaginary part
at most zero. -/
theorem notOpposite_of_im_neg {d d' : ℂ} (hd : d.im ≤ 0) (h0 : d ≠ 0) (hd' : d'.im < 0) :
    NotOpposite d d' := by
  intro r hr0 hr1 h
  have h1 := congrArg Complex.im h
  simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.zero_im] at h1
  rcases hr0.eq_or_lt with rfl | hr
  · exact h0 (by simpa using h)
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hr1) hd,
      mul_neg_of_pos_of_neg hr hd']

/-- A positive real number is not opposite to a number that is not real and not positive. -/
theorem notOpposite_of_pos {d d' : ℂ} (hd : d.im = 0 → 0 < d.re) (hd'i : d'.im = 0)
    (hd'r : 0 < d'.re) : NotOpposite d d' := by
  intro r hr0 hr1 h
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.zero_im, hd'i, mul_zero,
    add_zero] at h1
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.zero_re] at h2
  rcases mul_eq_zero.1 h1 with h3 | h3
  · rw [sub_eq_zero] at h3
    rw [← h3] at h2
    simp at h2
    linarith
  · have h4 := hd h3
    rcases hr0.eq_or_lt with rfl | hr
    · simp at h2
      linarith
    · nlinarith [mul_pos hr hd'r, mul_nonneg (sub_nonneg.2 hr1) h4.le]

/-- Paths of configurations of the plane whose differences are nowhere opposite are
homotopic. -/
theorem homotopic_of_notOpposite {x y : Tuples n} (γ γ' : Path x y)
    (h : ∀ (s : I) (j k : Fin n), j < k →
      NotOpposite ((γ s).1 k - (γ s).1 j) ((γ' s).1 k - (γ' s).1 j)) : γ.Homotopic γ' := by
  have hc : ∀ (δ : Path x y) k, Continuous fun p : I × I => (δ p.2).1 k := fun δ k =>
    (continuous_apply k).comp (continuous_subtype_val.comp (δ.continuous.comp continuous_snd))
  refine ⟨{
    toFun := fun p => ⟨fun k => ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (γ p.2).1 k +
      ((p.1 : ℝ) : ℂ) * (γ' p.2).1 k, fun j k hjk => ?inj⟩
    continuous_toFun := continuous_induced_rng.2 (continuous_pi fun k => by
      have h1 := hc γ k
      have h2 := hc γ' k
      have h3 : Continuous fun p : I × I => (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact ((Complex.continuous_ofReal.comp (continuous_const.sub h3)).mul h1).add
        ((Complex.continuous_ofReal.comp h3).mul h2))
    map_zero_left := fun s => Subtype.ext (funext fun k => by simp)
    map_one_left := fun s => Subtype.ext (funext fun k => by simp)
    prop' := fun s t ht => ?_ }⟩
  case inj =>
    simp only at hjk
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact h p.2 j k h' p.1 p.1.2.1 p.1.2.2 (by linear_combination -hjk)
    · exact h p.2 k j h' p.1 p.1.2.1 p.1.2.2 (by linear_combination hjk)
  refine Subtype.ext (funext fun k => ?_)
  rcases ht with rfl | rfl <;> simp <;> ring

/-- The point `0` travels on an arc below the axis to the last point, the others slide down. -/
noncomputable def slidePoint (m : ℕ) (t : ℝ) (k : Fin (m + 1)) : ℂ :=
  if k.val = 0 then ⟨t * m, -(t * (1 - t))⟩ else ⟨(k.val : ℝ) - t, 0⟩

/-- The slide as a path of configurations. -/
theorem exists_slide (m : ℕ) :
    ∃ γ : Path (natConf (1 : Equiv.Perm (Fin (m + 1)))) (natConf (shift m)),
      ∀ (t : I) k, (γ t).1 k = slidePoint m t k := by
  refine ⟨{ toFun := fun t => ⟨slidePoint m t, fun j k hjk => ?_⟩
            continuous_toFun := continuous_induced_rng.2 (continuous_pi fun k => ?_)
            source' := Subtype.ext (funext fun k => ?_)
            target' := Subtype.ext (funext fun k => ?_) }, fun t k => rfl⟩
  · simp only [slidePoint] at hjk
    split_ifs at hjk with hj hk hk
    · exact Fin.ext (hj.trans hk.symm)
    · have hre := congrArg Complex.re hjk
      have him := congrArg Complex.im hjk
      simp only at hre him
      rcases mul_eq_zero.1 (neg_eq_zero.1 him) with h | h
      · rw [h, zero_mul, sub_zero] at hre
        exact absurd (by exact_mod_cast hre.symm) hk
      · rw [show (t : ℝ) = 1 by linarith, one_mul] at hre
        have : (m : ℝ) + 1 = k.val := by linarith
        have : m + 1 = k.val := by exact_mod_cast this
        omega
    · have hre := congrArg Complex.re hjk
      have him := congrArg Complex.im hjk
      simp only at hre him
      rcases mul_eq_zero.1 (neg_eq_zero.1 him.symm) with h | h
      · rw [h, zero_mul, sub_zero] at hre
        exact absurd (by exact_mod_cast hre) hj
      · rw [show (t : ℝ) = 1 by linarith, one_mul] at hre
        have : (m : ℝ) + 1 = j.val := by linarith
        have : m + 1 = j.val := by exact_mod_cast this
        omega
    · have hre := congrArg Complex.re hjk
      simp only at hre
      exact Fin.ext (by exact_mod_cast (by linarith : (j.val : ℝ) = k.val))
  · dsimp only [Function.comp_def, slidePoint]
    by_cases hk : k.val = 0
    · simp only [if_pos hk]
      exact Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk (f := fun t : I => (t : ℝ) * m) (by fun_prop)
          (g := fun t : I => -((t : ℝ) * (1 - t))) (by fun_prop))
    · simp only [if_neg hk]
      exact Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk (f := fun t : I => (k.val : ℝ) - t) (by fun_prop)
          (g := fun _ : I => (0 : ℝ)) continuous_const)
  · rw [natConf_apply, Equiv.Perm.one_apply]
    by_cases hk : k.val = 0 <;> apply Complex.ext <;> simp [slidePoint, hk]
  · rw [natConf_apply]
    by_cases hk : k.val = 0
    · rw [shift_val_of_eq hk]
      apply Complex.ext <;> simp [slidePoint, hk]
    · rw [shift_val_of_ne hk, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hk)]
      apply Complex.ext <;> simp [slidePoint, hk]

/-- **Motions underneath are homotopic.**  Two paths from the configuration `0, …, m` to its
shift along which the first point stays below the others and these keep their order are
homotopic. -/
theorem homotopic_of_underneath
    (γ γ' : Path (natConf (1 : Equiv.Perm (Fin (m + 1)))) (natConf (shift m)))
    (hγ : ∀ t, Underneath (γ t).1) (hγ' : ∀ t, Underneath (γ' t).1) : γ.Homotopic γ' := by
  obtain ⟨σ₀, hσ₀⟩ := exists_slide m
  suffices ∀ δ : Path (natConf (1 : Equiv.Perm (Fin (m + 1)))) (natConf (shift m)),
      (∀ t, Underneath (δ t).1) → δ.Homotopic σ₀ from (this γ hγ).trans (this γ' hγ').symm
  intro δ hδ
  refine homotopic_of_notOpposite δ σ₀ fun t j k hjk => ?_
  have hne : (δ t).1 k - (δ t).1 j ≠ 0 := sub_ne_zero.2 fun h => hjk.ne' ((δ t).2 h)
  have hk : k.val ≠ 0 := by have : j.val < k.val := hjk; omega
  have hne' : (σ₀ t).1 k - (σ₀ t).1 j ≠ 0 := sub_ne_zero.2 fun h => hjk.ne' ((σ₀ t).2 h)
  by_cases hend : (t : ℝ) = 0 ∨ (t : ℝ) = 1
  · rw [show (σ₀ t).1 = (δ t).1 by
      rcases hend with h | h
      · rw [show t = 0 from Subtype.ext h, δ.source, σ₀.source]
      · rw [show t = 1 from Subtype.ext h, δ.target, σ₀.target]]
    exact notOpposite_self hne
  rw [not_or] at hend
  rw [hσ₀, hσ₀] at hne' ⊢
  by_cases hj : j.val = 0
  · have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm hend.1)
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 hend.2
    have h2 := (notOpposite_of_im_neg (d := -((δ t).1 k - (δ t).1 j))
      (d' := -(slidePoint m t k - slidePoint m t j)) ?_ (neg_ne_zero.2 hne) ?_).neg
    · simpa only [neg_neg] using h2
    · simp only [Complex.neg_im, Complex.sub_im]
      linarith [(hδ t).1 j k hj]
    · simp only [Complex.neg_im, Complex.sub_im, slidePoint, if_pos hj, if_neg hk]
      nlinarith
  · refine notOpposite_of_pos (fun him => ?_) (by simp [slidePoint, hj, hk]) ?_
    · rw [Complex.sub_re, sub_pos]
      rw [Complex.sub_im, sub_eq_zero] at him
      exact (hδ t).2 j k (Nat.pos_of_ne_zero hj) hjk him.symm
    · simp only [slidePoint, if_neg hj, if_neg hk, Complex.sub_re]
      have : (j.val : ℝ) < k.val := by exact_mod_cast hjk
      linarith

/-- The letters `(i, false), …, (n - 2, false)` move the point `i` below the others to the last
point, and these keep their order. -/
theorem strand_chainFrom (l : List (Fin (n - 1))) :
    ∀ i, i < n → l.map Fin.val = List.range' i (n - 1 - i) → ∀ s : ℝ,
      (∀ k : Fin n, k.val = i → (strand (l.map fun a => (a, false)) k s).im ≤ 0) ∧
      (∀ k : Fin n, k.val ≠ i → 0 ≤ (strand (l.map fun a => (a, false)) k s).im) ∧
      (∀ j k : Fin n, j.val ≠ i → k.val ≠ i → j < k →
        (strand (l.map fun a => (a, false)) j s).re <
          (strand (l.map fun a => (a, false)) k s).re) ∧
      ((l.length : ℝ) ≤ s → ∀ k : Fin n, strand (l.map fun a => (a, false)) k s =
        (((if k.val = i then n - 1 else if i < k.val then k.val - 1 else k.val) : ℕ) : ℂ)) := by
  induction l with
  | nil =>
    intro i hi hl s
    have hin : i = n - 1 := by
      have := congrArg List.length hl
      simp at this
      omega
    refine ⟨fun k _ => by simp, fun k _ => by simp, fun j k _ _ hjk => ?_,
      fun _ k => ?_⟩
    · simp only [List.map_nil, strand, Complex.natCast_re, Nat.cast_lt]
      exact hjk
    · have hk := k.isLt
      have h : (if k.val = i then n - 1 else if i < k.val then k.val - 1 else k.val) = k.val := by
        split_ifs <;> omega
      rw [h]
      simp
  | cons a l ih =>
    intro i hi hl s
    have hlen : n - 1 - i = l.length + 1 := by
      have := congrArg List.length hl
      simp at this
      omega
    rw [hlen, List.range'_succ, List.map_cons, List.cons_eq_cons] at hl
    obtain ⟨ha, hl'⟩ := hl
    have hi1 : i + 1 < n := by have := a.isLt; omega
    obtain ⟨h1, h2, h3, h4⟩ := ih (i + 1) hi1
      (by rw [hl']; congr 1; omega) (s - 1)
    simp only [List.map_cons]
    have hsw : ∀ k : Fin n, k.val ≠ i →
        (BraidGroup.adjSwap n a k).val = if k.val = i + 1 then i else k.val := by
      intro k hk
      split_ifs with h
      · rw [adjSwap_val_right a (h.trans (by rw [ha])), ha]
      · exact adjSwap_val_other a (by omega) (by omega)
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun j k hj hk hjk => ?_, fun hs k => ?_⟩
    · rcases le_total s 1 with hs | hs
      · rw [strand_cons_of_le _ _ _ hs, halfTurn_left_im (a, false) (hk.trans ha.symm)]
        simp only [cond_false]
        linarith [crossBump_nonneg s]
      · rw [strand_cons_of_one_le _ _ _ hs]
        exact h1 _ ((adjSwap_val_left a (hk.trans ha.symm)).trans (by rw [ha]))
    · rcases le_total s 1 with hs | hs
      · rw [strand_cons_of_le _ _ _ hs]
        by_cases hk' : k.val = i + 1
        · rw [halfTurn_right_im (a, false) (hk'.trans (by rw [ha]))]
          simp only [cond_false]
          linarith [crossBump_nonneg s]
        · rw [halfTurn_other_im (a, false) (by simp; omega) (by simp; omega)]
      · rw [strand_cons_of_one_le _ _ _ hs]
        refine h2 _ ?_
        rw [hsw k hk]
        split_ifs <;> omega
    · rcases le_total s 1 with hs | hs
      · rw [strand_cons_of_le _ _ _ hs, strand_cons_of_le _ _ _ hs]
        have hjk' : j.val < k.val := hjk
        have har : (a.val : ℝ) = (i : ℝ) := by rw [ha]
        by_cases hj' : j.val = i + 1
        · have h5 := halfTurn_right_re (a, false) (k := j) (hj'.trans (by rw [ha])) s
          rw [halfTurn_other_re (a, false) (k := k) (by simp; omega) (by simp; omega)]
          have h6 : (i : ℝ) + 2 ≤ k.val := by exact_mod_cast (by omega : i + 2 ≤ k.val)
          simp only at h5
          linarith [h5.2]
        by_cases hk' : k.val = i + 1
        · have h5 := halfTurn_right_re (a, false) (k := k) (hk'.trans (by rw [ha])) s
          rw [halfTurn_other_re (a, false) (k := j) (by simp; omega) (by simp; omega)]
          have h6 : (j.val : ℝ) + 1 ≤ i := by exact_mod_cast (by omega : j.val + 1 ≤ i)
          simp only at h5
          linarith [h5.1]
        rw [halfTurn_other_re (a, false) (k := j) (by simp; omega) (by simp; omega),
          halfTurn_other_re (a, false) (k := k) (by simp; omega) (by simp; omega)]
        exact_mod_cast hjk'
      · rw [strand_cons_of_one_le _ _ _ hs, strand_cons_of_one_le _ _ _ hs]
        have hjk' : j.val < k.val := hjk
        refine h3 _ _ ?_ ?_ (Fin.lt_def.2 ?_)
        · rw [hsw j hj]
          split_ifs <;> omega
        · rw [hsw k hk]
          split_ifs <;> omega
        · rw [hsw j hj, hsw k hk]
          split_ifs <;> omega
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hs
      rw [strand_cons_of_one_le _ _ _ (by linarith [Nat.cast_nonneg (α := ℝ) l.length]),
        h4 (by linarith)]
      congr 1
      by_cases hk : k.val = i
      · rw [adjSwap_val_left a (hk.trans ha.symm)]
        simp [hk, ha]
      · rw [hsw k hk]
        have hk2 := k.isLt
        split_ifs <;> omega

/-- The letters `(0, b), …, (n - 2, b)` in this order. -/
def chain (n : ℕ) (b : Bool) : List (Fin (n - 1) × Bool) :=
  (List.finRange (n - 1)).map fun a => (a, b)

/-- The strands of the chain of negative letters keep the first point underneath. -/
theorem underneath_strand (n : ℕ) (s : ℝ) :
    Underneath fun k : Fin n => strand (chain n false) k s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun j => j.elim0, fun j => j.elim0⟩
  obtain ⟨h1, h2, h3, -⟩ := strand_chainFrom (n := n) (List.finRange (n - 1)) 0 hn
    (by simp [List.map_coe_finRange_eq_range, List.range_eq_range']) s
  refine ⟨fun j k hj => ?_, fun j k hj hjk _ => h3 j k hj.ne' (by omega) hjk⟩
  by_cases hk : k.val = 0
  · rw [Fin.ext (hj.trans hk.symm) (a := j) (b := k)]
  · exact (h1 j hj).trans (h2 k hk)

/-- The chain of negative letters ends at the shifted configuration. -/
theorem strand_chain_end (m : ℕ) (k : Fin (m + 1)) {s : ℝ}
    (hs : ((chain (m + 1) false).length : ℝ) ≤ s) :
    strand (chain (m + 1) false) k s = ((shift m k).val : ℂ) := by
  obtain ⟨-, -, -, h4⟩ := strand_chainFrom (n := m + 1) (List.finRange (m + 1 - 1)) 0 (by omega)
    (by simp [List.map_coe_finRange_eq_range, List.range_eq_range']) s
  rw [chain, h4 (by simpa [chain] using hs)]
  congr 1
  by_cases hk : k.val = 0
  · simp [hk, shift_val_of_eq hk]
  · rw [shift_val_of_ne hk, if_neg hk, if_pos (Nat.pos_of_ne_zero hk)]

end SphereMotion

end Braid
