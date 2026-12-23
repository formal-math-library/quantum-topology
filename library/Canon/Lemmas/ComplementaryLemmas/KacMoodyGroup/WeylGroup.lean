import Canon.GroupTheory.Coxeter.WeylElement
import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.GradedRoots
import Mathlib.GroupTheory.Coxeter.Length

/-!
# The Weyl group and the simple roots

The Coxeter group of a generalised Cartan matrix acts on the weights by the simple reflections. If
`w s_i` is longer than `w`, then `w α_i` is a sum of simple roots.
-/

namespace ComplementaryLemmas.KacMoodyGroup.GradedRoots

variable {I : Type*} [DecidableEq I] {A : Matrix I I ℤ} {Y : Type*} [AddCommGroup Y]
  (G : GradedRoots A Y)

omit [DecidableEq I] in
/-- The entries of a generalised Cartan matrix in two rows. -/
lemma entry_cases (hA : A.IsGeneralizedCartan) {s t : I} (h : s ≠ t) : (A s t = 0 ∧ A t s = 0) ∨
    (A s t = -1 ∧ A t s = -1) ∨ (A s t = -1 ∧ A t s = -2) ∨ (A s t = -2 ∧ A t s = -1) ∨
      (A s t = -1 ∧ A t s = -3) ∨ (A s t = -3 ∧ A t s = -1) ∨ 4 ≤ A s t * A t s := by
  have h1 := hA.nonpos s t h
  have h2 := hA.nonpos t s h.symm
  have h3 := hA.eq_zero_iff s t
  rcases h1.lt_or_eq with h1 | h1
  · have h4 : A t s < 0 := lt_of_le_of_ne h2 fun h ↦ h1.ne (h3.2 h)
    by_contra hc
    simp only [not_or, not_le, not_and] at hc
    have h5 : -4 < A s t := by nlinarith
    have h6 : -4 < A t s := by nlinarith
    interval_cases (A s t) <;> interval_cases (A t s) <;> omega
  · exact .inl ⟨h1, h3.1 h1⟩

/-- The entries of the Coxeter matrix off the diagonal. -/
lemma toCoxeterMatrix_apply {s t : I} (h : s ≠ t) : A.toCoxeterMatrix s t =
    if A s t * A t s = 0 then 2 else if A s t * A t s = 1 then 3 else
      if A s t * A t s = 2 then 4 else if A s t * A t s = 3 then 6 else 0 := by
  simp only [Matrix.toCoxeterMatrix, Matrix.of_apply, h, if_false]

/-- The simple reflections on a vector and combinations of two simple roots. -/
lemma reflection_add (s t : I) (y : Y) (a b : ℤ) :
    G.reflection s (y + a • G.root s + b • G.root t) =
      y + (-G.coroot s y - a - b * A s t) • G.root s + b • G.root t := by
  rw [reflection_apply, map_add, map_add, map_zsmul, map_zsmul, G.coroot_root, G.coroot_root,
    G.isGeneralizedCartan.diag]
  module

/-- The simple reflections satisfy the relations of the Coxeter group. -/
theorem isLiftable_reflection :
    A.toCoxeterMatrix.IsLiftable G.reflection := by
  intro s t
  refine DFunLike.ext _ _ fun y ↦ ?_
  obtain rfl | h := eq_or_ne s t
  · rw [A.toCoxeterMatrix.diagonal, pow_one]
    exact G.reflection_reflection s y
  have hs := G.reflection_add s t
  have ht (y : Y) (a b : ℤ) : G.reflection t (y + a • G.root s + b • G.root t) =
      y + a • G.root s + (-G.coroot t y - b - a * A t s) • G.root t := by
    rw [add_right_comm, G.reflection_add, add_right_comm]
  have h0 (y : Y) (a b : ℤ) (ha : a = 0) (hb : b = 0) : y + a • G.root s + b • G.root t = y := by
    rw [ha, hb, zero_smul, zero_smul, add_zero, add_zero]
  rw [toCoxeterMatrix_apply h, AddMonoid.End.one_apply]
  conv_lhs => rw [← h0 y 0 0 rfl rfl]
  rcases entry_cases G.isGeneralizedCartan h with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h4
  rotate_left 6
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), pow_zero,
      AddMonoid.End.one_apply, h0 y 0 0 rfl rfl]
  all_goals
    rw [h1, h2]
    simp only [Int.reduceNeg, Int.reduceMul, Int.reduceEq, if_true, if_false, pow_succ, pow_zero,
      one_mul, AddMonoid.End.coe_mul, Function.comp_apply, hs, ht]
    refine h0 y _ _ ?_ ?_ <;> simp only [h1, h2] <;> ring

/-- The action of the Weyl group on the weights. -/
noncomputable def act : A.toCoxeterMatrix.Group →* AddMonoid.End Y :=
  A.toCoxeterMatrix.toCoxeterSystem.lift ⟨G.reflection, G.isLiftable_reflection⟩

/-- The generators act by the simple reflections. -/
lemma act_simple (i : I) : G.act (A.toCoxeterMatrix.toCoxeterSystem.simple i) = G.reflection i :=
  A.toCoxeterMatrix.toCoxeterSystem.lift_apply_simple G.isLiftable_reflection i

/-- The coefficients of the images of a simple root under alternating products of two simple
reflections. -/
def alternatingCoeff (a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => if Even n then ((alternatingCoeff a b n).1,
      b * (alternatingCoeff a b n).1 - (alternatingCoeff a b n).2)
    else (a * (alternatingCoeff a b n).2 - (alternatingCoeff a b n).1, (alternatingCoeff a b n).2)

/-- The images of a simple root under alternating products of two simple reflections. -/
lemma act_alternatingWord (i j : I) (n : ℕ) :
    G.act (A.toCoxeterMatrix.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j n))
      (G.root i) = (alternatingCoeff (-A i j) (-A j i) n).1 • G.root i +
        (alternatingCoeff (-A i j) (-A j i) n).2 • G.root j := by
  induction n with
  | zero =>
    rw [CoxeterSystem.alternatingWord, CoxeterSystem.wordProd_nil, map_one, alternatingCoeff,
      one_smul, zero_smul, add_zero]
    rfl
  | succ n ih =>
    rw [CoxeterSystem.alternatingWord_succ', CoxeterSystem.wordProd_cons, map_mul,
      AddMonoid.End.coe_mul, Function.comp_apply, ih, alternatingCoeff, act_simple]
    split_ifs with h
    · rw [reflection_apply, map_add, map_zsmul, map_zsmul, G.coroot_root, G.coroot_root,
        G.isGeneralizedCartan.diag]
      module
    · rw [reflection_apply, map_add, map_zsmul, map_zsmul, G.coroot_root, G.coroot_root,
        G.isGeneralizedCartan.diag]
      module

/-- The coefficients are nonnegative if the product of the reflections has infinite order. -/
lemma alternatingCoeff_infinite {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 4 ≤ a * b) (n : ℕ) :
    0 ≤ (alternatingCoeff a b n).1 ∧ 0 ≤ (alternatingCoeff a b n).2 ∧
      if Even n then 2 * (alternatingCoeff a b n).2 ≤ b * (alternatingCoeff a b n).1
      else 2 * (alternatingCoeff a b n).1 ≤ a * (alternatingCoeff a b n).2 := by
  induction n with
  | zero => exact ⟨zero_le_one, le_rfl, by simpa [alternatingCoeff] using hb⟩
  | succ n ih =>
    obtain ⟨hx, hy, h'⟩ := ih
    rw [alternatingCoeff]
    by_cases hn : Even n
    · rw [if_pos hn] at h'
      rw [if_pos hn, if_neg (by simpa [Nat.even_add_one] using hn)]
      refine ⟨hx, by linarith, ?_⟩
      nlinarith [mul_nonneg ha (sub_nonneg.2 h'), mul_nonneg (sub_nonneg.2 h) hx]
    · rw [if_neg hn] at h'
      rw [if_neg hn, if_pos (by simpa [Nat.even_add_one] using hn)]
      refine ⟨by linarith, hy, ?_⟩
      nlinarith [mul_nonneg hb (sub_nonneg.2 h'), mul_nonneg (sub_nonneg.2 h) hy]

/-- The coefficients are nonnegative up to the order of the product of the reflections. -/
lemma alternatingCoeff_nonneg (hA : A.IsGeneralizedCartan) {i j : I} (h : i ≠ j) {n : ℕ}
    (hn : A.toCoxeterMatrix i j = 0 ∨ n < A.toCoxeterMatrix i j) :
    0 ≤ (alternatingCoeff (-A i j) (-A j i) n).1 ∧
      0 ≤ (alternatingCoeff (-A i j) (-A j i) n).2 := by
  rw [toCoxeterMatrix_apply h] at hn
  rcases entry_cases hA h with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h4
  rotate_left 6
  · have h5 := alternatingCoeff_infinite (neg_nonneg.2 (hA.nonpos i j h))
      (neg_nonneg.2 (hA.nonpos j i h.symm)) (by rwa [neg_mul_neg]) n
    exact ⟨h5.1, h5.2.1⟩
  all_goals
    rw [h1, h2] at hn ⊢
    simp only [Int.reduceNeg, Int.reduceMul, Int.reduceEq, if_true, if_false, OfNat.ofNat_ne_zero,
      false_or] at hn
    interval_cases n <;> decide

/-- If `w s_i` is longer than `w`, then `w α_i` is a sum of simple roots. -/
theorem act_root_mem (w : A.toCoxeterMatrix.Group) (i : I)
    (h : ¬A.toCoxeterMatrix.toCoxeterSystem.IsRightDescent w i) :
    G.act w (G.root i) ∈ AddSubmonoid.closure (Set.range G.root) := by
  set cs := A.toCoxeterMatrix.toCoxeterSystem with hcs
  induction hl : cs.length w using Nat.strong_induction_on generalizing w i with
  | _ l ih =>
    by_cases hw : w = 1
    · rw [hw, map_one]
      exact AddSubmonoid.subset_closure ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw
    have hij : i ≠ j := fun hij ↦ h (hij ▸ hj)
    classical
    let P (n : ℕ) : Prop := ∃ v, w = v * cs.wordProd (CoxeterSystem.alternatingWord i j n) ∧
      cs.length w = cs.length v + n
    have hP1 : P 1 := by
      refine ⟨w * cs.simple j, ?_, (cs.isRightDescent_iff.1 hj).symm⟩
      rw [CoxeterSystem.alternatingWord, CoxeterSystem.alternatingWord]
      simp [CoxeterSystem.wordProd]
    have hPl {n : ℕ} (hn : P n) : n ≤ cs.length w := by
      obtain ⟨v, -, hv⟩ := hn
      omega
    set n := Nat.findGreatest P (cs.length w)
    have hn1 : 1 ≤ n := Nat.le_findGreatest (hPl hP1) hP1
    obtain ⟨v, hv, hvl⟩ : P n := Nat.findGreatest_spec (hPl hP1) hP1
    have hx : ¬cs.IsRightDescent v (if Even n then j else i) := by
      intro hd
      have hd' := cs.isRightDescent_iff.1 hd
      have hP : P (n + 1) := by
        refine ⟨v * cs.simple (if Even n then j else i), ?_, by omega⟩
        rw [CoxeterSystem.alternatingWord_succ', CoxeterSystem.wordProd_cons, ← mul_assoc,
          CoxeterSystem.simple_mul_simple_cancel_right, ← hv]
      exact Nat.findGreatest_is_greatest (lt_add_one n) (hPl hP) hP
    have hy : ¬cs.IsRightDescent v (if Even n then i else j) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn1
      have hw' : w = v * cs.simple (if Even n then i else j) *
          cs.wordProd (CoxeterSystem.alternatingWord i j m) := by
        rw [hv, hm, CoxeterSystem.alternatingWord_succ', CoxeterSystem.wordProd_cons, ← mul_assoc]
        congr 3
        simp only [Nat.even_add_one]
        split_ifs <;> rfl
      intro hd
      have h1 := cs.length_mul_le (v * cs.simple (if Even n then i else j))
        (cs.wordProd (CoxeterSystem.alternatingWord i j m))
      have h2 := cs.length_wordProd_le (CoxeterSystem.alternatingWord i j m)
      rw [CoxeterSystem.length_alternatingWord] at h2
      rw [← hw'] at h1
      have h3 : cs.length (v * cs.simple (if Even n then i else j)) < cs.length v := hd
      omega
    have hvi : ¬cs.IsRightDescent v i ∧ ¬cs.IsRightDescent v j := by
      split_ifs at hx hy
      exacts [⟨hy, hx⟩, ⟨hx, hy⟩]
    have hm : A.toCoxeterMatrix i j = 0 ∨ n < A.toCoxeterMatrix i j := by
      by_contra hcon
      rw [not_or, not_lt] at hcon
      refine cs.not_isReduced_alternatingWord j i (m := n + 1)
        (A.toCoxeterMatrix.symmetric i j ▸ hcon.1) (by rw [A.toCoxeterMatrix.symmetric]; omega) ?_
      have h1 := cs.length_mul_le v (cs.wordProd (CoxeterSystem.alternatingWord j i (n + 1)))
      have h2 := cs.length_wordProd_le (CoxeterSystem.alternatingWord j i (n + 1))
      rw [CoxeterSystem.alternatingWord_succ, cs.wordProd_concat, ← mul_assoc, ← hv,
        cs.not_isRightDescent_iff.1 h] at h1
      rw [CoxeterSystem.length_alternatingWord, CoxeterSystem.alternatingWord_succ,
        cs.wordProd_concat] at h2
      rw [CoxeterSystem.IsReduced, CoxeterSystem.length_alternatingWord,
        CoxeterSystem.alternatingWord_succ, cs.wordProd_concat]
      omega
    obtain ⟨hx0, hy0⟩ := alternatingCoeff_nonneg G.isGeneralizedCartan hij hm
    rw [hv, map_mul, AddMonoid.End.coe_mul, Function.comp_apply, G.act_alternatingWord, map_add,
      map_zsmul, map_zsmul]
    have key {c : ℤ} (hc : 0 ≤ c) {y : Y} (hy : y ∈ AddSubmonoid.closure (Set.range G.root)) :
        c • y ∈ AddSubmonoid.closure (Set.range G.root) := by
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hc
      rw [natCast_zsmul]
      exact nsmul_mem hy k
    exact add_mem (key hx0 (ih _ (by omega) v i hvi.1 rfl))
      (key hy0 (ih _ (by omega) v j hvi.2 rfl))

/-- If `w s_i` is shorter than `w`, then `-w α_i` is a sum of simple roots. -/
theorem neg_act_root_mem (w : A.toCoxeterMatrix.Group) (i : I)
    (h : A.toCoxeterMatrix.toCoxeterSystem.IsRightDescent w i) :
    -G.act w (G.root i) ∈ AddSubmonoid.closure (Set.range G.root) := by
  have h1 := G.act_root_mem (w * A.toCoxeterMatrix.toCoxeterSystem.simple i) i
    ((CoxeterSystem.isRightDescent_iff_not_isRightDescent_mul _).1 h)
  have h2 : G.reflection i (G.root i) = -G.root i := by
    rw [reflection_apply, G.coroot_root, G.isGeneralizedCartan.diag]
    module
  rwa [map_mul, AddMonoid.End.coe_mul, Function.comp_apply, act_simple, h2, map_neg] at h1

/-- An element of the Weyl group that fixes the simple roots is trivial. -/
theorem eq_one_of_act_root {w : A.toCoxeterMatrix.Group} (h : ∀ i, G.act w (G.root i) = G.root i) :
    w = 1 := by
  by_contra hw
  obtain ⟨i, hi⟩ := A.toCoxeterMatrix.toCoxeterSystem.exists_rightDescent_of_ne_one hw
  have h1 := G.neg_act_root_mem w i hi
  rw [h] at h1
  have h2 : G.Below (G.root i) 0 := by rwa [Below, zero_sub]
  have h3 : G.Below 0 (G.root i) := by
    rw [Below, sub_zero]
    exact AddSubmonoid.subset_closure ⟨i, rfl⟩
  have h4 := congrArg (G.coroot i) (h3.antisymm h2)
  rw [map_zero, G.coroot_root, G.isGeneralizedCartan.diag] at h4
  exact absurd h4 (by decide)

end ComplementaryLemmas.KacMoodyGroup.GradedRoots
