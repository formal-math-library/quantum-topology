import Canon.Lemmas.ComplementaryLemmas.DiagrammaticUnit.Dihedral
import Canon.Lemmas.ComplementaryLemmas.DiagrammaticUnit.Vertices
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Functions on a dihedral group which are zero away from the identity

Let `s ≠ t` be colours with `m_st` finite. If there are linear forms with values `0` and `1` at the
coroots of `s` and `t`, in either order, and the two-coloured quantum numbers `[j]` with `0 < j <
m_st` are units, then the function on the dihedral group of `s` and `t` which is the product of the
positive roots at `1` and zero elsewhere is a sum of functions `w ↦ p w(q)`.
-/

noncomputable section

open Module CoxeterMatrix CoxeterMatrix.Realization
open CoxeterSystem (braidWord)

namespace ComplementaryLemmas.DiagrammaticUnit

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {W : Type*} [Group W] {cs : CoxeterSystem M W}

/-! ### Sums of functions `w ↦ p w(q)` -/

/-- The constant function `1` is a function `w ↦ p w(q)` of degree zero. -/
theorem one_mem_twistedFunctions : (1 : W → SymmetricAlgebra k (Dual k h)) ∈
    twistedFunctions P cs 0 :=
  Submodule.subset_span ⟨0, 0, 1, 1, SetLike.one_mem_graded _, SetLike.one_mem_graded _,
    add_zero 0, funext fun w => by simp⟩

/-- Products of sums of functions `w ↦ p w(q)` are such sums. -/
theorem mul_mem_twistedFunctions {F G : W → SymmetricAlgebra k (Dual k h)} {d e : ℤ}
    (hF : F ∈ twistedFunctions P cs d) (hG : G ∈ twistedFunctions P cs e) :
    F * G ∈ twistedFunctions P cs (d + e) := by
  induction hF using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add F F' _ _ hF hF' => rw [add_mul]; exact add_mem hF hF'
  | smul t F _ hF => rw [smul_mul_assoc]; exact Submodule.smul_mem _ t hF
  | mem F hF =>
    obtain ⟨i, j, p, q, hp, hq, rfl, rfl⟩ := hF
    induction hG using Submodule.span_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add G G' _ _ hG hG' => rw [mul_add]; exact add_mem hG hG'
    | smul t G _ hG => rw [mul_smul_comm]; exact Submodule.smul_mem _ t hG
    | mem G hG =>
      obtain ⟨i', j', p', q', hp', hq', rfl, rfl⟩ := hG
      refine Submodule.subset_span ⟨i + i', j + j', p * p', q * q', SetLike.mul_mem_graded hp hp',
        SetLike.mul_mem_graded hq hq', by ring, funext fun w => ?_⟩
      rw [Pi.mul_apply, map_mul]
      ring

/-- The functions `w ↦ p - w(q)`. -/
theorem sub_mem_twistedFunctions {i : ℤ} {p q : SymmetricAlgebra k (Dual k h)}
    (hp : p ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) i)
    (hq : q ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) i) :
    (fun w => p - P.polyAction cs w q) ∈ twistedFunctions P cs i := by
  have h1 : (fun w => p * P.polyAction cs w 1) ∈ twistedFunctions P cs i :=
    Submodule.subset_span ⟨i, 0, p, 1, hp, SetLike.one_mem_graded _, add_zero i, rfl⟩
  have h2 : (fun w => 1 * P.polyAction cs w q) ∈ twistedFunctions P cs i :=
    Submodule.subset_span ⟨0, i, 1, q, SetLike.one_mem_graded _, hq, zero_add i, rfl⟩
  refine (congrArg (· ∈ twistedFunctions P cs i) (funext fun w => ?_)).mp (sub_mem h1 h2)
  simp

/-- Products of functions of degree two. -/
theorem prod_mem_twistedFunctions {ι : Type*} (S : Finset ι)
    {F : ι → W → SymmetricAlgebra k (Dual k h)}
    (hF : ∀ i ∈ S, F i ∈ twistedFunctions P cs 2) :
    ∏ i ∈ S, F i ∈ twistedFunctions P cs (2 * S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_mem_twistedFunctions
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have h1 := mul_mem_twistedFunctions (hF i (Finset.mem_insert_self i S))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))
    rwa [show 2 + 2 * (S.card : ℤ) = 2 * ((S.card + 1 : ℕ) : ℤ) by push_cast; ring] at h1

/-! ### The positive roots of a dihedral group -/

variable (P cs) in
/-- The positive roots `α_a`, `a(α_b)`, `ab(α_a)`, … of the dihedral group of two colours. -/
def alternatingRoot : B → B → ℕ → SymmetricAlgebra k (Dual k h)
  | a, _, 0 => SymmetricAlgebra.ι k _ (P.root a)
  | a, b, j + 1 => P.polyAction cs (cs.simple a) (alternatingRoot b a j)

/-- The product of the roots along an alternating word. -/
theorem rootProduct_startingWord [IsDomain k] (a b : B) (n : ℕ) :
    P.rootProduct cs (startingWord a b n) =
      algebraMap _ _ (∏ j ∈ Finset.range n, alternatingRoot P cs a b j) := by
  induction n generalizing a b with
  | zero => simp [startingWord, rootProduct]
  | succ n ih =>
    rw [startingWord, rootProduct, ih, fractionAction_algebraMap, Finset.prod_range_succ', map_prod,
      map_mul, mul_comm]
    rfl

/-- Exchanging the two arguments exchanges the two-coloured quantum numbers. -/
theorem twoColorQuantum_swap (x y : k) (n : ℕ) :
    twoColorQuantum x y n = (twoColorQuantum y x n).swap := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => simp [twoColorQuantum, ih (n + 1) (by omega), ih n (by omega)]

/-- The difference of a linear form and its image under the reflection `(ab)^j a` is a multiple of a
root, and the factor is given by two-coloured quantum numbers. -/
theorem sub_polyAction_eq (a b : B) (j : ℕ) (μ : Dual k h) :
    SymmetricAlgebra.ι k _ μ - P.polyAction cs ((cs.simple a * cs.simple b) ^ j * cs.simple a)
        (SymmetricAlgebra.ι k _ μ) =
      ((twoColorQuantum (-P.root a (P.coroot b)) (-P.root b (P.coroot a)) (j + 1)).1 *
          μ (P.coroot a) +
        (twoColorQuantum (-P.root b (P.coroot a)) (-P.root a (P.coroot b)) j).1 *
          μ (P.coroot b)) • alternatingRoot P cs a b j := by
  induction j generalizing a b μ with
  | zero =>
    rw [pow_zero, one_mul, polyAction_simple_ι, sub_sub_cancel]
    simp [twoColorQuantum, alternatingRoot]
  | succ j ih =>
    have h1 : P.polyAction cs (cs.simple a) (SymmetricAlgebra.ι k _ μ) =
        SymmetricAlgebra.ι k _ (μ - μ (P.coroot a) • P.root a) := by
      rw [polyAction_simple_ι, map_sub, map_smul]
    have h2 : (cs.simple a * cs.simple b) ^ (j + 1) * cs.simple a =
        cs.simple a * ((cs.simple b * cs.simple a) ^ j * cs.simple b * cs.simple a) := by
      rw [mul_pow_mul, pow_succ, mul_assoc ((cs.simple b * cs.simple a) ^ j)]
    have h3 : SymmetricAlgebra.ι k _ μ = P.polyAction cs (cs.simple a)
        (SymmetricAlgebra.ι k _ (μ - μ (P.coroot a) • P.root a)) := by
      rw [← h1, ← polyAction_mul_apply, cs.simple_mul_simple_self, polyAction_one_apply]
    rw [h2, polyAction_mul_apply, polyAction_mul_apply, h1, h3, ← map_sub, ih, map_smul,
      alternatingRoot]
    congr 1
    rw [twoColorQuantum, twoColorQuantum_swap _ _ (j + 1)]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, P.root_coroot, smul_eq_mul, Prod.fst_swap]
    ring

omit [Module.Free k h] [Module.Finite k h] in
/-- Linear forms have degree two. -/
theorem ι_mem_doubledIntGrading (μ : Dual k h) : SymmetricAlgebra.ι k _ μ ∈
    SymmetricAlgebra.doubledIntGrading k (Dual k h) 2 :=
  Submodule.mem_iSup_of_mem 1 <| Submodule.mem_iSup_of_mem (by norm_num)
    (by rw [pow_one]; exact LinearMap.mem_range_self _ _)

/-- A sum of functions `w ↦ p w(q)` which is the product of the positive roots of a dihedral group
at `1` and zero at its other elements. -/
theorem exists_pointFunction (hd : P.IsDemazureSurjective) {a b : B} (hm : M a b ≠ 0)
    {ϖ : Dual k h} (ha : ϖ (P.coroot a) = 0) (hb : ϖ (P.coroot b) = 1)
    (hq : ∀ j, 0 < j → j < M a b →
      IsUnit (twoColorQuantum (-P.root b (P.coroot a)) (-P.root a (P.coroot b)) j).1) :
    ∃ F ∈ twistedFunctions P cs (2 * M a b),
      F 1 = ∏ j ∈ Finset.range (M a b), alternatingRoot P cs a b j ∧
        ∀ w ∈ Subgroup.closure {cs.simple a, cs.simple b}, w ≠ 1 → F w = 0 := by
  obtain ⟨δ, hδ⟩ := (hd a).2 1
  replace hδ : δ (P.coroot a) = 1 := hδ
  have haϖ : P.polyAction cs (cs.simple a) (SymmetricAlgebra.ι k _ ϖ) =
      SymmetricAlgebra.ι k _ ϖ := by
    rw [polyAction_simple_ι, ha, zero_smul, sub_zero]
  set c := cs.simple a * cs.simple b with hc
  set κ : ℕ → k := fun j => Ring.inverse
    (twoColorQuantum (-P.root b (P.coroot a)) (-P.root a (P.coroot b)) j).1 with hκ
  have hcϖ : ∀ j ∈ Finset.Ico 1 (M a b), κ j • (SymmetricAlgebra.ι k _ ϖ -
      P.polyAction cs (c ^ j) (SymmetricAlgebra.ι k _ ϖ)) = alternatingRoot P cs a b j := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have h1 := sub_polyAction_eq (P := P) (cs := cs) a b j ϖ
    rw [polyAction_mul_apply, haϖ, ha, hb, mul_zero, zero_add, mul_one] at h1
    rw [h1, smul_smul, hκ, Ring.inverse_mul_cancel _ (hq j (by omega) hj.2), one_smul]
  refine ⟨(fun w => SymmetricAlgebra.ι k _ δ - P.polyAction cs w
    (P.polyAction cs (cs.simple a) (SymmetricAlgebra.ι k _ δ))) *
      ∏ j ∈ Finset.Ico 1 (M a b), κ j • fun w => SymmetricAlgebra.ι k _ ϖ -
        P.polyAction cs w (P.polyAction cs (c ^ j) (SymmetricAlgebra.ι k _ ϖ)), ?_, ?_, ?_⟩
  · have h1 := mul_mem_twistedFunctions (sub_mem_twistedFunctions (P := P) (cs := cs)
      (ι_mem_doubledIntGrading δ) (polyAction_mem P cs (cs.simple a) (ι_mem_doubledIntGrading δ)))
      (prod_mem_twistedFunctions (Finset.Ico 1 (M a b)) fun j _ => Submodule.smul_mem _ (κ j)
        (sub_mem_twistedFunctions (ι_mem_doubledIntGrading ϖ)
          (polyAction_mem P cs (c ^ j) (ι_mem_doubledIntGrading ϖ))))
    rwa [Nat.card_Ico, show 2 + 2 * ((M a b - 1 : ℕ) : ℤ) = 2 * M a b by
      have := Nat.one_le_iff_ne_zero.2 hm
      push_cast [this]
      ring] at h1
  · rw [Pi.mul_apply, Finset.prod_apply, polyAction_one_apply, polyAction_simple_ι, sub_sub_cancel,
      hδ, one_smul, Finset.range_eq_Ico,
      Finset.prod_eq_prod_Ico_succ_bot (Nat.pos_of_ne_zero hm)]
    refine congrArg₂ _ rfl (Finset.prod_congr rfl fun j hj => ?_)
    rw [Pi.smul_apply, polyAction_one_apply]
    exact hcϖ j hj
  · intro w hw hw₁
    rw [Pi.mul_apply, Finset.prod_apply]
    obtain ⟨j, hj, h1⟩ := exists_pow_eq_of_mem_closure cs hm (inv_mem hw)
    rcases Nat.eq_zero_or_pos j with rfl | hj₀
    · rw [pow_zero, one_mul, inv_eq_one, or_iff_right hw₁] at h1
      rw [← polyAction_mul_apply, ← h1, mul_inv_cancel, polyAction_one_apply, sub_self, zero_mul]
    · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_Ico.2 ⟨hj₀, hj⟩) ?_)
      rw [Pi.smul_apply, ← polyAction_mul_apply]
      have h2 : P.polyAction cs (w * c ^ j) (SymmetricAlgebra.ι k _ ϖ) =
          SymmetricAlgebra.ι k _ ϖ := by
        rcases h1 with h1 | h1
        · rw [← h1, mul_inv_cancel, polyAction_one_apply]
        · rw [← haϖ, ← polyAction_mul_apply, mul_assoc, ← h1, mul_inv_cancel,
            polyAction_one_apply, haϖ]
      rw [h2, sub_self, smul_zero]

/-- The conclusion for the braid word of two colours, whose first letter is one or the other. -/
theorem hasPointFunction [IsDomain k] (hd : P.IsDemazureSurjective) {s t : B} (hm : M s t ≠ 0)
    (hϖ : ∃ ϖ : Dual k h, ϖ (P.coroot s) = 0 ∧ ϖ (P.coroot t) = 1)
    (hϖ' : ∃ ϖ : Dual k h, ϖ (P.coroot t) = 0 ∧ ϖ (P.coroot s) = 1)
    (hq : ∀ j, 0 < j → j < M s t →
      IsUnit (twoColorQuantum (-P.root t (P.coroot s)) (-P.root s (P.coroot t)) j).1 ∧
        IsUnit (twoColorQuantum (-P.root t (P.coroot s)) (-P.root s (P.coroot t)) j).2) :
    HasPointFunction P cs s t := by
  rw [HasPointFunction, braidWord, alternatingWord_eq_startingWord]
  by_cases h2 : Even (M s t)
  · obtain ⟨ϖ, hs, ht⟩ := hϖ
    obtain ⟨F, hF, hF₁, hF₀⟩ := exists_pointFunction (cs := cs) hd hm hs ht
      fun j h0 hj => (hq j h0 hj).1
    refine ⟨F, hF, ?_, hF₀⟩
    rw [if_pos h2, if_pos h2, rootProduct_startingWord, hF₁]
  · obtain ⟨ϖ, ht, hs⟩ := hϖ'
    have hst := M.symmetric t s
    obtain ⟨F, hF, hF₁, hF₀⟩ := exists_pointFunction (cs := cs) hd (hst.trans_ne hm) ht hs
      fun j h0 hj => by
        rw [twoColorQuantum_swap]
        exact (hq j h0 (hj.trans_eq hst)).2
    refine ⟨F, ?_, ?_, ?_⟩
    · rwa [← hst]
    · rw [if_neg h2, if_neg h2, rootProduct_startingWord, hF₁, ← hst]
    · rwa [Set.pair_comm]

end ComplementaryLemmas.DiagrammaticUnit
