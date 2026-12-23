import Canon.Lemmas.BraidRep.GenericVerma.Equivariant
import Canon.Lemmas.LawrenceKrammer.HighestWeightVector
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The highest weight vectors two steps below the top

`E` maps the vectors two steps below the top of `V^{⊗n}` onto those one step below, so the
highest weight space `W_{n,2}` has dimension `n (n - 1) / 2`
(`QuantumGroup.GenericVerma.finrank_highest_two`); for `n ≥ 2` and generic parameters it contains
the Krammer vector of `Canon.Lemmas.LawrenceKrammer.HighestWeightVector`
(`highestVector_mem_highest`). The levels are the eigenspaces of `K` (`mem_level_iff_K`).
-/

open scoped TensorProduct

namespace QuantumGroup

namespace GenericVerma

noncomputable section

variable {k : Type*} [Field k] {q s : kˣ}

/-- The tensor powers of `V` as additive groups, over the monoid structure of Mathlib. -/
local instance tensorPowerAddCommGroup {ι : Type} : AddCommGroup (⨂[k] _ : ι, (ℕ →₀ k)) :=
  Module.addCommMonoidToAddCommGroup k

/-- The dimension of the space of vectors `l` steps below the top. -/
theorem finrank_level (n l : ℕ) :
    Module.finrank k (level k n l) = (n + l - 1).choose l := by
  let e := Sym.equivNatSumOfFintype (Fin n) l
  let _ : Fintype {j : Fin n → ℕ // ∑ i, j i = l} := Fintype.ofEquiv _ e
  have h : level k n l = Submodule.span k (Set.range fun j : {j : Fin n → ℕ // ∑ i, j i = l} =>
      tensorBasis k n j.1) := by
    rw [level]
    congr 1
    ext z
    simp [tensorBasis_apply]
  rw [h]
  refine (finrank_span_eq_card
    ((tensorBasis k n).linearIndependent.comp Subtype.val Subtype.val_injective)).trans ?_
  rw [← Fintype.card_congr e, Sym.card_sym_eq_choose, Fintype.card_fin]

/-- `K` on a vector of the tensor basis. -/
theorem powRep_K_tensorBasis (n : ℕ) (j : Fin n → ℕ) :
    powRep q s n (Uq.K k q _ (Finsupp.single 0 1)) (tensorBasis k n j) =
      ((s : k) ^ n * ((q⁻¹ : kˣ) : k) ^ (2 * ∑ i, j i)) • tensorBasis k n j := by
  rw [tensorBasis_apply, powRep_K_tprod]
  simp only [rep_K_single]
  rw [MultilinearMap.map_smul_univ, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_pow_eq_pow_sum, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]

/-- For `q` not a root of unity the levels are the eigenspaces of `K`. -/
theorem mem_level_iff_K (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) {n l : ℕ} {x : ⨂[k]^n (ℕ →₀ k)} :
    x ∈ level k n l ↔ powRep q s n (Uq.K k q _ (Finsupp.single 0 1)) x =
      ((s : k) ^ n * ((q⁻¹ : kˣ) : k) ^ (2 * l)) • x := by
  have hrepr : ∀ j, (tensorBasis k n).repr
      (powRep q s n (Uq.K k q _ (Finsupp.single 0 1)) x) j =
        ((s : k) ^ n * ((q⁻¹ : kˣ) : k) ^ (2 * ∑ i, j i)) * (tensorBasis k n).repr x j := by
    intro j
    have h : (Finsupp.lapply j ∘ₗ (tensorBasis k n).repr.toLinearMap) ∘ₗ
        powRep q s n (Uq.K k q _ (Finsupp.single 0 1)) =
        ((s : k) ^ n * ((q⁻¹ : kˣ) : k) ^ (2 * ∑ i, j i)) •
          (Finsupp.lapply j ∘ₗ (tensorBasis k n).repr.toLinearMap) := by
      refine (tensorBasis k n).ext fun i => ?_
      by_cases hij : i = j
      · simp [powRep_K_tensorBasis, hij]
      · simp [powRep_K_tensorBasis, Finsupp.single_eq_of_ne (Ne.symm hij)]
    simpa using LinearMap.congr_fun h x
  have hinj : ∀ m, (q : kˣ)⁻¹ ^ (2 * m) = q⁻¹ ^ (2 * l) → m = l := by
    intro m hm
    rw [inv_pow, inv_pow, inv_inj] at hm
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · refine hq (2 * (l - m)) (by omega) ?_
      rw [show 2 * l = 2 * m + 2 * (l - m) by omega, pow_add] at hm
      exact left_eq_mul.1 hm
    · refine hq (2 * (m - l)) (by omega) ?_
      rw [show 2 * m = 2 * l + 2 * (m - l) by omega, pow_add] at hm
      exact mul_eq_left.1 hm
  rw [mem_level_iff, ← (tensorBasis k n).repr.injective.eq_iff, Finsupp.ext_iff]
  refine forall_congr' fun j => ?_
  rw [hrepr, map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine ⟨fun h => ?_, fun h hj => hinj _ (Units.ext ?_)⟩
  · by_cases hj : (tensorBasis k n).repr x j = 0
    · rw [hj, mul_zero, mul_zero]
    · rw [h hj]
  · push_cast
    rw [Units.val_inv_eq_inv_val] at h
    exact mul_left_cancel₀ (pow_ne_zero n s.ne_zero) (mul_right_cancel₀ hj h)

/-- For `n` factors, the highest weight vectors two steps below the top have dimension
`n (n - 1) / 2`, whatever the parameters. -/
theorem finrank_highest_two (n : ℕ) :
    Module.finrank k (highestBaseChange q s n 2) = n.choose 2 := by
  rcases n with _ | n
  · have h : highestBaseChange q s 0 2 = ⊥ := by
      rw [highestBaseChange_eq, level]
      simp
    rw [h, finrank_bot, Nat.choose_zero_succ]
  · exact finrank_highestBaseChange n.succ_pos 2

/-- The Krammer vector on the first two factors of `V^{⊗(m+2)}`. -/
theorem highestVector_mem_highest (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    (hs : ∀ j : ℕ, lowerCoeff q s j ≠ 0) (m : ℕ) :
    LawrenceKrammer.WeightTwoFrame.highest q s
      (PiTensorProduct.tprod k fun x : Fin (m + 2) => vermaBasis hs ([2, 0, 0].getD x 0))
      (PiTensorProduct.tprod k fun x : Fin (m + 2) => vermaBasis hs ([1, 1, 0].getD x 0))
      (PiTensorProduct.tprod k fun x : Fin (m + 2) => vermaBasis hs ([0, 2, 0].getD x 0)) ∈
      highestBaseChange q s (m + 2) 2 := by
  have hd : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0 := by
    simpa using YangBaxter.zpow_sub_zpow_neg_ne_zero hq 0
  let u : ℕ → ℕ → Fin (m + 2) → ℕ := fun a c => Fin.cons a (Fin.cons c 0)
  have hvec : ∀ a c, (fun x : Fin (m + 2) => [a, c, 0].getD x 0) = u a c := by
    intro a c
    funext x
    cases x using Fin.cases with
    | zero => simp [u]
    | succ x =>
      cases x using Fin.cases with
      | zero => simp [u]
      | succ x =>
        simp only [u, Fin.cons_succ, Fin.val_succ, Pi.zero_apply, List.getD_cons_succ]
        cases (x : ℕ) <;> simp
  let T : (Fin (m + 2) → ℕ) → ⨂[k]^(m + 2) (ℕ →₀ k) := fun g =>
    PiTensorProduct.tprod k fun x => vermaBasis hs (g x)
  have hb : ∀ a c, (PiTensorProduct.tprod k fun x : Fin (m + 2) =>
      vermaBasis hs ([a, c, 0].getD x 0)) = T (u a c) := by
    intro a c
    simp only [T, ← hvec]
  have hT : ∀ g : Fin (m + 2) → ℕ, T g ∈ level k (m + 2) (∑ i, g i) := by
    intro g
    simp only [T, vermaBasis_apply, MultilinearMap.map_smul_univ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl, rfl⟩)
  have hsum : ∀ a c, ∑ i, u a c i = a + c := by
    intro a c
    simp [u, Fin.sum_univ_succ]
  have hE : ∀ a c, powRep q s (m + 2) (Uq.E k q _ 0) (T (u a c)) =
      (raiseCoeff q s a * ((s : k) * ((q⁻¹ : kˣ) : k) ^ (2 * c) * (s : k) ^ m)) •
        T (u (a - 1) c) +
      (raiseCoeff q s c * (s : k) ^ m) • T (u a (c - 1)) := by
    intro a c
    rw [powRep_E_family (rep_E_vermaBasis hs) (rep_K_vermaBasis hs), Fin.sum_univ_succ,
      Fin.sum_univ_succ, Finset.sum_eq_zero (fun x _ => by simp [u, raiseCoeff_zero]), add_zero]
    have hp : ∏ x ∈ Finset.Ioi (Fin.succ (0 : Fin (m + 1))),
        ((s : k) * ((q⁻¹ : kˣ) : k) ^ (2 * u a c x)) = (s : k) ^ m := by
      rw [Fin.prod_Ioi_succ, Fin.prod_Ioi_zero]
      simp [u]
    have hu : ∀ x, Function.update (u a c) (Fin.succ (0 : Fin (m + 1))) x = u a x := fun x => by
      simp only [u, ← Fin.cons_update, Fin.update_cons_zero]
    rw [hp, hu, Fin.prod_Ioi_zero, Fin.prod_univ_succ]
    simp [T, u, Fin.update_cons_zero]
  simp only [highestBaseChange_eq, Submodule.mem_inf, LinearMap.mem_ker, hb,
    LawrenceKrammer.WeightTwoFrame.highest]
  refine ⟨?_, ?_⟩
  · refine add_mem (add_mem ?_ ?_) ?_ <;> refine Submodule.smul_mem _ _ ?_
    · simpa [hsum] using hT (u 2 0)
    · simpa [hsum] using hT (u 1 1)
    · simpa [hsum] using hT (u 0 2)
  · simp only [map_add, map_smul, hE, Nat.add_one_sub_one, Nat.zero_sub, raiseCoeff,
      YangBaxter.raiseScalar_eq]
    have hqq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := q.mul_inv
    have hss : (s : k) * ((s⁻¹ : kˣ) : k) = 1 := s.mul_inv
    simp only [LawrenceKrammer.raiseTwoCoeff, pow_zero, pow_one, mul_zero, mul_one,
      smul_add, smul_smul]
    rw [Units.val_inv_eq_inv_val] at hqq hss
    match_scalars <;> grobner

/-- The Krammer vector is not zero when the value of `E` on `v_2` is not zero. -/
theorem highestVector_ne_zero (h2 : LawrenceKrammer.raiseTwoCoeff q s ≠ (0 : k))
    (hs : ∀ j : ℕ, lowerCoeff q s j ≠ 0) (m : ℕ) :
    LawrenceKrammer.WeightTwoFrame.highest q s
      (PiTensorProduct.tprod k fun x : Fin (m + 2) => vermaBasis hs ([2, 0, 0].getD x 0))
      (PiTensorProduct.tprod k fun x : Fin (m + 2) => vermaBasis hs ([1, 1, 0].getD x 0))
      (PiTensorProduct.tprod k fun x : Fin (m + 2) => vermaBasis hs ([0, 2, 0].getD x 0)) ≠
      0 := by
  intro h
  let b := Basis.piTensorProduct (R := k) fun _ : Fin (m + 2) => vermaBasis hs
  have hb : ∀ g : Fin (m + 2) → ℕ,
      (PiTensorProduct.tprod k fun x => vermaBasis hs (g x)) = b g := fun g => by simp [b]
  simp only [LawrenceKrammer.WeightTwoFrame.highest, hb] at h
  have h' := congrArg (fun x => b.repr x fun x : Fin (m + 2) =>
    [1, 1, 0].getD x 0) h
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_eq_same, map_zero, Finsupp.zero_apply] at h'
  rw [Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne] at h'
  · simp [h2] at h'
  all_goals
    intro e
    have := congrFun e 0
    simp at this

end

end GenericVerma

end QuantumGroup
