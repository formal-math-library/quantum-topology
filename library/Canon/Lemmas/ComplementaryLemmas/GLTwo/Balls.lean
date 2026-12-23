import Canon.Lemmas.ComplementaryLemmas.GLTwo.HaarScaling
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Locally constant functions of compact support on a non-archimedean local field

A function on `F` that vanishes off a ball `M` and is invariant under translation by a smaller
ball `L` is a finite combination of indicators of cosets of `L`.
-/

open MeasureTheory ValuativeRel IsNonarchimedeanLocalField
open scoped NNReal ENNReal Pointwise

noncomputable section

namespace ComplementaryLemmas.GLTwo

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The ball `{x | |x| ≤ |a|}`, a subgroup of `F`. -/
def ball (a : Fˣ) : AddSubgroup F where
  carrier := {x | normalizedAbsValue F x ≤ normalizedAbsValue F (a : F)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := ((normalizedAbsValue F).map_add x y).trans (max_le hx hy)
  neg_mem' {x} hx := by
    change normalizedAbsValue F (-x) ≤ _
    rwa [Valuation.map_neg]

/-- Membership in the ball of radius `|a|`. -/
theorem mem_ball {a : Fˣ} {x : F} :
    x ∈ ball a ↔ normalizedAbsValue F x ≤ normalizedAbsValue F (a : F) := Iff.rfl

/-- The absolute value of a unit is positive. -/
theorem normalizedAbsValue_unit_pos (a : Fˣ) : 0 < normalizedAbsValue F (a : F) :=
  pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 a.ne_zero)

/-- The ball of radius `|a|` is `a 𝒪`. -/
theorem coe_ball (a : Fˣ) : (ball a : Set F) = a • (𝒪[F] : Set F) := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem, Units.smul_def, smul_eq_mul, SetLike.mem_coe, mem_ball,
    SetLike.mem_coe, ← normalizedAbsValue_le_one_iff', map_mul, Units.val_inv_eq_inv_val, map_inv₀,
    mul_comm, ← div_eq_mul_inv, div_le_one₀ (normalizedAbsValue_unit_pos a)]

/-- Balls are open. -/
theorem isOpen_ball (a : Fˣ) : IsOpen (ball a : Set F) := by
  rw [coe_ball]
  exact (isOpen_integer F).smul a

/-- Balls are compact. -/
theorem isCompact_ball (a : Fˣ) : IsCompact (ball a : Set F) := by
  rw [coe_ball]
  exact (isCompact_integer F).smul a

/-- The absolute value and the valuation order `F` in the same way. -/
theorem normalizedAbsValue_lt_iff {x y : F} :
    normalizedAbsValue F x < normalizedAbsValue F y ↔ valuation F x < valuation F y :=
  ((WithZeroMulInt.toNNReal_strictMono (one_lt_card_residueField F)).comp
    (valueGroupWithZeroIsoInt F).strictMono).lt_iff_lt

/-- Every neighbourhood of `0` contains a ball. -/
theorem exists_ball_subset {s : Set F} (hs : s ∈ nhds (0 : F)) :
    ∃ a : Fˣ, (ball a : Set F) ⊆ s := by
  obtain ⟨γ, hγ, h⟩ := (IsValuativeTopology.hasBasis_nhds_zero' F).mem_iff.1 hs
  obtain ⟨y, rfl⟩ := valuation_surjective γ
  have hy : y ≠ 0 := (Valuation.ne_zero_iff _).1 hγ
  obtain ⟨ϖ, hϖ⟩ := exists_uniformiser F
  refine ⟨Units.mk0 y hy * ϖ, fun x hx => h ?_⟩
  refine normalizedAbsValue_lt_iff.1 (lt_of_le_of_lt (mem_ball.1 hx) ?_)
  rw [Units.val_mul, Units.val_mk0, map_mul, normalizedAbsValue_eq_zpow hϖ, zpow_neg_one]
  exact mul_lt_of_lt_one_right (normalizedAbsValue_unit_pos (Units.mk0 y hy))
    (inv_lt_one_of_one_lt₀ (one_lt_card_residueField F))

/-- The larger of two balls. -/
theorem ball_le_ball {a b : Fˣ} (h : normalizedAbsValue F (a : F) ≤ normalizedAbsValue F (b : F)) :
    ball a ≤ ball b := fun _ hx => (mem_ball.1 hx).trans h

/-- Smaller balls have finite index in larger ones. -/
theorem finite_quotient (M : AddSubgroup F) (hM : IsCompact (M : Set F)) (L : AddSubgroup F)
    (hL : IsOpen (L : Set F)) : Finite (M ⧸ L.addSubgroupOf M) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  exact AddSubgroup.quotient_finite_of_isOpen _ (hL.preimage continuous_subtype_val)

section Cosets

variable {A : Type*} [AddCommGroup A] {M L : AddSubgroup A} [Fintype (M ⧸ L.addSubgroupOf M)]
  {φ : A → ℂ}

omit [Fintype (M ⧸ L.addSubgroupOf M)] in
/-- For `x ∈ M`, the coset of `x` modulo `L` is the one whose representative differs from `x` by
an element of `L`. -/
theorem sub_out_mem_iff {x : A} (hx : x ∈ M) (q : M ⧸ L.addSubgroupOf M) :
    x - (q.out : M) ∈ L ↔ q = (⟨x, hx⟩ : M) := by
  conv_rhs => rw [← QuotientAddGroup.out_eq' q]
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  simp [sub_eq_neg_add]

/-- A function that vanishes off `M` and is invariant under translation by `L` is a finite
combination of indicators of cosets of `L`. -/
theorem eq_sum_cosets (hL : ∀ x, ∀ v ∈ L, φ (x + v) = φ x) (hM : ∀ x ∉ M, φ x = 0) (x : A) :
    φ x = ∑ q : M ⧸ L.addSubgroupOf M,
      φ (q.out : M) * (L : Set A).indicator 1 (x - (q.out : M)) := by
  classical
  by_cases hx : x ∈ M
  · rw [Finset.sum_eq_single ((⟨x, hx⟩ : M) : M ⧸ L.addSubgroupOf M)]
    · have h := (sub_out_mem_iff (L := L) hx ((⟨x, hx⟩ : M) : M ⧸ L.addSubgroupOf M)).2 rfl
      rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
      conv_lhs => rw [← add_sub_cancel (((((⟨x, hx⟩ : M) : M ⧸ L.addSubgroupOf M)).out : M) : A) x]
      exact hL _ _ h
    · intro q _ hq
      rw [Set.indicator_of_notMem (fun h => hq ((sub_out_mem_iff hx q).1 h)), mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · rw [hM x hx, Finset.sum_eq_zero]
    intro q _
    by_cases h : x - (q.out : M) ∈ L
    · have := hL (q.out : M) _ h
      rw [add_sub_cancel, hM x hx] at this
      rw [← this, zero_mul]
    · rw [Set.indicator_of_notMem h, mul_zero]

/-- The sum of the translates of `φ` over `M / L` is constant on `M` and vanishes elsewhere. -/
theorem sum_translates (hL : ∀ x, ∀ v ∈ L, φ (x + v) = φ x) (hM : ∀ x ∉ M, φ x = 0) (x : A) :
    ∑ q : M ⧸ L.addSubgroupOf M, φ (x + (q.out : M)) =
      (M : Set A).indicator 1 x * ∑ q : M ⧸ L.addSubgroupOf M, φ (q.out : M) := by
  by_cases hx : x ∈ M
  · rw [Set.indicator_of_mem hx, Pi.one_apply, one_mul]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft ((⟨x, hx⟩ : M) : M ⧸ L.addSubgroupOf M))
      fun q : M ⧸ L.addSubgroupOf M => φ (q.out : M))
    refine Finset.sum_congr rfl fun q _ => ?_
    have h : x + (q.out : M) - ((((⟨x, hx⟩ : M) : M ⧸ L.addSubgroupOf M) + q).out : M) ∈ L := by
      refine (sub_out_mem_iff (M.add_mem hx q.out.2) _).2 ?_
      conv_lhs => rw [← QuotientAddGroup.out_eq' q]
      rfl
    have := hL ((((⟨x, hx⟩ : M) : M ⧸ L.addSubgroupOf M) + q).out : M) _ h
    rw [add_sub_cancel] at this
    exact this
  · rw [Set.indicator_of_notMem hx, zero_mul, Finset.sum_eq_zero]
    exact fun q _ => hM _ fun h => hx ((M.add_mem_cancel_right q.out.2).1 h)

end Cosets

end ComplementaryLemmas.GLTwo
