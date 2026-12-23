import Canon.Lemmas.Algebra.SlTwoCommutation
import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.Integrable

/-!
# Integral forms of highest weight modules

The divided powers of the operators `f_i` make from the highest weight vector a subgroup of the
highest weight module that is kept by the divided powers of all `e_i` and `f_i`.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.KacMoodyGroup

variable {I : Type*} {A : Matrix I I ℤ} (l : I → ℤ)

variable (A) in
/-- The vector that the divided powers `f_i^(n)`, for the members of a list, make from the highest
weight vector. -/
def dividedVector : List (I × ℕ) → highest A l
  | [] => top A l
  | p :: w => dividedPower (opF A l p.1) p.2 (dividedVector w)

variable (A) in
/-- The subgroup of the highest weight module spanned by the vectors that divided powers of the
`f_i` make from the highest weight vector. -/
def lattice : Submodule ℤ (highest A l) := Submodule.span ℤ (Set.range (dividedVector A l))

/-- The divided powers of the `f_i` keep the lattice. -/
lemma dividedPower_opF_mem (i : I) (n : ℕ) {v : highest A l} (hv : v ∈ lattice A l) :
    dividedPower (opF A l i) n v ∈ lattice A l := by
  refine (Submodule.span_le (p := (lattice A l).comap
    ((dividedPower (opF A l i) n).restrictScalars ℤ))).2 ?_ hv
  rintro _ ⟨w, rfl⟩
  exact Submodule.subset_span ⟨(i, n) :: w, rfl⟩

variable [DecidableEq I] (hA : A.IsGeneralizedCartan)

include hA in
/-- The vectors that divided powers make are weight vectors. -/
lemma exists_weight_dividedVector (i : I) (w : List (I × ℕ)) :
    ∃ c : ℤ, opH A l i (dividedVector A l w) = c • dividedVector A l w := by
  induction w with
  | nil => exact ⟨l i, opH_top A l i⟩
  | cons p w ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c - A i p.1 * p.2, ?_⟩
    change opH A l i ((p.2.factorial : ℚ)⁻¹ • ((opF A l p.1) ^ p.2) (dividedVector A l w)) =
      (c - A i p.1 * p.2) • ((p.2.factorial : ℚ)⁻¹ • ((opF A l p.1) ^ p.2) (dividedVector A l w))
    rw [map_smul, weight_pow ((opRelations l hA).lie_h_f i p.1) hc, smul_comm]

/-- The divided powers of the `e_i` keep the lattice. -/
lemma dividedPower_opE_mem (i : I) (n : ℕ) {v : highest A l}
    (hv : v ∈ lattice A l) : dividedPower (opE l hA i) n v ∈ lattice A l := by
  refine (Submodule.span_le (p := (lattice A l).comap
    ((dividedPower (opE l hA i) n).restrictScalars ℤ))).2 ?_ hv
  rintro _ ⟨w, rfl⟩
  change dividedPower (opE l hA i) n (dividedVector A l w) ∈ lattice A l
  have H := opRelations l hA
  induction w generalizing n with
  | nil =>
    cases n with
    | zero =>
      rw [dividedPower_zero]
      exact Submodule.subset_span ⟨[], rfl⟩
    | succ n =>
      rw [dividedPower, LinearMap.smul_apply, pow_succ, Module.End.mul_apply]
      change _ • ((opE l hA i) ^ n) (opE l hA i (top A l)) ∈ _
      rw [opE_top, map_zero, smul_zero]
      exact zero_mem _
  | cons p w ih =>
    obtain ⟨j, m⟩ := p
    have : IsAddTorsionFree (highest A l) := .of_module_rat _
    by_cases hij : i = j
    · subst hij
      obtain ⟨c, hc⟩ := exists_weight_dividedVector l hA i w
      have h := SlTwoCommutation.divided_apply_divided_apply
        (e := (opE l hA i).restrictScalars ℤ) (f := (opF A l i).restrictScalars ℤ)
        (hop := (opH A l i).restrictScalars ℤ)
        (em := fun n ↦ (dividedPower (opE l hA i) n).restrictScalars ℤ)
        (fn := fun n ↦ (dividedPower (opF A l i) n).restrictScalars ℤ)
        (pow_eq_dividedPower _) (pow_eq_dividedPower _) (opE_opF_self l hA i) (fun v ↦ ?_)
        (fun v ↦ ?_) hc m n
      · refine (congrArg (· ∈ lattice A l) h).mpr (sum_mem fun t _ ↦ zsmul_mem ?_ _)
        exact dividedPower_opF_mem l i _ (ih _)
      · exact (opH_opE l hA i i v).trans (by rw [hA.diag]; rfl)
      · exact (opH_opF l hA i i v).trans (by rw [hA.diag]; rfl)
    · have h := SlTwoCommutation.divided_commute
        (e := (opE l hA i).restrictScalars ℤ) (f := (opF A l j).restrictScalars ℤ)
        (em := fun n ↦ (dividedPower (opE l hA i) n).restrictScalars ℤ)
        (fn := fun n ↦ (dividedPower (opF A l j) n).restrictScalars ℤ)
        (pow_eq_dividedPower _) (pow_eq_dividedPower _) (opE_opF_of_ne l hA hij) n m
        (dividedVector A l w)
      exact (congrArg (· ∈ lattice A l) h).mpr (dividedPower_opF_mem l j _ (ih _))

end ComplementaryLemmas.KacMoodyGroup
