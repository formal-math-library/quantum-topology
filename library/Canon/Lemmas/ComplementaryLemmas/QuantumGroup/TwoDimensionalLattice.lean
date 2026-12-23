import Canon.Lemmas.Crystal.Loop.Output
import Canon.Lemmas.Crystal.ModuleCrystalBasis

/-!
# A lattice of the two-dimensional module of quantum `𝔰𝔩₂` that `f̃` does not preserve

Let the index set have exactly one element and let `n default = 1`, so that `V(λ)` is the
two-dimensional module of quantum `𝔰𝔩₂`, with the basis `v_λ`, `θ v_λ`.  The span of `v_λ` and
`q θ v_λ` over the ring `A₀` of the rational functions regular at `q = 0` is the `A₀`-span of a basis
of weight vectors, and it is stable under Kashiwara's operator `ẽ`, but not under `f̃`.

## Main results

* `ComplementaryLemmas.TwoDimensionalLattice.linearIndependent`,
  `ComplementaryLemmas.TwoDimensionalLattice.span_eq_top`: the two vectors are a basis.
* `ComplementaryLemmas.TwoDimensionalLattice.eq_iSup`: the span is the sum of its parts in the weight spaces.
* `ComplementaryLemmas.TwoDimensionalLattice.kashiwaraE_mem`: it is stable under `ẽ`.
* `ComplementaryLemmas.TwoDimensionalLattice.kashiwaraF_vector_notMem`: `f̃ v_λ` is not in it.
-/

namespace ComplementaryLemmas

namespace TwoDimensionalLattice

open QuantumGroup QuantumGroup.IntegrableModule.RootForm

open scoped Pointwise

variable {I : Type*} [Unique I] (C : CartanDatum I) (n : I → ℕ)

/-- The coefficient of `v_λ` in `v_λ` is `1` and in `θ v_λ` it is `0`. -/
theorem counit_eq :
    IntegrableModule.counit C n (vector C n) = 1 ∧
      IntegrableModule.counit C n (LusztigAlgebraB.theta C default • vector C n) = 0 := by
  classical
  have h0 := counit_kashiwaraE_pow_monomial C n default (Nat.zero_le _) []
  have h1 := counit_kashiwaraE_pow_monomial C n default (Nat.zero_le _) [default]
  rw [pow_zero, Module.End.one_apply, List.map_nil, List.prod_nil, Module.End.one_apply,
    List.replicate_zero, if_pos rfl] at h0
  rw [pow_zero, Module.End.one_apply, List.map_singleton, List.prod_singleton, kashiwaraF_vector,
    List.replicate_zero, if_neg (List.cons_ne_nil _ _)] at h1
  exact ⟨h0, h1⟩

/-- When `n default ≥ 1`, one has `ẽ θ v_λ = v_λ`. -/
theorem kashiwaraE_theta_smul_vector (hn : 1 ≤ n default) :
    kashiwaraE C n default (LusztigAlgebraB.theta C default • vector C n) = vector C n := by
  have h := kashiwaraE_pow_kashiwaraF_pow_vector C n default hn
  rwa [pow_one, pow_one, kashiwaraF_vector] at h

/-- When `n default ≥ 1`, the vectors `v_λ` and `q θ v_λ` are linearly independent. -/
theorem linearIndependent (hn : 1 ≤ n default) :
    LinearIndependent (RatFunc ℚ) (fun x : ({vector C n, (RatFunc.X : RatFunc ℚ) •
      LusztigAlgebraB.theta C default • vector C n} : Set (IntegrableModule.RootForm C n)) =>
        (x : IntegrableModule.RootForm C n)) := by
  obtain ⟨h0, h1⟩ := counit_eq C n
  have hne : vector C n ≠
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.theta C default • vector C n := by
    intro h
    rw [h, map_smul, h1, smul_zero] at h0
    exact zero_ne_one h0
  refine (LinearIndepOn.pair_iff id hne).mpr fun a b hab => ?_
  have ha := congrArg (IntegrableModule.counit C n) hab
  simp only [id, map_add, map_smul, map_zero, h0, h1, smul_eq_mul, mul_one, mul_zero,
    add_zero] at ha
  have hb := congrArg (fun x => IntegrableModule.counit C n (kashiwaraE C n default x)) hab
  simp only [id, map_smul, map_zero, ha, zero_smul, zero_add,
    kashiwaraE_theta_smul_vector C n hn, h0, smul_eq_mul, mul_one] at hb
  exact ⟨ha, (mul_eq_zero.mp hb).resolve_right RatFunc.X_ne_zero⟩

/-- When `n default = 1`, the vectors `v_λ` and `q θ v_λ` span `V(λ)` over `ℚ(q)`. -/
theorem span_eq_top (hn : n default = 1) :
    Submodule.span (RatFunc ℚ) {vector C n, (RatFunc.X : RatFunc ℚ) •
      LusztigAlgebraB.theta C default • vector C n} = ⊤ := by
  obtain ⟨S, -, hS, hL⟩ := ((loopOutput C).basis n).lattice
  rw [crystalLattice_eq_of_unique] at hL
  rw [eq_top_iff, ← hS, Submodule.span_le]
  intro x hx
  have hx' := Submodule.subset_span (R := Crystal.regularAtZero) hx
  rw [← hL] at hx'
  refine Submodule.span_induction (p := fun x _ => x ∈ Submodule.span (RatFunc ℚ) {vector C n,
    (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.theta C default • vector C n}) ?_ ?_ ?_ ?_ hx'
  · rintro _ ⟨k, rfl⟩
    dsimp only
    rcases k with _ | _ | k
    · rw [dividedPower_zero, one_smul]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · rw [zero_add, dividedPower_one]
      exact (Submodule.smul_mem_iff _ RatFunc.X_ne_zero).mp
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    · rw [dividedPower_theta_smul_vector_eq_zero C n default (by omega)]
      exact zero_mem _
  · exact zero_mem _
  · exact fun a b _ _ ha hb => add_mem ha hb
  · exact fun a b _ hb => Submodule.smul_mem _ (a : RatFunc ℚ) hb

/-- The `A₀`-span of `v_λ` and `q θ v_λ` is the sum of its parts in the weight spaces. -/
theorem eq_iSup :
    Submodule.span Crystal.regularAtZero {vector C n, (RatFunc.X : RatFunc ℚ) •
        LusztigAlgebraB.theta C default • vector C n} =
      ⨆ wt : (I →₀ ℤ) →+ ℤ, Submodule.span Crystal.regularAtZero {vector C n,
          (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.theta C default • vector C n} ⊓
        (QuantumGroup.weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) wt).restrictScalars
            Crystal.regularAtZero := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun _ => inf_le_left)
  have hW : ∀ ν : I →₀ ℕ, IntegrableModule.RootForm.weightSpace C n ν ≤
      QuantumGroup.weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (IntegrableModule.RootForm C n)
        (rootWeight C n - ν.sum fun j k => (k : ℤ) • (RootDatum.rootLattice C).pairing j) :=
    IntegrableModule.weightSpace_le_uq_weightSpace C n (RootDatum.rootLattice C)
      (rootWeight_root C n)
  have hv := IntegrableModule.vector_mem_weightSpace C n
  have hw := theta_pow_smul_mem_weightSpace C n default 1 hv
  rw [pow_one] at hw
  rintro _ (rfl | rfl)
  · exact Submodule.mem_iSup_of_mem _
      ⟨Submodule.subset_span (Set.mem_insert _ _), hW _ hv⟩
  · exact Submodule.mem_iSup_of_mem _
      ⟨Submodule.subset_span (Set.mem_insert_of_mem _ rfl), hW _ (Submodule.smul_mem _ _ hw)⟩

/-- When `n default ≥ 1`, the `A₀`-span of `v_λ` and `q θ v_λ` is stable under `ẽ`. -/
theorem kashiwaraE_mem (hn : 1 ≤ n default) (i : I) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ Submodule.span Crystal.regularAtZero {vector C n, (RatFunc.X : RatFunc ℚ) •
      LusztigAlgebraB.theta C default • vector C n}) :
    kashiwaraE C n i x ∈ Submodule.span Crystal.regularAtZero {vector C n,
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.theta C default • vector C n} := by
  rw [Subsingleton.elim i default]
  refine Submodule.span_induction (p := fun x _ => kashiwaraE C n default x ∈
    Submodule.span Crystal.regularAtZero {vector C n,
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.theta C default • vector C n}) ?_ ?_ ?_ ?_ hx
  · rintro _ (rfl | rfl)
    · rw [kashiwaraE_vector]
      exact zero_mem _
    · rw [map_smul, kashiwaraE_theta_smul_vector C n hn]
      exact Submodule.smul_mem _ (⟨RatFunc.X, Crystal.X_mem_regularAtZero⟩ :
        Crystal.regularAtZero) (Submodule.subset_span (Set.mem_insert _ _))
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a b _ hb
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ a hb

/-- When `n default ≥ 1`, the vector `f̃ v_λ = θ v_λ` is not in the `A₀`-span of `v_λ` and
`q θ v_λ`: the coefficient of `v_λ` in `ẽ x` is a multiple of `q` in `A₀` for `x` in the span. -/
theorem kashiwaraF_vector_notMem (hn : 1 ≤ n default) :
    kashiwaraF C n default (vector C n) ∉
      Submodule.span Crystal.regularAtZero {vector C n, (RatFunc.X : RatFunc ℚ) •
        LusztigAlgebraB.theta C default • vector C n} := by
  obtain ⟨h0, -⟩ := counit_eq C n
  have h1 := kashiwaraE_theta_smul_vector C n hn
  rw [kashiwaraF_vector]
  intro h
  have key : ∃ a ∈ Crystal.regularAtZero, IntegrableModule.counit C n
      (kashiwaraE C n default (LusztigAlgebraB.theta C default • vector C n)) = RatFunc.X * a := by
    refine Submodule.span_induction (p := fun x _ => ∃ a ∈ Crystal.regularAtZero,
      IntegrableModule.counit C n (kashiwaraE C n default x) = RatFunc.X * a) ?_ ?_ ?_ ?_ h
    · rintro _ (rfl | rfl)
      · exact ⟨0, zero_mem _, by rw [kashiwaraE_vector, map_zero, mul_zero]⟩
      · exact ⟨1, one_mem _, by rw [map_smul, map_smul, h1, h0, smul_eq_mul]⟩
    · exact ⟨0, zero_mem _, by rw [map_zero, map_zero, mul_zero]⟩
    · rintro x y _ _ ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
      exact ⟨a + b, add_mem ha hb, by rw [map_add, map_add, hx, hy, mul_add]⟩
    · rintro c x _ ⟨a, ha, hx⟩
      exact ⟨c * a, Crystal.regularAtZero.mul_mem c.2 ha, by
        rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, hx, mul_left_comm]
        rfl⟩
  obtain ⟨a, ha, hx⟩ := key
  rw [h1, h0, ← map_one (algebraMap ℚ (RatFunc ℚ))] at hx
  exact one_ne_zero (Crystal.rat_eq_zero_of_eq_X_mul ha hx)

end TwoDimensionalLattice

end ComplementaryLemmas
