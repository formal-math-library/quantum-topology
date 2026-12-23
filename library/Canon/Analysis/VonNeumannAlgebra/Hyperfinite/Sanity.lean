import Canon.Analysis.VonNeumannAlgebra.Hyperfinite
import Canon.VonNeumann.Hyperfinite.Sanity

/-!
# Tests for `VonNeumannAlgebra.IsHyperfinite`

* The predicate agrees with `VonNeumannAlgebra.IsHyperfiniteB`, whose approximating algebras
  contain the identity operator.
* Examples: finite-dimensional von Neumann algebras, the scalars, the diagonal operators on
  `ℓ²(ℕ)`, all bounded operators on `ℓ²(ℕ)`, and the group von Neumann algebra of the finitary
  permutations of `ℕ`, which is a factor of type II₁.
* A non-example: all bounded operators on the non-separable space `ℓ²(ℝ)`.
* Properties: the bicommutant form, the approximating algebras lie in `M`, orbits of vectors are
  separable, and the algebra of all bounded operators is hyperfinite exactly on separable spaces.
-/

namespace VonNeumannAlgebra.IsHyperfinite

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Agreement with the unital form -/

/-- The approximating algebras may be required to contain the identity operator: the predicate
agrees with `IsHyperfiniteB`. -/
theorem iff_isHyperfiniteB (M : VonNeumannAlgebra H) : M.IsHyperfinite ↔ M.IsHyperfiniteB :=
  (isHyperfinite_iff_exists_nonUnital M).symm

/-- The unital form, spelled out. -/
theorem iff_exists_unital (M : VonNeumannAlgebra H) :
    M.IsHyperfinite ↔ ∃ A : ℕ → StarSubalgebra ℂ (H →L[ℂ] H), Monotone A ∧
      (∀ n, FiniteDimensional ℂ (A n)) ∧
      ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H)) =
        closure (ContinuousLinearMapWOT.ofCLM '' ⋃ n, (A n : Set (H →L[ℂ] H))) :=
  iff_isHyperfiniteB M

/-! ### Examples -/

/-- A von Neumann algebra of finite dimension is hyperfinite. -/
theorem of_finiteDimensional (M : VonNeumannAlgebra H)
    (h : FiniteDimensional ℂ M.toStarSubalgebra) : M.IsHyperfinite :=
  (iff_isHyperfiniteB M).mpr (isHyperfinite_of_finiteDimensional M h)

/-- Every von Neumann algebra on a finite-dimensional Hilbert space is hyperfinite. -/
theorem of_finiteDimensional_space [FiniteDimensional ℂ H] (M : VonNeumannAlgebra H) :
    M.IsHyperfinite :=
  (iff_isHyperfiniteB M).mpr (isHyperfinite_of_finiteDimensional_space M)

/-- The scalar operators form a hyperfinite algebra on every Hilbert space. -/
theorem scalarOperators : (VonNeumannAlgebra.scalarOperators H).IsHyperfinite :=
  (iff_isHyperfiniteB _).mpr isHyperfinite_scalarOperators

/-- The diagonal operators on `ℓ²(ℕ)`, a copy of `ℓ^∞(ℕ)`, form a hyperfinite algebra. -/
theorem diagonal : (DiagonalOperators.diagonal ℕ).IsHyperfinite :=
  (iff_isHyperfiniteB _).mpr isHyperfinite_diagonal

/-- The group von Neumann algebra of the finitary permutations of `ℕ` is hyperfinite. -/
theorem groupVN_finitaryPerm :
    (GroupVonNeumann.groupVN GroupVonNeumann.finitaryPerm).IsHyperfinite :=
  (iff_isHyperfiniteB _).mpr isHyperfinite_groupVN_finitaryPerm

/-- A hyperfinite factor of type II₁ exists: the group von Neumann algebra of the finitary
permutations of `ℕ`. -/
theorem exists_isIIOneFactor :
    ∃ M : VonNeumannAlgebra (GroupVonNeumann.GroupL2 (Equiv.Perm ℕ)),
      M.IsIIOneFactor ∧ M.IsHyperfinite :=
  ⟨_, GroupVonNeumann.isIIOneFactor_groupVN_finitaryPerm, groupVN_finitaryPerm⟩

/-- All bounded operators on `ℓ²(ℕ)` form a hyperfinite algebra. -/
theorem allOperators_lp_nat : (allOperators (lp (fun _ : ℕ => ℂ) 2)).IsHyperfinite :=
  (iff_isHyperfiniteB _).mpr isHyperfinite_allOperators_lp_nat

/-! ### A non-example -/

/-- All bounded operators on the non-separable Hilbert space `ℓ²(ℝ)` do not form a hyperfinite
algebra. -/
theorem not_allOperators_lp_real : ¬ (allOperators (lp (fun _ : ℝ => ℂ) 2)).IsHyperfinite :=
  fun h => not_isHyperfinite_allOperators_lp_real ((iff_isHyperfiniteB _).mp h)

/-! ### Properties -/

/-- The algebra of all bounded operators on `H` is hyperfinite exactly when `H` is separable. -/
theorem allOperators_iff :
    (allOperators H).IsHyperfinite ↔ TopologicalSpace.SeparableSpace H :=
  (iff_isHyperfiniteB _).trans isHyperfinite_allOperators_iff

/-- Bicommutant form: `M` is hyperfinite exactly when it is the bicommutant of the union of an
increasing sequence of finite-dimensional unital `*`-subalgebras. -/
theorem iff_bicommutant (M : VonNeumannAlgebra H) :
    M.IsHyperfinite ↔ ∃ A : ℕ → StarSubalgebra ℂ (H →L[ℂ] H), Monotone A ∧
      (∀ n, FiniteDimensional ℂ (A n)) ∧
      (M : Set (H →L[ℂ] H)) =
        Set.centralizer (Set.centralizer (⋃ n, (A n : Set (H →L[ℂ] H)))) :=
  (iff_isHyperfiniteB M).trans (isHyperfinite_iff_bicommutant M)

/-- The algebras of an approximating sequence lie inside `M`. -/
theorem exists_forall_mem {M : VonNeumannAlgebra H} (hM : M.IsHyperfinite) :
    ∃ A : ℕ → NonUnitalStarSubalgebra ℂ (H →L[ℂ] H), Monotone A ∧
      (∀ n, FiniteDimensional ℂ (A n)) ∧ (∀ n, ∀ a ∈ A n, a ∈ M) ∧
      ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H)) =
        closure (ContinuousLinearMapWOT.ofCLM '' ⋃ n, (A n : Set (H →L[ℂ] H))) := by
  obtain ⟨A, hA, hfin, h⟩ := hM
  refine ⟨A, hA, hfin, fun n a ha => ?_, h⟩
  have hmem : ContinuousLinearMapWOT.ofCLM a ∈
      ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H)) := by
    rw [h]
    exact subset_closure ⟨a, Set.mem_iUnion.mpr ⟨n, ha⟩, rfl⟩
  obtain ⟨b, hb, hba⟩ := hmem
  rwa [← ContinuousLinearMapWOT.ofCLM_injective hba]

/-- A hyperfinite von Neumann algebra moves each vector inside a separable set. -/
theorem isSeparable_apply {M : VonNeumannAlgebra H} (hM : M.IsHyperfinite) (ξ : H) :
    TopologicalSpace.IsSeparable {y : H | ∃ x ∈ M, x ξ = y} :=
  ((iff_isHyperfiniteB M).mp hM).isSeparable_apply ξ

end VonNeumannAlgebra.IsHyperfinite
