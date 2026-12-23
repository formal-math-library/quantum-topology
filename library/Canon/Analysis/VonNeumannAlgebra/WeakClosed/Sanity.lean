import Canon.Analysis.VonNeumannAlgebra.WeakClosed
import Canon.Lemmas.VonNeumann.Basic
import Canon.Lemmas.VonNeumann.Bicommutant
import Canon.Lemmas.VonNeumann.EvenProjection

/-!
# Tests for `StarSubalgebra.IsVonNeumannAlgebra`

* The double commutant theorem: a `*`-subalgebra is a von Neumann algebra exactly when it is its
  own double commutant; the same for sets of operators; agreement with Mathlib's structure
  `VonNeumannAlgebra`.
* Examples: all operators, the scalars, commutants, finite-dimensional `*`-subalgebras, the
  diagonal operators on `ℓ²(ℕ)`.
* Non-examples on `ℓ²(ℕ)`: the eventually constant diagonal operators, and their closure for the
  norm, which is closed for the norm and not for the weak operator topology.
* Properties: weak limits, strong approximation, closedness for the norm, intersections, and
  the smallest von Neumann algebra containing the coordinate projections of `ℓ²(ℕ)`.
-/

namespace StarSubalgebra.IsVonNeumannAlgebra

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### The double commutant theorem -/

/-- **Double commutant theorem**: a `*`-subalgebra of operators is a von Neumann algebra exactly
when it is equal to its double commutant. -/
theorem iff_centralizer_centralizer (M : StarSubalgebra ℂ (H →L[ℂ] H)) :
    M.IsVonNeumannAlgebra ↔
      Set.centralizer (Set.centralizer (M : Set (H →L[ℂ] H))) = (M : Set (H →L[ℂ] H)) := by
  constructor
  · intro h
    have h1 := Bicommutant.image_ofCLM_centralizer_centralizer M
    rw [IsClosed.closure_eq h] at h1
    exact ContinuousLinearMapWOT.ofCLM_injective.image_injective h1
  · intro h
    have h1 := Bicommutant.isClosed_image_ofCLM_centralizer
      (Set.centralizer (M : Set (H →L[ℂ] H)))
    rwa [h] at h1

/-- The double commutant theorem for sets: a set of operators is the set of elements of a von
Neumann algebra exactly when it is stable under adjoints and equal to its double commutant. -/
theorem exists_coe_eq_iff (S : Set (H →L[ℂ] H)) :
    (∃ M : StarSubalgebra ℂ (H →L[ℂ] H), (M : Set (H →L[ℂ] H)) = S ∧ M.IsVonNeumannAlgebra) ↔
      (∀ x ∈ S, star x ∈ S) ∧ Set.centralizer (Set.centralizer S) = S := by
  constructor
  · rintro ⟨M, rfl, hM⟩
    exact ⟨fun x hx => star_mem hx, (iff_centralizer_centralizer M).mp hM⟩
  · rintro ⟨hstar, hS⟩
    have hcoe : ((StarSubalgebra.centralizer ℂ (Set.centralizer S) :
        StarSubalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H)) = S := by
      rw [StarSubalgebra.coe_centralizer]
      have hstar' : star (Set.centralizer S) = Set.centralizer S := by
        ext y
        rw [Set.mem_star, Set.mem_centralizer_iff, Set.mem_centralizer_iff]
        constructor
        · intro h x hx
          have := congrArg star (h (star x) (hstar x hx))
          rw [star_mul, star_mul, star_star, star_star] at this
          exact this.symm
        · intro h x hx
          have := congrArg star (h (star x) (hstar x hx))
          rw [star_mul, star_mul, star_star] at this
          exact this.symm
      rw [hstar', Set.union_self, hS]
    refine ⟨StarSubalgebra.centralizer ℂ (Set.centralizer S), hcoe, ?_⟩
    rw [iff_centralizer_centralizer, hcoe, hS]

/-- A von Neumann algebra in the sense of Mathlib, a `*`-subalgebra equal to its double
commutant, is closed in the weak operator topology. -/
theorem of_vonNeumannAlgebra (M : VonNeumannAlgebra H) :
    M.toStarSubalgebra.IsVonNeumannAlgebra :=
  Bicommutant.isClosed_image_ofCLM_vonNeumannAlgebra M

/-- The predicate holds exactly for the `*`-subalgebras that underlie a von Neumann algebra in the
sense of Mathlib. -/
theorem iff_exists_vonNeumannAlgebra (M : StarSubalgebra ℂ (H →L[ℂ] H)) :
    M.IsVonNeumannAlgebra ↔ ∃ N : VonNeumannAlgebra H, N.toStarSubalgebra = M :=
  ⟨fun h => ⟨⟨M, (iff_centralizer_centralizer M).mp h⟩, rfl⟩,
    fun ⟨N, hN⟩ => hN ▸ of_vonNeumannAlgebra N⟩

/-! ### Examples -/

/-- All bounded operators form a von Neumann algebra. -/
theorem top : (⊤ : StarSubalgebra ℂ (H →L[ℂ] H)).IsVonNeumannAlgebra := by
  rw [IsVonNeumannAlgebra, StarSubalgebra.coe_top,
    Set.image_univ_of_surjective ContinuousLinearMapWOT.ofCLM_surjective]
  exact isClosed_univ

/-- The commutant of any set of operators together with their adjoints is a von Neumann
algebra. -/
theorem centralizer (T : Set (H →L[ℂ] H)) :
    (StarSubalgebra.centralizer ℂ T).IsVonNeumannAlgebra :=
  of_vonNeumannAlgebra (VonNeumannAlgebra.ofCommutant T)

/-- A finite-dimensional `*`-subalgebra of operators is a von Neumann algebra. -/
theorem of_finiteDimensional (M : StarSubalgebra ℂ (H →L[ℂ] H)) [FiniteDimensional ℂ M] :
    M.IsVonNeumannAlgebra := by
  have hfin : FiniteDimensional ℂ M.toSubalgebra.toSubmodule := ‹FiniteDimensional ℂ M›
  have hcoe : ((M.toSubalgebra.toSubmodule.map
      (ContinuousLinearMapWOT.linearEquiv ℂ (σ := RingHom.id ℂ) (E := H) (F := H)).symm.toLinearMap :
      Submodule ℂ (H →WOT[ℂ] H)) : Set (H →WOT[ℂ] H)) =
      ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H)) := rfl
  rw [IsVonNeumannAlgebra, ← hcoe]
  exact Submodule.closed_of_finiteDimensional _

/-- The scalar multiples of the identity form a von Neumann algebra. -/
theorem bot : (⊥ : StarSubalgebra ℂ (H →L[ℂ] H)).IsVonNeumannAlgebra := by
  have hle : (⊥ : StarSubalgebra ℂ (H →L[ℂ] H)).toSubalgebra.toSubmodule ≤
      Submodule.span ℂ {(1 : H →L[ℂ] H)} := by
    intro x hx
    obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.mp hx
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  have : FiniteDimensional ℂ (⊥ : StarSubalgebra ℂ (H →L[ℂ] H)) :=
    Submodule.finiteDimensional_of_le hle
  exact of_finiteDimensional ⊥

/-- On a finite-dimensional Hilbert space every `*`-subalgebra of operators is a von Neumann
algebra. -/
theorem of_finiteDimensional_space [FiniteDimensional ℂ H]
    (M : StarSubalgebra ℂ (H →L[ℂ] H)) : M.IsVonNeumannAlgebra := by
  have hfin : FiniteDimensional ℂ (H →L[ℂ] H) :=
    (LinearMap.toContinuousLinearMap : (H →ₗ[ℂ] H) ≃ₗ[ℂ] (H →L[ℂ] H)).finiteDimensional
  have : FiniteDimensional ℂ M :=
    FiniteDimensional.finiteDimensional_submodule M.toSubalgebra.toSubmodule
  exact of_finiteDimensional M

/-- The diagonal operators on `ℓ²(ℕ)`, a copy of `ℓ^∞(ℕ)`, form a von Neumann algebra. -/
theorem diagonal : (DiagonalOperators.diagonal ℕ).toStarSubalgebra.IsVonNeumannAlgebra :=
  of_vonNeumannAlgebra _

/-! ### Properties -/

/-- A von Neumann algebra contains every limit of its elements in the weak operator topology:
if `⟪η, x i ξ⟫` tends to `⟪η, y ξ⟫` for all vectors `ξ` and `η` and the `x i` are in `M`, then
`y` is in `M`. -/
theorem mem_of_tendsto {M : StarSubalgebra ℂ (H →L[ℂ] H)} (hM : M.IsVonNeumannAlgebra)
    {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → H →L[ℂ] H} {y : H →L[ℂ] H}
    (hx : ∀ᶠ i in l, x i ∈ M)
    (hy : ∀ ξ η : H, Filter.Tendsto (fun i => ⟪η, x i ξ⟫_ℂ) l (nhds ⟪η, y ξ⟫_ℂ)) : y ∈ M := by
  have h1 : Filter.Tendsto (fun i => ContinuousLinearMapWOT.ofCLM (x i)) l
      (nhds (ContinuousLinearMapWOT.ofCLM y)) :=
    ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr fun ξ η => hy ξ η
  have h2 : ContinuousLinearMapWOT.ofCLM y ∈
      ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H)) :=
    IsClosed.mem_of_tendsto hM h1 (hx.mono fun i hi => Set.mem_image_of_mem _ hi)
  obtain ⟨z, hz, hzy⟩ := h2
  rwa [← ContinuousLinearMapWOT.ofCLM_injective hzy]

/-- A von Neumann algebra contains every operator that its elements approximate on any two
vectors at a time, hence every limit of its elements in the strong operator topology. -/
theorem mem_of_forall_exists_norm_lt {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hM : M.IsVonNeumannAlgebra) {x : H →L[ℂ] H}
    (hx : ∀ (ξ₁ ξ₂ : H) (ε : ℝ), 0 < ε → ∃ a ∈ M, ‖x ξ₁ - a ξ₁‖ < ε ∧ ‖x ξ₂ - a ξ₂‖ < ε) :
    x ∈ M := by
  have h := (Bicommutant.mem_centralizer_centralizer_iff_forall_exists M x).mpr hx
  rwa [(iff_centralizer_centralizer M).mp hM] at h

/-- A von Neumann algebra is closed for the operator norm. -/
theorem isClosed_coe {M : StarSubalgebra ℂ (H →L[ℂ] H)} (hM : M.IsVonNeumannAlgebra) :
    IsClosed (M : Set (H →L[ℂ] H)) := by
  have h := IsClosed.preimage
    (ContinuousLinearMapWOT.continuous_ofCLM (σ := RingHom.id ℂ) (E := H) (F := H)) hM
  rwa [Set.preimage_image_eq _ ContinuousLinearMapWOT.ofCLM_injective] at h

/-- The intersection of two von Neumann algebras is a von Neumann algebra. -/
theorem inf {M N : StarSubalgebra ℂ (H →L[ℂ] H)} (hM : M.IsVonNeumannAlgebra)
    (hN : N.IsVonNeumannAlgebra) : (M ⊓ N).IsVonNeumannAlgebra := by
  rw [IsVonNeumannAlgebra, StarSubalgebra.coe_inf,
    Set.image_inter ContinuousLinearMapWOT.ofCLM_injective]
  exact IsClosed.inter hM hN

/-- The diagonal operators form the smallest von Neumann algebra on `ℓ²(ℕ)` that contains the
projections onto the coordinates. -/
theorem diagonal_le {M : StarSubalgebra ℂ (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)}
    (hM : M.IsVonNeumannAlgebra) (h : ∀ k, DiagonalOperators.coordProj ℕ k ∈ M) :
    (DiagonalOperators.diagonal ℕ).toStarSubalgebra ≤ M := by
  have hsub : ∀ n, DiagonalOperators.diagAlg n ≤ M := by
    intro n x hx
    have hx' : x ∈ Submodule.span ℂ (DiagonalOperators.diagSet n) := hx
    refine Submodule.span_le (p := M.toSubalgebra.toSubmodule).mpr ?_ hx'
    rintro y (rfl | ⟨i, -, rfl⟩)
    · exact one_mem M
    · exact h i
  intro x hx
  have h1 : ContinuousLinearMapWOT.ofCLM x ∈ closure (ContinuousLinearMapWOT.ofCLM ''
      ⋃ n, (DiagonalOperators.diagAlg n : Set (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2))) := by
    rw [← DiagonalOperators.image_ofCLM_diagonal]
    exact Set.mem_image_of_mem _ hx
  have h2 := closure_minimal (Set.image_mono (Set.iUnion_subset fun n => hsub n)) hM h1
  obtain ⟨z, hz, hzx⟩ := h2
  rwa [← ContinuousLinearMapWOT.ofCLM_injective hzx]

/-- A von Neumann algebra on `ℓ²(ℕ)` that contains the projections onto the coordinates contains
the projection onto the coordinates of even index. -/
theorem evenProj_mem {M : StarSubalgebra ℂ (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)}
    (hM : M.IsVonNeumannAlgebra) (h : ∀ k, DiagonalOperators.coordProj ℕ k ∈ M) :
    DiagonalOperators.evenProj ∈ M :=
  diagonal_le hM h DiagonalOperators.evenProj_mem_diagonal

/-! ### Non-examples -/

/-- The diagonal operators on `ℓ²(ℕ)` that are constant from some coordinate on form a unital
`*`-algebra of operators that is not a von Neumann algebra. -/
theorem not_chainUnion_diagAlg :
    ¬ (WeakClosure.chainUnion DiagonalOperators.diagAlg
      DiagonalOperators.diagAlg_mono).IsVonNeumannAlgebra := fun h =>
  DiagonalOperators.evenProj_not_mem_limitAlg
    (StarSubalgebra.le_topologicalClosure _
      (evenProj_mem h DiagonalOperators.coordProj_mem_chainUnion))

/-- The norm closure of the eventually constant diagonal operators on `ℓ²(ℕ)` is a unital
`*`-algebra of operators, closed for the norm, that is not a von Neumann algebra: closedness for
the norm is not enough. -/
theorem not_limitAlg : ¬ DiagonalOperators.limitAlg.IsVonNeumannAlgebra := fun h =>
  DiagonalOperators.evenProj_not_mem_limitAlg
    (evenProj_mem h DiagonalOperators.coordProj_mem_limitAlg)

end StarSubalgebra.IsVonNeumannAlgebra
