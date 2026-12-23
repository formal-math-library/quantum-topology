import Canon.Lemmas.EulerStructure.Quotient

/-!
# The points of an Euler chain

The points of an Euler chain may be chosen freely in the open cells, and a finite CW complex has
Euler structures if and only if the Euler characteristic of each of its path components is zero.

## Main results

* `ComplementaryLemmas.exists_mk_eq_and_point_eq`
* `ComplementaryLemmas.nonempty_eulerStructure_iff_pathComponent`
-/

universe u

open Topology CWComplex AlgebraicTopology

namespace ComplementaryLemmas

variable {X : Type u} [TopologicalSpace X] [cw : CWComplex (Set.univ : Set X)]
  [fin : CWComplex.Finite (Set.univ : Set X)]

/-- Every Euler structure is represented by an Euler chain with given points in the cells. -/
theorem exists_mk_eq_and_point_eq (e : EulerStructure X) (p : (Σ n, cell (Set.univ : Set X) n) → X)
    (hp : ∀ c, p c ∈ openCell c.1 c.2) : ∃ ξ : EulerChain X, .mk ξ = e ∧ ξ.point = p := by
  obtain ⟨ξ, rfl⟩ := e.exists_mk_eq
  have h (c : Σ n, cell (Set.univ : Set X) n) : ∃ γ : C(stdSimplex ℝ (Fin 2), X),
      Set.range γ ⊆ openCell c.1 c.2 ∧ γ (stdSimplex.vertex 0) = ξ.point c ∧
        γ (stdSimplex.vertex 1) = p c := by
    have := RelCWComplex.contractibleSpace_openCell (C := (Set.univ : Set X)) c.1 c.2
    exact exists_simplex_joining _ (ξ.point_mem c) (hp c)
  choose γ hγ h₀ h₁ using h
  refine ⟨{
    chain := ξ.chain + signedCellSum fun c ↦ simplexChain (γ c)
    point := p
    point_mem := hp
    d_chain := by
      rw [map_add, ξ.d_chain, d_signedCellSum_simplexChain]
      simp only [h₀, h₁, add_sub_cancel] },
    .symm ((EulerStructure.mk_eq_mk_iff _ _).2 ⟨γ, hγ, h₀, h₁, 0, ?_, map_zero _⟩), rfl⟩
  simp only [map_zero, sub_add_cancel_left, neg_add_cancel]

omit cw fin in
/-- The indicator function of a path component, as a linear form on singular 0-chains that is zero
on boundaries. -/
theorem exists_augmentation_pathComponent (x : X) :
    ∃ φ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X 0 →ₗ[ℤ] ℤ,
      (∀ σ, φ (simplexChain σ) = (pathComponent x).indicator 1 (σ (stdSimplex.vertex 0))) ∧
      φ.comp ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom = 0 := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_simplexChain (X := X) (n := 0)
    fun σ ↦ (pathComponent x).indicator 1 (σ (stdSimplex.vertex 0))
  refine ⟨φ, hφ, singularChain_linearMap_ext (R := ℤ) (X := X) (n := 1) (M := ℤ) fun σ ↦ ?_⟩
  have h1 : singularSimplexChain ℤ σ = simplexChain
      (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op (SimplexCategory.mk 1)) σ) := by
    rw [simplexChain_eq_singularSimplexChain, Equiv.symm_apply_apply]
  rw [h1, LinearMap.comp_apply, d_simplexChain_one, map_sub, hφ, hφ]
  generalize TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op (SimplexCategory.mk 1)) σ = τ
  have h : Joined (τ (stdSimplex.vertex 0)) (τ (stdSimplex.vertex 1)) :=
    (PathConnectedSpace.joined _ _).map τ.continuous
  have h' : τ (stdSimplex.vertex 1) ∈ pathComponent x ↔ τ (stdSimplex.vertex 0) ∈ pathComponent x :=
    ⟨fun h₁ ↦ h₁.trans h.symm, fun h₁ ↦ h₁.trans h⟩
  exact sub_eq_zero.2 (Set.indicator_eq_indicator h' rfl)

omit fin in
/-- A cell lies in a path component if one of its points does. -/
theorem openCell_subset_pathComponent_iff {c : Σ n, cell (Set.univ : Set X) n} {x y : X}
    (hy : y ∈ openCell c.1 c.2) : openCell c.1 c.2 ⊆ pathComponent x ↔ y ∈ pathComponent x := by
  refine ⟨fun h ↦ h hy, fun h ↦ ?_⟩
  have := RelCWComplex.contractibleSpace_openCell (C := (Set.univ : Set X)) c.1 c.2
  rw [← pathComponent_congr h]
  exact (isPathConnected_iff_pathConnectedSpace.2 inferInstance).subset_pathComponent hy

open Classical in
/-- A finite CW complex has Euler structures if and only if the alternating number of the cells in
each of its path components is zero. -/
theorem nonempty_eulerStructure_iff_pathComponent :
    Nonempty (EulerStructure X) ↔ ∀ x : X, signedCellSum (fun c : Σ n, cell (Set.univ : Set X) n ↦
      if openCell c.1 c.2 ⊆ pathComponent x then (1 : ℤ) else 0) = 0 := by
  refine ⟨fun ⟨e⟩ x ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨ξ, -⟩ := e.exists_mk_eq
    obtain ⟨φ, h₁, h₂⟩ := exists_augmentation_pathComponent x
    have h := LinearMap.congr_fun h₂ ξ.chain
    rw [LinearMap.comp_apply, ξ.d_chain, ← AddMonoidHom.coe_coe, map_signedCellSum] at h
    refine .trans (congrArg _ (funext fun c ↦ ?_)) h
    rw [AddMonoidHom.coe_coe, h₁]
    simp [Set.indicator_apply, openCell_subset_pathComponent_iff (ξ.point_mem c)]
  · let κ (c : Σ n, cell (Set.univ : Set X) n) : ZerothHomotopy X :=
      .mk (map (C := (Set.univ : Set X)) c.1 c.2 0)
    have hκ (c) (k : ZerothHomotopy X) : openCell c.1 c.2 ⊆ pathComponent k.out ↔ κ c = k := by
      rw [openCell_subset_pathComponent_iff ⟨0, Metric.mem_ball_self one_pos, rfl⟩, eq_comm]
      exact ⟨fun h ↦ (Quotient.out_eq k).symm.trans (Quotient.sound h),
        fun h ↦ Quotient.exact ((Quotient.out_eq k).trans h)⟩
    have h₀ : signedCellSum (fun c : Σ n, cell (Set.univ : Set X) n ↦
        Finsupp.single (κ c) (1 : ℤ)) = 0 := by
      ext k
      refine (map_signedCellSum (X := X) (Finsupp.applyAddHom k) _).trans (.trans ?_ (h k.out))
      simp only [Finsupp.applyAddHom_apply, Finsupp.single_apply, hκ]
    have h₁ (c) : ∃ σ : C(stdSimplex ℝ (Fin 2), X), Set.range σ ⊆ pathComponent (κ c).out ∧
        σ (stdSimplex.vertex 0) = (κ c).out ∧
          σ (stdSimplex.vertex 1) = map (C := (Set.univ : Set X)) c.1 c.2 0 := by
      have := isPathConnected_iff_pathConnectedSpace.1
        (isPathConnected_pathComponent (x := (κ c).out))
      exact exists_simplex_joining _ (mem_pathComponent_self _)
        ((hκ c _).2 rfl ⟨0, Metric.mem_ball_self one_pos, rfl⟩)
    choose σ _ hσ₀ hσ₁ using h₁
    refine ⟨.mk {
      chain := signedCellSum fun c ↦ simplexChain (σ c)
      point := fun c ↦ map (C := (Set.univ : Set X)) c.1 c.2 0
      point_mem := fun c ↦ ⟨0, Metric.mem_ball_self one_pos, rfl⟩
      d_chain := ?_ }⟩
    rw [d_signedCellSum_simplexChain]
    have h₂ := map_signedCellSum (X := X) (Finsupp.liftAddHom fun k : ZerothHomotopy X ↦
      zmultiplesHom _ (simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) k.out)))
      fun c ↦ Finsupp.single (κ c) 1
    simp only [h₀, map_zero, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul] at h₂
    simp only [hσ₀, hσ₁, ← h₂, sub_zero]

end ComplementaryLemmas
