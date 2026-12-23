/-
Existence of connected infinite cyclic covers from the first homology.
-/
import Canon.Lemmas.Covering.InfiniteCyclic
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# Connected infinite cyclic covers of spaces with infinite cyclic first homology

* `exists_isAddQuotientCoveringMap_int_of_surjective`: a homomorphism of the fundamental group
  onto the integers is realised by a quotient covering map, for an action of the integers, with
  path connected total space.
* `exists_isAddQuotientCoveringMap_int_of_homology`: a path connected, locally path connected and
  semilocally simply connected space whose first integral homology is infinite cyclic has such a
  covering.
* `IsOpen.semilocallySimplyConnected_of_chartedSpace`,
  `IsOpen.locallyPathConnectedSpace_of_chartedSpace`: open subsets of a manifold without boundary
  are semilocally simply connected and locally path connected.
* `IsOpen.semilocallySimplyConnected_of_forall_exists_chart`,
  `IsOpen.locallyPathConnectedSpace_of_forall_exists_chart`: the same for a space in which every
  point lies in the domain of some chart, no atlas being chosen.
-/

open CategoryTheory AlgebraicTopology

universe u

/-- Over a path connected, locally path connected and semilocally simply connected space, every
homomorphism of the fundamental group onto the infinite cyclic group is realised by a quotient
covering map, for an action of the integers, with path connected total space. -/
theorem exists_isAddQuotientCoveringMap_int_of_surjective {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X)
    {x₀ : X} (ψ : FundamentalGroup X x₀ →* Multiplicative ℤ) (hψ : Function.Surjective ψ) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : AddAction ℤ E) (p : E → X),
      IsAddQuotientCoveringMap p ℤ ∧ PathConnectedSpace E := by
  obtain ⟨E, _, p, t, hp, hs, hE, hfib, hinf⟩ := exists_isCoveringMap_zpow_of_surjective hX ψ hψ
  exact ⟨E, inferInstance, t.zpowAddAction, p, hp.isAddQuotientCoveringMap_zpow hs hfib hinf, hE⟩

/-- A path connected, locally path connected and semilocally simply connected space whose first
integral singular homology group is infinite cyclic is the base of a quotient covering map, for
an action of the integers, with path connected total space. -/
theorem exists_isAddQuotientCoveringMap_int_of_homology {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X)
    (l : ((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)
      ≃+ ℤ) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : AddAction ℤ E) (p : E → X),
      IsAddQuotientCoveringMap p ℤ ∧ PathConnectedSpace E := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let e : Additive (Abelianization (FundamentalGroup X x₀)) ≃+ ℤ :=
    (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) x₀).trans l
  refine exists_isAddQuotientCoveringMap_int_of_surjective hX
    ((AddMonoidHom.toMultiplicativeRight e.toAddMonoidHom).comp Abelianization.of) fun k => ?_
  obtain ⟨g, hg⟩ : ∃ g, Abelianization.of g = Additive.toMul (e.symm (Multiplicative.toAdd k)) :=
    QuotientGroup.mk_surjective _
  refine ⟨g, ?_⟩
  change Multiplicative.ofAdd (e (Additive.ofMul (Abelianization.of g))) = k
  rw [hg, ofMul_toMul, AddEquiv.apply_symm_apply, ofAdd_toAdd]

/-- An open subset of a space modelled on a real normed space is semilocally simply connected. -/
theorem IsOpen.semilocallySimplyConnected_of_chartedSpace (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {O : Set M}
    (hO : IsOpen O) : SemilocallySimplyConnected ↥O :=
  ChartedSpace.semilocallySimplyConnected E ↥(⟨O, hO⟩ : TopologicalSpace.Opens M)

/-- An open subset of a space modelled on a real normed space is locally path connected. -/
theorem IsOpen.locallyPathConnectedSpace_of_chartedSpace (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {O : Set M}
    (hO : IsOpen O) : LocallyPathConnectedSpace ↥O :=
  ChartedSpace.locallyPathConnectedSpace E ↥(⟨O, hO⟩ : TopologicalSpace.Opens M)

/-- A space in which every point lies in the domain of a chart with values in `H`, with all such
charts as its atlas. -/
@[reducible]
noncomputable def ChartedSpace.ofForallExistsChart (H : Type*) [TopologicalSpace H] (M : Type*)
    [TopologicalSpace M] (h : ∀ x : M, ∃ Φ : OpenPartialHomeomorph M H, x ∈ Φ.source) :
    ChartedSpace H M where
  atlas := Set.univ
  chartAt x := (h x).choose
  mem_chart_source x := (h x).choose_spec
  chart_mem_atlas _ := Set.mem_univ _

/-- An open subset of a space in which every point lies in the domain of a chart with values in a
real normed space is semilocally simply connected. -/
theorem IsOpen.semilocallySimplyConnected_of_forall_exists_chart (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
    (h : ∀ x : M, ∃ Φ : OpenPartialHomeomorph M E, x ∈ Φ.source) {O : Set M} (hO : IsOpen O) :
    SemilocallySimplyConnected ↥O :=
  letI := ChartedSpace.ofForallExistsChart E M h
  hO.semilocallySimplyConnected_of_chartedSpace E

/-- An open subset of a space in which every point lies in the domain of a chart with values in a
real normed space is locally path connected. -/
theorem IsOpen.locallyPathConnectedSpace_of_forall_exists_chart (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
    (h : ∀ x : M, ∃ Φ : OpenPartialHomeomorph M E, x ∈ Φ.source) {O : Set M} (hO : IsOpen O) :
    LocallyPathConnectedSpace ↥O :=
  letI := ChartedSpace.ofForallExistsChart E M h
  hO.locallyPathConnectedSpace_of_chartedSpace E
