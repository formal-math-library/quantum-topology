import Canon.Lemmas.FurtherProofs.ReflectionComparison.CubeSuspension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Iterated suspensions near infinity

The interior of the cube `[0, 1]^N` is a copy of the Euclidean space `ℝ^N`, by the sigmoid function
in each coordinate.  So the `N`-fold suspension of a compact space is the product of `ℝ^N` and the
space together with a point at infinity.

## Main results

* `ComplementaryLemmas.ThomCollapse.isOpenEmbedding_toCube`: Euclidean space is the interior of the cube.
* `ComplementaryLemmas.ThomCollapse.exists_forall_norm_lt`: points of large norm lie near the base point
  of the suspension, uniformly in a compact family.
* `ComplementaryLemmas.ThomCollapse.continuous_of_infinity`: a map to the suspension is continuous if it is
  so at the points of a set and tends to infinity at the boundary of that set.
-/

universe u

open Set Filter Topology
open scoped unitInterval
open PointedTopCat (iteratedSuspension)
open FurtherProofs.ReflectionComparison (cubeSuspend cubeSuspend_eq_pt)

namespace ComplementaryLemmas.ThomCollapse

variable {N : ℕ}

/-- Euclidean space as the interior of the cube. -/
noncomputable def toCube (y : EuclideanSpace ℝ (Fin N)) : Fin N → I :=
  fun i => unitInterval.sigmoid (y i)

theorem isEmbedding_toCube : IsEmbedding (toCube (N := N)) :=
  (IsEmbedding.piMap fun _ => isEmbedding_sigmoid).comp
    (EuclideanSpace.equiv (Fin N) ℝ).toHomeomorph.isEmbedding

theorem continuous_toCube : Continuous (toCube (N := N)) :=
  isEmbedding_toCube.continuous

theorem injective_toCube : Function.Injective (toCube (N := N)) :=
  isEmbedding_toCube.injective

/-- Euclidean space fills the complement of the boundary of the cube. -/
theorem range_toCube : range (toCube (N := N)) = (Cube.boundary (Fin N))ᶜ := by
  ext s
  constructor
  · rintro ⟨y, rfl⟩ ⟨i, hi | hi⟩
    · exact (unitInterval.sigmoid_pos (y i)).ne' hi
    · exact (unitInterval.sigmoid_lt_one (y i)).ne hi
  · intro hs
    have h : ∀ i, ∃ a, unitInterval.sigmoid a = s i := fun i => by
      have h1 : s i ∈ range unitInterval.sigmoid := by
        rw [unitInterval.range_sigmoid]
        exact ⟨unitInterval.pos_iff_ne_zero.2 fun h0 => hs ⟨i, Or.inl h0⟩,
          unitInterval.lt_one_iff_ne_one.2 fun h0 => hs ⟨i, Or.inr h0⟩⟩
      exact h1
    choose a ha using h
    exact ⟨WithLp.toLp 2 a, funext ha⟩

theorem isClosed_boundary : IsClosed (Cube.boundary (Fin N)) := by
  have h : Cube.boundary (Fin N) =
      ⋃ i, ({s : Fin N → I | s i = 0} ∪ {s : Fin N → I | s i = 1}) := by
    ext s
    simp only [Cube.boundary, mem_ofPred_eq, mem_iUnion, mem_union]
  rw [h]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

theorem isOpenEmbedding_toCube : IsOpenEmbedding (toCube (N := N)) :=
  ⟨isEmbedding_toCube, by rw [range_toCube]; exact isClosed_boundary.isOpen_compl⟩

theorem toCube_notMem_boundary (y : EuclideanSpace ℝ (Fin N)) :
    toCube y ∉ Cube.boundary (Fin N) := by
  have h : toCube y ∈ range (toCube (N := N)) := mem_range_self y
  rwa [range_toCube] at h

variable {Y : PointedTopCat.{u}} {Q : Type*} [TopologicalSpace Q] [CompactSpace Q]
  {ρ : Q → Y.right}

/-- **Points of large norm lie near the base point.**  In a compact family of points of `Y`, the
points of the suspension over vectors of large norm lie in a given neighbourhood of the base
point. -/
theorem exists_forall_norm_lt (hρ : Continuous ρ)
    {W : Set ((iteratedSuspension N).obj Y).right}
    (hW : W ∈ 𝓝 (PointedTopCat.pt ((iteratedSuspension N).obj Y))) :
    ∃ R : ℝ, ∀ y : EuclideanSpace ℝ (Fin N), R < ‖y‖ → ∀ q,
      cubeSuspend Y N (toCube y, ρ q) ∈ W := by
  obtain ⟨W', hWW', hW', hpt⟩ := mem_nhds_iff.1 hW
  have hcont : Continuous fun p : (Fin N → I) × Q => cubeSuspend Y N (p.1, ρ p.2) :=
    (cubeSuspend Y N).continuous.comp (continuous_fst.prodMk (hρ.comp continuous_snd))
  have hsub : Cube.boundary (Fin N) ×ˢ (univ : Set Q) ⊆
      (fun p : (Fin N → I) × Q => cubeSuspend Y N (p.1, ρ p.2)) ⁻¹' W' := by
    rintro ⟨s, q⟩ ⟨hs, -⟩
    change cubeSuspend Y N (s, ρ q) ∈ W'
    rw [cubeSuspend_eq_pt N s (ρ q) (Or.inl hs)]
    exact hpt
  obtain ⟨u, v, hu, -, hbu, huv, hsubset⟩ := generalized_tube_lemma
    isClosed_boundary.isCompact isCompact_univ (hW'.preimage hcont) hsub
  have hcomp : IsCompact (toCube (N := N) ⁻¹' uᶜ) := by
    refine (isEmbedding_toCube.isInducing.isCompact_preimage_iff ?_).2 hu.isClosed_compl.isCompact
    rw [range_toCube]
    exact compl_subset_compl.2 hbu
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
  refine ⟨R, fun y hy q => ?_⟩
  have hyu : toCube y ∈ u := by
    by_contra hyu
    exact hy.not_ge (by simpa only [mem_closedBall_zero_iff] using hR hyu)
  have hmem : (toCube y, q) ∈ u ×ˢ v := ⟨hyu, huv (mem_univ q)⟩
  exact hWW' (hsubset hmem)

/-- **Maps which tend to infinity.**  Let a map to the suspension be continuous at the points of a
set and take the base point as its value elsewhere.  If for every bound the points of the set at
which the map has coordinates of norm below this bound lie in a closed part of the set, then the
map is continuous. -/
theorem continuous_of_infinity (hρ : Continuous ρ) {P : Type*} [TopologicalSpace P]
    {h : P → ((iteratedSuspension N).obj Y).right} {U : Set P}
    (hc : ∀ p ∈ U, ContinuousAt h p) (h0 : ∀ p ∉ U, h p = PointedTopCat.pt _)
    (hA : ∀ R : ℝ, ∃ A ⊆ U, IsClosed A ∧ ∀ p ∈ U, p ∉ A →
      ∃ (y : EuclideanSpace ℝ (Fin N)) (q : Q), R < ‖y‖ ∧
        h p = cubeSuspend Y N (toCube y, ρ q)) : Continuous h := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ U
  · exact hc p hp
  · intro W hW
    rw [h0 p hp] at hW
    obtain ⟨R, hR⟩ := exists_forall_norm_lt hρ hW
    obtain ⟨A, hAU, hAc, hAR⟩ := hA R
    refine mem_map.2 (mem_of_superset (hAc.isOpen_compl.mem_nhds fun h => hp (hAU h)) ?_)
    intro p' hp'
    by_cases hU' : p' ∈ U
    · obtain ⟨y, q, hy, hq⟩ := hAR p' hU' hp'
      rw [mem_preimage, hq]
      exact hR y hy q
    · rw [mem_preimage, h0 p' hU']
      exact mem_of_mem_nhds hW

end ComplementaryLemmas.ThomCollapse
