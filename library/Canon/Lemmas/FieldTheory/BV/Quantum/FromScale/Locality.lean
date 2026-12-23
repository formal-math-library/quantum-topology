/-
Locality of a family of interactions that follows the flow, from one sequence of scales.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Difference
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.KernelProperties
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Observables

/-!
# Locality from one sequence of scales

Let a family of interactions follow the flow, and let those at a sequence of parametrices that tends
to zero shrink to the diagonal over each compact set.  Then the family is local: for every
neighbourhood of the diagonal the interactions at all small enough parametrices are supported in it.
Over a compact set this is the propagation of supports along the flow.  The manifold is covered by a
locally finite family of compact sets, and the neighbourhoods of the diagonal found for them meet in
one.

## Main results

* `BVTheory.exists_isDiagonalNhd_isSmallOver`: one neighbourhood for a locally finite family.
* `BVTheory.TendsToZero.exists_isWithin_distSupport_subset`: locality.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

universe u

namespace BVTheory

variable {M : Type u} [TopologicalSpace M]

/-- **One neighbourhood of the diagonal for a locally finite family** of closed sets: what lies in
it is small over each of them. -/
theorem exists_isDiagonalNhd_isSmallOver {ι : Type*} {K : ι → Set M} (hK : LocallyFinite K)
    (hKc : ∀ i, IsClosed (K i)) {V : ι → Set (Fin 2 → M)} (hV : ∀ i, IsDiagonalNhd (V i)) :
    ∃ W : Set (Fin 2 → M), IsDiagonalNhd W ∧ ∀ S ⊆ W, ∀ i, IsSmallOver S (K i) (V i) := by
  let F : Fin 2 → ι → Set (Fin 2 → M) := fun a i =>
    {z | z a ∈ K i} ∩ {z | IsLinked (V i) (z 0) (z 1)}ᶜ
  have hF : ∀ a, IsClosed (⋃ i, F a i) := fun a =>
    have h := (hK.preimage_continuous (continuous_apply a)).subset fun i => inter_subset_left
    h.isClosed_iUnion fun i => ((hKc i).preimage (continuous_apply a)).inter
      (isOpen_setOf_isLinked (hV i).1 0 1).isClosed_compl
  refine ⟨(⋃ i, F 0 i)ᶜ ∩ (⋃ i, F 1 i)ᶜ, ⟨(hF 0).isOpen_compl.inter (hF 1).isOpen_compl, fun x =>
    ⟨?_, ?_⟩⟩, fun S hS i a b hab ha => ?_⟩
  · exact fun h => (mem_iUnion.1 h).elim fun i hi => hi.2 (.inl (mem_isDiagonalNhd_pair (hV i) x))
  · exact fun h => (mem_iUnion.1 h).elim fun i hi => hi.2 (.inl (mem_isDiagonalNhd_pair (hV i) x))
  · by_contra hn
    rcases hab with h | h
    · exact (hS h).1 (mem_iUnion.2 ⟨i, ha, hn⟩)
    · exact (hS h).2 (mem_iUnion.2 ⟨i, ha, fun h' => hn (IsLinked.symm h')⟩)

variable [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]

/-- Tuples near the diagonal with a point in a compact set, described by linked pairs. -/
theorem exists_isDiagonalNhd_linked_subset {k : ℕ} {W : Set (Fin k → M)} (hW : IsDiagonalNhd W)
    {K : Set M} (hK : IsCompact K) :
    ∃ V : Set (Fin 2 → M), IsDiagonalNhd V ∧ ∀ x : Fin k → M, ∀ p, x p ∈ K →
      (∀ i j, IsLinked V (x i) (x j)) → x ∈ W := by
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨δ, hδ, hδW⟩ := (hK.image (continuous_pi fun _ : Fin k => continuous_id)
    ).exists_thickening_subset_open hW.1 (by rintro _ ⟨a, -, rfl⟩; exact hW.2 a)
  refine ⟨{x | dist (x 0) (x 1) < δ}, ⟨isOpen_lt ((continuous_apply 0).dist (continuous_apply 1))
    continuous_const, fun x => by simpa using hδ⟩, fun x p hp hx => hδW ?_⟩
  refine mem_thickening_iff.2 ⟨fun _ => x p, ⟨x p, hp, rfl⟩, (dist_pi_lt_iff hδ).2 fun i => ?_⟩
  simpa [IsLinked, dist_comm (x p)] using hx i p

variable (M) in
/-- A locally finite cover by compact sets with neighbourhoods that form a locally finite family. -/
theorem exists_locallyFinite_compact : ∃ (K U : M → Set M), (∀ i, IsCompact (K i)) ∧
    (∀ i, IsOpen (U i)) ∧ (∀ i, K i ⊆ U i) ∧ LocallyFinite U ∧ ⋃ i, K i = univ := by
  choose D hD hxD using fun x : M => exists_compact_mem_nhds x
  obtain ⟨U, hU, hUM, hUf, hUD⟩ := precise_refinement (fun x => interior (D x))
    (fun _ => isOpen_interior)
    (iUnion_eq_univ_iff.2 fun x => ⟨x, mem_interior_iff_mem_nhds.2 (hxD x)⟩)
  obtain ⟨V, hVM, -, hVU⟩ := exists_iUnion_eq_closure_subset hU hUf.point_finite hUM
  exact ⟨fun i => closure (V i), U, fun i => (hD i).of_isClosed_subset isClosed_closure
    ((hVU i).trans ((hUD i).trans interior_subset)), hU, hVU, hUf,
    univ_subset_iff.1 (hVM ▸ iUnion_mono fun i => subset_closure)⟩

variable {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T}

/-- **Locality from one sequence of scales**: a family of interactions that follows the flow and
shrinks to the diagonal over compact sets along one sequence of parametrices that tends to zero is
local. -/
theorem TendsToZero.exists_isWithin_distSupport_subset {Φ : ℕ → Parametrix G} (hΦ : TendsToZero Φ)
    {I : Parametrix G → Series T.bundle}
    (hflow : ∀ Φ Ψ P, IsPropagatorDifference Φ Ψ P → IsRGFlow P (I Φ) (I Ψ))
    (hs : ∀ i k W K, IsDiagonalNhd W → IsCompact K →
      ∀ᶠ j in atTop, IsClusteredOver (distSupport (I (Φ j) i k)) K W)
    (i k : ℕ) {W : Set (Fin k → M)} (hW : IsDiagonalNhd W) :
    ∃ W', IsDiagonalNhd W' ∧ ∀ Ψ : Parametrix G, Ψ.IsWithin W' → distSupport (I Ψ i k) ⊆ W := by
  obtain ⟨K, U, hK, hU, hKU, hUf, hKM⟩ := exists_locallyFinite_compact M
  choose V₁ hV₁ hV₁W using fun x => exists_isDiagonalNhd_linked_subset hW (hK x)
  choose V hV _ K' hK' _ hK'U hscale using fun x =>
    exists_scale_clustered (E := T.bundle) (i, k) (hK x) (hU x) (hKU x) (hV₁ x)
  obtain ⟨W', hW', hsmall⟩ := exists_isDiagonalNhd_isSmallOver (hUf.subset hK'U)
    (fun x => (hK' x).isClosed) hV
  refine ⟨W', hW', fun Ψ hΨ z hz => ?_⟩
  obtain ⟨s, hs'⟩ := exists_finset_weight_le (2 * i + k)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨P, hP⟩ := exists_isPropagatorDifference Ψ Ψ
    obtain ⟨γ, -, h1, hγ, -⟩ := hflow Ψ Ψ P hP
    rw [← h1, (hγ 1).apply_zero] at hz
    obtain ⟨v, -, -, hv⟩ := hz univ isOpen_univ trivial
    exact absurd rfl hv
  obtain ⟨x, hx⟩ := mem_iUnion.1 (hKM.ge (mem_univ (z ⟨0, hk⟩)))
  obtain ⟨j, hj, hclu⟩ := ((hΦ (V x) (K' x) (hV x) (hK' x)).and ((eventually_all_finset s).2
    fun b _ => hs b.1 b.2 (V x) (K' x) (hV x) (hK' x))).exists
  obtain ⟨P, hP⟩ := exists_isPropagatorDifference (Φ j) Ψ
  obtain ⟨γ, h0, h1, hγ, hd⟩ := hflow (Φ j) Ψ P hP
  refine hV₁W x z _ hx fun a b => ?_
  rw [← h1] at hz
  exact hscale x P γ hγ hd (isSmallOver_of_subset_union hP.tsupport_subset ((Φ j).isSmallOver hj)
    (hsmall _ hΨ x)) (fun b hb => h0 ▸ hclu b (hs' b hb)) 1 z hz _ hx a b

end BVTheory
