import Canon.AlgebraicGeometry.Spectral.ZariskiSpectrum
import Canon.Lemmas.Topology.CWComplex.Sphere
import Mathlib.Topology.Category.TopCat.Sphere

/-!
# Auxiliary results for preorientations

Preorientations are based maps from the two-sphere to a space of maps. Composition with such a
family of maps is continuous (`ContinuousMap.continuous_comp_family`), and the sphere is a CW
complex (`TopCat.hasCWHomotopyType_sphere`), so that a cohomology theory is represented on it.
-/

universe u

open Metric Set Topology

namespace ContinuousMap

variable {S X Y Z : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- The images of a compact set under the members of a continuous family indexed by a compact set
make up a compact set. -/
theorem isCompact_biUnion_image {e : S → C(X, Y)} (he : Continuous e) {L : Set S}
    (hL : IsCompact L) {K : Set X} (hK : IsCompact K) : IsCompact (⋃ s ∈ L, e s '' K) := by
  classical
  refine isCompact_of_finite_subcover fun {ι} V hV hcov => ?_
  have h (s : S) (hs : s ∈ L) : ∃ F : Finset ι, e s '' K ⊆ ⋃ i ∈ F, V i :=
    (hK.image (e s).continuous).elim_finite_subcover V hV
      ((subset_biUnion_of_mem (u := fun s => e s '' K) hs).trans hcov)
  choose! F hF using h
  obtain ⟨t, htL, ht⟩ := hL.elim_nhds_subcover (fun s => e ⁻¹' {g | MapsTo g K (⋃ i ∈ F s, V i)})
    fun s hs => ((isOpen_setOfPred_mapsTo hK (isOpen_biUnion fun i _ => hV i)).preimage
      he).mem_nhds (mapsTo_iff_image_subset.2 (hF s hs))
  refine ⟨t.biUnion F, iUnion₂_subset fun s hs => ?_⟩
  obtain ⟨r, hr, hsr⟩ := mem_iUnion₂.1 (ht hs)
  refine (mapsTo_iff_image_subset.1 hsr).trans (iUnion₂_subset fun i hi => ?_)
  exact subset_biUnion_of_mem (u := V) (Finset.mem_biUnion.2 ⟨r, hr, hi⟩)

/-- `(g, s) ↦ g ∘ e s` is continuous for a continuous family `e` of maps indexed by a locally
compact space. -/
theorem continuous_comp_family [LocallyCompactSpace S] {e : S → C(X, Y)} (he : Continuous e) :
    Continuous fun p : C(Y, Z) × S => p.1.comp (e p.2) := by
  refine continuous_compactOpen.2 fun K hK U hU => isOpen_iff_mem_nhds.2 fun ⟨f, s⟩ hs => ?_
  obtain ⟨L, hL, hLN, hLc⟩ := local_compact_nhds
    (((isOpen_setOfPred_mapsTo hK (hU.preimage f.continuous)).preimage he).mem_nhds hs)
  refine Filter.mem_of_superset (prod_mem_nhds
    (eventually_mapsTo (isCompact_biUnion_image he hLc hK) hU (f := f) ?_) hL) ?_
  · intro y hy
    obtain ⟨t, ht, x, hx, rfl⟩ : ∃ t ∈ L, ∃ x ∈ K, e t x = y := by simpa using hy
    exact hLN ht hx
  · exact fun p hp x hx => hp.1 (mem_biUnion hp.2 (mem_image_of_mem _ hx))

end ContinuousMap

/-- A copy of a CW complex in a larger universe is a CW complex, with the same cells. -/
@[instance_reducible]
noncomputable def Topology.cwComplexULift {X : Type} [TopologicalSpace X]
    (c : CWComplex (univ : Set X)) : CWComplex (univ : Set (ULift.{u} X)) where
  cell n := ULift.{u} (c.cell n)
  map n i := (c.map n i.down).trans Equiv.ulift.symm.toPartialEquiv
  source_eq n i := by
    rw [PartialEquiv.trans_source, Equiv.toPartialEquiv_source, preimage_univ, inter_univ,
      c.source_eq]
  continuousOn n i := continuous_uliftUp.comp_continuousOn (c.continuousOn n i.down)
  continuousOn_symm n i := by
    refine ((c.continuousOn_symm n i.down).comp continuous_uliftDown.continuousOn ?_).congr
      fun y _ => rfl
    intro y hy
    simpa using hy
  pairwiseDisjoint' := by
    rintro ⟨n, i⟩ _ ⟨m, j⟩ _ hab
    have hne : (⟨n, i.down⟩ : Σ n, c.cell n) ≠ ⟨m, j.down⟩ := by
      intro h
      cases i
      cases j
      cases h
      exact hab rfl
    have h := c.pairwiseDisjoint' (mem_univ _) (mem_univ _) hne
    simp only [Function.onFun] at h ⊢
    rw [disjoint_left] at h ⊢
    rintro y ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
    exact h ⟨x, hx, rfl⟩ ⟨x', hx', congrArg ULift.down hxx'⟩
  mapsTo' n i := by
    obtain ⟨I, hI⟩ := c.mapsTo' n i.down
    refine ⟨fun m => (I m).map Equiv.ulift.symm.toEmbedding, fun x hx => ?_⟩
    have h := hI hx
    simp only [mem_iUnion] at h ⊢
    obtain ⟨m, hm, j, hj, z, hz, hzx⟩ := h
    exact ⟨m, hm, ⟨j⟩, by simpa using hj, z, hz, congrArg ULift.up hzx⟩
  closed' A _ h := by
    have hA : IsClosed (ULift.up ⁻¹' A) := by
      refine c.closed' _ (subset_univ _) fun n j => ?_
      have h' := (h n ⟨j⟩).preimage continuous_uliftUp
      convert h' using 1
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_image]
      constructor
      · rintro ⟨hx, z, hz, rfl⟩
        exact ⟨hx, z, hz, rfl⟩
      · rintro ⟨hx, z, hz, hzx⟩
        exact ⟨hx, z, hz, congrArg ULift.down hzx⟩
    exact hA.preimage continuous_uliftDown
  union' := by
    refine eq_univ_of_forall fun y => ?_
    have h : y.down ∈ ⋃ (n : ℕ) (j : c.cell n), c.map n j '' closedBall 0 1 := by
      rw [c.union']
      exact mem_univ _
    simp only [mem_iUnion] at h ⊢
    obtain ⟨n, j, z, hz, hzy⟩ := h
    exact ⟨n, ⟨j⟩, z, hz, congrArg ULift.up hzy⟩

namespace TopCat

/-- Spheres have the homotopy type of a CW complex. -/
theorem hasCWHomotopyType_sphere (n : ℕ) : (TopCat.sphere.{u} n).HasCWHomotopyType :=
  ⟨ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1), inferInstance, inferInstance,
    (EuclideanSpace.nonempty_cwComplex_sphere n).map cwComplexULift,
    ⟨ContinuousMap.HomotopyEquiv.refl _⟩⟩

instance (n : ℕ) : LocallyCompactSpace (TopCat.sphere.{u} n) :=
  inferInstanceAs (LocallyCompactSpace
    (ULift (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))

end TopCat
