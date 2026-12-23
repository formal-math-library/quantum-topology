/-
Disjoint disk neighbourhoods of the points of a finite subset.
-/
import Canon.Lemmas.TopManifold.NhdsChart

/-!
# Disk neighbourhoods of the points of a finite subset

In a Hausdorff space in which every point has an open neighbourhood homeomorphic to `ℝ^n` or to
the closed half-space, such neighbourhoods may be taken inside any given open neighbourhood,
and those of finitely many points may be taken pairwise disjoint.  A finite subset therefore
has an open neighbourhood that is a disjoint union of finitely many copies of `ℝ^n` and of the
half-space.

## Main results

* `FactorizationHomology.exists_disk_le`: inside an open neighbourhood of a point that has an
  open neighbourhood homeomorphic to `ℝ^n` or to the half-space lies another such neighbourhood.
* `FactorizationHomology.exists_pairwiseDisjoint_disks`: disk neighbourhoods of all points,
  pairwise disjoint over a given finite subset.
-/

open Set Topology TopologicalSpace

namespace FactorizationHomology

variable {M : Type*} [TopologicalSpace M] {n : ℕ} [NeZero n]

/-- If the point `x` lies in an open set `C` homeomorphic to `ℝ^n` or to the closed half-space,
then every open neighbourhood `W` of `x` contains an open neighbourhood of `x` homeomorphic to
`ℝ^n` or to the closed half-space: the preimage of a small ball, or of a small half-ball when
the chart sends `x` to the bounding hyperplane. -/
theorem exists_disk_le {x : M} {C W : Opens M} (hxC : x ∈ C) (hxW : x ∈ W)
    (hC : Nonempty (C ≃ₜ EuclideanSpace ℝ (Fin n)) ∨ Nonempty (C ≃ₜ EuclideanHalfSpace n)) :
    ∃ D : Opens M, x ∈ D ∧ D ≤ W ∧
      (Nonempty (D ≃ₜ EuclideanSpace ℝ (Fin n)) ∨ Nonempty (D ≃ₜ EuclideanHalfSpace n)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have key : ∃ U : Set W, IsOpen U ∧ (⟨x, hxW⟩ : W) ∈ U ∧
      (Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin (k + 1))) ∨
        Nonempty (U ≃ₜ EuclideanHalfSpace (k + 1))) := by
    rcases hC with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · obtain ⟨Φ, hΦ, -⟩ := TopManifold.exists_chart_of_nhds_homeomorph
        (C.isOpen.mem_nhds hxC) isOpen_univ (e.trans (Homeomorph.Set.univ _).symm)
      obtain ⟨U, hU, hxU, hUe⟩ :=
        (TopManifold.exists_isOpen_homeomorph_euclideanSpace_iff (x := (⟨x, hxW⟩ : W))).2
          ⟨Φ.subtypeRestr ⟨⟨x, hxW⟩⟩, by
            rw [OpenPartialHomeomorph.subtypeRestr_source]
            exact hΦ⟩
      exact ⟨U, hU, hxU, Or.inl hUe⟩
    · obtain ⟨Φ, hΦ, -⟩ := TopManifold.exists_chart_of_nhds_homeomorph
        (C.isOpen.mem_nhds hxC) isOpen_univ (e.trans (Homeomorph.Set.univ _).symm)
      let φ : EuclideanHalfSpace (k + 1) ≃ₜ TopManifold.ClosedUpperHalfSpace (k + 1) :=
        (TopManifold.lastHalfSpaceHomeomorph k).symm.trans
          (TopManifold.closedUpperHalfSpaceLastHomeomorph k).symm
      obtain ⟨U, hU, hxU, hUe⟩ :=
        TopManifold.exists_isOpen_homeomorph_euclideanSpace_or_closedUpperHalfSpace
          ((Φ.subtypeRestr ⟨⟨x, hxW⟩⟩).transHomeomorph φ) (x := ⟨x, hxW⟩) (by
            rw [OpenPartialHomeomorph.transHomeomorph_source,
              OpenPartialHomeomorph.subtypeRestr_source]
            exact hΦ)
      exact ⟨U, hU, hxU, hUe.imp id fun ⟨ψ⟩ => ⟨ψ.trans φ.symm⟩⟩
  obtain ⟨U, hU, hxU, hUe⟩ := key
  refine ⟨⟨Subtype.val '' U, W.isOpen.isOpenMap_subtype_val U hU⟩, ⟨⟨x, hxW⟩, hxU, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact y.2
  · exact hUe.imp
      (fun ⟨ψ⟩ => ⟨(Topology.IsEmbedding.subtypeVal.homeomorphImage U).symm.trans ψ⟩)
      (fun ⟨ψ⟩ => ⟨(Topology.IsEmbedding.subtypeVal.homeomorphImage U).symm.trans ψ⟩)

/-- In a Hausdorff space in which every point has an open neighbourhood homeomorphic to `ℝ^n` or
to the closed half-space, there are such neighbourhoods `D x` of all the points `x` that are
pairwise disjoint for the points of a given finite subset `S`.  The union of the `D x` over
`S` is then an open neighbourhood of `S` that is a disjoint union of finitely many copies of
`ℝ^n` and of the half-space. -/
theorem exists_pairwiseDisjoint_disks [T2Space M]
    (hM : ∀ x : M, ∃ C : Opens M, x ∈ C ∧
      (Nonempty (C ≃ₜ EuclideanSpace ℝ (Fin n)) ∨ Nonempty (C ≃ₜ EuclideanHalfSpace n)))
    {S : Set M} (hS : S.Finite) :
    ∃ D : M → Opens M, (∀ x, x ∈ D x) ∧ S.PairwiseDisjoint D ∧
      ∀ x, Nonempty (D x ≃ₜ EuclideanSpace ℝ (Fin n)) ∨
        Nonempty (D x ≃ₜ EuclideanHalfSpace n) := by
  obtain ⟨V, hV, hdisj⟩ := hS.t2_separation
  have h : ∀ x, ∃ D : Opens M, x ∈ D ∧ D ≤ ⟨V x, (hV x).2⟩ ∧
      (Nonempty (D ≃ₜ EuclideanSpace ℝ (Fin n)) ∨ Nonempty (D ≃ₜ EuclideanHalfSpace n)) :=
    fun x => by
      obtain ⟨C, hxC, hC⟩ := hM x
      exact exists_disk_le hxC (W := ⟨V x, (hV x).2⟩) (hV x).1 hC
  choose D hxD hDV hD using h
  exact ⟨D, hxD, fun x hx y hy hxy =>
    Opens.coe_disjoint.1 ((hdisj hx hy hxy).mono (hDV x) (hDV y)), hD⟩

end FactorizationHomology
