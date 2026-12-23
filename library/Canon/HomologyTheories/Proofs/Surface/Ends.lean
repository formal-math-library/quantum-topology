/-
End charts of a surface whose loops are killed by a compact set.
-/
import Canon.HomologyTheories.Proofs.Surface.Domain
import Canon.HomologyTheories.Proofs.Surface.EndCircle
import Canon.HomologyTheories.Proofs.Surface.EndPlane
import Canon.Lemmas.Skein.FiniteGeneration.EndPiece
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve

/-!
# End charts of a surface whose loops are killed by a compact set

A compact domain of a space, off which there are finitely many disjoint sides, each with compact
closure or with a coordinate of a punctured plane that is compact off every punctured disc and
leaves every compact set, gives end charts of the space.

In a connected surface with a compact set such that maps constant on it kill all loops, a collared
domain around that set has one side beyond each band, and a side of non-compact closure, capped
by a disc along its band, is a simply connected open surface, so a plane.  Read backwards, it is
the chart of an end, so the surface has end charts.

## Main results

* `HomologyTheories.exists_isEndCharts_of_sides`
* `HomologyTheories.exists_isEndCharts`: end charts of a surface whose loops are killed by a
  compact set
-/

universe u

open Set Filter Metric Topology

namespace HomologyTheories

/-- If finitely many disjoint sets fill the complement of a compact set and those of non-compact
closure are punctured planes with the compactness properties of an end, then their coordinates
are end charts. -/
theorem exists_isEndCharts_of_sides {X : Type u} [TopologicalSpace X] {D : Set X}
    (hD : IsCompact D) {κ : Type} [Finite κ] {E : κ → Set X}
    (hdisj : Pairwise fun i j => Disjoint (E i) (E j)) (hcover : Dᶜ ⊆ ⋃ i, E i)
    (hend : ∀ i, ¬IsCompact (closure (E i)) → ∃ e : OpenPartialHomeomorph ℂ X,
      e.source = {0}ᶜ ∧ e.target = E i ∧
        (∀ r > 0, IsCompact (closure (E i) \ e '' (ball 0 r \ {0}))) ∧
        ∀ K, IsCompact K → ∃ r > 0, Disjoint K (e '' (ball 0 r \ {0}))) :
    ∃ (ι : Type) (_ : Finite ι) (e : ι → OpenPartialHomeomorph ℂ X),
      _root_.Surface.IsEndCharts e := by
  choose e hes het hec hed using fun j : {i // ¬IsCompact (closure (E i))} => hend j.1 j.2
  refine ⟨_, inferInstance, e, ⟨hes, fun i j hij => ?_, fun r hr => ?_, fun K hK => ?_⟩⟩
  · show Disjoint (e i).target (e j).target
    rw [het, het]
    exact hdisj fun h => hij (Subtype.ext h)
  · have hopen : IsOpen (⋃ j, e j '' (ball 0 r \ {0})) := isOpen_iUnion fun j =>
      (e j).isOpen_image_of_subset_source (isOpen_ball.sdiff isClosed_singleton)
        ((hes j).symm ▸ fun w hw => hw.2)
    refine ((hD.union (isCompact_iUnion fun i : {i // IsCompact (closure (E i))} => i.2)).union
      (isCompact_iUnion fun j => hec j r hr)).of_isClosed_subset hopen.isClosed_compl fun x hx => ?_
    by_cases hxD : x ∈ D
    · exact .inl (.inl hxD)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover hxD)
    by_cases hc : IsCompact (closure (E i))
    · exact .inl (.inr (mem_iUnion.2 ⟨⟨i, hc⟩, subset_closure hi⟩))
    · exact .inr (mem_iUnion.2 ⟨⟨i, hc⟩, subset_closure hi, fun h =>
        hx (mem_iUnion.2 ⟨⟨i, hc⟩, h⟩)⟩)
  · have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, Disjoint K (e j '' (ball 0 r \ {0})) := by
      refine eventually_all.2 fun j => ?_
      obtain ⟨r, hr, hd⟩ := hed j K hK
      filter_upwards [Ioo_mem_nhdsGT hr] with s hs
      exact hd.mono_right (image_mono (sdiff_subset_sdiff_left (ball_subset_ball hs.2.le)))
    exact (hev.and self_mem_nhdsWithin).exists.imp fun r hr => ⟨hr.2, hr.1⟩

/-- **End charts.**  A connected surface with a compact set such that the maps constant on it
kill all loops has finitely many ends, with end charts. -/
theorem exists_isEndCharts {X : Type u} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] (hX : Canon.HasPlaneCharts X) {C : Set X}
    (hC : IsCompact C)
    (hkill : ∀ {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) (y : Y), (∀ x ∈ C, f x = y) →
      ∀ (x : X) (q : Path x x), (q.map f.continuous).Homotopic (Path.refl (f x))) :
    ∃ (ι : Type) (_ : Finite ι) (e : ι → OpenPartialHomeomorph ℂ X),
      _root_.Surface.IsEndCharts e := by
  have := Canon.HasPlaneCharts.locallyPathConnectedSpace hX
  obtain ⟨D, κ, _, β, hCD, hD⟩ := exists_isCollaredDomain hX hC
  refine exists_isEndCharts_of_sides hD.isCompact
    (fun i j hij => disjoint_left.2 fun x hi hj =>
      hij (hD.connectedComponentIn_injective hCD hkill ?_))
    hD.compl_eq_iUnion.subset fun i hi => ?_
  · exact (connectedComponentIn_eq hi).trans (connectedComponentIn_eq hj).symm
  have hband : IsEndBand (connectedComponentIn Dᶜ (β i (1, 1))) (β i) :=
    { isOpen := hD.isClosed.isOpen_compl.connectedComponentIn
      isOpenEmbedding := hD.isOpenEmbedding i
      mem_iff := fun z t => ⟨fun h => lt_of_not_ge fun ht =>
          connectedComponentIn_subset _ _ h ((hD.mem_iff i z t).2 ht),
        fun ht => hD.image_subset_connectedComponentIn i ⟨(z, t), ⟨mem_univ _, ht⟩, rfl⟩⟩
      frontier_eq := hD.frontier_connectedComponentIn hCD hkill i }
  exact hband.exists_endChart hX
    (isConnected_connectedComponentIn_iff.2 fun h => zero_lt_one.not_ge ((hD.mem_iff i 1 1).1 h))
    (fun x hx h => connectedComponentIn_subset _ _ h (hCD hx)) hkill hi

end HomologyTheories
