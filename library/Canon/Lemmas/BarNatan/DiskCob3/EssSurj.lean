/-
Every abstract smoothing is the combinatorial type of a curve in the disc.
-/
import Canon.BarNatan.PlanarArcDiagram.Drawing.Sanity
import Canon.Lemmas.BarNatan.DiskCob3.PlacedReading
import Canon.Lemmas.BarNatan.DiskCob3.Underlying
import Canon.Lemmas.BarNatan.PlanarCrossingless

/-!
# Every combinatorial type is that of a curve in the disc

A noncrossing pairing of the boundary points and a number of loops are drawn in the disc.

## Main results

* `BarNatan.DiskCob3.exists_isReading`: every abstract smoothing is the type of a curve, so the
  functor from embedded to abstract cobordisms is essentially surjective.
-/

open Set FurtherNotions Jordan CategoryTheory

namespace BarNatan.DiskCob3

variable {k : ℕ}

/-- **Every abstract smoothing is the combinatorial type of a curve in the disc.** -/
theorem exists_isReading (O : BarNatan.Smoothing k) :
    ∃ (S : DiskCob3 (circlePoints k)) (c : O.Loop → Set ℂ), S.IsReading O c := by
  obtain ⟨D, hD⟩ := O.toArcDiagram_isDrawable.exists_planarArcDiagram
  obtain ⟨P⟩ := D.nonempty_drawing
  obtain ⟨d, rfl, L, R, h⟩ := P.exists_isRecord
  replace hD : d.toArcDiagram = O.toArcDiagram := hD
  let S : DiskCob3 (circlePoints k) := ArcPicture.place P.isCollared fun i => i.elim0
  have hS : S.curve = ⋃₀ P.arcs := by
    change ⋃₀ P.arcs ∪ ⋃ i : Fin 0, _ = _
    rw [iUnion_of_empty, union_empty]
  have hA : pieces S.curve = P.arcs := by
    rw [hS]
    exact image_connectedComponentIn_sUnion P.finite_arcs
      (fun A hA => ⟨(ArcPicture.isCompact_of_mem_arcs hA).isClosed, ArcPicture.nonempty_of_mem_arcs hA,
        ArcPicture.isPreconnected_of_mem_arcs hA⟩) P.disjoint_arcs
  have hl : Fintype.card O.Loop = d.toArcDiagram.loops := congrArg ArcDiagram.loops hD.symm
  refine ⟨S, L ∘ Fintype.equivFinOfCardEq hl, isReading_iff.2 ⟨fun q => ?_, ?_⟩⟩
  · obtain ⟨A, hA', h'⟩ := h.pair (Sum.inl q)
    rw [hD] at h'
    rw [hA, ← ArcPicture.mark_outer P.isCollared, ← ArcPicture.mark_outer P.isCollared]
    exact ⟨A, hA', h'⟩
  · rw [hA]
    exact h.closed_arcs.comp (Equiv.bijective _).bijOn_univ

instance : (forget k).EssSurj where
  mem_essImage O := by
    obtain ⟨S, c, hS⟩ := exists_isReading O
    exact ⟨S, ⟨typeIso (isReading_type S) hS⟩⟩

end BarNatan.DiskCob3
