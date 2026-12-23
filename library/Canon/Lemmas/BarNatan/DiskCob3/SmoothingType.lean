/-
Smoothings placed into the holes of a drawn planar arc diagram have the type of the record.
-/
import Canon.Lemmas.BarNatan.DiskCob3.DrawingCube
import Canon.Lemmas.BarNatan.DiskCob3.EssSurj
import Canon.Lemmas.BarNatan.DiskCob3.PlacedReading

/-!
# The type of placed smoothings

## Main results

* `BarNatan.Reading.IsReading.exists_isReading_iff`: the types of a curve in the disk.
* `BarNatan.PlanarArcCode.exists_isReading_iff_smoothing`: the type of smoothings that are placed
  into the holes of a planar arc diagram.
-/

open Set

noncomputable section

namespace BarNatan

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- A curve in the disk has one type, up to the names of its loops. -/
theorem Reading.IsReading.exists_isReading_iff {b : Fin k → ℂ} {S : Set ℂ} {O O' : Smoothing k}
    {l : O.Loop → Set ℂ} (h : IsReading b S O l) :
    (∃ l', IsReading b S O' l') ↔ O'.pair = O.pair ∧ Nonempty (O'.Loop ≃ O.Loop) := by
  constructor
  · rintro ⟨l', h'⟩
    refine ⟨funext fun i => (h.mem_component_iff.1 (h'.pair_mem i)).resolve_left (O'.pair_ne i),
      ⟨(Equiv.ofInjective l' h'.injective_loop).trans ((Equiv.setCongr ?_).trans
        (Equiv.ofInjective l h.injective_loop).symm)⟩⟩
    exact h'.range_loop.trans h.range_loop.symm
  · rintro ⟨hp, ⟨e⟩⟩
    exact ⟨l ∘ e, { h.toIsCurve with
      pair_mem := fun i => hp ▸ h.pair_mem i
      injective_loop := h.injective_loop.comp e.injective
      range_loop := (e.surjective.range_comp l).trans h.range_loop }⟩

/-- **Smoothings placed into the holes of a planar arc diagram.** Every planar arc diagram and all
smoothings can be drawn in the disk. When drawn smoothings of the types `O i` are placed into the
holes of a drawing of the diagram, the type of the result is the smoothing of the diagram with the
`O i`, up to the names of the loops. -/
theorem PlanarArcCode.exists_isReading_iff_smoothing (c : PlanarArcCode ι ks k)
    (O : ∀ i, Smoothing (ks i)) :
    Nonempty (PlanarArcDiagram.mk c).Drawing ∧
      (∀ i, ∃ (S : DiskCob3 (circlePoints (ks i))) (l : (O i).Loop → Set ℂ), S.IsReading (O i) l) ∧
        ∀ (P : (PlanarArcDiagram.mk c).Drawing) (S : ∀ i, DiskCob3 (circlePoints (ks i))),
          (∀ i, ∃ l : (O i).Loop → Set ℂ, (S i).IsReading (O i) l) → ∀ O' : Smoothing k,
            ((∃ l : O'.Loop → Set ℂ, (P.cobOp.obj S).IsReading O' l) ↔
              O'.pair = (c.toArcDiagram.smoothing O).pair ∧
                Nonempty (O'.Loop ≃ (c.toArcDiagram.smoothing O).Loop)) := by
  refine ⟨PlanarArcDiagram.nonempty_drawing _, fun i => DiskCob3.exists_isReading (O i),
    fun P S h O' => ?_⟩
  choose l h using h
  obtain ⟨c', hc', h'⟩ := P.exists_isRecord
  obtain ⟨L, R, hn⟩ := h'.of_iso (PlanarArcDiagram.mk_eq_mk_iff.1 hc')
  exact (ArcPicture.isReading_place P.isCollared hn.pair h hn.closed_arcs
    c.isRegions.1).exists_isReading_iff

end BarNatan

end
