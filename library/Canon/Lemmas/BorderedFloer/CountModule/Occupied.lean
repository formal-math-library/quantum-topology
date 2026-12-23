/-
Counted curves end in the arcs that their chords leave occupied.
-/
import Canon.Lemmas.BorderedFloer.CountModule.RelationA
import Canon.Lemmas.BorderedFloer.CurveOccupancy
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link

/-!
# Idempotents of the counts

For an almost complex structure split near the puncture every counted curve goes from the arcs of
its first generator to those of its second through those that its chords leave occupied, so the
type A module of the counts exists as soon as their parity identity holds.

## Main results

* `BorderedFloer.endsOccupied_of_split`: the ends of counted curves.
* `BorderedFloer.exists_isTypeAModule_of_split`: the type A module of a split structure.
-/

open scoped Manifold Topology
open Set Filter

namespace BorderedFloer

open AnalyticBorderedDiagram HeegaardFloer

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- An admissible structure is split over an open neighbourhood of the puncture. -/
theorem exists_isOpen_split {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    (hJ : J ∈ H.admissibleStructures) :
    ∃ V, IsOpen V ∧ H.puncture ∈ V ∧ J ∈ H.structuresSplitOver V := by
  obtain ⟨W, hW, hJW⟩ := hJ
  obtain ⟨V, hVW, hV, hp⟩ := mem_nhds_iff.1 hW
  exact ⟨V, hV, hp, hJW.1,
    fun s hs => ⟨(hJW.2 s hs).1, fun a ha => (hJW.2 s hs).2 a (hVW ha)⟩⟩

/-- A non-zero count has a curve. -/
theorem curves_nonempty_of_curveCount {J : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} (h : H.curveCount J x y ρs ≠ 0) :
    ∃ n, (H.curves J x y n ρs).Nonempty := by
  by_contra e
  refine (imageCount_ne_zero_of_curveCount_ne_zero h).2 ?_
  rw [imageCount, show {O | ∃ n, H.embeddedIndex x y n ρs = 1 ∧
      O ∈ H.imageModuliSpace J x y n ρs} = ∅
    from eq_empty_of_forall_notMem fun _ ⟨n, _, C, hC, _⟩ => e ⟨n, C, hC⟩]
  simp

/-- **The ends of counted curves.** -/
theorem endsOccupied_of_split {V : Set H.Surface} (hV : IsOpen V) (hp : H.puncture ∈ V)
    {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} (hJ : J ∈ H.structuresSplitOver V) :
    EndsOccupied H (J : H.StructureFamily) := by
  intro x y ρs hc
  obtain ⟨-, -, X, tX, cX, Pm, Pp, E, u, v, hcurve, -, -⟩ := curves_nonempty_of_curveCount hc
  obtain ⟨_, _⟩ := hcurve.source
  exact CurveOccupancy.occupiedAfter_eq hcurve (hV.mem_nhds hp)
    fun s hs a ha w => (hJ.2 s hs).2 a ha w

/-- **The type A module of a split structure.** -/
theorem exists_isTypeAModule_of_split [Fintype H.Generator] {V : Set H.Surface} (hV : IsOpen V)
    (hp : H.puncture ∈ V) {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    (hJ : J ∈ H.structuresSplitOver V) (hpar : CountParity H (J : H.StructureFamily)) :
    ∃ M : AInfinityModule (borderedDGA Z), H.IsTypeAModule J M :=
  exists_isTypeAModule_of_parity ⟨V, hV.mem_nhds hp, hJ⟩ (endsOccupied_of_split hV hp hJ) hpar

end BorderedFloer
