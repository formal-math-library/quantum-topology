import Canon.Lemmas.BMWPlanar.CodeMoves

/-!
# The link diagram of a closed network

## Main results

* `PlanarAlgebraB.BMW.exists_forall_mem_linkDiagrams_iso`: a closed network has one link diagram up
  to relabelling.
-/

namespace PlanarAlgebraB.BMW

open Diagram

/-- A move of lists of slices keeps the link diagram. -/
private theorem iso_of_step {s : Bool} {w w' : List (Slice Label)} (h : Valid s 0 w 0)
    (h' : Valid s 0 w' 0) (hs : Step (fun _ => True) w w') :
    (diagramOfWord w).Iso (diagramOfWord w') := by
  obtain ⟨u, v, l, l', rfl, rfl, ⟨hl, rfl⟩ | hl | hl⟩ := hs
  exacts [(List.append_nil u).symm ▸ diagramOfWord_snake hl h, diagramOfWord_exchange hl h,
    diagramOfWord_rotation hl h h']

/-- **A closed network has exactly one link diagram**, up to the names of the crossings and of their
ends. -/
theorem exists_forall_mem_linkDiagrams_iso {s : Bool} (T : TangleB Label s 0 0) :
    ∃ D ∈ linkDiagrams T, ∀ D' ∈ linkDiagrams T, D.Iso D' := by
  obtain ⟨⟨w, h⟩, rfl⟩ := Quot.exists_rep T
  refine ⟨diagramOfWord w, ⟨w, h, rfl, rfl⟩, ?_⟩
  rintro _ ⟨w', h', e, rfl⟩
  let P : TangleB Label s 0 0 → Prop := Quot.lift
    (fun x : { w : List (Slice Label) // Valid s 0 w 0 } => (diagramOfWord w).Iso
      (diagramOfWord x.1)) fun x y hxy => propext ⟨fun k => k.trans (iso_of_step x.2 y.2 hxy),
        fun k => k.trans (iso_of_step x.2 y.2 hxy).symm⟩
  exact cast (congrArg P e.symm) (PD.Iso.refl _)

end PlanarAlgebraB.BMW
