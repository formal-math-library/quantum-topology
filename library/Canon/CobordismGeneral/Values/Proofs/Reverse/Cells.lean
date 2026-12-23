import Canon.CobordismGeneral.Values.Proofs.Reverse.Index
import Canon.CobordismLow.Structured.Proofs.Local.Faces

/-!
# The cells with one direction reversed

An index is the same read backwards in one direction, so the diagram it corepresents is isomorphic
to that opposite in this direction.  A face is proper exactly when its reflection is, so the
boundaries correspond.

## Main definitions

* `CobordismGeneral.Values.revCell i d`: the isomorphism of the cells.
* `CobordismGeneral.Values.revCellBoundary i r k`: the isomorphism of their boundaries.

## Main results

* `CobordismGeneral.Values.revCellBoundary_ι`: they agree.
* `CobordismGeneral.Values.isPushout_revCell`: attaching a cell, read backwards.
-/

open CategoryTheory Simplicial Opposite CobordismLow
open CobordismLow.Local (part boundary face Face topFace vertexMap corep)

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ} (i : Fin n)

/-- Reflecting the maps out of an index. -/
def revCellMap (d : Local.Index n) : revIndex i ⋙ corep d ⟶ corep d :=
  Functor.whiskerRight
    ({ app := fun _ ↦ ↾fun f ↦ (revIndex i).map f
       naturality := fun x y u ↦ by
        ext f
        change (revIndex i).map (f ≫ (revIndex i).map u) = (revIndex i).map f ≫ u
        rw [Functor.map_comp, revIndex_map_revIndex_map]
        rfl } :
      revIndex i ⋙ coyoneda.obj (op d) ⟶ coyoneda.obj (op d))
    HigherCat.discrete

/-- Reflecting twice gives back the maps. -/
theorem isIso_revCellMap (d : Local.Index n) : IsIso (revCellMap i d) := by
  have (x : Local.Index n) : IsIso ((revCellMap i d).app x) := by
    refine ⟨HigherCat.discrete.map (↾fun f ↦ (revIndex i).map f), ?_, ?_⟩ <;>
      refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun f ↦ ?_ <;>
      exact revIndex_map_revIndex_map i f
  exact NatIso.isIso_of_isIso_app _

/-- **An index reversed in one direction corepresents the reversed diagram.** -/
def revCell (d : Local.Index n) : revIndex i ⋙ corep d ≅ corep d :=
  @asIso _ _ _ _ (revCellMap i d) (isIso_revCellMap i d)

variable {r : ℕ} {k : Fin n → SimplexCategory}

/-- A reflected map has the whole face exactly when the map has. -/
theorem face_revIndex_map_eq_topFace {d : Local.Index n} (f : Local.Index.mk r k ⟶ d) :
    face (d := d) ((revIndex i).map f) = topFace r k ↔ face f = topFace r k := by
  have key : ∀ {e : Local.Index n} (g : Local.Index.mk r k ⟶ e), face g = topFace r k →
      face (d := e) ((revIndex i).map g) = topFace r k := fun g hg ↦ by
    refine Prod.ext (funext fun j ↦ Finset.eq_univ_of_forall fun x ↦ ?_)
      ((congrArg Prod.snd hg : _) :)
    have hsurj : ∀ y, ∃ z, vertexMap g j z = y := fun y ↦ by
      have hy : y ∈ (face g).1 j := by rw [hg]; exact Finset.mem_univ _
      obtain ⟨z, -, hz⟩ := Finset.mem_image.1 hy
      exact ⟨z, hz⟩
    refine Finset.mem_image.2 ?_
    rcases eq_or_ne j i with rfl | hj
    · obtain ⟨z, hz⟩ := hsurj x.rev
      refine ⟨z.rev, Finset.mem_univ _, ?_⟩
      change (revMap j g.2.unop j).toOrderHom z.rev = x
      rw [revMap_self]
      change Fin.rev (vertexMap g j z.rev.rev) = x
      rw [Fin.rev_rev, hz]
      exact Fin.rev_rev x
    · obtain ⟨z, hz⟩ := hsurj x
      refine ⟨z, Finset.mem_univ _, ?_⟩
      change (revMap i g.2.unop j).toOrderHom z = x
      rw [revMap_of_ne i _ hj]
      exact hz
  exact ⟨fun h ↦ (revIndex_map_revIndex_map i f) ▸ key (e := d) ((revIndex i).map f) h, key f⟩

/-- The reflection of the boundary. -/
def revCellBoundaryMap (r : ℕ) (k : Fin n → SimplexCategory) :
    revIndex i ⋙ (part (boundary r k)).toDiagram ⟶ (part (boundary r k)).toDiagram :=
  Local.Sub.lift (Functor.whiskerLeft (revIndex i) (part (boundary r k)).ι ≫ revCellMap i _) _
    fun {d _} z ↦ fun h ↦ z.2 ((face_revIndex_map_eq_topFace i (d := (revIndex i).obj d) z.1).1 h)

/-- The reflection of the boundary is invertible. -/
theorem isIso_revCellBoundaryMap : IsIso (revCellBoundaryMap i r k) := by
  have (x : Local.Index n) : IsIso ((revCellBoundaryMap i r k).app x) := by
    refine ⟨
      { app := fun L ↦ ↾fun z ↦ ⟨(revIndex i).map z.1,
          fun h ↦ z.2 ((face_revIndex_map_eq_topFace i z.1).1 h)⟩
        naturality := fun _ _ _ ↦ rfl }, ?_, ?_⟩ <;>
      refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun f ↦ Subtype.ext ?_ <;>
      exact revIndex_map_revIndex_map i f.1
  exact NatIso.isIso_of_isIso_app _

/-- **The boundary of a reversed cell is that of the cell.** -/
def revCellBoundary (r : ℕ) (k : Fin n → SimplexCategory) :
    revIndex i ⋙ (part (boundary r k)).toDiagram ≅ (part (boundary r k)).toDiagram :=
  @asIso _ _ _ _ (revCellBoundaryMap i r k) (isIso_revCellBoundaryMap i)

/-- The two identifications agree. -/
theorem revCellBoundary_ι :
    (revCellBoundary i r k).hom ≫ (part (boundary r k)).ι =
      Functor.whiskerLeft (revIndex i) (part (boundary r k)).ι ≫ (revCell i _).hom :=
  rfl

/-- **A cell attached to a diagram, read backwards**: reversing the diagram attaches the cell. -/
theorem isPushout_revCell {O B : Local.Diagram n}
    {e : (part (boundary r k)).toDiagram ⟶ O} {ι : O ⟶ B} {c : corep (Local.Index.mk r k) ⟶ B}
    (sq : IsPushout e (part (boundary r k)).ι ι c) :
    IsPushout ((revCellBoundary i r k).inv ≫ Functor.whiskerLeft (revIndex i) e)
      (part (boundary r k)).ι (Functor.whiskerLeft (revIndex i) ι)
      ((revCell i (Local.Index.mk r k)).inv ≫ Functor.whiskerLeft (revIndex i) c) := by
  refine (sq.map ((Functor.whiskeringLeft _ _ SSet.{0}).obj (revIndex i))).of_iso
    (revCellBoundary i r k) (Iso.refl _) (revCell i _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · exact (revCellBoundary_ι i).symm
  · simp
  · simp

end CobordismGeneral.Values
