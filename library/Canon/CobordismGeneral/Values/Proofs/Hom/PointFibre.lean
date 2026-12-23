import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.FibreImages
import Canon.CobordismGeneral.Values.Proofs.Hom.IsoLift

/-!
# Homotopy fibres over a point in a complete row of edges

Let a marked bisimplicial space be, row by row, the homotopy fibre of a map of marked spaces over a
point, the edges of the target forming a complete Segal space.  No section of the map is needed (based fibres, which have one, are a special case when the edges
of the target are complete, `IsPointFibre.of_isBasedFibre`): an
edge with image isomorphic to the degenerate edge moves into the fibre along an invertible cell
over the given one, so every invertible endomorphism of the degenerate edge is the image of an
invertible cell out of a given edge over it.

## Main definitions and results

* `CobordismGeneral.Values.IsPointFibre`: the setting.
* `IsPointFibre.exists_lift_edge`, `IsPointFibre.isIso_of_isIso_mapEdge`
* `IsPointFibre.exists_edge_of_iso`: moving edges into the fibre.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace CobordismGeneral.Values

variable {SP SQ SA : Type u} {P Q A : SimplicialObject (SimplicialObject SSet.{u})}

/-- `P` is, row by row, the homotopy fibre of `p` over the point `x`, the edges of `A` form a
complete Segal space, and the three spaces are marked. -/
structure IsPointFibre (j : P ⟶ Q) (p : Q ⟶ A) (x : levelPoint A 0)
    (σP : P _⦋0⦌ ⟶ discreteSpace SP) (σQ : Q _⦋0⦌ ⟶ discreteSpace SQ)
    (σA : A _⦋0⦌ ⟶ discreteSpace SA) : Prop where
  markedP : IsMarked σP
  markedQ : IsMarked σQ
  markedA : IsMarked σA
  fibre : ∀ a, IsFibreOver (j.app a) (p.app a) (basePoint x a)
  complete : IsCompleteSegalSpace (A.obj (op ⦋1⦌))

/-- A based fibre over a complete row of edges is a fibre over a point. -/
theorem IsPointFibre.of_isBasedFibre {j : P ⟶ Q} {p : Q ⟶ A} {Δ : A ⟶ Q} {x : levelPoint A 0}
    {o : levelPoint P 0} {σP : P _⦋0⦌ ⟶ discreteSpace SP} {σQ : Q _⦋0⦌ ⟶ discreteSpace SQ}
    {σA : A _⦋0⦌ ⟶ discreteSpace SA} (h : IsBasedFibre j p Δ x o σP σQ σA)
    (hA : IsCompleteSegalSpace (A.obj (op ⦋1⦌))) : IsPointFibre j p x σP σQ σA :=
  ⟨h.markedP, h.markedQ, h.markedA, h.fibre, hA⟩

namespace IsPointFibre

variable {j : P ⟶ Q} {p : Q ⟶ A} {x : levelPoint A 0} {σP : P _⦋0⦌ ⟶ discreteSpace SP}
  {σQ : Q _⦋0⦌ ⟶ discreteSpace SQ} {σA : A _⦋0⦌ ⟶ discreteSpace SA}
  (h : IsPointFibre j p x σP σQ σA)

include h

/-- The fibre goes to the degenerate simplices on the point. -/
theorem mapPoint_base {n : ℕ} (z : levelPoint P n) :
    mapPoint p (mapPoint j z) = pointSimplex n x :=
  (congrArg (fun φ => (φ.app (op ⦋0⦌)).app (op ⦋0⦌) z) (h.fibre (op ⦋n⦌)).w).trans
    (basePoint_app_zero x n _)

/-- A cell between points of the fibre over the identity comes from the fibre. -/
theorem exists_lift {n : ℕ} {s t : levelPoint P n}
    (f : h.markedQ.isPinned.Cell (mapPoint j s) (mapPoint j t))
    (hf : h.markedQ.isPinned.mapCell h.markedA.isPinned p (h.mapPoint_base s) (h.mapPoint_base t)
      f = 𝟙 _) :
    ∃ g : h.markedP.isPinned.Cell s t,
      h.markedP.isPinned.mapCell h.markedQ.isPinned j rfl rfl g = f := by
  have e := congrArg HoPoint.arrow hf
  rw [IsPinned.arrow_mapCell, HoPoint.arrow_id] at e
  obtain ⟨γ, hs, ht, hγ⟩ := (h.fibre (op ⦋n⦌)).exists_arrow_lift s t (HoPoint.arrow f) rfl rfl
    (e.trans (congrArg HoArrow.id (h.mapPoint_base s).symm))
  obtain ⟨g, rfl⟩ := HoPoint.exists_arrow_eq (hZ := h.markedP.isPinned.segal n) γ (p := ⟨s⟩)
    (q := ⟨t⟩) hs ht
  exact ⟨g, HoPoint.arrow_injective ((IsPinned.arrow_mapCell _ _ _ g).trans hγ)⟩

/-- Two objects of the fibre with images in one path component are in one path component. -/
theorem π₀_eq_of_map_eq {s t : levelPoint P 0}
    (e : SSet.π₀.mk (mapPoint j s) = SSet.π₀.mk (mapPoint j t)) :
    SSet.π₀.mk s = SSet.π₀.mk t := by
  obtain ⟨f⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := h.markedQ.isPinned.segal 0) (p := ⟨_⟩)
    (q := ⟨_⟩) e
  obtain ⟨g, -⟩ := h.exists_lift f.hom (h.markedA.isPinned.cell_zero_eq _ _)
  exact h.markedP.π₀_eq_of_cell g

/-- A cell of the fibre with invertible image is invertible. -/
theorem isIso_of_isIso_map {n : ℕ} {s t : levelPoint P n} (g : h.markedP.isPinned.Cell s t)
    (hg : IsIso (h.markedP.isPinned.mapCell h.markedQ.isPinned j rfl rfl g)) : IsIso g := by
  have : IsIso ((HoPoint.map (hZ := (h.fibre (op ⦋n⦌)).segal_fibre)
    (hZ' := (h.fibre (op ⦋n⦌)).segal_total) (j.app (op ⦋n⦌))).map g) := hg
  exact (h.fibre (op ⦋n⦌)).isIso_of_map g

/-- A cell between edges of the image of a simplex of the fibre whose image is the identity comes
from the fibre. -/
theorem exists_lift_edge {N : ℕ} {z : levelPoint P N} {i k i' k' : Fin (N + 1)}
    (f : h.markedQ.isPinned.Cell (edgeOf Q (mapPoint j z) i k)
      (edgeOf Q (mapPoint j z) i' k'))
    (hf : h.markedQ.isPinned.imageEnd h.markedA.isPinned p (h.mapPoint_base z) f = 𝟙 _) :
    ∃ g : h.markedP.isPinned.Cell (edgeOf P z i k) (edgeOf P z i' k'),
      h.markedP.isPinned.mapEdge h.markedQ.isPinned j g = f := by
  obtain ⟨f', hf'⟩ := HoPoint.exists_arrow_eq (hZ := h.markedQ.isPinned.segal 1)
    (HoPoint.arrow f) (p := ⟨mapPoint j (edgeOf P z i k)⟩)
    (q := ⟨mapPoint j (edgeOf P z i' k')⟩)
    (IsPinned.mapPoint_edgeOf j z i k).symm (IsPinned.mapPoint_edgeOf j z i' k').symm
  obtain ⟨g, hg⟩ := h.exists_lift f' (HoPoint.arrow_injective (by
    rw [IsPinned.arrow_mapCell, hf', ← IsPinned.arrow_imageEnd _ h.markedA.isPinned p
      (hω := h.mapPoint_base z), hf]))
  refine ⟨g, HoPoint.arrow_injective ?_⟩
  rw [IsPinned.arrow_mapEdge, ← hf', ← hg, IsPinned.arrow_mapCell]

/-- A cell of the fibre between edges with invertible image is invertible. -/
theorem isIso_of_isIso_mapEdge {N : ℕ} {z : levelPoint P N} {i k i' k' : Fin (N + 1)}
    (g : h.markedP.isPinned.Cell (edgeOf P z i k) (edgeOf P z i' k'))
    (hg : IsIso (h.markedP.isPinned.mapEdge h.markedQ.isPinned j g)) : IsIso g := by
  refine h.isIso_of_isIso_map g ((HoPoint.isIso_iff _).2 ?_)
  rw [IsPinned.arrow_mapCell, ← IsPinned.arrow_mapEdge _ h.markedQ.isPinned j g]
  exact (HoPoint.isIso_iff _).1 hg

/-- Images of cells of the fibre are identities of the base. -/
theorem imageEnd_mapEdge {N : ℕ} {z : levelPoint P N} {i k i' k' : Fin (N + 1)}
    (g : h.markedP.isPinned.Cell (edgeOf P z i k) (edgeOf P z i' k')) :
    h.markedQ.isPinned.imageEnd h.markedA.isPinned p (h.mapPoint_base z)
      (h.markedP.isPinned.mapEdge h.markedQ.isPinned j g) = 𝟙 _ := by
  apply HoPoint.arrow_injective
  rw [IsPinned.arrow_imageEnd, IsPinned.arrow_mapEdge, HoArrow.map_map,
    (h.fibre (op ⦋1⦌)).w, ← HoArrow.map_map,
    subsingleton_terminalSpace_arrow.elim ((HoPoint.arrow g).map (toTerminalSpace _))
      (HoArrow.id (((toTerminalSpace (P.obj (op ⦋1⦌))).app (op ⦋0⦌)).app (op ⦋0⦌)
        (edgeOf P z i k))),
    HoArrow.map_id_arrow, HoPoint.arrow_id]
  exact congrArg HoArrow.id (basePoint_app_zero x 1 _)

/-- Images of cells between edges of the fibre are identities of the base. -/
theorem mapCell_mapCell {d d' : levelPoint P 1} (g : h.markedP.isPinned.Cell d d') :
    h.markedQ.isPinned.mapCell h.markedA.isPinned p (h.mapPoint_base d) (h.mapPoint_base d')
      (h.markedP.isPinned.mapCell h.markedQ.isPinned j rfl rfl g) = 𝟙 _ := by
  apply HoPoint.arrow_injective
  rw [IsPinned.arrow_mapCell, IsPinned.arrow_mapCell, HoArrow.map_map,
    (h.fibre (op ⦋1⦌)).w, ← HoArrow.map_map,
    subsingleton_terminalSpace_arrow.elim ((HoPoint.arrow g).map (toTerminalSpace _))
      (HoArrow.id (((toTerminalSpace (P.obj (op ⦋1⦌))).app (op ⦋0⦌)).app (op ⦋0⦌) d)),
    HoArrow.map_id_arrow, HoPoint.arrow_id]
  exact congrArg HoArrow.id (basePoint_app_zero x 1 _)

/-- **Moving an edge into the fibre.**  An invertible cell from the image of an edge to the
degenerate edge is the image of an invertible cell from the edge to an edge of the fibre. -/
theorem exists_edge_of_iso (G : levelPoint Q 1) {y : levelPoint A 1} (hG : mapPoint p G = y)
    (ψ : h.markedA.isPinned.Cell y (pointSimplex 1 x)) [IsIso ψ] :
    ∃ (d : levelPoint P 1) (φ : h.markedQ.isPinned.Cell G (mapPoint j d)), IsIso φ ∧
      h.markedQ.isPinned.mapCell h.markedA.isPinned p hG (h.mapPoint_base d) φ = ψ := by
  subst hG
  obtain ⟨d, φ, hφ, e⟩ := @CobordismGeneral.Values.exists_lift_of_isIso _ _ _ _ _ _
      (h.fibre (op ⦋1⦌))
    h.complete ⟨G⟩ ⟨pointSimplex 1 x⟩ (basePoint_app_zero x 1) ψ ‹_›
  exact ⟨d, φ, hφ, HoPoint.arrow_injective ((IsPinned.arrow_mapCell _ _ _ φ).trans e)⟩

end IsPointFibre

end CobordismGeneral.Values
