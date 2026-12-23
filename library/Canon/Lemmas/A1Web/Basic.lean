/-
A1-webs on a surface with marked points and the link diagrams of the surface.
-/
import Canon.Skein.A1WebSpace
import Canon.Lemmas.SurfaceDiagram.Basic
import Canon.Lemmas.SurfaceDiagram.Components
import Canon.Lemmas.SurfaceDiagram.LocalModels
import Canon.Lemmas.SurfaceDiagram.Loops
import Canon.Lemmas.Surface.Curve

/-!
# A1-webs and link diagrams

An A1-web in `(F, B)` and a link diagram on a marked surface (`Skein.SurfaceDiagram`) are given
by the same data, an image and marked corners, with the same local models; they differ in where
their ends lie.  The ends of a web are the points of `B`, and isotopies of webs fix them; the
ends of a link diagram avoid the marked points and slide along the boundary.  This file passes
from one to the other, so that the facts proved for link diagrams can be used for webs.

## Main definitions and results

* `Skein.A1WebSpace.Web.toDiagram`: a web as a link diagram on the surface marked by a set that
  its ends avoid; `Skein.A1WebSpace.Web.toClosedDiagram` for a web in `(F, ∅)`, which has no
  end.
* `Skein.SurfaceDiagram.isWeb`: a link diagram with the ends `B` is an A1-web in `(F, B)`.
* `Skein.A1WebSpace.Web.isCrossingTriple_iff`, `Skein.A1WebSpace.Web.isotopic_iff`: for webs in
  `(F, ∅)` the relations between webs are those between their link diagrams.
* `Skein.A1WebSpace.IsWeb.finite`, `Skein.A1WebSpace.IsWeb.subset_boundary`: the surface has webs
  only for finitely many marked points on its boundary.
-/

open scoped Manifold ContDiff Topology

open Set

namespace Skein.A1WebSpace

open SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B B' : Set F}

namespace Web

/-- The image of an A1-web is compact. -/
theorem isCompact_carrier (W : Web B) : IsCompact W.carrier :=
  W.2.1

/-- Near each of its points an A1-web is an arc, a crossing with its marked pair of corners, or
the end of an arc on the boundary. -/
theorem local_model (W : Web B) {p : F} (hp : p ∈ W.carrier) :
    IsArcAt W.carrier p ∨ IsCrossingAt W.carrier p (W.mark p) ∨ IsEndAt W.carrier p :=
  W.2.2.1 p hp

/-- Away from its crossings an A1-web marks nothing. -/
theorem mark_eq (W : Web B) {p : F} (hp : ¬ IsCrossingAt W.carrier p (W.mark p)) :
    W.mark p = noMark p :=
  W.2.2.2.1 p hp

/-- The ends of an A1-web in `(F, B)` are the points of `B`. -/
theorem isEndAt_iff (W : Web B) {p : F} : IsEndAt W.carrier p ↔ p ∈ B :=
  W.2.2.2.2 p

/-- A point of an A1-web in `(F, B)` on the boundary of the surface is a point of `B`: the web
meets the boundary at its ends only. -/
theorem mem_of_isBoundaryPoint (W : Web B) {p : F} (hp : p ∈ W.carrier)
    (hb : (𝓡∂ 2).IsBoundaryPoint p) : p ∈ B := by
  rcases W.local_model hp with h | h | h
  · exact absurd hb
      (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 (isInteriorPoint_of_isArcAt h))
  · exact absurd hb
      (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 (isInteriorPoint_of_isCrossingAt h))
  · exact W.isEndAt_iff.1 h

/-- The marked points of a surface with a web lie on the boundary. -/
theorem _root_.Skein.A1WebSpace.IsWeb.subset_boundary {K : Set F}
    {m : (p : F) → Filter.Germ (𝓝 p) Prop} (h : IsWeb B K m) : B ⊆ (𝓡∂ 2).boundary F :=
  fun p hp => isBoundaryPoint_of_isEndAt ((h.2.2.2 p).2 hp)

/-- A surface with a web has finitely many marked points. -/
theorem _root_.Skein.A1WebSpace.IsWeb.finite {K : Set F} {m : (p : F) → Filter.Germ (𝓝 p) Prop}
    (h : IsWeb B K m) : B.Finite :=
  (finite_setOf_isEndAt h.1 fun p hp => (h.2.1 p hp).imp_right (Or.imp_left fun h => ⟨_, h⟩)).subset
    fun p hp => (h.2.2.2 p).2 hp

/-- The empty set, with nothing marked, is an A1-web when no point is marked. -/
theorem _root_.Skein.A1WebSpace.isWeb_empty : IsWeb (∅ : Set F) (∅ : Set F) noMark :=
  ⟨isCompact_empty, fun _ hp => absurd hp (notMem_empty _), fun _ _ => rfl,
    fun _ => ⟨fun hp => hp.mem, fun hp => absurd hp (notMem_empty _)⟩⟩

/-- A web in `(F, ∅)` does not meet the boundary of the surface. -/
theorem not_isBoundaryPoint (W : Web (∅ : Set F)) {p : F} (hp : p ∈ W.carrier) :
    ¬ (𝓡∂ 2).IsBoundaryPoint p := fun hb =>
  notMem_empty p (W.mem_of_isBoundaryPoint hp hb)

/-- The points on the boundary of the surface of the two smoothings of a web are points of the
web: a smoothing changes the web in plane coordinates only, away from the boundary. -/
theorem IsCrossingTriple.mem_of_isBoundaryPoint {W WA WB : Web B} (h : W.IsCrossingTriple WA WB)
    {p : F} (hb : (𝓡∂ 2).IsBoundaryPoint p) :
    (p ∈ WA.carrier → p ∈ W.carrier) ∧ (p ∈ WB.carrier → p ∈ W.carrier) := by
  obtain ⟨q, e, he, -, -, -, -, -, -, -, hAo, hBo, -⟩ := h
  have hps : p ∉ e.source := fun hs =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 (isInteriorPoint_of_isSmoothChart he hs)
      hb
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have : p ∈ W.carrier \ e.source := hAo ▸ ⟨hp, hps⟩
    exact this.1
  · have : p ∈ W.carrier \ e.source := hBo ▸ ⟨hp, hps⟩
    exact this.1

section Diagram

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- An A1-web as a link diagram on the surface marked by a set `B'`, when the points of the web
on the boundary avoid `B'` and lie on boundary components that contain a point of `B'`: the
diagram has the image and the marked corners of the web. -/
def toDiagram (W : Web B) (B' : Set F)
    (h : ∀ p ∈ W.carrier, (𝓡∂ 2).IsBoundaryPoint p →
      p ∉ B' ∧ ∃ b ∈ B', b ∈ connectedComponentIn ((𝓡∂ 2).boundary F) p) :
    SurfaceDiagram B' where
  carrier := W.carrier
  mark := W.mark
  isCompact_carrier := W.isCompact_carrier
  local_model _ hp := W.local_model hp
  mark_eq _ hp := W.mark_eq hp
  end_mem := h

/-- A web in `(F, ∅)`, which has no end, as a link diagram on the surface without marked
points. -/
def toClosedDiagram (W : Web (∅ : Set F)) : SurfaceDiagram (∅ : Set F) :=
  W.toDiagram ∅ fun _ hp hb => absurd hb (W.not_isBoundaryPoint hp)

/-- A link diagram whose ends are the points of `B` is an A1-web in `(F, B)`. -/
theorem _root_.Skein.SurfaceDiagram.isWeb (D : SurfaceDiagram B')
    (h : ∀ p, IsEndAt D.carrier p ↔ p ∈ B) : IsWeb B D.carrier D.mark :=
  ⟨D.isCompact_carrier, D.local_model, D.mark_eq, h⟩

/-- A link diagram on the surface without marked points is an A1-web in `(F, ∅)`: it has no
end. -/
theorem _root_.Skein.SurfaceDiagram.isWeb_empty (D : SurfaceDiagram (∅ : Set F)) :
    IsWeb (∅ : Set F) D.carrier D.mark :=
  D.isWeb fun p => ⟨fun hp => by
    obtain ⟨-, b, hb, -⟩ := D.end_mem p hp.mem (isBoundaryPoint_of_isEndAt hp)
    exact absurd hb (notMem_empty b), fun hp => absurd hp (notMem_empty p)⟩

/-- Every link diagram on the surface without marked points is the diagram of a web in
`(F, ∅)`. -/
theorem toClosedDiagram_mk (D : SurfaceDiagram (∅ : Set F)) :
    toClosedDiagram (mk D.carrier D.mark D.isWeb_empty) = D :=
  SurfaceDiagram.ext' rfl rfl

/-- Webs in `(F, ∅)` form a crossing triple exactly when their link diagrams form a Kauffman
triple. -/
theorem isCrossingTriple_iff {W WA WB : Web (∅ : Set F)} :
    W.IsCrossingTriple WA WB ↔
      W.toClosedDiagram.IsKauffmanTriple WA.toClosedDiagram WB.toClosedDiagram :=
  Iff.rfl

/-- Webs in `(F, ∅)` are isotopic exactly when their link diagrams are. -/
theorem isotopic_iff {W W' : Web (∅ : Set F)} :
    W.Isotopic W' ↔ W.toClosedDiagram.IsotopicB W'.toClosedDiagram :=
  Iff.rfl

/-- The two smoothings of a link diagram have the ends of the diagram: a smoothing changes the
diagram in plane coordinates only, away from the boundary. -/
theorem _root_.Skein.SurfaceDiagram.IsKauffmanTriple.isEndAt_iff {D DA DB : SurfaceDiagram B'}
    (h : D.IsKauffmanTriple DA DB) (p : F) :
    (IsEndAt DA.carrier p ↔ IsEndAt D.carrier p) ∧
      (IsEndAt DB.carrier p ↔ IsEndAt D.carrier p) := by
  obtain ⟨q, e, he, -, -, -, -, -, -, -, hAo, hBo, -⟩ := h
  have key : ∀ E E' : SurfaceDiagram B', E.carrier \ e.source = E'.carrier \ e.source →
      IsEndAt E.carrier p → IsEndAt E'.carrier p := by
    intro E E' hE hp
    have hint : ¬ (𝓡∂ 2).IsInteriorPoint p := fun hi =>
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 hi (isBoundaryPoint_of_isEndAt hp)
    have hpE : p ∈ E'.carrier \ e.source :=
      hE ▸ ⟨hp.mem, fun hs => hint (isInteriorPoint_of_isSmoothChart he hs)⟩
    rcases E'.local_model p hpE.1 with h1 | h1 | h1
    · exact absurd (isInteriorPoint_of_isArcAt h1) hint
    · exact absurd (isInteriorPoint_of_isCrossingAt h1) hint
    · exact h1
  exact ⟨⟨key _ _ hAo, key _ _ hAo.symm⟩, ⟨key _ _ hBo, key _ _ hBo.symm⟩⟩

end Diagram

end Web

end Skein.A1WebSpace
