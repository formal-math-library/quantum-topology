/-
Oriented planar arc diagrams up to planar isotopy.
-/
import Canon.BarNatan.PlanarArcDiagram

/-!
# Oriented planar arc diagrams

An oriented planar arc diagram is a planar arc diagram all of whose arcs are directed.  The
directions of the arcs between marked points are read off from strings of in and out symbols
along the circles; the direction of a closed arc is recorded by the region on its left.  A
picture is recorded by a record of its planar arc diagram together with the regions on the left
of its closed arcs, and an oriented planar arc diagram is the class of such records up to the
numbering of the closed arcs and of the regions.

## Main definitions

* `BarNatan.OrientedPlanarArcCode`: records of oriented planar arc diagrams, with numbered closed
  arcs and regions.
* `BarNatan.OrientedPlanarArcCode.Iso`: two records of one oriented diagram.
* `BarNatan.OrientedPlanarArcCode.IsSubst`: a record of the result of placing oriented diagrams
  into the holes of an oriented diagram.
* `BarNatan.OrientedPlanarArcDiagram`: oriented planar arc diagrams.
* `BarNatan.OrientedPlanarArcDiagram.IsSubst`: an oriented diagram is the result of placing
  oriented diagrams into the holes of an oriented diagram.
-/

namespace BarNatan

/-- A record of an oriented planar arc diagram with holes labelled by `ι`, with the string `s`
of in and out symbols read along the outer circle and the string `ss i` read along the boundary
of the hole `i`: a record of the planar arc diagram without directions, together with the region
that lies on the left of every closed arc when it is run through in its direction, which is one
of the two regions that the closed arc separates.  The directions of the arcs between marked
points are those that the strings prescribe, and the last condition says that there are such
directions: every arc starts at one of its ends and stops at the other. -/
def OrientedPlanarArcCode (ι : Type) [Fintype ι] [DecidableEq ι] (ss : ι → List Bool)
    (s : List Bool) : Type :=
  (D : PlanarArcCode ι (fun i => (ss i).length) s.length) ×
    { left : Fin D.toArcDiagram.loops → Fin D.regions //
      (∀ l, left l ∈ D.sides l) ∧ D.toArcDiagram.IsOrientedBy ss s }

namespace OrientedPlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}

/-- The record of the planar arc diagram without the directions of its arcs. -/
def toPlanarArcCode (D : OrientedPlanarArcCode ι ss s) :
    PlanarArcCode ι (fun i => (ss i).length) s.length :=
  D.1

/-- The region on the left of a closed arc, run through in its direction. -/
def left (D : OrientedPlanarArcCode ι ss s) :
    Fin D.toPlanarArcCode.toArcDiagram.loops → Fin D.toPlanarArcCode.regions :=
  D.2.1

/-- The record with the given record without directions and the given regions on the left of
the closed arcs. -/
def mk (D : PlanarArcCode ι (fun i => (ss i).length) s.length)
    (left : Fin D.toArcDiagram.loops → Fin D.regions)
    (left_mem : ∀ l, left l ∈ D.sides l := by decide +revert)
    (oriented : D.toArcDiagram.IsOrientedBy ss s := by decide +revert) :
    OrientedPlanarArcCode ι ss s :=
  ⟨D, left, left_mem, oriented⟩

/-- The region on the left of a closed arc is one of the two regions that it separates. -/
theorem left_mem (D : OrientedPlanarArcCode ι ss s) (l : Fin D.toPlanarArcCode.toArcDiagram.loops) :
    D.left l ∈ D.toPlanarArcCode.sides l :=
  D.2.2.1 l

/-- The arcs between marked points can be directed as the strings prescribe. -/
theorem oriented (D : OrientedPlanarArcCode ι ss s) :
    D.toPlanarArcCode.toArcDiagram.IsOrientedBy ss s :=
  D.2.2.2

/-- Two records of one oriented planar arc diagram: they have the same arcs between marked
points, and their closed arcs and their regions correspond under a renaming that keeps the
regions on the left of the closed arcs. -/
def Iso (D D' : OrientedPlanarArcCode ι ss s) : Prop :=
  ∃ (eL : Fin D.toPlanarArcCode.toArcDiagram.loops ≃ Fin D'.toPlanarArcCode.toArcDiagram.loops)
    (eR : Fin D.toPlanarArcCode.regions ≃ Fin D'.toPlanarArcCode.regions),
    D.toPlanarArcCode.IsRenaming D'.toPlanarArcCode eL eR ∧
      ∀ l, D'.left (eL l) = eR (D.left l)

/-- Two records of one oriented planar arc diagram are, without the directions of the closed
arcs, records of one planar arc diagram. -/
theorem Iso.toPlanarArcCode_iso {D D' : OrientedPlanarArcCode ι ss s} (h : D.Iso D') :
    D.toPlanarArcCode.Iso D'.toPlanarArcCode := by
  obtain ⟨eL, eR, h, -⟩ := h
  exact ⟨eL, eR, h⟩

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {ts : ∀ i, κ i → List Bool} {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- The closed arcs of `F`, each known by the two regions that it separates and by the one of
them on its left, are, along the gluing `J` of the regions, the closed arcs of `D`, the closed
arcs of the records `E i` placed into its holes, and the closed curves made of arcs of `D` and
of the `E i` joined along the seams: such a curve contains an arc of `D` that starts at a marked
point `z` of a hole, and the region on the left of that arc is the region at its other end, the
region at `z` being on its right. -/
def IsLeftGluing (D : OrientedPlanarArcCode ι ss s)
    (E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i)) (τ : (Σ i, κ i) ≃ ι')
    (F : OrientedPlanarArcCode ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s)
    (J : PlanarArcCode.SubstRegion D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) →
      Fin F.toPlanarArcCode.regions) : Prop :=
  ∀ (e : Sym2 (Fin F.toPlanarArcCode.regions)) (r : Fin F.toPlanarArcCode.regions),
    (∃ l, F.toPlanarArcCode.sides l = e ∧ F.left l = r) ↔
    (∃ l, (D.toPlanarArcCode.sides l).map (fun a => J (Sum.inl a)) = e ∧
      J (Sum.inl (D.left l)) = r) ∨
    (∃ i l, ((E i).toPlanarArcCode.sides l).map (fun b => J (Sum.inr ⟨i, b⟩)) = e ∧
      J (Sum.inr ⟨i, (E i).left l⟩) = r) ∨
    ∃ i p, PlanarArcCode.OnSubstLoop D.toPlanarArcCode.toArcDiagram
        (fun i => (E i).toPlanarArcCode.toArcDiagram) i p ∧
      ArcDiagram.isStart ss s (Sum.inr ⟨i, p⟩) = true ∧
      s(J (Sum.inl (D.toPlanarArcCode.region (Sum.inr ⟨i, p⟩))),
        J (Sum.inl (D.toPlanarArcCode.region
          (D.toPlanarArcCode.toArcDiagram.pair (Sum.inr ⟨i, p⟩))))) = e ∧
      J (Sum.inl (D.toPlanarArcCode.region
        (D.toPlanarArcCode.toArcDiagram.pair (Sum.inr ⟨i, p⟩)))) = r

/-- The record `F` is a record of the result of placing the oriented diagram of `E i` into the
hole `i` of the oriented diagram of `D`, for every `i`, base point on base point, its holes
being the holes of all the `E i`, renamed along `τ`: without the directions of the closed arcs
it is a record of the result of placing the diagrams into the holes, and its closed arcs are
directed as those of `D` and of the `E i`, a closed curve made of arcs of `D` and of the `E i`
being directed as these arcs are. -/
def IsSubst (D : OrientedPlanarArcCode ι ss s)
    (E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i)) (τ : (Σ i, κ i) ≃ ι')
    (F : OrientedPlanarArcCode ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s) : Prop :=
  F.toPlanarArcCode.toArcDiagram = (D.toPlanarArcCode.toArcDiagram.subst
      fun i => (E i).toPlanarArcCode.toArcDiagram).reindex τ ∧
    ∃ J, PlanarArcCode.IsGluing D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) τ
      F.toPlanarArcCode J ∧ IsLeftGluing D E τ F J

end OrientedPlanarArcCode

/-- An oriented planar arc diagram with holes labelled by `ι`, with `d` inputs when `ι` is
`Fin d`: a planar arc diagram all of whose arcs are directed, taken up to planar isotopy.  The
string `s` of in and out symbols is read along the outer circle and the string `ss i` along the
boundary of the hole `i`, counterclockwise from the base points, `true` standing for in: strands
enter the output disk at the marked points of `s` labelled in and leave it at those labelled out,
and they enter the hole `i` at the marked points of `ss i` labelled in and leave it at those
labelled out.

A picture is recorded by a record of its planar arc diagram without directions together with the
region that lies on the left of every closed arc when it is run through in its direction
(`BarNatan.OrientedPlanarArcCode`); the directions of the arcs between marked points are those
that the strings prescribe.  The diagram is the class of the records of the picture, which differ
by the numbering of the closed arcs and of the regions (`BarNatan.OrientedPlanarArcCode.Iso`).

See more: bar-natan-tangles-cobordisms p.22
See more: bar-natan-tangles-cobordisms p.23
Convention: `true` stands for in; the oriented diagrams of the definition, in combinatorial form, with holes labelled by any finite type: the class of a record of the diagram with the region on the left of every closed arc, up to the numbering of the closed arcs and of the regions. -/
def OrientedPlanarArcDiagram (ι : Type) [Fintype ι] [DecidableEq ι] (ss : ι → List Bool)
    (s : List Bool) : Type :=
  Quot (OrientedPlanarArcCode.Iso (ι := ι) (ss := ss) (s := s))

namespace OrientedPlanarArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}

/-- The oriented planar arc diagram of a record. -/
def mk (D : OrientedPlanarArcCode ι ss s) : OrientedPlanarArcDiagram ι ss s :=
  Quot.mk _ D

/-- The planar arc diagram of an oriented planar arc diagram, without the directions of its
arcs. -/
def toPlanarArcDiagram (D : OrientedPlanarArcDiagram ι ss s) :
    PlanarArcDiagram ι (fun i => (ss i).length) s.length :=
  Quot.map OrientedPlanarArcCode.toPlanarArcCode (fun _ _ h => h.toPlanarArcCode_iso) D

/-- The wiring diagram of an oriented planar arc diagram: the arcs between marked points and the
number of closed arcs. -/
def toArcDiagram (D : OrientedPlanarArcDiagram ι ss s) :
    ArcDiagram ι (fun i => (ss i).length) s.length :=
  D.toPlanarArcDiagram.toArcDiagram

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {ts : ∀ i, κ i → List Bool} {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- The oriented diagram `F` is the result of placing the oriented diagram `E i` into the hole
`i` of `D`, for every `i`, base point on base point, its holes being the holes of all the `E i`,
renamed along `τ`: the diagrams have records `d`, `e i` and `f` such that, without the
directions of the closed arcs, `f` is a record of the result of placing the diagrams into the
holes, and the closed arcs of `f` are directed as those of `d` and of the `e i`, a closed curve
made of arcs of `d` and of the `e i` being directed as these arcs are.

See more: bar-natan-tangles-cobordisms p.23
Convention: a diagram is placed into every hole at once, the radial diagram leaving a hole as it is; the result is stated as a relation between diagrams, which is total and single-valued; the holes of the result are the holes of the diagrams placed, renamed along `τ`. -/
def IsSubst (D : OrientedPlanarArcDiagram ι ss s)
    (E : ∀ i, OrientedPlanarArcDiagram (κ i) (ts i) (ss i)) (τ : (Σ i, κ i) ≃ ι')
    (F : OrientedPlanarArcDiagram ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s) : Prop :=
  ∃ (d : OrientedPlanarArcCode ι ss s) (e : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i))
    (f : OrientedPlanarArcCode ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s),
    mk d = D ∧ (∀ i, mk (e i) = E i) ∧ mk f = F ∧ d.IsSubst e τ f

end OrientedPlanarArcDiagram

end BarNatan
