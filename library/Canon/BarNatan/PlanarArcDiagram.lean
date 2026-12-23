/-
Planar arc diagrams up to planar isotopy: wiring diagrams together with their regions.
-/
import Canon.BarNatan.ArcDiagram
import Canon.Lemmas.BarNatan.ArcDiagramExt
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Planar arc diagrams

A planar arc diagram is an output disk from which input disks, the holes, have been removed,
together with disjoint embedded arcs, each of which is closed or joins two marked points of the
boundary circles; every circle carries a base point, and the diagram is taken up to planar
isotopy.  The wiring diagram of such a picture, which is the pairing of its marked points together
with the number of its closed arcs, does not determine it: a closed arc, or a piece of the picture
that is not joined to the rest, can lie in any of several regions.  A picture is recorded here by
its wiring diagram together with the regions into which its arcs cut the disk, and a planar arc
diagram is the class of such records up to the numbering of the closed arcs and of the regions.

## Main definitions

* `BarNatan.PlanarArcCode`: records of planar arc diagrams, with numbered closed arcs and
  regions.
* `BarNatan.PlanarArcCode.Iso`: two records of one diagram, which differ by the numbering of the
  closed arcs and of the regions.
* `BarNatan.PlanarArcCode.IsSubst`: a record of the result of placing diagrams into the holes of
  a diagram.
* `BarNatan.PlanarArcDiagram`: planar arc diagrams.
* `BarNatan.PlanarArcDiagram.IsSubst`: a diagram is the result of placing diagrams into the holes
  of a diagram.
-/

namespace BarNatan

section Regions

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- The `n` numbered regions given by `region`, `base` and `sides` are the regions into which a
picture with the wiring diagram `D` cuts the output disk with the holes removed.  Here `region x`
is the region bordering the piece of circle that ends at the marked point `x`, where the circles
are run through as by `BarNatan.ArcDiagram.rotPerm`, counterclockwise around the holes and
clockwise along the outer circle; `base c` is the region bordering the circle `c` at its base
point, `none` standing for the outer circle and `some i` for the boundary of the hole `i`; and
`sides l` are the two regions that the closed arc `l` separates.  The conditions are, in this
order: the arcs between marked points can be drawn disjointly; an arc has the same region on one
of its sides all along, so that the piece of circle that ends at one of its ends and the piece
that starts at its other end border the same region; the base point of a circle with marked
points lies on the piece of circle between its last and its first marked point; the disk with
the holes removed is connected, so that a colouring of the regions with two colours that gives
one colour to the two regions on the two sides of every arc is constant; and the output disk has
no handle, which with the connectedness is the count saying that the regions and the connected
pieces of the picture, each closed arc being one piece, form a tree, in which a piece is joined
to the regions that it borders. -/
def ArcDiagram.IsRegions (D : ArcDiagram ι ks k) (n : ℕ) (region : ArcEnd ι ks k → Fin n)
    (base : Option ι → Fin n) (sides : Fin D.loops → Sym2 (Fin n)) : Prop :=
  D.IsDrawable ∧
  (∀ x, region (ArcDiagram.rotPerm ι ks k (D.pair x)) = region x) ∧
  ((∀ q : Fin k, (q : ℕ) + 1 = k → region (Sum.inl q) = base none) ∧
    ∀ (i : ι) (p : Fin (ks i)), (p : ℕ) = 0 → region (Sum.inr ⟨i, p⟩) = base (some i)) ∧
  (∀ f : Fin n → Bool, (∀ x, f (region (D.pair x)) = f (region x)) →
    (∀ l, ((sides l).map f).IsDiag) → ∀ r r', f r = f r') ∧
  D.numFaces + D.loops + 1 = D.numPieces + n

end Regions

/-- A record of a planar arc diagram with holes labelled by `ι`, with `k` marked points on the
outer circle and `ks i` marked points on the boundary of the hole `i`: the wiring diagram of the
picture, which is the pairing of the marked points by the arcs together with the number of closed
arcs, the number of the regions into which the arcs cut the output disk with the holes removed,
and, the regions being numbered in any order, the regions at the marked points, the regions at
the base points of the circles, which places the circles without marked points, and the two
regions on the two sides of every closed arc, as in `BarNatan.ArcDiagram.IsRegions`. -/
def PlanarArcCode (ι : Type) [Fintype ι] [DecidableEq ι] (ks : ι → ℕ) (k : ℕ) : Type :=
  (D : ArcDiagram ι ks k) × (n : ℕ) ×
    { d : (ArcEnd ι ks k → Fin n) × (Option ι → Fin n) × (Fin D.loops → Sym2 (Fin n)) //
      D.IsRegions n d.1 d.2.1 d.2.2 }

namespace PlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- The wiring diagram of a record: the arcs between marked points and the number of closed
arcs. -/
def toArcDiagram (D : PlanarArcCode ι ks k) : ArcDiagram ι ks k := D.1

/-- The number of regions into which the arcs cut the output disk with the holes removed. -/
def regions (D : PlanarArcCode ι ks k) : ℕ := D.2.1

/-- The region that borders the piece of circle ending at a marked point. -/
def region (D : PlanarArcCode ι ks k) : ArcEnd ι ks k → Fin D.regions := D.2.2.1.1

/-- The region that borders a circle at its base point: the region in which a circle without
marked points lies, and the region given by `region_base` for a circle with marked points. -/
def base (D : PlanarArcCode ι ks k) : Option ι → Fin D.regions := D.2.2.1.2.1

/-- The two regions on the two sides of a closed arc. -/
def sides (D : PlanarArcCode ι ks k) : Fin D.toArcDiagram.loops → Sym2 (Fin D.regions) :=
  D.2.2.1.2.2

/-- The record with the given wiring diagram and regions. -/
def mk (D : ArcDiagram ι ks k) (regions : ℕ) (region : ArcEnd ι ks k → Fin regions)
    (base : Option ι → Fin regions) (sides : Fin D.loops → Sym2 (Fin regions))
    (h : D.IsRegions regions region base sides := by
      unfold BarNatan.ArcDiagram.IsRegions
      decide +revert) :
    PlanarArcCode ι ks k :=
  ⟨D, regions, ⟨(region, base, sides), h⟩⟩

/-- The regions of a record are the regions of a picture in the disk. -/
theorem isRegions (D : PlanarArcCode ι ks k) :
    D.toArcDiagram.IsRegions D.regions D.region D.base D.sides :=
  D.2.2.2

/-- The closed arcs and the regions of `D'` are those of `D`, renamed along `eL` and `eR`: the
arcs between marked points are the same, and the regions at the marked points, the regions at
the base points and the regions on the two sides of the closed arcs correspond. -/
abbrev IsRenaming (D D' : PlanarArcCode ι ks k)
    (eL : Fin D.toArcDiagram.loops ≃ Fin D'.toArcDiagram.loops)
    (eR : Fin D.regions ≃ Fin D'.regions) : Prop :=
  (∀ x, D'.toArcDiagram.pair x = D.toArcDiagram.pair x) ∧
  (∀ x, D'.region x = eR (D.region x)) ∧
  (∀ c, D'.base c = eR (D.base c)) ∧
  ∀ l, D'.sides (eL l) = (D.sides l).map eR

/-- Two records of one planar arc diagram: they have the same arcs between marked points, and
their closed arcs and their regions correspond under renaming. -/
def Iso (D D' : PlanarArcCode ι ks k) : Prop :=
  ∃ (eL : Fin D.toArcDiagram.loops ≃ Fin D'.toArcDiagram.loops)
    (eR : Fin D.regions ≃ Fin D'.regions), D.IsRenaming D' eL eR

/-- Two records of one planar arc diagram have the same wiring diagram. -/
theorem Iso.toArcDiagram_eq {D D' : PlanarArcCode ι ks k} (h : D.Iso D') :
    D.toArcDiagram = D'.toArcDiagram := by
  obtain ⟨eL, -, h, -⟩ := h
  exact ArcDiagram.ext (fun x => (h x).symm) (by simpa using Fintype.card_congr eL)

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- The marked point `p` of the hole `i` of `D` lies on a closed curve made of arcs of `D` and of
the diagrams `E i` placed into its holes: the curve through it has no end. -/
def OnSubstLoop (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (i : ι)
    (p : Fin (ks i)) : Prop :=
  ∀ x : ArcDiagram.SubstEnd ι ks k κ ls,
    (curveSetoid (ArcDiagram.substArc_involutive D E) ArcDiagram.substSeam_involutive).r
      (Sum.inl (Sum.inr ⟨i, p⟩)) x → ArcDiagram.substSeam x ≠ x

set_option synthInstance.maxSize 1024 in
instance (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (i : ι)
    (p : Fin (ks i)) : Decidable (OnSubstLoop D E i p) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- The regions of a record together with the regions of the records placed into its holes. -/
abbrev SubstRegion (D : PlanarArcCode ι ks k)
    (E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)) : Type :=
  Fin D.regions ⊕ Σ i, Fin (E i).regions

/-- The map `J` glues the regions of `D` and of the records `E i` placed into its holes to the
regions of `F`, whose holes are the holes of all the `E i`, renamed along `τ`: a region of `D`
and a region of `E i` become one region of `F` when they border the same piece of the boundary
of the hole `i`, which is the outer circle of `E i`, and regions are glued only as these seams
require; the regions at the marked points and the base points that remain are the regions of `D`
and of the `E i` there; and the closed arcs of `F` are those of `D`, those of the `E i`, and the
closed curves made of arcs of `D` and of the `E i` joined along the seams, each with its two
sides.  The conditions are, in this order: every region of `F` comes from a region of `D` or of
some `E i`; the piece of the boundary of the hole `i` that ends at its marked point `p` is the
piece of the outer circle of `E i` that starts at its marked point `p`, counterclockwise; the
base point of the hole `i` is the base point of the outer circle of `E i`; regions are glued
only along the seams, so that a colouring of the regions of `D` and of the `E i` with two colours
that agrees across every seam takes one value on regions that `J` glues; the regions at the
marked points of the outer circle are those of `D`; the regions at the marked points of the
holes are those of the `E i`; the region at the base point of the outer circle is that of `D`;
the regions at the base points of the holes are those of the `E i`; and the closed arcs of `F`,
each known by the two regions that it separates, are the closed arcs of `D`, the closed arcs of
the `E i`, and the closed curves through the seams, where such a curve contains an arc of `D`
and separates the regions on the two sides of that arc. -/
abbrev IsGluing (D : PlanarArcCode ι ks k)
    (E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)) (τ : (Σ i, κ i) ≃ ι')
    (F : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k)
    (J : SubstRegion D E → Fin F.regions) : Prop :=
  Function.Surjective J ∧
  (∀ i p, J (Sum.inl (D.region (Sum.inr ⟨i, p⟩))) =
    J (Sum.inr ⟨i, (E i).region (ArcDiagram.rotPerm (κ i) (ls i) (ks i) (Sum.inl p))⟩)) ∧
  (∀ i, J (Sum.inl (D.base (some i))) = J (Sum.inr ⟨i, (E i).base none⟩)) ∧
  (∀ f : SubstRegion D E → Bool,
    (∀ i p, f (Sum.inl (D.region (Sum.inr ⟨i, p⟩))) =
      f (Sum.inr ⟨i, (E i).region (ArcDiagram.rotPerm (κ i) (ls i) (ks i) (Sum.inl p))⟩)) →
    (∀ i, f (Sum.inl (D.base (some i))) = f (Sum.inr ⟨i, (E i).base none⟩)) →
    ∀ a b, J a = J b → f a = f b) ∧
  (∀ q, F.region (Sum.inl q) = J (Sum.inl (D.region (Sum.inl q)))) ∧
  (∀ c p, F.region (Sum.inr ⟨c, p⟩) =
    J (Sum.inr ⟨(τ.symm c).1, (E (τ.symm c).1).region (Sum.inr ⟨(τ.symm c).2, p⟩)⟩)) ∧
  F.base none = J (Sum.inl (D.base none)) ∧
  (∀ c, F.base (some c) =
    J (Sum.inr ⟨(τ.symm c).1, (E (τ.symm c).1).base (some (τ.symm c).2)⟩)) ∧
  ∀ e : Sym2 (Fin F.regions), (∃ l, F.sides l = e) ↔
    (∃ l, (D.sides l).map (fun a => J (Sum.inl a)) = e) ∨
    (∃ i l, ((E i).sides l).map (fun b => J (Sum.inr ⟨i, b⟩)) = e) ∨
    ∃ i p, OnSubstLoop D.toArcDiagram (fun i => (E i).toArcDiagram) i p ∧
      s(J (Sum.inl (D.region (Sum.inr ⟨i, p⟩))),
        J (Sum.inl (D.region (D.toArcDiagram.pair (Sum.inr ⟨i, p⟩))))) = e

/-- The record `F` is a record of the result of placing the diagram of `E i` into the hole `i`
of the diagram of `D`, for every `i`, base point on base point, its holes being the holes of all
the `E i`, renamed along `τ`: its wiring diagram is the composition of the wiring diagrams, and
its regions are the regions of `D` and of the `E i`, glued along the boundaries of the holes of
`D`. -/
def IsSubst (D : PlanarArcCode ι ks k)
    (E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)) (τ : (Σ i, κ i) ≃ ι')
    (F : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k) : Prop :=
  F.toArcDiagram = (D.toArcDiagram.subst fun i => (E i).toArcDiagram).reindex τ ∧
    ∃ J, IsGluing D E τ F J

end PlanarArcCode

/-- A planar arc diagram with holes labelled by `ι`, with `d` inputs when `ι` is `Fin d`: an
output disk from which input disks, the holes, have been removed, together with disjoint embedded
arcs in the complement of the holes, each of which is closed or joins two marked points of the
boundary circles, taken up to planar isotopy.  The outer circle carries `k` marked points and the
boundary of the hole `i` carries `ks i` of them; every circle has a base point, and its marked
points are numbered counterclockwise starting there.

A picture is recorded by its wiring diagram together with the regions into which its arcs cut
the output disk with the holes removed (`BarNatan.PlanarArcCode`), and the diagram is the class
of the records of the picture, which differ by the numbering of the closed arcs and of the
regions (`BarNatan.PlanarArcCode.Iso`).  So planar arc diagrams are the same as pictures up to
planar isotopy: `BarNatan.PlanarArcDiagram.exists_equiv_isotopy_classes`.

See more: bar-natan-tangles-cobordisms p.22
Convention: the unoriented diagrams of the definition, in combinatorial form, with holes labelled by any finite type: the class of the wiring diagram with its regions, up to the numbering of the closed arcs and of the regions. -/
def PlanarArcDiagram (ι : Type) [Fintype ι] [DecidableEq ι] (ks : ι → ℕ) (k : ℕ) : Type :=
  Quot (PlanarArcCode.Iso (ι := ι) (ks := ks) (k := k))

namespace PlanarArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- The planar arc diagram of a record. -/
def mk (D : PlanarArcCode ι ks k) : PlanarArcDiagram ι ks k :=
  Quot.mk _ D

/-- The wiring diagram of a planar arc diagram: the arcs between marked points and the number of
closed arcs. -/
def toArcDiagram (D : PlanarArcDiagram ι ks k) : ArcDiagram ι ks k :=
  Quot.lift PlanarArcCode.toArcDiagram (fun _ _ h => h.toArcDiagram_eq) D

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- The diagram `F` is the result of placing the diagram `E i` into the hole `i` of `D`, for
every `i`, base point on base point, its holes being the holes of all the `E i`, renamed along
`τ`.  So it is when pictures of the `E i` are placed into the holes of a picture of `D`:
`BarNatan.PlanarArcDiagram.isSubst_mk_iff_exists_isPlacing`.  There is always exactly one result
(`BarNatan.PlanarArcDiagram.exists_isSubst`, `BarNatan.PlanarArcDiagram.IsSubst.unique`).

The diagrams have records `d`, `e i` and `f` such that the wiring diagram of `f` is the
composition of the wiring diagrams, and the regions of `f` are the regions of `d` and of the
`e i`, glued along the boundaries of the holes of `D`.

See more: bar-natan-tangles-cobordisms p.23
Convention: a diagram is placed into every hole at once, the radial diagram leaving a hole as it is; the result is stated as a relation between diagrams, which is total and single-valued; the holes of the result are the holes of the diagrams placed, renamed along τ. -/
def IsSubst (D : PlanarArcDiagram ι ks k)
    (E : ∀ i, PlanarArcDiagram (κ i) (ls i) (ks i)) (τ : (Σ i, κ i) ≃ ι')
    (F : PlanarArcDiagram ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k) : Prop :=
  ∃ (d : PlanarArcCode ι ks k) (e : ∀ i, PlanarArcCode (κ i) (ls i) (ks i))
    (f : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k),
    mk d = D ∧ (∀ i, mk (e i) = E i) ∧ mk f = F ∧ d.IsSubst e τ f

end PlanarArcDiagram

end BarNatan
