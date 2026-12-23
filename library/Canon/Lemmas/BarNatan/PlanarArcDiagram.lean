/-
Planar arc diagrams with their regions: records, renaming closed arcs and regions, classes.
-/
import Canon.BarNatan.PlanarArcDiagram

/-!
# Records of planar arc diagrams and their classes

The parts of the conditions `BarNatan.PlanarArcCode.IsRenaming` and
`BarNatan.PlanarArcCode.IsGluing` under their names; being records of one planar arc diagram is an
equivalence relation; and two records give the same planar arc diagram exactly when they differ
by the numbering of their closed arcs and regions.

## Main results

* `BarNatan.PlanarArcCode.Iso.refl`, `BarNatan.PlanarArcCode.Iso.symm`,
  `BarNatan.PlanarArcCode.Iso.trans`: being records of one diagram is an equivalence relation.
* `BarNatan.PlanarArcDiagram.mk_eq_mk_iff`: two records have the same class exactly when they
  are records of one diagram.
* `BarNatan.PlanarArcDiagram.exists_mk`: every planar arc diagram has a record.
-/

namespace BarNatan

namespace PlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- The arcs between marked points can be drawn disjointly. -/
theorem planar (D : PlanarArcCode ι ks k) : D.toArcDiagram.IsDrawable :=
  D.isRegions.1

/-- An arc has the same region on one of its sides all along: the piece of circle that ends at
one of its ends and the piece that starts at its other end border the same region. -/
theorem region_face (D : PlanarArcCode ι ks k) (x : ArcEnd ι ks k) :
    D.region (ArcDiagram.rotPerm ι ks k (D.toArcDiagram.pair x)) = D.region x :=
  D.isRegions.2.1 x

/-- The base point of a circle with marked points lies on the piece of circle between its last
and its first marked point. -/
theorem region_base (D : PlanarArcCode ι ks k) :
    (∀ q : Fin k, (q : ℕ) + 1 = k → D.region (Sum.inl q) = D.base none) ∧
      ∀ (i : ι) (p : Fin (ks i)), (p : ℕ) = 0 → D.region (Sum.inr ⟨i, p⟩) = D.base (some i) :=
  D.isRegions.2.2.1

/-- The disk with the holes removed is connected: a colouring of the regions with two colours
that gives one colour to the two regions on the two sides of every arc is constant. -/
theorem connected (D : PlanarArcCode ι ks k) (f : Fin D.regions → Bool)
    (h : ∀ x, f (D.region (D.toArcDiagram.pair x)) = f (D.region x))
    (h' : ∀ l, ((D.sides l).map f).IsDiag) (r r' : Fin D.regions) : f r = f r' :=
  D.isRegions.2.2.2.1 f h h' r r'

/-- The output disk has no handle: the regions and the connected pieces of the picture, each
closed arc being one piece, form a tree. -/
theorem card_regions (D : PlanarArcCode ι ks k) :
    D.toArcDiagram.numFaces + D.toArcDiagram.loops + 1 = D.toArcDiagram.numPieces + D.regions :=
  D.isRegions.2.2.2.2

section Renaming

variable {D D' : PlanarArcCode ι ks k} {eL : Fin D.toArcDiagram.loops ≃ Fin D'.toArcDiagram.loops}
  {eR : Fin D.regions ≃ Fin D'.regions}

/-- The arcs between marked points of a renamed record are the same. -/
theorem IsRenaming.pair (h : D.IsRenaming D' eL eR) (x : ArcEnd ι ks k) :
    D'.toArcDiagram.pair x = D.toArcDiagram.pair x :=
  h.1 x

/-- The regions at the marked points of a renamed record correspond. -/
theorem IsRenaming.region (h : D.IsRenaming D' eL eR) (x : ArcEnd ι ks k) :
    D'.region x = eR (D.region x) :=
  h.2.1 x

/-- The regions at the base points of a renamed record correspond. -/
theorem IsRenaming.base (h : D.IsRenaming D' eL eR) (c : Option ι) :
    D'.base c = eR (D.base c) :=
  h.2.2.1 c

/-- The regions on the two sides of the closed arcs of a renamed record correspond. -/
theorem IsRenaming.sides (h : D.IsRenaming D' eL eR) (l : Fin D.toArcDiagram.loops) :
    D'.sides (eL l) = (D.sides l).map eR :=
  h.2.2.2 l

end Renaming

/-- A record of a planar arc diagram is a record of the same diagram as itself. -/
theorem Iso.refl (D : PlanarArcCode ι ks k) : D.Iso D :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun l => (congrFun Sym2.map_id' (D.sides l)).symm⟩

/-- Being records of one planar arc diagram is symmetric. -/
theorem Iso.symm {D D' : PlanarArcCode ι ks k} (h : D.Iso D') : D'.Iso D := by
  obtain ⟨eL, eR, h⟩ := h
  refine ⟨eL.symm, eR.symm, fun x => (h.pair x).symm, fun x => ?_, fun c => ?_, fun l => ?_⟩
  · rw [h.region x, Equiv.symm_apply_apply]
  · rw [h.base c, Equiv.symm_apply_apply]
  · have h1 := h.sides (eL.symm l)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1, Sym2.map_map]
    simp

/-- Being records of one planar arc diagram is transitive. -/
theorem Iso.trans {D D' D'' : PlanarArcCode ι ks k} (h : D.Iso D') (h' : D'.Iso D'') :
    D.Iso D'' := by
  obtain ⟨eL, eR, h⟩ := h
  obtain ⟨eL', eR', h'⟩ := h'
  refine ⟨eL.trans eL', eR.trans eR', fun x => ?_, fun x => ?_, fun c => ?_, fun l => ?_⟩
  · rw [h'.pair x, h.pair x]
  · rw [h'.region x, h.region x, Equiv.trans_apply]
  · rw [h'.base c, h.base c, Equiv.trans_apply]
  · rw [Equiv.trans_apply, h'.sides, h.sides, Sym2.map_map]
    rfl

/-- Being records of one planar arc diagram is an equivalence relation. -/
theorem iso_equivalence : Equivalence (Iso (ι := ι) (ks := ks) (k := k)) :=
  ⟨Iso.refl, Iso.symm, Iso.trans⟩

section Gluing

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} [Fintype ι'] [DecidableEq ι'] {D : PlanarArcCode ι ks k}
  {E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)} {τ : (Σ i, κ i) ≃ ι'}
  {F : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}
  {J : SubstRegion D E → Fin F.regions}

/-- Every region of the result comes from a region of `D` or of some `E i`. -/
theorem IsGluing.surjective (g : IsGluing D E τ F J) : Function.Surjective J :=
  g.1

/-- The piece of the boundary of the hole `i` that ends at its marked point `p` is the piece of
the outer circle of `E i` that starts at its marked point `p`, counterclockwise. -/
theorem IsGluing.seam (g : IsGluing D E τ F J) (i : ι) (p : Fin (ks i)) :
    J (Sum.inl (D.region (Sum.inr ⟨i, p⟩))) =
      J (Sum.inr ⟨i, (E i).region (ArcDiagram.rotPerm (κ i) (ls i) (ks i) (Sum.inl p))⟩) :=
  g.2.1 i p

/-- The base point of the hole `i` is the base point of the outer circle of `E i`. -/
theorem IsGluing.seam_base (g : IsGluing D E τ F J) (i : ι) :
    J (Sum.inl (D.base (some i))) = J (Sum.inr ⟨i, (E i).base none⟩) :=
  g.2.2.1 i

/-- Regions are glued only along the seams: a colouring of the regions of `D` and of the `E i`
with two colours that agrees across every seam takes one value on regions that `J` glues. -/
theorem IsGluing.exact (g : IsGluing D E τ F J) (f : SubstRegion D E → Bool)
    (h : ∀ i p, f (Sum.inl (D.region (Sum.inr ⟨i, p⟩))) =
      f (Sum.inr ⟨i, (E i).region (ArcDiagram.rotPerm (κ i) (ls i) (ks i) (Sum.inl p))⟩))
    (h' : ∀ i, f (Sum.inl (D.base (some i))) = f (Sum.inr ⟨i, (E i).base none⟩))
    (a b : SubstRegion D E) (hab : J a = J b) : f a = f b :=
  g.2.2.2.1 f h h' a b hab

/-- The regions at the marked points of the outer circle are those of `D`. -/
theorem IsGluing.region_outer (g : IsGluing D E τ F J) (q : Fin k) :
    F.region (Sum.inl q) = J (Sum.inl (D.region (Sum.inl q))) :=
  g.2.2.2.2.1 q

/-- The regions at the marked points of the holes are those of the `E i`. -/
theorem IsGluing.region_hole (g : IsGluing D E τ F J) (c : ι')
    (p : Fin (ls (τ.symm c).1 (τ.symm c).2)) : F.region (Sum.inr ⟨c, p⟩) =
      J (Sum.inr ⟨(τ.symm c).1, (E (τ.symm c).1).region (Sum.inr ⟨(τ.symm c).2, p⟩)⟩) :=
  g.2.2.2.2.2.1 c p

/-- The region at the base point of the outer circle is that of `D`. -/
theorem IsGluing.base_outer (g : IsGluing D E τ F J) :
    F.base none = J (Sum.inl (D.base none)) :=
  g.2.2.2.2.2.2.1

/-- The regions at the base points of the holes are those of the `E i`. -/
theorem IsGluing.base_hole (g : IsGluing D E τ F J) (c : ι') : F.base (some c) =
    J (Sum.inr ⟨(τ.symm c).1, (E (τ.symm c).1).base (some (τ.symm c).2)⟩) :=
  g.2.2.2.2.2.2.2.1 c

/-- The closed arcs of the result, each known by the two regions that it separates, are the
closed arcs of `D`, the closed arcs of the `E i`, and the closed curves through the seams: such
a curve contains an arc of `D`, and separates the regions on the two sides of that arc. -/
theorem IsGluing.sides (g : IsGluing D E τ F J) (e : Sym2 (Fin F.regions)) :
    (∃ l, F.sides l = e) ↔
      (∃ l, (D.sides l).map (fun a => J (Sum.inl a)) = e) ∨
      (∃ i l, ((E i).sides l).map (fun b => J (Sum.inr ⟨i, b⟩)) = e) ∨
      ∃ i p, OnSubstLoop D.toArcDiagram (fun i => (E i).toArcDiagram) i p ∧
        s(J (Sum.inl (D.region (Sum.inr ⟨i, p⟩))),
          J (Sum.inl (D.region (D.toArcDiagram.pair (Sum.inr ⟨i, p⟩))))) = e :=
  g.2.2.2.2.2.2.2.2 e

end Gluing

end PlanarArcCode

namespace PlanarArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- Two records have the same class exactly when they are records of one diagram. -/
theorem mk_eq_mk_iff {D D' : PlanarArcCode ι ks k} : mk D = mk D' ↔ D.Iso D' :=
  ⟨fun h => (PlanarArcCode.iso_equivalence.eqvGen_iff).1 (Quot.eqvGen_exact h),
    fun h => Quot.sound h⟩

/-- Every planar arc diagram has a record. -/
theorem exists_mk (D : PlanarArcDiagram ι ks k) : ∃ d : PlanarArcCode ι ks k, mk d = D :=
  Quot.exists_rep D

/-- The wiring diagram of the class of a record is the wiring diagram of the record. -/
theorem toArcDiagram_mk (D : PlanarArcCode ι ks k) : (mk D).toArcDiagram = D.toArcDiagram :=
  rfl

/-- The arcs between marked points of a planar arc diagram can be drawn disjointly. -/
theorem planar (D : PlanarArcDiagram ι ks k) : D.toArcDiagram.IsDrawable := by
  obtain ⟨d, rfl⟩ := D.exists_mk
  exact d.planar

end PlanarArcDiagram

end BarNatan
