/-
Pictures of oriented planar arc diagrams.
-/
import Canon.BarNatan.OrientedPlanarArcDiagram
import Canon.Lemmas.BarNatan.ArcPicture.IsotopyClasses

/-!
# Pictures of oriented planar arc diagrams

A picture of an oriented planar arc diagram is a picture of a planar arc diagram all of whose arcs
are directed.  A closed arc runs counterclockwise or clockwise, and has the region inside it on its
left in the first case alone.

## Main definitions

* `BarNatan.OrientedArcPicture`: pictures of oriented planar arc diagrams.
* `BarNatan.OrientedArcPicture.Isotopic`: planar isotopy.
* `BarNatan.OrientedArcPicture.IsRecord`: the records of a picture.

## Main results

* `BarNatan.OrientedPlanarArcDiagram.exists_equiv_isotopy_classes`: the oriented planar arc diagrams
  are the isotopy classes of their pictures.
-/

open Set Jordan

noncomputable section

namespace BarNatan

/-- A picture of an oriented planar arc diagram, with the string `s` of in and out symbols along the
outer circle and the string `ss i` along the boundary of the hole `i`: a picture whose arcs are
directed.  An arc between marked points starts at one of them and stops at the other, as the strings
say, and a closed arc runs counterclockwise or clockwise. -/
structure OrientedArcPicture (ι : Type) (ss : ι → List Bool) (s : List Bool) extends
    ArcPicture ι (fun i => (ss i).length) s.length where
  isStart_ne : ∀ A ∈ arcs, ∀ x y, IsArc A (toArcPicture.mark x) (toArcPicture.mark y) →
    ArcDiagram.isStart ss s y = !ArcDiagram.isStart ss s x
  /-- The closed arcs that run counterclockwise. -/
  counterclockwise : Set (Set ℂ)
  counterclockwise_subset : counterclockwise ⊆ {A ∈ arcs | IsJordanCurve A}

namespace OrientedArcPicture

variable {ι : Type} {ss : ι → List Bool} {s : List Bool}

/-- Planar isotopy: an isotopy of the plane carries one picture onto the other, and the closed arcs
that run counterclockwise onto those that run counterclockwise. -/
def Isotopic (P P' : OrientedArcPicture ι ss s) : Prop :=
  ∃ h, P.IsIsotopy P'.toArcPicture h ∧ (h '' ·) '' P.counterclockwise = P'.counterclockwise

variable [Fintype ι] [DecidableEq ι]

/-- The record `c` is a record of the picture `P`: without the directions it is one, and the region
on the left of a closed arc lies inside the arc if and only if the arc runs counterclockwise. -/
def IsRecord (P : OrientedArcPicture ι ss s) (c : OrientedPlanarArcCode ι ss s) : Prop :=
  ∃ L R, P.IsNumbering c.toPlanarArcCode L R ∧
    ∀ l, R (c.left l) ⊆ inside (L l) ↔ L l ∈ P.counterclockwise

variable {P P' : OrientedArcPicture ι ss s} {c c' : OrientedPlanarArcCode ι ss s}

/-- A side of a closed arc is known by whether it lies inside. -/
theorem _root_.BarNatan.ArcPicture.IsNumbering.side_unique {ks : ι → ℕ} {k : ℕ}
    {P : ArcPicture ι ks k} {c : PlanarArcCode ι ks k} {L : Fin c.toArcDiagram.loops → Set ℂ}
    {R : Fin c.regions → Set ℂ} (h : P.IsNumbering c L R) {l : Fin c.toArcDiagram.loops}
    {r r' : Fin c.regions} (hr : r ∈ c.sides l) (hr' : r' ∈ c.sides l)
    (hi : R r ⊆ inside (L l) ↔ R r' ⊆ inside (L l)) : r = r' := by
  obtain ⟨a, b, hs, ha, hb⟩ := h.exists_sides l
  rw [hs, Sym2.mem_iff] at hr hr'
  rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl
  exacts [rfl, absurd (hi.1 ha) hb, absurd (hi.2 ha) hb, rfl]

/-- Two records of one picture differ by the numbering of the closed arcs and of the regions. -/
theorem IsRecord.iso (h : P.IsRecord c) (h' : P.IsRecord c') : c.Iso c' := by
  obtain ⟨L, R, h, hl⟩ := h
  obtain ⟨L', R', h', hl'⟩ := h'
  obtain ⟨eL, eR, he, hL, hR⟩ := h.exists_isRenaming h'
  refine ⟨eL, eR, he, fun l => h'.side_unique (c'.left_mem _) ?_ ?_⟩
  · rw [he.sides, Sym2.mem_map]
    exact ⟨_, c.left_mem l, rfl⟩
  · rw [hl', hR, hL, hl]

/-- A renumbered record of a picture is a record of the picture. -/
theorem IsRecord.of_iso (h : P.IsRecord c) (hc : c.Iso c') : P.IsRecord c' := by
  obtain ⟨L, R, h, hl⟩ := h
  obtain ⟨eL, eR, he, hleft⟩ := hc
  refine ⟨_, _, h.of_isRenaming he, fun l => ?_⟩
  obtain ⟨l, rfl⟩ := eL.surjective l
  simpa [hleft] using hl l

/-- An isotopy of pictures keeps the records. -/
theorem Isotopic.isRecord (hP : P.Isotopic P') (h : P.IsRecord c) : P'.IsRecord c := by
  obtain ⟨f, hf, hc⟩ := hP
  obtain ⟨L, R, h, hl⟩ := h
  refine ⟨_, _, hf.isNumbering h, fun l => ?_⟩
  rw [inside_image, image_subset_image_iff f.injective, hl, ← hc,
    f.injective.image_injective.mem_set_image]

/-- A record of a picture without its directions is completed by the regions on the left of the
closed arcs. -/
theorem exists_isRecord_of_isRecord {d : PlanarArcCode ι (fun i => (ss i).length) s.length}
    (h : P.toArcPicture.IsRecord d) : ∃ c, P.IsRecord c := by
  classical
  obtain ⟨L, R, h⟩ := h
  choose a b hs ha hb using h.exists_sides
  refine ⟨.mk d (fun l => if L l ∈ P.counterclockwise then a l else b l) (fun l => ?_) fun x => ?_,
    L, R, h, fun l => ?_⟩
  · rw [hs]
    split_ifs <;> simp
  · obtain ⟨A, hA, hAx⟩ := h.pair x
    exact P.isStart_ne A hA _ _ hAx
  · change R (if L l ∈ P.counterclockwise then a l else b l) ⊆ inside (L l) ↔ _
    split_ifs with hl
    exacts [iff_of_true (ha l) hl, iff_of_false (hb l) hl]

/-- The arcs of a picture are directed as a record says. -/
theorem exists_picture_of_isNumbering {P₀ : ArcPicture ι (fun i => (ss i).length) s.length}
    {L : Fin c.toPlanarArcCode.toArcDiagram.loops → Set ℂ}
    {R : Fin c.toPlanarArcCode.regions → Set ℂ} (h : P₀.IsNumbering c.toPlanarArcCode L R) :
    ∃ P : OrientedArcPicture ι ss s, P.toArcPicture = P₀ ∧
      ∀ l, R (c.left l) ⊆ inside (L l) ↔ L l ∈ P.counterclockwise := by
  refine ⟨⟨P₀, fun A hA x y hxy => ?_, L '' {l | R (c.left l) ⊆ inside (L l)}, ?_⟩, rfl,
    fun l => ?_⟩
  · obtain ⟨A', hA', hAx⟩ := h.pair x
    rw [ArcPicture.partner_unique hA hA' hxy hAx]
    exact c.oriented x
  · rintro _ ⟨l, -, rfl⟩
    exact h.closed_arcs.mapsTo (mem_univ l)
  · exact ((injOn_univ.1 h.closed_arcs.injOn).mem_set_image
      (s := {l | R (c.left l) ⊆ inside (L l)})).symm

/-- A picture without directions is the one of a picture with a given record. -/
theorem exists_picture_of_isRecord {P₀ : ArcPicture ι (fun i => (ss i).length) s.length}
    (h : P₀.IsRecord c.toPlanarArcCode) :
    ∃ P : OrientedArcPicture ι ss s, P.toArcPicture = P₀ ∧ P.IsRecord c := by
  obtain ⟨L, R, h⟩ := h
  obtain ⟨P, rfl, hP⟩ := exists_picture_of_isNumbering h
  exact ⟨P, rfl, L, R, h, hP⟩

/-- Two pictures with one record are isotopic. -/
theorem IsRecord.isotopic (h : P.IsRecord c) (h' : P'.IsRecord c) : P.Isotopic P' := by
  obtain ⟨L, R, h, hl⟩ := h
  obtain ⟨L', R', h', hl'⟩ := h'
  obtain ⟨f, hf, hL, -⟩ := h.exists_isotopy h'
  have key : ∀ l, L l ∈ P.counterclockwise ↔ L' l ∈ P'.counterclockwise := fun l => by
    rw [← hl, ← hl', h.subset_inside_iff h']
  refine ⟨f, hf, Subset.antisymm ?_ fun A hA => ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨l, -, rfl⟩ := h.closed_arcs.surjOn (P.counterclockwise_subset hA)
    simpa only [hL] using (key l).1 hA
  · obtain ⟨l, -, rfl⟩ := h'.closed_arcs.surjOn (P'.counterclockwise_subset hA)
    exact ⟨L l, (key l).2 hA, hL l⟩

end OrientedArcPicture

/-- **The oriented planar arc diagrams are the pictures of oriented planar arc diagrams up to planar
isotopy**: the diagram of a picture is the class of its records. -/
theorem OrientedPlanarArcDiagram.exists_equiv_isotopy_classes {ι : Type} [Fintype ι] [DecidableEq ι]
    {ss : ι → List Bool} {s : List Bool} :
    ∃ e : Quot (@OrientedArcPicture.Isotopic ι ss s) ≃ OrientedPlanarArcDiagram ι ss s,
      ∀ P c, e (Quot.mk _ P) = mk c ↔ P.IsRecord c :=
  Quot.exists_equiv_of_relation
    (fun P => OrientedArcPicture.exists_isRecord_of_isRecord P.exists_isRecord.choose_spec)
    (fun c => (OrientedArcPicture.exists_picture_of_isRecord
      (ArcPicture.exists_picture c.toPlanarArcCode).choose_spec).imp fun _ h => h.2)
    (fun h => ⟨h.isotopic, fun h' => h'.isRecord h⟩) fun h => ⟨h.iso, h.of_iso⟩

end BarNatan
