/-
Planar arc diagrams with their regions: placing diagrams into holes always has a result.
-/
import Canon.Lemmas.BarNatan.PlanarArcDiagram
import Canon.Lemmas.BarNatan.RegionCocycle
import Canon.Lemmas.BarNatan.ThroughClass

/-!
# The result of placing planar arc diagrams into the holes of a planar arc diagram exists

Given a record `D` of a planar arc diagram and a record `E i` of a planar arc diagram for every
hole `i` of `D`, this file constructs a record of the result of placing the diagrams of the `E i`
into the holes of the diagram of `D`.  Its wiring diagram is the composition of the wiring
diagrams, and its regions are the regions of `D` and of the `E i`, glued along the boundaries of
the holes of `D`.  The count of the regions of the result is obtained from the counts for `D` and
for the `E i` by extending a one-cycle of the result along the curves through the seams.

## Main definitions

* `BarNatan.PlanarArcCode.substCode`: the record of the result, its holes labelled by the pairs
  of a hole of `D` and a hole of the diagram placed there.
* `BarNatan.PlanarArcCode.reindex`: a record with its holes renamed.

## Main results

* `BarNatan.PlanarArcCode.sides_substCode`: the two sides of the closed arcs of the record
  constructed.
* `BarNatan.PlanarArcCode.isGluing_substCode`: the regions of the record constructed are the
  regions of `D` and of the `E i`, glued.
* `BarNatan.PlanarArcCode.exists_isSubst`: records of a diagram and of diagrams for its holes
  have a record of a result.
* `BarNatan.PlanarArcDiagram.exists_isSubst`: placing planar arc diagrams into the holes of a
  planar arc diagram always has a result.
-/

open CombinatorialMapB

namespace BarNatan

/-- On a circle with marked points, the marked point before the first one is the last one. -/
theorem val_finRotate_symm_add_one : ∀ {n : ℕ} (p : Fin n), (p : ℕ) = 0 →
    (((finRotate n).symm p : Fin n) : ℕ) + 1 = n
  | 0, p, _ => p.elim0
  | n + 1, p, hp => by
    obtain rfl : p = 0 := Fin.ext hp
    have h : (finRotate (n + 1)).symm 0 = Fin.last n := by
      rw [Equiv.symm_apply_eq, finRotate_last]
    rw [h]
    rfl

namespace ArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- The numbers of faces and of pieces are carried along a bijection of the marked points that
commutes with the rotations and with the arcs. -/
theorem numFaces_congr {ι' : Type} [Fintype ι'] [DecidableEq ι'] {k' : ℕ} {ks' : ι' → ℕ}
    {D : ArcDiagram ι ks k}
    {D' : ArcDiagram ι' ks' k'} (φ : ArcEnd ι ks k ≃ ArcEnd ι' ks' k')
    (hrot : ∀ x, φ (rotPerm ι ks k x) = rotPerm ι' ks' k' (φ x))
    (hpair : ∀ x, φ (D.pair x) = D'.pair (φ x)) :
    D'.numFaces = D.numFaces ∧ D'.numPieces = D.numPieces := by
  have h1 : rotPerm ι' ks' k' = φ.permCongr (rotPerm ι ks k) := by
    ext y
    rw [Equiv.permCongr_apply, hrot, Equiv.apply_symm_apply]
  have h2 : D'.pairPerm = φ.permCongr D.pairPerm := by
    ext y
    rw [Equiv.permCongr_apply]
    change D'.pair y = φ (D.pair (φ.symm y))
    rw [hpair, Equiv.apply_symm_apply]
  have h3 : rotPerm ι' ks' k' * D'.pairPerm = φ.permCongr (rotPerm ι ks k * D.pairPerm) := by
    rw [h1, h2]
    ext y
    simp [Equiv.permCongr_apply]
  constructor
  · show Diagram.numCycles (rotPerm ι' ks' k' * D'.pairPerm) =
      Diagram.numCycles (rotPerm ι ks k * D.pairPerm)
    rw [Diagram.numCycles_eq_numOrbits, Diagram.numCycles_eq_numOrbits, h3,
      ← numOrbits_image_permCongr φ {rotPerm ι ks k * D.pairPerm}, Set.image_singleton]
  · rw [numPieces_eq_numOrbits, numPieces_eq_numOrbits, h1, h2,
      ← numOrbits_image_permCongr φ {rotPerm ι ks k, D.pairPerm}, Set.image_pair]

omit [Fintype ι] [DecidableEq ι] in
/-- Renaming the holes commutes with passing to the next marked point of a circle. -/
theorem reindexEndSymm_rotPerm {ι' : Type} (e : ι ≃ ι')
    (y : ArcEnd ι' (fun j => ks (e.symm j)) k) :
    reindexEndSymm e (rotPerm ι' (fun j => ks (e.symm j)) k y) =
      rotPerm ι ks k (reindexEndSymm e y) := by
  rcases y with q | ⟨j, p⟩ <;> rfl

omit [Fintype ι] [DecidableEq ι] in
/-- A seam point lies on the curve of a marked point of a hole of `D`. -/
theorem exists_curveSetoid_hole {κ : ι → Type} {ls : ∀ i, κ i → ℕ} (D : ArcDiagram ι ks k)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) {w : SubstEnd ι ks k κ ls}
    (hw : substSeam w ≠ w) :
    ∃ (i : ι) (p : Fin (ks i)), (curveSetoid (substArc_involutive D E) substSeam_involutive).r
      (Sum.inl (Sum.inr ⟨i, p⟩)) w := by
  rcases w with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
  · exact absurd rfl hw
  · exact ⟨i, p, (curveSetoid _ _).iseqv.refl _⟩
  · exact ⟨i, p, curveSetoid_seam (substArc_involutive D E) substSeam_involutive
      (Sum.inr ⟨i, Sum.inl p⟩)⟩
  · exact absurd rfl hw

end ArcDiagram

namespace PlanarArcCode

open ArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}

section Glue

variable (D : PlanarArcCode ι ks k) (E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i))

/-- A region of `D` and a region of the diagram `E i` placed into the hole `i` meet along the
boundary of the hole: at a piece of this boundary, or at its base point. -/
inductive SeamStep : SubstRegion D E → SubstRegion D E → Prop
  | seam (i : ι) (p : Fin (ks i)) : SeamStep (Sum.inl (D.region (Sum.inr ⟨i, p⟩)))
      (Sum.inr ⟨i, (E i).region (rotPerm (κ i) (ls i) (ks i) (Sum.inl p))⟩)
  | base (i : ι) : SeamStep (Sum.inl (D.base (some i))) (Sum.inr ⟨i, (E i).base none⟩)

/-- The regions of `D` and of the diagrams `E i`, glued along the boundaries of the holes. -/
abbrev Glued : Type := Quot (SeamStep D E)

noncomputable instance : Fintype (Glued D E) := by
  classical exact Fintype.ofSurjective (Quot.mk (SeamStep D E)) Quot.mk_surjective

/-- The number of glued regions. -/
noncomputable def gluedCard : ℕ := Fintype.card (Glued D E)

/-- A numbering of the glued regions. -/
noncomputable def gluedEquiv : Glued D E ≃ Fin (gluedCard D E) :=
  Fintype.equivFin (Glued D E)

/-- The glued region of a region of `D` or of a diagram `E i`. -/
noncomputable def glue (a : SubstRegion D E) : Fin (gluedCard D E) :=
  gluedEquiv D E (Quot.mk _ a)

/-- Every glued region comes from a region of `D` or of some `E i`. -/
theorem glue_surjective : Function.Surjective (glue D E) := fun r => by
  obtain ⟨a, ha⟩ := Quot.mk_surjective ((gluedEquiv D E).symm r)
  exact ⟨a, by rw [glue, ha, Equiv.apply_symm_apply]⟩

/-- The two regions at a piece of the boundary of a hole are glued. -/
theorem glue_seam (i : ι) (p : Fin (ks i)) : glue D E (Sum.inl (D.region (Sum.inr ⟨i, p⟩))) =
    glue D E (Sum.inr ⟨i, (E i).region (rotPerm (κ i) (ls i) (ks i) (Sum.inl p))⟩) :=
  congrArg (gluedEquiv D E) (Quot.sound (SeamStep.seam i p))

/-- The two regions at the base point of a hole are glued. -/
theorem glue_base (i : ι) : glue D E (Sum.inl (D.base (some i))) =
    glue D E (Sum.inr ⟨i, (E i).base none⟩) :=
  congrArg (gluedEquiv D E) (Quot.sound (SeamStep.base i))

/-- A function on the regions of `D` and of the `E i` that agrees across every seam takes one
value on regions that are glued. -/
theorem apply_eq_of_glue_eq {β : Type*} (f : SubstRegion D E → β)
    (hseam : ∀ i p, f (Sum.inl (D.region (Sum.inr ⟨i, p⟩))) =
      f (Sum.inr ⟨i, (E i).region (rotPerm (κ i) (ls i) (ks i) (Sum.inl p))⟩))
    (hbase : ∀ i, f (Sum.inl (D.base (some i))) = f (Sum.inr ⟨i, (E i).base none⟩))
    {a b : SubstRegion D E} (h : glue D E a = glue D E b) : f a = f b := by
  have hf : ∀ a b, SeamStep D E a b → f a = f b := by
    rintro _ _ (⟨i, p⟩ | ⟨i⟩)
    · exact hseam i p
    · exact hbase i
  exact congrArg (Quot.lift f hf) ((gluedEquiv D E).injective h)

/-- A function on the regions of `D` and of the `E i` that agrees across every seam is a function
of the glued regions. -/
theorem exists_apply_glue_eq {β : Type*} (f : SubstRegion D E → β)
    (hseam : ∀ i p, f (Sum.inl (D.region (Sum.inr ⟨i, p⟩))) =
      f (Sum.inr ⟨i, (E i).region (rotPerm (κ i) (ls i) (ks i) (Sum.inl p))⟩))
    (hbase : ∀ i, f (Sum.inl (D.base (some i))) = f (Sum.inr ⟨i, (E i).base none⟩)) :
    ∃ g : Fin (gluedCard D E) → β, ∀ a, g (glue D E a) = f a := by
  have hf : ∀ a b, SeamStep D E a b → f a = f b := by
    rintro _ _ (⟨i, p⟩ | ⟨i⟩)
    · exact hseam i p
    · exact hbase i
  refine ⟨fun r => Quot.lift f hf ((gluedEquiv D E).symm r), fun a => ?_⟩
  show Quot.lift f hf ((gluedEquiv D E).symm (gluedEquiv D E (Quot.mk _ a))) = f a
  rw [Equiv.symm_apply_apply]

/-- The region of `D` or of a diagram `E i` at a marked point of one of these diagrams. -/
def endRegion (w : SubstEnd ι ks k κ ls) : SubstRegion D E :=
  Sum.elim (fun x => Sum.inl (D.region x)) (fun y => Sum.inr ⟨y.1, (E y.1).region y.2⟩) w

/-- The glued region at a marked point of `D` or of a diagram `E i`: the region on the side of
its arc that the marked point names. -/
noncomputable def nearRegion (w : SubstEnd ι ks k κ ls) : Fin (gluedCard D E) :=
  glue D E (endRegion D E w)

/-- The glued region at the other end of the arc at a marked point of `D` or of a diagram `E i`:
the region on the other side of its arc. -/
noncomputable def farRegion (w : SubstEnd ι ks k κ ls) : Fin (gluedCard D E) :=
  nearRegion D E (substArc D.toArcDiagram (fun i => (E i).toArcDiagram) w)

/-- Passing to the other end of an arc exchanges the two sides. -/
theorem farRegion_substArc (w : SubstEnd ι ks k κ ls) :
    farRegion D E (substArc D.toArcDiagram (fun i => (E i).toArcDiagram) w) = nearRegion D E w := by
  rw [farRegion, substArc_involutive]

/-- The region at the next marked point of a circle of `D` is the region at the other end of the
arc. -/
theorem region_rotPerm (x : ArcEnd ι ks k) :
    D.region (rotPerm ι ks k x) = D.region (D.toArcDiagram.pair x) := by
  have h := D.region_face (D.toArcDiagram.pair x)
  rwa [D.toArcDiagram.pair_pair] at h

/-- Crossing a seam exchanges the two sides: the region named by the point across the seam is the
region on the other side of the arc. -/
theorem nearRegion_substSeam {w : SubstEnd ι ks k κ ls} (hw : substSeam w ≠ w) :
    nearRegion D E (substSeam w) = farRegion D E w := by
  rcases w with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
  · exact absurd rfl hw
  · show glue D E (Sum.inr ⟨i, (E i).region (Sum.inl p)⟩) =
      glue D E (Sum.inl (D.region (D.toArcDiagram.pair (Sum.inr ⟨i, p⟩))))
    rw [← D.region_rotPerm]
    have h := glue_seam D E i (finRotate (ks i) p)
    have h2 : rotPerm (κ i) (ls i) (ks i) (Sum.inl (finRotate (ks i) p)) = Sum.inl p :=
      congrArg Sum.inl (Equiv.symm_apply_apply _ p)
    rw [h2] at h
    exact h.symm
  · show glue D E (Sum.inl (D.region (Sum.inr ⟨i, p⟩))) =
      glue D E (Sum.inr ⟨i, (E i).region ((E i).toArcDiagram.pair (Sum.inl p))⟩)
    rw [← (E i).region_rotPerm]
    exact glue_seam D E i p
  · exact absurd rfl hw

/-- Crossing a seam exchanges the two sides: the region on the other side of the arc at the
point across the seam is the region named by the point. -/
theorem farRegion_substSeam {w : SubstEnd ι ks k κ ls} (hw : substSeam w ≠ w) :
    farRegion D E (substSeam w) = nearRegion D E w := by
  have hw' : substSeam (substSeam w) ≠ substSeam w := fun h =>
    hw (by rw [substSeam_involutive w] at h; exact h.symm)
  have h := nearRegion_substSeam D E hw'
  rw [substSeam_involutive w] at h
  exact h.symm

/-- The region named by the far end of a curve through the seams is the region on the other side
of its first arc. -/
theorem nearRegion_through (w : SubstEnd ι ks k κ ls) :
    nearRegion D E (through (substArc D.toArcDiagram fun i => (E i).toArcDiagram) substSeam w) =
      farRegion D E w :=
  apply_through_eq (nearRegion D E) (fun w hw => by
    rw [← farRegion_substSeam D E hw]
    rfl) w

/-- The region on the other side of the last arc of a curve through the seams, seen from its far
end, is the region named by its first end. -/
theorem farRegion_through (w : SubstEnd ι ks k κ ls) :
    farRegion D E (through (substArc D.toArcDiagram fun i => (E i).toArcDiagram) substSeam w) =
      nearRegion D E w := by
  rw [apply_through_eq (farRegion D E) (fun w hw => by
    rw [farRegion_substArc, nearRegion_substSeam D E hw]) w, farRegion_substArc]

/-- The two glued regions on the two sides of the arc at a marked point of `D` or of a diagram
`E i`. -/
noncomputable def arcSides (w : SubstEnd ι ks k κ ls) : Sym2 (Fin (gluedCard D E)) :=
  s(nearRegion D E w, farRegion D E w)

/-- The two ends of an arc have the same two sides. -/
theorem arcSides_substArc (w : SubstEnd ι ks k κ ls) :
    arcSides D E (substArc D.toArcDiagram (fun i => (E i).toArcDiagram) w) = arcSides D E w := by
  rw [arcSides, farRegion_substArc, arcSides, Sym2.eq_swap]
  rfl

/-- The arcs on the two sides of a seam point have the same two sides. -/
theorem arcSides_substSeam (w : SubstEnd ι ks k κ ls) :
    arcSides D E (substSeam w) = arcSides D E w := by
  by_cases hw : substSeam w = w
  · rw [hw]
  · rw [arcSides, nearRegion_substSeam D E hw, farRegion_substSeam D E hw, arcSides, Sym2.eq_swap]

/-! ### The regions of the result -/

/-- The region of the result at a marked point. -/
noncomputable def substRegion (x : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k) :
    Fin (gluedCard D E) :=
  nearRegion D E (substIncl x)

/-- The region of the result at the base point of a circle. -/
noncomputable def substBase : Option (Σ i, κ i) → Fin (gluedCard D E)
  | none => glue D E (Sum.inl (D.base none))
  | some c => glue D E (Sum.inr ⟨c.1, (E c.1).base (some c.2)⟩)

/-- The closed arcs of the result: those of `D`, those of the diagrams `E i`, and the closed
curves through the seams. -/
noncomputable def substLoopEquiv :
    Fin (D.toArcDiagram.subst fun i => (E i).toArcDiagram).loops ≃
      (Fin D.toArcDiagram.loops ⊕ (Σ i, Fin (E i).toArcDiagram.loops)) ⊕
        SubstLoop D.toArcDiagram (fun i => (E i).toArcDiagram) :=
  (finSumFinEquiv (m := D.toArcDiagram.loops + ∑ i, (E i).toArcDiagram.loops)
    (n := Fintype.card (SubstLoop D.toArcDiagram fun i => (E i).toArcDiagram))).symm.trans
    (Equiv.sumCongr
      ((finSumFinEquiv (m := D.toArcDiagram.loops) (n := ∑ i, (E i).toArcDiagram.loops)).symm.trans
        (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFinOfCardEq (by simp)).symm))
      (Fintype.equivFin _).symm)

/-- The two sides of a closed curve through the seams. -/
noncomputable def curveSides (c : SubstLoop D.toArcDiagram fun i => (E i).toArcDiagram) :
    Sym2 (Fin (gluedCard D E)) :=
  Quotient.lift (arcSides D E) (fun _ _ h => apply_eq_of_curveSetoid _ _ (arcSides D E)
    (arcSides_substArc D E) (arcSides_substSeam D E) h) (Subtype.val c)

/-- The two sides of a closed arc of the result. -/
noncomputable def substSides (l : Fin (D.toArcDiagram.subst fun i => (E i).toArcDiagram).loops) :
    Sym2 (Fin (gluedCard D E)) :=
  Sum.elim (Sum.elim (fun l => (D.sides l).map fun a => glue D E (Sum.inl a))
    fun y => ((E y.1).sides y.2).map fun b => glue D E (Sum.inr ⟨y.1, b⟩)) (curveSides D E)
    (substLoopEquiv D E l)

/-- The region at the next marked point of a circle of the result is the region on the other
side of the arc at the marked point. -/
theorem substRegion_rotPerm (y : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k) :
    substRegion D E (rotPerm (Σ i, κ i) (fun x => ls x.1 x.2) k y) =
      farRegion D E (substIncl y) := by
  rcases y with q | ⟨⟨i, j⟩, p⟩
  · exact congrArg (fun a => glue D E (Sum.inl a)) (D.region_rotPerm (Sum.inl q))
  · exact congrArg (fun b => glue D E (Sum.inr ⟨i, b⟩))
      ((E i).region_rotPerm (Sum.inr ⟨j, p⟩))

/-- The region of the result at the other end of an arc is the region on the other side of the
first arc of the curve. -/
theorem substRegion_pair (x : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k) :
    substRegion D E ((D.toArcDiagram.subst fun i => (E i).toArcDiagram).pair x) =
      farRegion D E (substIncl x) := by
  rw [substRegion, substIncl_subst_pair, nearRegion_through]

/-- The region of the result is the same along each face. -/
theorem substRegion_face (x : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k) :
    substRegion D E (rotPerm (Σ i, κ i) (fun x => ls x.1 x.2) k
      ((D.toArcDiagram.subst fun i => (E i).toArcDiagram).pair x)) = substRegion D E x := by
  rw [substRegion_rotPerm, substIncl_subst_pair, farRegion_through]
  rfl

/-- The regions of the result at the base points of the circles with marked points. -/
theorem substRegion_base :
    (∀ q : Fin k, (q : ℕ) + 1 = k → substRegion D E (Sum.inl q) = substBase D E none) ∧
      ∀ (c : Σ i, κ i) (p : Fin (ls c.1 c.2)), (p : ℕ) = 0 →
        substRegion D E (Sum.inr ⟨c, p⟩) = substBase D E (some c) := by
  refine ⟨fun q hq => congrArg (fun a => glue D E (Sum.inl a)) (D.region_base.1 q hq), ?_⟩
  rintro ⟨i, j⟩ p hp
  exact congrArg (fun b => glue D E (Sum.inr ⟨i, b⟩)) ((E i).region_base.2 j p hp)

/-- A colouring of the regions of the result that takes one value on the two sides of every arc
takes one value on the two sides of every arc of `D` and of the diagrams `E i`. -/
theorem isDiag_map_arcSides (f : Fin (gluedCard D E) → Bool)
    (h1 : ∀ x, f (substRegion D E ((D.toArcDiagram.subst fun i => (E i).toArcDiagram).pair x)) =
      f (substRegion D E x))
    (h2 : ∀ l, ((substSides D E l).map f).IsDiag) (w : SubstEnd ι ks k κ ls) :
    ((arcSides D E w).map f).IsDiag := by
  by_cases hc : ∀ x, (curveSetoid (substArc_involutive D.toArcDiagram fun i => (E i).toArcDiagram)
      substSeam_involutive).r x w → substSeam x ≠ x
  · have h := h2 ((substLoopEquiv D E).symm (Sum.inr ⟨⟦w⟧, fun x hx => hc x (Quotient.exact hx)⟩))
    rw [substSides, Equiv.apply_symm_apply] at h
    exact h
  · push Not at hc
    obtain ⟨e, he, hfree⟩ := hc
    obtain ⟨x, rfl⟩ := exists_substIncl_eq hfree
    rw [← apply_eq_of_curveSetoid _ _ (arcSides D E) (arcSides_substArc D E)
      (arcSides_substSeam D E) he, arcSides, Sym2.map_mk, Sym2.mk_isDiag_iff, ← substRegion_pair]
    exact (h1 x).symm

/-- The regions of the result are connected. -/
theorem substRegion_connected (f : Fin (gluedCard D E) → Bool)
    (h1 : ∀ x, f (substRegion D E ((D.toArcDiagram.subst fun i => (E i).toArcDiagram).pair x)) =
      f (substRegion D E x))
    (h2 : ∀ l, ((substSides D E l).map f).IsDiag) (r r' : Fin (gluedCard D E)) : f r = f r' := by
  have hside := isDiag_map_arcSides D E f h1 h2
  have hD : ∀ a, f (glue D E (Sum.inl a)) = f (glue D E (Sum.inl (D.base none))) := fun a =>
    D.connected (fun a => f (glue D E (Sum.inl a)))
      (fun x => ((Sym2.mk_isDiag_iff.1 (hside (Sum.inl x)))).symm)
      (fun l => by
        have h := h2 ((substLoopEquiv D E).symm (Sum.inl (Sum.inl l)))
        rw [substSides, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inl, Sym2.map_map] at h
        exact h) a (D.base none)
  have hE : ∀ i b, f (glue D E (Sum.inr ⟨i, b⟩)) = f (glue D E (Sum.inr ⟨i, (E i).base none⟩)) :=
    fun i b => (E i).connected (fun b => f (glue D E (Sum.inr ⟨i, b⟩)))
      (fun y => ((Sym2.mk_isDiag_iff.1 (hside (Sum.inr ⟨i, y⟩)))).symm)
      (fun l => by
        have h := h2 ((substLoopEquiv D E).symm (Sum.inl (Sum.inr ⟨i, l⟩)))
        rw [substSides, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, Sym2.map_map] at h
        exact h) b ((E i).base none)
  have hall : ∀ a, f (glue D E a) = f (glue D E (Sum.inl (D.base none))) := by
    rintro (a | ⟨i, b⟩)
    · exact hD a
    · rw [hE i b, ← glue_base, hD]
  obtain ⟨a, rfl⟩ := glue_surjective D E r
  obtain ⟨a', rfl⟩ := glue_surjective D E r'
  rw [hall a, hall a']

/-! ### The count of the regions of the result -/

/-- Every one-cycle of the result and every function on its closed arcs are the differences of a
function on its regions. -/
theorem exists_regionCoboundary_subst
    {z : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k → ZMod 2}
    (hz : z ∈ oneCycles (ZMod 2) (rotPerm (Σ i, κ i) (fun x => ls x.1 x.2) k)
      (D.toArcDiagram.subst fun i => (E i).toArcDiagram).pairPerm)
    (m : Fin (D.toArcDiagram.subst fun i => (E i).toArcDiagram).loops → ZMod 2) :
    ∃ f : Fin (gluedCard D E) → ZMod 2,
      (D.toArcDiagram.subst fun i => (E i).toArcDiagram).regionCoboundary (substRegion D E)
        (substSides D E) f = (z, m) := by
  classical
  have htwo : (2 : ZMod 2) = 0 := CharTwo.two_eq_zero
  -- the cycle takes one value at the two ends of an arc, and its sums over the circles vanish
  have hsym : ∀ x, z ((D.toArcDiagram.subst fun i => (E i).toArcDiagram).pair x) = z x := by
    intro x
    have h := apply_of_mem_oneCycles
      (D.toArcDiagram.subst fun i => (E i).toArcDiagram).pair_pair
      (D.toArcDiagram.subst fun i => (E i).toArcDiagram).pair_ne hz x
    rw [CharTwo.neg_eq] at h
    exact h
  have hout : ∑ q : Fin k, z (Sum.inl q) = 0 := by
    have h1 := sum_mul_eq_zero_of_mem_oneCycles hz (fun x => if circle x = none then 1 else 0)
      fun x => by rw [circle_rotPerm]
    rw [Fintype.sum_sum_type] at h1
    simpa [circle] using h1
  have hin : ∀ c : Σ i, κ i, ∑ p : Fin (ls c.1 c.2), z (Sum.inr ⟨c, p⟩) = 0 := by
    intro c
    have h1 := sum_mul_eq_zero_of_mem_oneCycles hz (fun x => if circle x = some c then 1 else 0)
      fun x => by rw [circle_rotPerm]
    rw [Fintype.sum_sum_type, Fintype.sum_sigma] at h1
    simpa [circle, Finset.sum_ite_eq] using h1
  -- the cycle along the curves through the seams
  let z'' : SubstEnd ι ks k κ ls → ZMod 2 :=
    Sum.elim (Sum.elim (fun q => z (Sum.inl q)) fun _ => 0)
      fun y => Sum.elim (fun _ => 0) (fun x => z (Sum.inr ⟨⟨y.1, x.1⟩, x.2⟩)) y.2
  have h0 : ∀ x, z'' (substIncl x) = z x := by
    rintro (q | ⟨⟨i, j⟩, p⟩) <;> rfl
  let mc : Quotient (curveSetoid (substArc_involutive D.toArcDiagram fun i => (E i).toArcDiagram)
      substSeam_involutive) → ZMod 2 := fun c =>
    if hc : ∀ x, ⟦x⟧ = c → substSeam x ≠ x then m ((substLoopEquiv D E).symm (Sum.inr ⟨c, hc⟩))
    else 0
  obtain ⟨zz, hza, hzb, hze, hzc⟩ := exists_curve_extension
    (substArc_involutive D.toArcDiagram fun i => (E i).toArcDiagram) substSeam_involutive z''
    (by
      intro e he
      obtain ⟨x, rfl⟩ := exists_substIncl_eq he
      rw [← substIncl_subst_pair, h0, h0, hsym]) mc
  have hzi : ∀ x, zz (substIncl x) = z x := fun x => (hze _ (substSeam_substIncl x)).trans (h0 x)
  -- its restrictions to the diagrams `E i` are one-cycles
  have hEin : ∀ i (j : κ i), ∑ t : Fin (ls i j), zz (Sum.inr ⟨i, Sum.inr ⟨j, t⟩⟩) = 0 :=
    fun i j => (Finset.sum_congr rfl fun t _ => hzi (Sum.inr ⟨⟨i, j⟩, t⟩)).trans (hin ⟨i, j⟩)
  have hEpair : ∀ i (y : ArcEnd (κ i) (ls i) (ks i)),
      zz (Sum.inr ⟨i, (E i).toArcDiagram.pair y⟩) = zz (Sum.inr ⟨i, y⟩) :=
    fun i y => hza (Sum.inr ⟨i, y⟩)
  have hEout : ∀ i, ∑ p : Fin (ks i), zz (Sum.inr ⟨i, Sum.inl p⟩) = 0 := by
    intro i
    have htot : ∑ y : ArcEnd (κ i) (ls i) (ks i), zz (Sum.inr ⟨i, y⟩) = 0 :=
      Finset.sum_involution (fun y _ => (E i).toArcDiagram.pair y)
        (fun y _ => by rw [hEpair]; exact CharTwo.add_self_eq_zero _)
        (fun y _ _ => (E i).toArcDiagram.pair_ne y) (fun y _ => Finset.mem_univ _)
        (fun y _ => (E i).toArcDiagram.pair_pair y)
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Finset.sum_eq_zero fun j _ => hEin i j,
      add_zero] at htot
    exact htot
  have hzE : ∀ i, (fun y => zz (Sum.inr ⟨i, y⟩)) ∈
      oneCycles (ZMod 2) (rotPerm (κ i) (ls i) (ks i)) (E i).toArcDiagram.pairPerm := fun i =>
    mem_oneCycles (E i).toArcDiagram.pair_pair (E i).toArcDiagram.pair_ne
      (fun y => by
        show zz (Sum.inr ⟨i, (E i).toArcDiagram.pair y⟩) = -zz (Sum.inr ⟨i, y⟩)
        rw [hEpair, CharTwo.neg_eq])
      fun u hu => sum_mul_eq_zero hu (hEout i) (hEin i)
  -- and so is its restriction to `D`
  have hzD : (fun x => zz (Sum.inl x)) ∈
      oneCycles (ZMod 2) (rotPerm ι ks k) D.toArcDiagram.pairPerm :=
    mem_oneCycles D.toArcDiagram.pair_pair D.toArcDiagram.pair_ne
      (fun x => by
        show zz (Sum.inl (D.toArcDiagram.pair x)) = -zz (Sum.inl x)
        rw [CharTwo.neg_eq]
        exact hza (Sum.inl x))
      fun u hu => sum_mul_eq_zero hu
        ((Finset.sum_congr rfl fun q _ => hzi (Sum.inl q)).trans hout)
        fun i => (Finset.sum_congr rfl fun p _ =>
          (hzb (Sum.inl (Sum.inr ⟨i, p⟩))).symm).trans (hEout i)
  -- functions on the regions of `D` and of the `E i` with these differences
  obtain ⟨fD, hfD1, hfD2⟩ := D.exists_regionPotential hzD
    fun l => m ((substLoopEquiv D E).symm (Sum.inl (Sum.inl l)))
  choose fE hfE1 hfE2 using fun i => (E i).exists_regionPotential (hzE i)
    fun l => m ((substLoopEquiv D E).symm (Sum.inl (Sum.inr ⟨i, l⟩)))
  -- they differ by a constant along the boundary of each hole
  have hs : ∀ i (p : Fin (ks i)), fD (D.region (Sum.inr ⟨i, p⟩)) +
      fE i ((E i).region (rotPerm (κ i) (ls i) (ks i) (Sum.inl p))) =
        fD (D.base (some i)) + fE i ((E i).base none) := by
    intro i p
    have hg : ∀ p : Fin (ks i), fD (D.region (Sum.inr ⟨i, finRotate (ks i) p⟩)) +
        fE i ((E i).region (rotPerm (κ i) (ls i) (ks i) (Sum.inl (finRotate (ks i) p)))) =
        fD (D.region (Sum.inr ⟨i, p⟩)) +
          fE i ((E i).region (rotPerm (κ i) (ls i) (ks i) (Sum.inl p))) := by
      intro p
      have e1 : D.region (Sum.inr ⟨i, finRotate (ks i) p⟩) =
          D.region (D.toArcDiagram.pair (Sum.inr ⟨i, p⟩)) := D.region_rotPerm (Sum.inr ⟨i, p⟩)
      have e2 : rotPerm (κ i) (ls i) (ks i) (Sum.inl (finRotate (ks i) p)) = Sum.inl p :=
        congrArg Sum.inl (Equiv.symm_apply_apply _ p)
      have e3 := (E i).region_rotPerm (Sum.inl p)
      have e4 := hfD1 (Sum.inr ⟨i, p⟩)
      have e5 := hfE1 i (Sum.inl p)
      have e6 : zz (Sum.inl (Sum.inr ⟨i, p⟩)) = zz (Sum.inr ⟨i, Sum.inl p⟩) :=
        (hzb (Sum.inl (Sum.inr ⟨i, p⟩))).symm
      rw [e1, e2, e3]
      linear_combination e4 + e5 + e6 - (fD (D.region (Sum.inr ⟨i, p⟩)) +
        fE i ((E i).region ((E i).toArcDiagram.pair (Sum.inl p))) -
          zz (Sum.inr ⟨i, Sum.inl p⟩)) * htwo
    have hp0 : 0 < ks i := lt_of_le_of_lt (Nat.zero_le _) p.2
    rw [apply_eq_of_apply_finRotate (fun p : Fin (ks i) => fD (D.region (Sum.inr ⟨i, p⟩)) +
      fE i ((E i).region (rotPerm (κ i) (ls i) (ks i) (Sum.inl p)))) hg p ⟨0, hp0⟩,
      D.region_base.2 i ⟨0, hp0⟩ rfl]
    exact congrArg (fun c => fD (D.base (some i)) + fE i c)
      ((E i).region_base.1 _ (val_finRotate_symm_add_one ⟨0, hp0⟩ rfl))
  -- so they glue to a function on the regions of the result
  obtain ⟨f, hf⟩ := exists_apply_glue_eq D E
    (Sum.elim fD fun y => fE y.1 y.2 + (fD (D.base (some y.1)) + fE y.1 ((E y.1).base none)))
    (fun i p => by
      show fD (D.region (Sum.inr ⟨i, p⟩)) =
        fE i ((E i).region (rotPerm (κ i) (ls i) (ks i) (Sum.inl p))) +
          (fD (D.base (some i)) + fE i ((E i).base none))
      linear_combination hs i p -
        fE i ((E i).region (rotPerm (κ i) (ls i) (ks i) (Sum.inl p))) * htwo)
    (fun i => by
      show fD (D.base (some i)) =
        fE i ((E i).base none) + (fD (D.base (some i)) + fE i ((E i).base none))
      linear_combination -fE i ((E i).base none) * htwo)
  have hstar : ∀ w, f (nearRegion D E w) + f (farRegion D E w) = zz w := by
    rintro (x | ⟨i, y⟩)
    · show f (glue D E (Sum.inl (D.region x))) +
        f (glue D E (Sum.inl (D.region (D.toArcDiagram.pair x)))) = _
      rw [hf, hf]
      exact hfD1 x
    · show f (glue D E (Sum.inr ⟨i, (E i).region y⟩)) +
        f (glue D E (Sum.inr ⟨i, (E i).region ((E i).toArcDiagram.pair y)⟩)) = _
      rw [hf, hf]
      show fE i ((E i).region y) + (fD (D.base (some i)) + fE i ((E i).base none)) +
        (fE i ((E i).region ((E i).toArcDiagram.pair y)) +
          (fD (D.base (some i)) + fE i ((E i).base none))) = _
      linear_combination hfE1 i y + (fD (D.base (some i)) + fE i ((E i).base none)) * htwo
  refine ⟨f, Prod.ext (funext fun x => ?_) (funext fun l => ?_)⟩
  · show f (substRegion D E x) +
      f (substRegion D E ((D.toArcDiagram.subst fun i => (E i).toArcDiagram).pair x)) = z x
    rw [substRegion_pair, ← hzi x]
    exact hstar (substIncl x)
  · show sideSum f (substSides D E l) = m l
    obtain ⟨l', rfl⟩ := (substLoopEquiv D E).symm.surjective l
    rw [substSides, Equiv.apply_symm_apply]
    rcases l' with (l₀ | ⟨i, l₀⟩) | ⟨c, hc⟩
    · show sideSum f ((D.sides l₀).map fun a => glue D E (Sum.inl a)) = _
      rw [sideSum_map, ← hfD2 l₀]
      exact congrArg (fun g => sideSum g (D.sides l₀)) (funext fun a => hf (Sum.inl a))
    · show sideSum f (((E i).sides l₀).map fun b => glue D E (Sum.inr ⟨i, b⟩)) = _
      rw [sideSum_map, ← hfE2 i l₀,
        ← sideSum_add_const (fE i) (fD (D.base (some i)) + fE i ((E i).base none))]
      exact congrArg (fun g => sideSum g ((E i).sides l₀)) (funext fun b => hf (Sum.inr ⟨i, b⟩))
    · obtain ⟨w, rfl⟩ := Quotient.exists_rep c
      show sideSum f (arcSides D E w) = _
      rw [arcSides, sideSum_mk, hstar, hzc w fun x hx => hc x (Quotient.sound hx)]
      exact dif_pos hc

/-- The count of the regions of the result. -/
theorem substRegion_card :
    (D.toArcDiagram.subst fun i => (E i).toArcDiagram).numFaces +
        (D.toArcDiagram.subst fun i => (E i).toArcDiagram).loops + 1 =
      (D.toArcDiagram.subst fun i => (E i).toArcDiagram).numPieces + gluedCard D E :=
  ArcDiagram.card_regions_of_exists_regionCoboundary_eq
    (IsDrawable.subst D.planar fun i => (E i).planar) (glue D E (Sum.inl (D.base none)))
    (substRegion_face D E) (substRegion_connected D E)
    fun _ hz m => exists_regionCoboundary_subst D E hz m

/-- A record of the result of placing the diagrams of the `E i` into the holes of the diagram of
`D`, its holes labelled by the pairs of a hole of `D` and a hole of the diagram placed there. -/
noncomputable def substCode : PlanarArcCode (Σ i, κ i) (fun x => ls x.1 x.2) k :=
  PlanarArcCode.mk (D.toArcDiagram.subst fun i => (E i).toArcDiagram) (gluedCard D E)
    (substRegion D E) (substBase D E) (substSides D E)
    ⟨IsDrawable.subst D.planar fun i => (E i).planar, substRegion_face D E, substRegion_base D E,
      substRegion_connected D E, substRegion_card D E⟩

end Glue

/-! ### Renaming the holes -/

section Reindex

variable {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- The same record of a planar arc diagram with its holes renamed along a bijection. -/
def reindex (e : ι ≃ ι') (P : PlanarArcCode ι ks k) :
    PlanarArcCode ι' (fun j => ks (e.symm j)) k :=
  PlanarArcCode.mk (P.toArcDiagram.reindex e) P.regions (fun x => P.region (reindexEndSymm e x))
    (fun c => P.base (c.map e.symm)) P.sides
    ⟨(isDrawable_reindex e P.toArcDiagram).2 P.planar,
      fun x => by
        show P.region (reindexEndSymm e (rotPerm ι' (fun j => ks (e.symm j)) k
          (reindexEnd e (P.toArcDiagram.pair (reindexEndSymm e x))))) =
            P.region (reindexEndSymm e x)
        rw [reindexEndSymm_rotPerm, reindexEndSymm_reindexEnd, P.region_face],
      ⟨fun q hq => P.region_base.1 q hq, fun j p hp => P.region_base.2 (e.symm j) p hp⟩,
      fun f h1 h2 => P.connected f (fun y => by
        have h := h1 (reindexEnd e y)
        change f (P.region (reindexEndSymm e (reindexEnd e (P.toArcDiagram.pair
          (reindexEndSymm e (reindexEnd e y)))))) =
            f (P.region (reindexEndSymm e (reindexEnd e y))) at h
        rwa [reindexEndSymm_reindexEnd, reindexEndSymm_reindexEnd] at h) h2,
      by
        obtain ⟨h1, h2⟩ := numFaces_congr (D := P.toArcDiagram) (D' := P.toArcDiagram.reindex e)
          ⟨reindexEnd e, reindexEndSymm e, reindexEndSymm_reindexEnd e,
            reindexEnd_reindexEndSymm e⟩
          (by
            rintro (q | ⟨i, p⟩)
            · rfl
            · exact congrArg Sum.inr (congrArg (Sigma.mk (e i)) (cast_finRotate _ p)))
          (fun x => by
            change reindexEnd e (P.toArcDiagram.pair x) =
              reindexEnd e (P.toArcDiagram.pair (reindexEndSymm e (reindexEnd e x)))
            rw [reindexEndSymm_reindexEnd])
        rw [h1, h2]
        exact P.card_regions⟩

end Reindex

/-! ### The result of placing diagrams into holes -/

section Exists

variable {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- The two sides of a closed arc of the record `substCode D E`, with its holes renamed along
`τ`, by the kind of the closed arc: a closed arc of `D`, a closed arc of a record `E i`, or a
closed curve through the seams. -/
theorem sides_substCode (D : PlanarArcCode ι ks k)
    (E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)) (τ : (Σ i, κ i) ≃ ι')
    (l' : (Fin D.toArcDiagram.loops ⊕ (Σ i, Fin (E i).toArcDiagram.loops)) ⊕
      SubstLoop D.toArcDiagram (fun i => (E i).toArcDiagram)) :
    ((substCode D E).reindex τ).sides ((substLoopEquiv D E).symm l') =
      Sum.elim (Sum.elim (fun l => (D.sides l).map fun a => glue D E (Sum.inl a))
        fun y => ((E y.1).sides y.2).map fun b => glue D E (Sum.inr ⟨y.1, b⟩)) (curveSides D E)
        l' := by
  show substSides D E _ = _
  rw [substSides, Equiv.apply_symm_apply]

/-- The regions of the record `substCode D E`, with its holes renamed along `τ`, are the regions
of `D` and of the records `E i` glued along `glue D E`. -/
theorem isGluing_substCode (D : PlanarArcCode ι ks k)
    (E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)) (τ : (Σ i, κ i) ≃ ι') :
    IsGluing D E τ ((substCode D E).reindex τ) (glue D E) := by
  refine ⟨glue_surjective D E, glue_seam D E, glue_base D E,
    fun f hseam hbase a b h => apply_eq_of_glue_eq D E f hseam hbase h, fun q => rfl,
    fun c p => rfl, rfl, fun c => rfl, fun e => ?_⟩
  have hside := sides_substCode D E τ
  constructor
  · rintro ⟨l, rfl⟩
    obtain ⟨l', rfl⟩ := (substLoopEquiv D E).symm.surjective l
    rw [hside]
    rcases l' with (l₀ | ⟨i, l₀⟩) | ⟨c, hc⟩
    · exact Or.inl ⟨l₀, rfl⟩
    · exact Or.inr (Or.inl ⟨i, l₀, rfl⟩)
    · obtain ⟨w, rfl⟩ := Quotient.exists_rep c
      obtain ⟨i, p, hr⟩ := exists_curveSetoid_hole D.toArcDiagram (fun i => (E i).toArcDiagram)
        (hc w rfl)
      refine Or.inr (Or.inr ⟨i, p, fun x hx => hc x (Quotient.sound
        ((curveSetoid _ _).iseqv.trans ((curveSetoid _ _).iseqv.symm hx) hr)), ?_⟩)
      exact apply_eq_of_curveSetoid _ _ (arcSides D E) (arcSides_substArc D E)
        (arcSides_substSeam D E) hr
  · rintro (⟨l₀, rfl⟩ | ⟨i, l₀, rfl⟩ | ⟨i, p, hO, rfl⟩)
    · exact ⟨(substLoopEquiv D E).symm (Sum.inl (Sum.inl l₀)), hside _⟩
    · exact ⟨(substLoopEquiv D E).symm (Sum.inl (Sum.inr ⟨i, l₀⟩)), hside _⟩
    · exact ⟨(substLoopEquiv D E).symm (Sum.inr ⟨⟦Sum.inl (Sum.inr ⟨i, p⟩)⟧,
        fun x hx => hO x ((curveSetoid _ _).iseqv.symm (Quotient.exact hx))⟩), hside _⟩

/-- Records of a planar arc diagram and of planar arc diagrams for its holes have a record of a
result of placing the diagrams into the holes. -/
theorem exists_isSubst (D : PlanarArcCode ι ks k)
    (E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)) (τ : (Σ i, κ i) ≃ ι') :
    ∃ F : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k, D.IsSubst E τ F :=
  ⟨(substCode D E).reindex τ, rfl, glue D E, isGluing_substCode D E τ⟩

end Exists

end PlanarArcCode

namespace PlanarArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- **Placing planar arc diagrams into the holes of a planar arc diagram always has a result.** -/
theorem exists_isSubst (D : PlanarArcDiagram ι ks k)
    (E : ∀ i, PlanarArcDiagram (κ i) (ls i) (ks i)) (τ : (Σ i, κ i) ≃ ι') :
    ∃ F : PlanarArcDiagram ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k, D.IsSubst E τ F := by
  obtain ⟨d, rfl⟩ := D.exists_mk
  choose e he using fun i => (E i).exists_mk
  obtain ⟨f, hf⟩ := d.exists_isSubst e τ
  exact ⟨mk f, d, e, f, rfl, he, rfl, hf⟩

end PlanarArcDiagram

end BarNatan
