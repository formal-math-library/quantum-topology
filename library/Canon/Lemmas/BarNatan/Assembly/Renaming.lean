/-
Relabellings of records, seen on the curves.
-/
import Canon.Lemmas.BarNatan.Assembly.Record
import Canon.Lemmas.BarNatan.RelabelOfMap

/-!
# Relabellings on the curves

A relabelling of a record of an oriented tangle diagram is a bijection of its curves that carries
the darts to the darts and keeps the regions on the sides.  Records put together from relabelled
records are relabelled.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.Renaming`: a relabelling, seen on the curves.
* `BarNatan.OrientedTangleDiagram.IsRelabelling.exists_renaming`,
  `BarNatan.OrientedTangleDiagram.Renaming.exists_isRelabelling`: it is the same as a relabelling.
* `BarNatan.OrientedPlanarArcCode.Assembly.exists_renaming`: records put together from relabelled
  records.
-/

namespace BarNatan

open ArcDiagram

namespace OrientedTangleDiagram

open TangleDiagram (relabel)

variable {s : List Bool}

/-- The record `Y` is the record `X` relabelled, seen on the curves. -/
structure Renaming (X Y : OrientedTangleDiagram s) where
  /-- The crossings. -/
  cross : Fin X.numCrossings ≃ Fin Y.numCrossings
  /-- The rotations of the darts at the crossings. -/
  turn : Fin X.numCrossings → Fin 4
  /-- The curves. -/
  strand : X.Strand → Y.Strand
  /-- The regions. -/
  region : Fin X.regions → Fin Y.regions
  bijective : Function.Bijective strand
  oddOver_cross : ∀ c, Y.oddOver (cross c) = (X.oddOver c != decide (turn c = 1 ∨ turn c = 3))
  start_relabel : ∀ x, Y.start (relabel cross turn x) = X.start x
  strand_thru : ∀ x, strand (Curves.thru x) = Curves.thru (relabel cross turn x)
  base_none : Y.base none = region (X.base none)
  rightLeft_strand : ∀ c, Y.rightLeft (strand c) = (X.rightLeft c).map region region

variable {X Y : OrientedTangleDiagram s}

theorem relabel_injective (e : Fin X.numCrossings ≃ Fin Y.numCrossings)
    (r : Fin X.numCrossings → Fin 4) :
    Function.Injective (relabel (k := s.length) e r) := by
  have h : relabel (k := s.length) e r = TangleDiagram.relabelEquiv (k := s.length) e r := by
    funext x
    rcases x with q | ⟨c, p⟩ <;> rfl
  rw [h]
  exact (TangleDiagram.relabelEquiv e r).injective

theorem relabel_surjective (e : Fin X.numCrossings ≃ Fin Y.numCrossings)
    (r : Fin X.numCrossings → Fin 4) :
    Function.Surjective (relabel (k := s.length) e r) := by
  have h : relabel (k := s.length) e r = TangleDiagram.relabelEquiv (k := s.length) e r := by
    funext x
    rcases x with q | ⟨c, p⟩ <;> rfl
  rw [h]
  exact (TangleDiagram.relabelEquiv e r).surjective

namespace Renaming

variable (R : X.Renaming Y)

theorem region_relabel (x) : Y.region (relabel R.cross R.turn x) = R.region (X.region x) := by
  rw [Y.region_eq_rightLeft, X.region_eq_rightLeft, R.start_relabel, ← R.strand_thru,
    R.rightLeft_strand]
  split <;> rfl

theorem rim_eq (o : Option (Fin s.length)) : Y.rim o = R.region (X.rim o) := by
  cases o with
  | none => exact R.base_none
  | some p => exact R.region_relabel (Sum.inl ((finRotate s.length).symm p))

/-- A relabelling seen on the curves is a relabelling. -/
theorem exists_isRelabelling : ∃ π : Fin X.arcs.loops ≃ Fin Y.arcs.loops,
    X.IsRelabelling Y R.cross R.turn π ∧
      ∀ l, R.strand (Curves.closed l) = Curves.closed (π l) := by
  obtain ⟨π, hπ⟩ := Curves.exists_equiv R.bijective R.strand_thru (relabel_surjective _ _)
  have h : ∀ l, Y.sides (π l) = (X.sides l).map R.region ∧ Y.left (π l) = R.region (X.left l) := by
    intro l
    obtain ⟨h1, h2⟩ := (X.rightLeft_closed_eq_iff l _ _).1 rfl
    have h3 := (Y.rightLeft_closed_eq_iff (π l) _ _).1
      ((congrArg Y.rightLeft (hπ l).symm).trans (R.rightLeft_strand _))
    exact ⟨h3.1.trans ((Sym2.map_mk _ _ _).symm.trans (congrArg _ h1.symm)),
      h3.2.trans (congrArg R.region h2.symm)⟩
  exact ⟨π, isRelabelling_of_map (fun x => (Curves.map_pair R.strand_thru Y.arcs.pair_pair
      (relabel_injective _ _) X.arcs.pair_ne x).symm) R.oddOver_cross R.start_relabel R.region
    R.region_relabel R.base_none (fun l => (h l).1) fun l => (h l).2, hπ⟩

theorem relabel_refl (x : ArcEnd (Fin X.numCrossings) (fun _ => 4) s.length) :
    relabel (Equiv.refl _) (fun _ => 0) x = x := by
  rcases x with q | ⟨c, p⟩
  · rfl
  · exact congrArg (fun p : Fin 4 => (Sum.inr ⟨c, p⟩ :
      ArcEnd (Fin X.numCrossings) (fun _ => 4) s.length)) (add_zero p)

/-- The relabelling that changes nothing. -/
def refl (X : OrientedTangleDiagram s) : X.Renaming X where
  cross := Equiv.refl _
  turn _ := 0
  strand := id
  region := id
  bijective := Function.bijective_id
  oddOver_cross _ := (Bool.bne_false _).symm
  start_relabel x := congrArg X.start (relabel_refl x)
  strand_thru x := congrArg Curves.thru (relabel_refl x).symm
  base_none := rfl
  rightLeft_strand _ := rfl

/-- Two relabellings in succession. -/
def trans {Z : OrientedTangleDiagram s} (R : X.Renaming Y) (S : Y.Renaming Z) : X.Renaming Z :=
  have h : ∀ x, relabel (k := s.length) (R.cross.trans S.cross)
      (fun c => R.turn c + S.turn (R.cross c)) x =
        relabel S.cross S.turn (relabel R.cross R.turn x) := fun x => by
    rcases x with q | ⟨c, p⟩
    · rfl
    · exact congrArg (fun p : Fin 4 => (Sum.inr ⟨S.cross (R.cross c), p⟩ :
        ArcEnd (Fin Z.numCrossings) (fun _ => 4) s.length)) (add_assoc p _ _).symm
  { cross := R.cross.trans S.cross
    turn c := R.turn c + S.turn (R.cross c)
    strand := S.strand ∘ R.strand
    region := S.region ∘ R.region
    bijective := S.bijective.comp R.bijective
    oddOver_cross c := by
      rw [Equiv.trans_apply, S.oddOver_cross, R.oddOver_cross]
      generalize X.oddOver c = b
      generalize R.turn c = i
      generalize S.turn (R.cross c) = j
      revert b i j
      decide
    start_relabel x := by rw [h, S.start_relabel, R.start_relabel]
    strand_thru x := by rw [h, Function.comp_apply, R.strand_thru, S.strand_thru]
    base_none := by rw [S.base_none, R.base_none]; rfl
    rightLeft_strand c := by
      rw [Function.comp_apply, S.rightLeft_strand, R.rightLeft_strand]
      rfl }

end Renaming

/-- A relabelling is a relabelling seen on the curves. -/
theorem IsRelabelling.exists_renaming {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
    {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}
    (h : X.IsRelabelling Y e r π) : ∃ R : X.Renaming Y, R.cross = e ∧ R.turn = r ∧
      ∀ l, R.strand (Curves.closed l) = Curves.closed (π l) := by
  obtain ⟨hp, ho, hs, g, hr, hb, hsd, hl⟩ := h
  let f : X.Strand → Y.Strand := Curves.lift (fun x => Curves.thru (relabel e r x))
    (fun l => Curves.closed (π l)) fun x =>
      (congrArg Curves.thru (hp x).symm).trans (Curves.thru_apply _)
  refine ⟨⟨e, r, f, g, ⟨fun c c' hc => ?_, fun c => ?_⟩, ho, hs, fun _ => rfl, hb, fun c => ?_⟩,
    rfl, rfl, fun _ => rfl⟩
  · rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l, rfl⟩ <;> rcases c'.exists_rep with ⟨x', rfl⟩ | ⟨l', rfl⟩
    · rcases Curves.eq_or_eq_of_thru Y.arcs.pair_pair hc with h | h
      · rw [relabel_injective e r h]
      · rw [relabel_injective e r (h.trans (hp x))]
        exact (Curves.thru_apply x).symm
    · exact absurd hc.symm (Curves.closed_ne_thru _ _)
    · exact absurd hc (Curves.closed_ne_thru _ _)
    · rw [π.injective (Curves.closed_injective hc)]
  · rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l, rfl⟩
    · obtain ⟨x, rfl⟩ := relabel_surjective e r x
      exact ⟨Curves.thru x, rfl⟩
    · obtain ⟨l, rfl⟩ := π.surjective l
      exact ⟨Curves.closed l, rfl⟩
  · rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l, rfl⟩
    · show Y.rightLeft (Curves.thru (relabel e r x)) = _
      rw [Y.rightLeft_thru, X.rightLeft_thru, hs, hp, hr, hr]
      split <;> rfl
    · refine (Y.rightLeft_closed_eq_iff (π l) _ _).2 ?_
      obtain ⟨h1, h2⟩ := (X.rightLeft_closed_eq_iff l _ _).1 rfl
      exact ⟨(hsd l).trans ((congrArg _ h1).trans (Sym2.map_mk _ _ _)),
        (hl l).trans (congrArg g h2)⟩

end OrientedTangleDiagram

namespace OrientedPlanarArcCode.Assembly

open OrientedTangleDiagram TangleDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}
  {D : OrientedPlanarArcCode ι ss s} {V V' : ∀ i, OrientedTangleDiagram (ss i)}
  {U U' : OrientedTangleDiagram s} (A : D.Assembly V U) (A' : D.Assembly V' U')
  (R : ∀ i, (V i).Renaming (V' i))

/-- **Records put together from relabelled records are relabelled.** -/
theorem exists_renaming : ∃ S : U.Renaming U',
    (∀ x, S.cross (A.cross x) = A'.cross ⟨x.1, (R x.1).cross x.2⟩) ∧
    (∀ x, S.turn (A.cross x) = (R x.1).turn x.2) ∧ (∀ c, S.strand (A.outer c) = A'.outer c) ∧
    ∀ i c, S.strand (A.inner ⟨i, c⟩) = A'.inner ⟨i, (R i).strand c⟩ := by
  let b : (Σ i, (V i).Strand) → Σ i, (V' i).Strand := fun x => ⟨x.1, (R x.1).strand x.2⟩
  have hb : Function.Bijective b := (Equiv.sigmaCongrRight fun i =>
    Equiv.ofBijective _ (R i).bijective).bijective
  obtain ⟨f, hf, h1, h2⟩ := A.isGlued.exists_bijective A'.isGlued hb fun x =>
    congrArg (Sigma.mk x.1) ((R x.1).strand_thru (Sum.inl x.2))
  obtain ⟨g, g1, g2⟩ := A.isGlued_region.desc A'.outerRegion
    (fun x => A'.innerRegion ⟨x.1, (R x.1).region x.2⟩) fun x => by
      rw [A'.isGlued_region.seam]
      exact congrArg (fun a => A'.innerRegion ⟨x.1, a⟩) ((R x.1).rim_eq x.2)
  let e : Fin U.numCrossings ≃ Fin U'.numCrossings :=
    A.cross.symm.trans ((Equiv.sigmaCongrRight fun i => (R i).cross).trans A'.cross)
  let r : Fin U.numCrossings → Fin 4 := fun c => (R (A.cross.symm c).1).turn (A.cross.symm c).2
  have he : ∀ x, e (A.cross x) = A'.cross ⟨x.1, (R x.1).cross x.2⟩ := fun x =>
    congrArg (fun x : Σ i, Fin (V i).numCrossings => A'.cross ⟨x.1, (R x.1).cross x.2⟩)
      (A.cross.symm_apply_apply x)
  have hr : ∀ x, r (A.cross x) = (R x.1).turn x.2 := fun x =>
    congrArg (fun x : Σ i, Fin (V i).numCrossings => (R x.1).turn x.2) (A.cross.symm_apply_apply x)
  refine ⟨⟨e, r, f, g, hf, fun c => ?_, fun x => ?_, fun x => ?_, ?_, fun c => ?_⟩, he, hr, h1,
    fun i c => h2 ⟨i, c⟩⟩
  · obtain ⟨x, rfl⟩ := A.cross.surjective c
    rw [he, hr, A'.oddOver_cross, A.oddOver_cross]
    exact (R x.1).oddOver_cross x.2
  · rcases x with q | ⟨c, p⟩
    · exact (U'.start_outer q).trans (U.start_outer q).symm
    · obtain ⟨x, rfl⟩ := A.cross.surjective c
      show U'.start (Sum.inr ⟨e (A.cross x), p + r (A.cross x)⟩) = _
      rw [he, hr, A'.start_cross, A.start_cross]
      exact (R x.1).start_relabel (Sum.inr ⟨x.2, p⟩)
  · rcases x with q | ⟨c, p⟩
    · exact (congrArg f (A.outer_end q).symm).trans ((h1 _).trans (A'.outer_end q))
    · obtain ⟨⟨i, c⟩, rfl⟩ := A.cross.surjective c
      show f _ = (Curves.thru (Sum.inr ⟨e (A.cross ⟨i, c⟩), p + r (A.cross ⟨i, c⟩)⟩) : U'.Strand)
      rw [he, hr, ← A.inner_dart, h2]
      exact (congrArg (fun c => A'.inner ⟨i, c⟩) ((R i).strand_thru (Sum.inr ⟨c, p⟩))).trans
        (A'.inner_dart i _ _)
  · rw [A'.base_none, A.base_none, g1]
  · rcases A.isGlued.cover c with ⟨c, rfl⟩ | ⟨⟨i, c⟩, rfl⟩
    · rw [h1, A'.rightLeft_outer, A.rightLeft_outer]
      exact Prod.ext (g1 _).symm (g1 _).symm
    · rw [h2, A'.rightLeft_inner, A.rightLeft_inner, (R i).rightLeft_strand]
      exact Prod.ext (g2 ⟨i, _⟩).symm (g2 ⟨i, _⟩).symm

end OrientedPlanarArcCode.Assembly

end BarNatan
