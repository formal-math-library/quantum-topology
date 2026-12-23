/-
Tests for colours that agree outside a step.
-/
import Canon.BarNatan.Movie.Sanity
import Canon.Export.LinkHom.PointColouring
import Canon.Lemmas.Export.LinkHom.ClosedCurl
import Canon.Lemmas.Export.LinkHom.ClosedTriangle

namespace Export.PointColouringSanity

open BarNatan ClarkMorrisonWalker Sum

/-- Across a renumbering that keeps every name, colourings agree only if they are equal. -/
theorem coloursAgreeOutside_sameNames (b : Bool)
    (k k' : CodePoint (ClosedCurl.diagram b).toCode → Bool) :
    ColoursAgreeOutside (.relabel (Equiv.refl _) (fun _ => 0) (Equiv.refl _)
      (ClosedCurl.sameNames (ClosedCurl.diagram b))) k k' ↔ k = k' := by
  constructor
  · intro h
    funext u
    refine (h (inl u) _ ⟨u, rfl, rfl⟩).trans (congrArg k' ?_)
    rcases u with d | l
    · exact congrArg inl
        (congrArg OrientedTangleDiagram.dartOf (TangleDiagram.relabel_refl_zero _))
    · rfl
  · rintro rfl p q ⟨u, rfl, rfl⟩
    refine congrArg k ?_
    rcases u with d | l
    · exact congrArg inl (congrArg OrientedTangleDiagram.dartOf
        (TangleDiagram.relabel_refl_zero (n := (ClosedCurl.diagram b).numCrossings)
          (inr ⟨d.1, d.2⟩))).symm
    · rfl

/-- Across a half turn of the numbering at the crossing a dart keeps its colour under its new
number, two further on. -/
theorem coloursAgreeOutside_rotated : ∀ (b : Bool)
    (k : CodePoint (ClosedCurl.diagram b).toCode → Bool)
    (k' : CodePoint (ClosedCurl.rotated b).toCode → Bool),
    ColoursAgreeOutside (.relabel (X := ClosedCurl.diagram b) (Y := ClosedCurl.rotated b)
      (Equiv.refl (Fin 1)) (fun _ => 2) (Equiv.refl (Fin 0))
      (ClosedCurl.rotation b)) k k' ↔
      ∀ i : ZMod 4, k (inl ((0 : Fin 1), i)) = k' (inl ((0 : Fin 1), i + 2)) := by
  intro b k k'
  constructor
  · intro h i
    exact h _ _ ⟨inl ((0 : Fin 1), i), rfl, rfl⟩
  · rintro h p q ⟨d | l, rfl, rfl⟩
    · obtain ⟨c, i⟩ := d
      obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact h i
    · exact l.elim0

/-- Colourings that are one constant on both diagrams agree at every step. -/
theorem coloursAgreeOutside_constant : ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y)
    (v : Bool),
    ColoursAgreeOutside σ (fun _ => v) fun _ => v := by
  intro X Y σ v
  cases σ <;> intro p q _ <;> cases p <;> cases q <;> rfl

open ClosedTriangle in
/-- At a slide of the closed triangle the all-false and the all-true colours do not agree: the
strands through the ends of the triangle keep their colours. -/
theorem not_coloursAgreeOutside_closedTriangle : ∀ (h : Equiv.Perm (Fin 3)) {m : ℕ}
    (J : code.PieceRegion (withActive (OrientedTangleDiagram.triangle h true true true) others) →
      Fin m)
    (ν : Fin (Fintype.card (code.SeamLoop
        (withActive (OrientedTangleDiagram.triangle h true true true) others))) ≃
      code.SeamLoop (withActive (OrientedTangleDiagram.triangle h true true true) others))
    (hJ : code.IsRegionGluing
      (withActive (OrientedTangleDiagram.triangle h true true true) others) J) {m' : ℕ}
    (J' : code.PieceRegion (withActive (OrientedTangleDiagram.triangle' h true true true) others) →
      Fin m')
    (ν' : Fin (Fintype.card (code.SeamLoop
        (withActive (OrientedTangleDiagram.triangle' h true true true) others))) ≃
      code.SeamLoop (withActive (OrientedTangleDiagram.triangle' h true true true) others))
    (hJ' : code.IsRegionGluing
      (withActive (OrientedTangleDiagram.triangle' h true true true) others) J'),
    ¬ ColoursAgreeOutside (.act code (.r3 h true true true) others J ν hJ J' ν' hJ')
      (fun _ => false) fun _ => true := by
  intro h m J ν hJ m' J' ν' hJ' H
  let z : ArcEnd (Fin (0 + 1)) (fun j => (holes j).length) 0 := inr ⟨0, (0 : Fin 6)⟩
  have hz : ∀ (L : OrientedTangleDiagram ends) (c : Fin L.numCrossings) (p : Fin 4),
      L.arcs.pair (inl (0 : Fin 6)) = inr ⟨c, p⟩ →
      code.toPlanarArcCode.toArcDiagram.OnStrand (pieces L others) false (inl z)
        (ArcDiagram.dartPoint (pieces L others) (finSigmaFinEquiv ⟨0, c⟩, p)) := by
    intro L c p e
    unfold ArcDiagram.OnStrand
    rw [curveSetoid_iff_eqvGen]
    refine .trans _ (inr ⟨0, inl (0 : Fin 6)⟩) _ (.rel _ _ (.inr rfl)) (.rel _ _ (.inl ?_))
    refine (congrArg (fun s : Σ j, Fin (pieces L others j).numCrossings =>
      (inr ⟨s.1, inr ⟨s.2, p⟩⟩ : ArcDiagram.SubstEnd (Fin (0 + 1)) (fun j => (holes j).length) 0
        (fun j => Fin (pieces L others j).numCrossings) fun _ _ => 4))
        (Equiv.symm_apply_apply finSigmaFinEquiv
          (⟨0, c⟩ : Σ j, Fin (pieces L others j).numCrossings))).trans ?_
    exact (congrArg (fun y : ArcEnd (Fin L.numCrossings) (fun _ => 4) ends.length =>
      (inr ⟨0, y⟩ : ArcDiagram.SubstEnd (Fin (0 + 1)) (fun j => (holes j).length) 0
        (fun j => Fin (pieces L others j).numCrossings) fun _ _ => 4)) e).symm
  refine Bool.false_ne_true (H (inl (inl (_, _))) (inr (inl (_, _)))
    (.inl ⟨_, _, z, rfl, rfl, hz _ _ _ rfl, hz _ _ _ rfl⟩))

open BarNatan.MovieSanity

/-- The birth of a circle in the empty diagram asks nothing: the circle born has no counterpart
and so any colour. -/
theorem coloursAgreeOutside_birth (b : Bool) (k : CodePoint islandEmpty.frame.toCode → Bool)
    (k' : CodePoint (islandCircle b).frame.toCode → Bool) :
    ColoursAgreeOutside (birthStep b) k k' := by
  have h := (counts_frame islandEmpty).trans (count_examples true b).1
  have : IsEmpty (CodePoint islandEmpty.frame.toCode) :=
    ⟨fun u => u.elim (fun d => (Fin.cast (congrArg Prod.fst h) d.1).elim0)
      fun l => (Fin.cast (congrArg Prod.snd h) l).elim0⟩
  rintro p q (⟨u, _, _, rfl, -⟩ | ⟨x, rfl, -⟩ | ⟨x, y, hxy, -⟩)
  exacts [isEmptyElim u, isEmptyElim (outsidePoint island noPieces _ _ _ x), hxy.elim]

/-- The closed curl has one crossing. -/
theorem loopKink_points (b a : Bool) :
    (loopKink b a).frame.numCrossings = 1 ∧ (loopKink b a).frame.arcs.loops = 0 ∧
      (loopStrand a).frame.numCrossings = 0 ∧ (loopStrand a).frame.arcs.loops = 1 :=
  have h := Prod.mk.inj ((counts_frame (loopKink b a)).trans (count_examples a b).2.2.2.2.2.2.1)
  have h' := Prod.mk.inj ((counts_frame (loopStrand a)).trans (count_examples a b).2.2.2.2.2.2.2)
  ⟨h.1, h.2, h'.1, h'.2⟩

/-- Where a curl is taken out, the two darts on the strand through the boundary of the disk keep
the colour of the circle that is left, and the two darts of the small lobe are not compared. -/
theorem coloursAgreeOutside_uncurl : ∀ (b a : Bool)
    (k : CodePoint (loopKink b a).frame.toCode → Bool)
    (k' : CodePoint (loopStrand a).frame.toCode → Bool),
    ColoursAgreeOutside (uncurlStep b a) k k' ↔
      k (inl (Fin.cast (loopKink_points b a).1.symm 0, (0 : ZMod 4))) =
          k' (inr (Fin.cast (loopKink_points b a).2.2.2.symm 0)) ∧
        k (inl (Fin.cast (loopKink_points b a).1.symm 0, (3 : ZMod 4))) =
          k' (inr (Fin.cast (loopKink_points b a).2.2.2.symm 0)) := by
  have strands : ∀ (b a : Bool) (p : Fin 4) (q : Fin 2),
      (loop a).toPlanarArcCode.toArcDiagram.OnStrand
        (pieces (OrientedTangleDiagram.kink b a) noPieces) false (inl (inr ⟨0, q⟩))
        (ArcDiagram.dartPoint (pieces (OrientedTangleDiagram.kink b a) noPieces) ((0 : Fin 1), p)) ↔
      (p = 0 ∨ p = 3) := by
    intro b a
    cases a <;> cases b <;> decide +kernel
  intro b a k k'
  have hv : IsAtMarkedPoint (loop a) noPieces (loopStrand a).region (loopStrand a).seam
      (loopStrand a).isRegionGluing (inr (Fin.cast (loopKink_points b a).2.2.2.symm 0))
      (inr ⟨0, (0 : Fin 2)⟩) := by
    cases a <;> exact ⟨_, rfl, rfl⟩
  constructor
  · intro H
    constructor <;>
      exact H (inl (inl _)) (inr (inr _)) (.inl ⟨inl (_, _), _, inr ⟨0, (0 : Fin 2)⟩, rfl, rfl,
        (strands b a _ 0).2 (by decide), hv⟩)
  · rintro ⟨h₀, h₃⟩ p q (⟨u, v, z, rfl, rfl, hu, -⟩ | ⟨x, rfl, -⟩ | ⟨x, y, hxy, -⟩)
    · rcases v with e | l
      · exact (Fin.cast (loopKink_points b a).2.2.1 e.1).elim0
      obtain rfl : l = Fin.cast (loopKink_points b a).2.2.2.symm 0 :=
        Fin.cast_injective (loopKink_points b a).2.2.2 (Subsingleton.elim _ _)
      rcases u with ⟨c, i⟩ | n
      · obtain rfl : c = Fin.cast (loopKink_points b a).1.symm 0 :=
          Fin.cast_injective (loopKink_points b a).1 (Subsingleton.elim _ _)
        rcases z with z | ⟨j, z⟩
        · exact z.elim0
        obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        rcases (strands b a i z).1 hu with rfl | rfl
        exacts [h₀, h₃]
      · exact (Fin.cast (loopKink_points b a).2.1 n).elim0
    · rcases x with ⟨j, -⟩ | l | ⟨j, -⟩
      exacts [j.elim0, l.elim0, j.elim0]
    · exact hxy.elim

/-- A colour that differs on the two strands at the crossing is thereby determined inside the disk
of that move: the small lobe gets the other colour. -/
theorem uncurl_determined (b a : Bool) (k : CodePoint (loopKink b a).frame.toCode → Bool)
    (hopp : ∀ d, k (inl ((loopKink b a).frame.toCode.1.opp d)) ≠ k (inl d))
    (k' : CodePoint (loopStrand a).frame.toCode → Bool)
    (h : ColoursAgreeOutside (uncurlStep b a) k k') :
    k (inl (Fin.cast (loopKink_points b a).1.symm 0, (2 : ZMod 4))) =
        !k' (inr (Fin.cast (loopKink_points b a).2.2.2.symm 0)) ∧
      k (inl (Fin.cast (loopKink_points b a).1.symm 0, (1 : ZMod 4))) =
        !k' (inr (Fin.cast (loopKink_points b a).2.2.2.symm 0)) := by
  obtain ⟨h₀, h₃⟩ := (coloursAgreeOutside_uncurl b a k k').1 h
  have e₀ := hopp (Fin.cast (loopKink_points b a).1.symm 0, (0 : ZMod 4))
  have e₃ := hopp (Fin.cast (loopKink_points b a).1.symm 0, (3 : ZMod 4))
  exact ⟨Bool.eq_not.2 (h₀ ▸ e₀), Bool.eq_not.2 (h₃ ▸ e₃)⟩

end Export.PointColouringSanity
