/-
Transverse Reidemeister moves keep the self-linking number.
-/
import Canon.Diagram.TransverseMove
import Canon.Lemmas.Diagram.BigonSeifertCircles
import Canon.Lemmas.Diagram.ConjPlanar
import Canon.Lemmas.Diagram.CurlCircles
import Canon.Lemmas.Diagram.MoveWrithe
import Canon.Lemmas.Diagram.TriangleOriented
import Canon.Lemmas.Diagram.TriangleSmoothings

/-!
# The self-linking number along transverse moves

The self-linking number of a transverse link given by a closed braid is the writhe of the diagram
less the number of strands, which is the number of its Seifert circles.  The page of the transverse
Reidemeister moves (Plamenevskaya, *Transverse knots and Khovanov homology*, p. 6) obtains them
from transverse isotopies, so they have to keep this number.  They do, for every diagram, while a
first move of the form that is not allowed changes it by two.

* `Checks.TransverseSelfLinking.writhe_sub_numSeifertCircles`: a transverse move keeps the writhe
  less the number of Seifert circles.
* `Checks.TransverseSelfLinking.writhe_sub_numSeifertCircles_of_negative_curl`: a negative curl
  lowers it by two.
-/

open Diagram Diagram.PD

namespace Checks.TransverseSelfLinking

variable {X Y : Σ D : PD, D.Orientation}

/-- A curl adds one Seifert circle. -/
theorem numSeifertCircles_curl {ccw firstOver : Bool}
    (h : IsOrientedMove (.inl (ccw, firstOver)) X Y) :
    Y.1.numSeifertCircles Y.2 = X.1.numSeifertCircles X.2 + 1 := by
  obtain ⟨d, hd, -, -, f, r, hvia, hout⟩ := h
  have h1 := hvia.numSeifertCircles_eq_passThrough (List.nodup_singleton _) hout
  have h2 := numCircles_smooth_curl Y.1 hd (Y.1.seifertResolution Y.2)
  have h3 : Y.1.seifertResolution Y.2 d.1 = Y.1.isOver d :=
    ((isOver_eq_seifertResolution_iff Y.2 d).2 (by rw [← hd, Y.2.out_edge])).symm
  rw [if_pos h3] at h2
  unfold numSeifertCircles at h1 ⊢
  rw [PD.numCircles_eq, h2, h1]
  omega

/-- A bigon between two strands that run in the same direction keeps the number of Seifert
circles. -/
theorem numSeifertCircles_bigon {firstPositive : Bool}
    (h : IsOrientedMove (.inr (.inl (true, firstPositive))) X Y) :
    Y.1.numSeifertCircles Y.2 = X.1.numSeifertCircles X.2 := by
  obtain ⟨⟨a, b, hab, h1, h2, -, -, hpar, -, f, r, hvia, hout⟩, -⟩ := h
  have hpar' : Y.2.out a ≠ Y.2.out b := hpar.1 rfl
  have e1 := hvia.numSeifertCircles_eq_passThrough
    (List.nodup_cons.2 ⟨by simpa using hab, List.nodup_singleton _⟩) hout
  have key : ∀ c d : Y.1.Dart, Y.1.edge (Y.1.rot c) = d → Y.2.out c ≠ Y.2.out d →
      Y.1.isOver c ≠ Y.1.seifertResolution Y.2 c.1 := by
    intro c d hcd hne h
    have h' := (isOver_eq_seifertResolution_iff Y.2 c).1 h
    have h'' := Y.2.out_edge (Y.1.rot c)
    rw [hcd, h'] at h''
    exact hne (by simpa using h''.symm)
  have e2 := numCircles_smooth_of_bigon_pass hab h1 h2 (Y.1.seifertResolution Y.2)
    (key a b h1 hpar') (key b a h2 hpar'.symm)
  unfold numSeifertCircles at e1 ⊢
  rw [PD.numCircles_eq, e2, e1]

/-- A state that cuts off exactly one of the corners of a triangle has as many circles after the
third move as before. -/
theorem numCircles_conjEdge {D : PD} {a b c : D.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c)
    (h₃ : D.edge (D.rot c) = a) (t : D.State)
    (h : (t a.1 = D.isOver a ∧ t b.1 = !D.isOver b ∧ t c.1 = !D.isOver c) ∨
      (t a.1 = !D.isOver a ∧ t b.1 = D.isOver b ∧ t c.1 = !D.isOver c) ∨
      (t a.1 = !D.isOver a ∧ t b.1 = !D.isOver b ∧ t c.1 = D.isOver c)) :
    (D.conjEdge (D.trianglePerm a b c)).numCircles t = D.numCircles t := by
  have hp := conjPlanar_trianglePerm hab hbc hac h₁ h₂ h₃
  rcases h with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · exact numCircles_conj_trianglePerm hab hbc hac h₁ h₂ h₃
      (D.conjEdge (D.trianglePerm a b c)).edge (D.conjEdge (D.trianglePerm a b c)).edge_edge
      (D.conjEdge (D.trianglePerm a b c)).edge_ne (D.conjEdge (D.trianglePerm a b c)).planar
      (fun d => D.conjEdge_edge hp d) t ha hb hc
  · exact numCircles_conj_trianglePerm hbc hac.symm hab.symm h₂ h₃ h₁
      (D.conjEdge (D.trianglePerm a b c)).edge (D.conjEdge (D.trianglePerm a b c)).edge_edge
      (D.conjEdge (D.trianglePerm a b c)).edge_ne (D.conjEdge (D.trianglePerm a b c)).planar
      (fun d => (D.conjEdge_edge hp d).trans (by rw [D.trianglePerm_rotate hab hbc hac])) t hb hc ha
  · exact numCircles_conj_trianglePerm hac.symm hab hbc.symm h₃ h₁ h₂
      (D.conjEdge (D.trianglePerm a b c)).edge (D.conjEdge (D.trianglePerm a b c)).edge_edge
      (D.conjEdge (D.trianglePerm a b c)).edge_ne (D.conjEdge (D.trianglePerm a b c)).planar
      (fun d => (D.conjEdge_edge hp d).trans
        (by rw [D.trianglePerm_rotate hac.symm hab hbc.symm])) t hc ha hb

/-- The sign of the crossing of a dart tells whether the smoothing that respects the directions
joins the dart to the next one. -/
theorem sign_eq_one_iff {D : PD} (o : D.Orientation) (d : D.Dart) :
    D.sign o d.1 = 1 ↔ D.seifertResolution o d.1 = false := by
  unfold PD.sign seifertResolution PD.sign
  split_ifs <;> simp

/-- A third move of a transverse form keeps the number of Seifert circles. -/
theorem numSeifertCircles_triangle {tm tb mb : Bool} (hτ : tm = mb → tb = tm)
    (h : IsOrientedMove (.inr (.inr (tm, tb, mb))) X Y) :
    Y.1.numSeifertCircles Y.2 = X.1.numSeifertCircles X.2 := by
  obtain ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha, hc, htm, htb, hmb, hl, e, r, hedge, hover,
    hdir⟩ := h
  have hp := conjPlanar_trianglePerm hab hbc hac h₁ h₂ h₃
  have hvia : (X.1.conjEdge (X.1.trianglePerm a b c)).IsIsoVia Y.1 e r := by
    refine ⟨hl, fun k i => ?_, fun k i => hover k i⟩
    rw [X.1.conjEdge_edge hp]
    exact hedge k i
  have hs : ∀ k, Y.1.sign Y.2 (e k) = X.1.sign X.2 k := fun k =>
    sign_eq_of_dart_eq X.2 Y.2 k (e k) (r k) (fun i => hover k i) fun i => hdir k i
  unfold numSeifertCircles
  rw [← hvia.numCircles_eq, ← numCircles_conjEdge hab hbc hac h₁ h₂ h₃ (X.1.seifertResolution X.2)]
  · refine congrArg _ (funext fun k => ?_)
    simp only [seifertResolution, hs]
  · have ja := isOver_eq_seifertResolution_iff X.2 a
    have jb := isOver_eq_seifertResolution_iff X.2 b
    have jc := isOver_eq_seifertResolution_iff X.2 c
    have oa := X.2.out_edge (X.1.rot a)
    have ob := X.2.out_edge (X.1.rot b)
    have oc := X.2.out_edge (X.1.rot c)
    rw [h₁] at oa
    rw [h₂] at ob
    rw [h₃] at oc
    rw [oc] at ja
    rw [oa] at jb
    rw [ob] at jc
    rw [sign_eq_one_iff] at hmb
    rw [ha] at ja ⊢
    rw [hc] at jc ⊢
    cases hob : X.1.isOver b
    · rw [hob, if_neg Bool.false_ne_true, sign_eq_one_iff] at htm htb
      rw [hob] at jb
      generalize X.1.seifertResolution X.2 a.1 = ta at *
      generalize X.1.seifertResolution X.2 b.1 = tb' at *
      generalize X.1.seifertResolution X.2 c.1 = tc at *
      generalize X.2.out (X.1.rot a) = A at *
      generalize X.2.out (X.1.rot b) = B at *
      generalize X.2.out (X.1.rot c) = C at *
      clear * - hτ htm htb hmb ja jb jc
      revert tm tb mb ta tb' tc A B C
      decide
    · rw [hob, if_pos rfl, sign_eq_one_iff] at htm htb
      rw [hob] at jb
      generalize X.1.seifertResolution X.2 a.1 = ta at *
      generalize X.1.seifertResolution X.2 b.1 = tb' at *
      generalize X.1.seifertResolution X.2 c.1 = tc at *
      generalize X.2.out (X.1.rot a) = A at *
      generalize X.2.out (X.1.rot b) = B at *
      generalize X.2.out (X.1.rot c) = C at *
      clear * - hτ htm htb hmb ja jb jc
      revert tm tb mb ta tb' tc A B C
      decide

/-- **The self-linking number.**  A transverse Reidemeister move keeps the writhe less the number
of Seifert circles. -/
theorem writhe_sub_numSeifertCircles (h : IsTransverseReidemeisterMove X Y) :
    X.1.writhe X.2 - X.1.numSeifertCircles X.2 = Y.1.writhe Y.2 - Y.1.numSeifertCircles Y.2 := by
  have key : ∀ τ, IsTransverseForm τ → ∀ X Y : Σ D : PD, D.Orientation, IsOrientedMove τ X Y →
      X.1.writhe X.2 - X.1.numSeifertCircles X.2 =
        Y.1.writhe Y.2 - Y.1.numSeifertCircles Y.2 := by
    rintro (⟨ccw, firstOver⟩ | ⟨⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩⟩) hτ X Y h
    · have h1 := IsOrientedMove.writhe_curl h
      rw [if_pos (by cases ccw <;> cases firstOver <;> simp_all [IsTransverseForm])] at h1
      rw [h1, numSeifertCircles_curl h]
      push_cast
      ring
    · obtain rfl : parallel = true := hτ
      rw [IsOrientedMove.writhe_bigon h, numSeifertCircles_bigon h]
    · rw [writhe_eq_of_isOrientedMove_triangle h, numSeifertCircles_triangle hτ h]
  obtain ⟨τ, hτ, ⟨h, -⟩ | ⟨h, -⟩⟩ := h
  · exact key τ hτ X Y h
  · exact (key τ hτ Y X h).symm

/-- The first move that is not allowed, a negative curl, lowers the writhe less the number of
Seifert circles by two. -/
theorem writhe_sub_numSeifertCircles_of_negative_curl {ccw : Bool}
    (h : IsOrientedMove (.inl (ccw, ccw)) X Y) :
    Y.1.writhe Y.2 - Y.1.numSeifertCircles Y.2 =
      X.1.writhe X.2 - X.1.numSeifertCircles X.2 - 2 := by
  have h1 := IsOrientedMove.writhe_curl h
  rw [if_neg (by simp)] at h1
  rw [h1, numSeifertCircles_curl h]
  push_cast
  ring

end Checks.TransverseSelfLinking
