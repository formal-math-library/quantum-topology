/-
Reidemeister moves inside composite diagrams, and the oriented tangle drawn by a composite diagram.
-/
import Canon.BarNatan.OrientedTangle
import Canon.Lemmas.BarNatan.TangleComposite

/-!
# Moves inside composite diagrams

A Reidemeister move performed in one hole of an oriented planar arc diagram is a move between the
diagrams obtained by placing the pieces into the holes, whichever records of these are taken;
hence the oriented tangle drawn by the result depends only on the oriented tangles drawn by the
pieces.

## Main results

* `BarNatan.OrientedTangleDiagram.RMove.act_of_isActOriented`: a move in one hole is a move
  between any two results of placing the pieces into the holes.
* `BarNatan.OrientedTangle.mk_eq_of_isActOriented`: the oriented tangle drawn by the result
  depends only on the oriented tangles drawn by the pieces.
-/

namespace BarNatan

open ArcDiagram

namespace OrientedTangleDiagram

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}

/-- **A move in one hole is a move of the whole diagram**, for any two results of placing the
pieces into the holes of an oriented planar arc diagram, in the sense of
`BarNatan.OrientedPlanarArcCode.IsActOriented`. -/
theorem RMove.act_of_isActOriented (D : OrientedPlanarArcCode (Fin d) ss s)
    (T T' : ∀ i, OrientedTangleDiagram (ss i)) (i : Fin d) (U U' : OrientedTangleDiagram s)
    (hU : D.IsActOriented T U) (hU' : D.IsActOriented T' U') (h : RMove (T i) (T' i))
    (hne : ∀ j, j ≠ i → T j = T' j) : RMove U U' := by
  obtain ⟨m, J, hJ⟩ := D.exists_isRegionGluing T
  obtain ⟨m', J', hJ'⟩ := D.exists_isRegionGluing T'
  have h1 := RMove.act D T T' i J (Fintype.equivFin (D.SeamLoop T)).symm hJ J'
    (Fintype.equivFin (D.SeamLoop T')).symm hJ' h hne
  exact ((h1.symm.relabel (Iso.symm (hU.iso_composite hJ _))).symm).relabel
    (Iso.symm (hU'.iso_composite hJ' _))

end OrientedTangleDiagram

namespace OrientedTangle

open OrientedPlanarArcCode

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}

/-- Replacing the oriented tangle diagram in one hole by another diagram of the same oriented
tangle does not change the oriented tangle drawn by the result. -/
theorem mk_eq_of_isActOriented_update (D : OrientedPlanarArcCode (Fin d) ss s)
    (G : ∀ j, OrientedTangleDiagram (ss j)) (i : Fin d) {V V' : OrientedTangleDiagram (ss i)}
    (h : Relation.EqvGen (fun T T' : OrientedTangleDiagram (ss i) =>
      T.Iso T' ∨ OrientedTangleDiagram.RMove T T') V V')
    {U U' : OrientedTangleDiagram s} (hU : D.IsActOriented (Function.update G i V) U)
    (hU' : D.IsActOriented (Function.update G i V') U') :
    OrientedTangle.mk U = OrientedTangle.mk U' := by
  induction h generalizing U U' with
  | rel V V' hVV' =>
    rcases hVV' with hiso | hmove
    · refine Quot.sound (Or.inl (hU.iso_congr hU' fun j => ?_))
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Function.update_self]
        exact hiso
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact OrientedTangleDiagram.Iso.refl _
    · refine Quot.sound (Or.inr (OrientedTangleDiagram.RMove.act_of_isActOriented D _ _ i U U'
        hU hU' ?_ fun j hj => ?_))
      · rw [Function.update_self, Function.update_self]
        exact hmove
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  | refl V => exact Quot.sound (Or.inl (hU.iso hU'))
  | symm V V' _ ih => exact (ih hU' hU).symm
  | trans V W X _ _ ih ih' =>
    obtain ⟨U'', hU''⟩ := D.exists_isActOriented (Function.update G i W)
    exact (ih hU hU'').trans (ih' hU'' hU')

/-- **The oriented tangle drawn by the result of placing oriented tangle diagrams into the holes
of an oriented planar arc diagram depends only on the oriented tangles drawn by the pieces.** -/
theorem mk_eq_of_isActOriented {D : OrientedPlanarArcCode (Fin d) ss s}
    {T T' : ∀ i, OrientedTangleDiagram (ss i)} {U U' : OrientedTangleDiagram s}
    (hU : D.IsActOriented T U) (hU' : D.IsActOriented T' U')
    (h : ∀ i, OrientedTangle.mk (T i) = OrientedTangle.mk (T' i)) :
    OrientedTangle.mk U = OrientedTangle.mk U' := by
  classical
  have key : ∀ (S : Finset (Fin d)) (W : OrientedTangleDiagram s),
      D.IsActOriented (fun j => if j ∈ S then T' j else T j) W →
        OrientedTangle.mk W = OrientedTangle.mk U := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro W hW
      have h0 : (fun j => if j ∈ (∅ : Finset (Fin d)) then T' j else T j) = T :=
        funext fun j => by simp
      rw [h0] at hW
      exact Quot.sound (Or.inl (hW.iso hU))
    | insert i S hi ih =>
      intro W hW
      have h1 : (fun j => if j ∈ insert i S then T' j else T j) =
          Function.update (fun j => if j ∈ S then T' j else T j) i (T' i) := by
        funext j
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self, if_pos (Finset.mem_insert_self _ _)]
        · rw [Function.update_of_ne hj]
          simp [Finset.mem_insert, hj]
      have h2 : Function.update (fun j => if j ∈ S then T' j else T j) i (T i) =
          fun j => if j ∈ S then T' j else T j := by
        funext j
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self, if_neg hi]
        · rw [Function.update_of_ne hj]
      obtain ⟨W₀, hW₀⟩ := D.exists_isActOriented fun j => if j ∈ S then T' j else T j
      rw [h1] at hW
      have hW₀' := hW₀
      rw [← h2] at hW₀'
      exact (mk_eq_of_isActOriented_update D _ i (Quot.eqvGen_exact (h i).symm) hW hW₀').trans
        (ih W₀ hW₀)
  have h3 : (fun j => if j ∈ (Finset.univ : Finset (Fin d)) then T' j else T j) = T' :=
    funext fun j => if_pos (Finset.mem_univ j)
  have hU'' := hU'
  rw [← h3] at hU''
  exact (key Finset.univ U' hU'').symm

end OrientedTangle

end BarNatan
