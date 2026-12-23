/-
Yamada's bound on diagram codes.
-/
import Canon.Diagram.SeifertCircles
import Canon.Knot.BraidIndex
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Braid.ClosureComponents
import Canon.Lemmas.Braid.ClosureDiagram.SeifertCircles
import Canon.Lemmas.Diagram.CodeLink
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Diagram.ExistsLink
import Canon.Lemmas.Diagram.Layout.FreeArcs
import Canon.Lemmas.Diagram.Layout.OfVogelStep
import Canon.Lemmas.Diagram.MoveComponents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Diagram.TriangleWrithe
import Canon.Lemmas.Diagram.Vogel.BraidForm
import Canon.Lemmas.Diagram.Vogel.Reduction

/-!
# Yamada's bound on codes

A Vogel step keeps the link and the number of Seifert
circles.  A code without defects is a closed braid on as many strands as it has Seifert circles.
So a link is the closure of a braid on as many strands as any of its diagrams has Seifert
circles, and the closure diagram of a shortest such braid attains that number.

## Main results

* `Diagram.PD.IsDiagramOf.exists_isClosure`: Yamada's bound.
* `Braid.exists_isDiagramOf_numSeifertCircles_le`: the braid index is attained.
-/

open scoped Manifold

namespace Diagram.PD

variable {k : ℕ} {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
  {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}

/-- The two sides of a Vogel step are diagrams of one link. -/
theorem IsVogelStep.equivalent {X Y : Σ D : PD, D.Orientation} (hXY : IsVogelStep X Y)
    (h : X.1.IsDiagramOf X.2 L) (h' : Y.1.IsDiagramOf Y.2 L') : L.Equivalent L' := by
  obtain ⟨F, η, rank, p, z, q, w, hF, hS, hp, hq, ⟨hsp, e⟩, hsq, e'⟩ :=
    exists_layouts_of_isVogelStep hXY h h'
  obtain ⟨hsp', hsq', hiso⟩ := hp.spatiallyJoined hq hF hS
  exact e.symm.trans (hiso.equivalent.trans e')

/-- A Vogel step keeps the number of components. -/
theorem IsVogelStep.numComponents_eq {X Y : Σ D : PD, D.Orientation} (hXY : IsVogelStep X Y) :
    X.1.numComponentsB = Y.1.numComponentsB := by
  obtain ⟨x, e, ov, h, rfl⟩ := hXY
  obtain ⟨-, -, a, b, hab, -, -, -, -, -, -, hcarry⟩ :=
    exists_addsOrientedBigon_insertBigon (D := X.1) (x := x) (y := X.1.edge e) (ov := ov)
      (hxy := h.ne_edge) (hface := h.face_eq) X.2
  exact hcarry.numComponents_eq (by simpa using hab)

/-- A relabelling that keeps the directions keeps the number of Seifert circles. -/
theorem IsoCarrying.numSeifertCircles_eq (h : IsoCarrying P P' o.out o'.out) :
    P.numSeifertCircles o = P'.numSeifertCircles o' := by
  obtain ⟨e, r, hvia, hout⟩ := h.exists_isIsoVia
  unfold numSeifertCircles
  rw [← hvia.numCircles_eq]
  congr 1
  funext c
  unfold seifertResolution
  rw [sign_congr hout, hvia.sign_mapOrientation]

/-- The closure diagram of a braid on `n` strands has `n` Seifert circles. -/
theorem numSeifertCircles_closureDiagram {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (Braid.closureDiagram w).numSeifertCircles (Braid.closureOrientation w) = n := by
  have e : (Braid.closureDiagram w).seifertResolution (Braid.closureOrientation w) =
      fun j => !(w.get j).2 := by
    funext j
    simp only [seifertResolution, sign, oddOver, Braid.closureDiagram, Braid.closureOrientation]
    cases (w.get j).2 <;> rfl
  rw [numSeifertCircles, e]
  exact Braid.numCircles_closureDiagram_not w

/-- **Yamada's bound.**  A link is the closure of a braid on as many strands as a diagram of it
has Seifert circles. -/
theorem IsDiagramOf.exists_isClosure (h : P.IsDiagramOf o L) :
    ∃ β : Braid.BraidGroup (P.numSeifertCircles o), Braid.IsClosure β L := by
  obtain ⟨Y, hXY, hY, hcirc⟩ := exists_vogel_chain ⟨P, o⟩
  have key : ∀ Z, Relation.ReflTransGen IsVogelStep ⟨P, o⟩ Z →
      ∃ M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
        Z.1.IsDiagramOf Z.2 M ∧ M.Equivalent L := by
    intro Z hZ
    induction hZ with
    | refl => exact ⟨L, h, Knot.Link.Equivalent.refl L⟩
    | @tail A C _ hstep ih =>
      obtain ⟨M, hM, hML⟩ := ih
      obtain ⟨k', M', hM'⟩ := C.1.exists_isDiagramOf C.2
      have hk : k' = k := by
        rw [← hM'.numComponents_eq, ← hstep.numComponents_eq, hM.numComponents_eq]
      subst hk
      exact ⟨M', hM', (hstep.equivalent hM hM').symm.trans hML⟩
  obtain ⟨M, hM, hML⟩ := key Y hXY
  obtain ⟨w, hw⟩ := exists_isoCarrying_closureDiagram_of_not_hasDefect hY
  have hc := hM.of_isoCarrying hw
  obtain ⟨B, hB⟩ := Braid.ClosedBraid.exists_isClosedBraid_of_card w hc.toSphere.card_component
  have hcl : Braid.IsClosure (Braid.BraidGroup.mk _ (FreeGroup.mk w)) M :=
    (Braid.IsClosure.of_equivalent ⟨w, B, rfl, hB, Knot.Link.IsotopicB.refl B⟩
      (hB.isDiagramOf.equivalent hc))
  have hs : Y.1.numCircles (Y.1.seifertResolution Y.2) = P.numSeifertCircles o := hcirc
  rw [← hs]
  exact ⟨_, hcl.of_equivalent hML⟩

end Diagram.PD

namespace Braid

/-- **The braid index is attained.**  A link has a diagram with at most as many Seifert circles as
its braid index. -/
theorem exists_isDiagramOf_numSeifertCircles_le {m : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) :
    ∃ (P : Diagram.PD) (o : P.Orientation),
      P.IsDiagramOf o L ∧ P.numSeifertCircles o ≤ Knot.braidIndex L := by
  have hne : {n : ℕ | ∃ β : BraidGroup n, IsClosure β L}.Nonempty := by
    obtain ⟨D, hD⟩ := L.exists_isDiagramOf
    obtain ⟨P, o, hPD⟩ := Diagram.PD.exists_presents D
    have hP : P.IsDiagramOf o L := ⟨D, hPD, hD⟩
    exact ⟨_, hP.exists_isClosure⟩
  obtain ⟨β, hβ⟩ := Nat.sInf_mem hne
  obtain ⟨w, -, hw⟩ := hβ.exists_isDiagramOf
  exact ⟨_, _, hw, (Diagram.PD.numSeifertCircles_closureDiagram w).le⟩

end Braid
