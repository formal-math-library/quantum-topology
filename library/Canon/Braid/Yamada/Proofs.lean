/-
Proofs of the theorems on Seifert circles and the braid index.
-/
import Canon.Braid.Yamada.Proofs.Finger
import Canon.Braid.Yamada.Proofs.SameCode
import Canon.Braid.Yamada.Statements
import Canon.Lemmas.Braid.YamadaBound
import Canon.Lemmas.Diagram.ClosedBraid.Circles
import Canon.Lemmas.Diagram.ClosedBraid.Code
import Canon.Lemmas.Diagram.ClosedBraid.Picture
import Canon.Lemmas.Diagram.ClosedBraid.Smoothing
import Canon.Lemmas.Diagram.Connect
import Canon.Lemmas.Diagram.MoveLink
import Canon.Lemmas.Diagram.PushCode
import Canon.Lemmas.Knot.Sphere

/-!
# Seifert circles and the braid index: proofs

A closed braid diagram has as many Seifert circles as strands: along a circle the angle about the
axis grows, and a simple circle winds once.  A diagram with `s` Seifert circles is turned into a
closed braid on `s` strands by Vogel's steps, which keep the link; the closure diagram of a
shortest braid has as many Seifert circles as strands.

For a diagram on the sphere the steps are drawn: the diagram is first brought into one piece, each
step pushes one arc of a defect over the other inside their face, and two diagrams in one piece
with one code differ by an isotopy of the sphere.
-/

namespace Braid

open scoped Manifold

-- the statements find the charted space of a model space by this instance
attribute [local instance 10000] chartedSpaceSelf

/-- Proof of the count of the Seifert circles of a closed braid diagram.

Route: the survey gives no proof (p. 17 calls it clear). Here: the count on any code of the diagram
is `Diagram.PlaneDiagram.IsClosedBraidDiagram.numSeifertCircles_eq`; a smoothing with discs off the
axis exists (`Diagram.PlaneDiagram.exists_isSeifertSmoothing_notMem`) and each of its circles winds
once, as the angle grows along it, and they are nested
(`Diagram.PlaneDiagram.IsClosedBraidDiagram.of_isSeifertSmoothing`). The consequence for links uses
the closure diagram of a shortest braid (`exists_isDiagramOf_numSeifertCircles_le`). -/
theorem seifertCircles_of_isClosedBraidDiagram_proved :
    (∀ (k n : ℕ) (D : Diagram.PlaneDiagram k) (O : EuclideanSpace ℝ (Fin 2)),
      D.IsClosedBraidDiagram O n →
        (∀ (P : Diagram.PD) (o : P.Orientation), P.Presents o D → P.numSeifertCircles o = n) ∧
        (∃ (r : EuclideanSpace ℝ (Fin 2) → ℝ) (S : Diagram.PlaneDiagram n),
          D.IsSeifertSmoothing r S ∧ ∀ p ∈ D.crossings, O ∉ Metric.closedBall p (r p)) ∧
        ∀ (m : ℕ) (r : EuclideanSpace ℝ (Fin 2) → ℝ) (S : Diagram.PlaneDiagram m),
          D.IsSeifertSmoothing r S → (∀ p ∈ D.crossings, O ∉ Metric.closedBall p (r p)) →
            m = n ∧ (∀ i, Diagram.WindsOnceAround (S i) O) ∧ Diagram.IsNestedFamily S.toFun) ∧
    ∀ (m : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      ∃ (P : Diagram.PD) (o : P.Orientation),
        P.IsDiagramOf o L ∧ P.numSeifertCircles o ≤ Knot.braidIndex L := by
  refine ⟨fun k n D O hD => ⟨fun P o hP => hD.numSeifertCircles_eq hP, ?_,
    fun m r S hS hO => hD.of_isSeifertSmoothing hS hO⟩,
    fun m L => exists_isDiagramOf_numSeifertCircles_le L⟩
  obtain ⟨r, m, S, hS, hO⟩ := Diagram.PlaneDiagram.exists_isSeifertSmoothing_notMem hD
  obtain ⟨rfl, -, -⟩ := hD.of_isSeifertSmoothing hS hO
  exact ⟨r, S, hS, hO⟩

/-- Proof of Yamada's bound.

Route: the Yamada–Vogel algorithm of Birman–Brendle, p. 14, on codes of diagrams
(`Diagram.PD.IsDiagramOf.exists_isClosure`). Lemma 2.1 is `Diagram.PD.IsVogelStep.numIncoherent_eq`,
with `Diagram.PD.IsVogelStep.numCircles_eq` for the kept number of circles; the iteration is
`Diagram.PD.exists_vogel_chain`. Departures: for Lemma 2.2 a code without defect is shown to be the
code of a closure diagram on as many strands as it has circles
(`Diagram.PD.exists_isoCarrying_closureDiagram_of_not_hasDefect`, by an Alexander numbering and
Euler's formula in place of the regions of the sphere); that a reducing move keeps the link is read
on codes (`Diagram.PD.IsVogelStep.equivalent`), and one code gives one link
(`Diagram.PD.IsDiagramOf.equivalent`, by layouts), so Reidemeister's theorem is not used. -/
theorem exists_isClosure_numSeifertCircles_proved {m : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOf o L) :
    (∃ β : BraidGroup (P.numSeifertCircles o), IsClosure β L) ∧
      Knot.braidIndex L ≤ P.numSeifertCircles o :=
  ⟨hP.exists_isClosure, Nat.sInf_le hP.exists_isClosure⟩

/-- Proof of Yamada's theorem.

Route: Birman–Brendle, Corollary 2.1: the closure diagram of a shortest braid gives one inequality
(`exists_isDiagramOf_numSeifertCircles_le`), the algorithm the other
(`Diagram.PD.IsDiagramOf.exists_isClosure`). Departure: a link of the sphere is first moved into
`ℝ³` (`Knot.Link.exists_isotopic_toSphere`), and equivalence there and in the sphere agree
(`Knot.Link.equivalent_toSphere_iff`). -/
theorem isLeast_numSeifertCircles_braidIndex_proved {m : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    (∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
        K.IsotopicB L.toSphere) ∧
      ∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
        K.IsotopicB L.toSphere →
          IsLeast {s : ℕ | ∃ (P : Diagram.PD) (o : P.Orientation),
            P.IsDiagramOfSphere o K ∧ P.numSeifertCircles o = s} (Knot.braidIndex L) := by
  refine ⟨Knot.Link.exists_isotopic_toSphere K, fun L hK => ⟨?_, ?_⟩⟩
  · obtain ⟨P, o, hP, hle⟩ := exists_isDiagramOf_numSeifertCircles_le L
    exact ⟨P, o, ⟨L, hK, hP⟩, hle.antisymm (Nat.sInf_le hP.exists_isClosure)⟩
  · rintro s ⟨P, o, ⟨L', hK', hP⟩, rfl⟩
    obtain ⟨β, hβ⟩ := hP.exists_isClosure
    exact Nat.sInf_le ⟨β, hβ.of_equivalent
      (Knot.Link.equivalent_toSphere_iff.1 (hK'.symm.trans hK).equivalent)⟩

/-- Proof of Vogel's algorithm.

Route: Birman–Brendle, pp. 14–17. The reducing moves are chosen on codes
(`Diagram.PD.exists_vogel_chain`); each lowers the number of incoherent pairs of Seifert circles,
which is Lemma 2.1 (`Diagram.PD.IsVogelStep.numIncoherent_eq`), and is drawn as a finger across the
face followed by a second Reidemeister move (`Diagram.PD.IsDefectPair.exists_isPushSite`,
`Diagram.PlaneDiagram.IsPushSite.exists_push`). Departures: the diagram is first brought into one
piece, keeping link and circles (`Diagram.PlaneDiagram.exists_meetsConnected`); in place of Lemma
2.2 on regions, a code without defect is that of a closure diagram
(`Diagram.PD.exists_isoCarrying_closureDiagram_of_not_hasDefect`), and diagrams in one piece with
one code are isotopic on the sphere (`Diagram.PD.Presents.sphereIsotopic`), which gives the closed
braid diagram. -/
theorem exists_vogel_braiding_proved {k : ℕ} (D : Diagram.PlaneDiagram k) :
    ∃ E : Diagram.PlaneDiagram k,
      Relation.ReflTransGen (fun X Y : Diagram.PlaneDiagram k => X.SphereIsotopic Y ∨
          (X.IsOmega2 Y ∧ Y.crossingNumber = X.crossingNumber + 2)) D E ∧
      (∃ (O : EuclideanSpace ℝ (Fin 2)) (n : ℕ), E.IsClosedBraidDiagram O n) ∧
      (∀ L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
        D.IsDiagramOf L → E.IsDiagramOf L' → L.toSphere.Equivalent L'.toSphere) ∧
      ∀ (P : Diagram.PD) (o : P.Orientation) (P' : Diagram.PD) (o' : P'.Orientation),
        P.Presents o D → P'.Presents o' E → P'.numSeifertCircles o' = P.numSeifertCircles o := by
  obtain ⟨D₁, hDD₁, hc₁, hR, hs₁⟩ := Diagram.PlaneDiagram.exists_meetsConnected D
  obtain ⟨P₀, o₀, hP₀⟩ := Diagram.PD.exists_presents D₁
  obtain ⟨L₁, hL₁⟩ := D₁.exists_isDiagramOf
  obtain ⟨Y, hchain, hY, hcirc⟩ := Diagram.PD.exists_vogel_chain ⟨P₀, o₀⟩
  have key : ∀ Z, Relation.ReflTransGen Diagram.PD.IsVogelStep ⟨P₀, o₀⟩ Z →
      ∃ DZ : Diagram.PlaneDiagram k,
        Relation.ReflTransGen (fun X Y : Diagram.PlaneDiagram k => X.SphereIsotopic Y ∨
          (X.IsOmega2 Y ∧ Y.crossingNumber = X.crossingNumber + 2)) D DZ ∧ Z.1.Presents Z.2 DZ ∧
        DZ.MeetsConnected ∧ ∀ M, DZ.IsDiagramOf M → M.Equivalent L₁ := by
    intro Z hZ
    induction hZ with
    | refl =>
      exact ⟨D₁, hDD₁, hP₀, hc₁, fun M hM =>
        Diagram.PD.IsDiagramOf.equivalent ⟨D₁, hP₀, hM⟩ ⟨D₁, hP₀, hL₁⟩⟩
    | @tail A B _ hstep ih =>
      obtain ⟨DA, hA, hPA, hcA, hlA⟩ := ih
      obtain ⟨MA, hMA⟩ := DA.exists_isDiagramOf
      have hstep' := hstep
      obtain ⟨x, e, ov, h, rfl⟩ := hstep
      obtain ⟨X', comp, par, s, t, hiso, hmark, hsite⟩ := h.exists_isPushSite hPA
      obtain ⟨X₁, X₂, hplane, ⟨c, r, i, j, a, b, a', b', p, q, hbig⟩, hnum, hB⟩ :=
        hsite.exists_push h ov hmark
      refine ⟨X₂, ((hA.tail (Or.inl hiso)).tail (Or.inl hplane.sphereIsotopic)).tail
        (Or.inr ⟨Or.inl ⟨c, r, i, j, a, b, a', b', p, q, hbig⟩, hnum⟩), hB,
        ((hcA.of_sphereIsotopic hiso).of_sphereIsotopic hplane.sphereIsotopic).of_addsBigon hbig,
        fun M hM => ?_⟩
      exact (hstep'.equivalent ⟨DA, hPA, hMA⟩ ⟨X₂, hB, hM⟩).symm.trans (hlA MA hMA)
  obtain ⟨DY, hDY, hPY, hcY, hlY⟩ := key Y hchain
  obtain ⟨w, hw⟩ := Diagram.PD.exists_isoCarrying_closureDiagram_of_not_hasDefect hY
  obtain ⟨MY, hMY⟩ := DY.exists_isDiagramOf
  have hcl := Diagram.PD.IsDiagramOf.of_isoCarrying ⟨DY, hPY, hMY⟩ hw
  obtain ⟨B, f, hB⟩ := Braid.ClosedBraid.exists_isClosedBraid_of_card w hcl.toSphere.card_component
  have hE : (Braid.closureDiagram w).Presents (Braid.closureOrientation w) hB.planeDiagram :=
    ⟨_, _, hB.isMarking hB.isProjectionOf_planeDiagram⟩
  obtain ⟨e, r, hvia, hout⟩ := hw.exists_isIsoVia
  have hPY' : (Braid.closureDiagram w).Presents (Braid.closureOrientation w) DY := by
    obtain ⟨comp, par, hm⟩ := hvia.presents hPY
    refine ⟨comp, par, ?_⟩
    unfold Diagram.PD.IsMarking at hm ⊢
    rw [hout]
    exact hm
  refine ⟨hB.planeDiagram, hDY.tail (Or.inl (hPY'.sphereIsotopic hE hcY)),
    ⟨0, _, hB.isClosedBraidDiagram_planeDiagram⟩, fun L L' hL hL' => ?_,
    fun P o P' o' hP hP' => ?_⟩
  · refine Knot.Link.equivalent_toSphere_iff.2 ?_
    exact (Diagram.PlaneDiagram.ReidemeisterEquivalent.equivalent hR hL hL₁).trans
      ((hlY MY hMY).symm.trans
        (Diagram.PD.IsDiagramOf.equivalent ⟨DY, hPY', hMY⟩ ⟨hB.planeDiagram, hE, hL'⟩))
  · rw [← hs₁ P o P₀ o₀ hP hP₀]
    have h1 : Y.1.numSeifertCircles Y.2 = P₀.numSeifertCircles o₀ := hcirc
    rw [← h1, hw.numSeifertCircles_eq]
    exact (Diagram.PD.IsoCarrying.numSeifertCircles_eq (hP'.exists_relabelling hE))

end Braid
