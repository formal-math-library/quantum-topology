import Canon.JonesUnknot.Proofs.Halves.Disc
import Canon.JonesUnknot.Proofs.Halves.Virtual
import Canon.Lemmas.Knot.SphereDiagramReverse

/-!
# Two discs that make up an oriented diagram

For moves of oriented diagrams the darts of a crossing are numbered from the end by which the lower
strand comes in.  The discs that draw a knot are placed in such a diagram, moves of Gauss diagrams
lead to another one, and the discs of which this is made up draw the knot, too.

## Main results

* `RefinedNotions.JonesUnknot.Draws.exists_linkDiagram`: from two discs to an oriented diagram.
* `RefinedNotions.JonesUnknot.draws_of_isVirtuallyEquivalent`: from an oriented diagram to two discs.
-/

open Canon Diagram
open scoped Manifold

namespace RefinedNotions.JonesUnknot

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {A B : Disc}

namespace Disc

variable {P P' : PD} {φ ψ : ℕ → P.Dart} {δ : P.Dart → P'.Dart}

/-- A disc of a diagram is placed in the same diagram with other names of the darts. -/
theorem IsPlaced.comp (h : A.IsPlaced P φ) (hc : ∀ d d', (δ d).1 = (δ d').1 → d.1 = d'.1)
    (ht : ∀ c i j, δ (c, i + j) = ((δ (c, i)).1, (δ (c, i)).2 + j))
    (ho : ∀ d, P'.isOver (δ d) = P.isOver d) (he : ∀ d, P'.edge (δ d) = δ (P.edge d)) :
    A.IsPlaced P' (δ ∘ φ) where
  toIsWellFormed := h.toIsWellFormed
  injective c hlt c' hlt' e := h.injective c hlt c' hlt' (hc _ _ e)
  turn c hlt i hi := (congrArg δ (h.turn c hlt i hi)).trans (ht _ _ _)
  isOver c b hb := (ho _).trans (h.isOver c b hb)
  edge e hm := (he _).trans (congrArg δ (h.edge e hm))

/-- The discs that make up a diagram make up the same diagram with other names of the darts. -/
theorem AreHalves.comp (h : A.AreHalves B P φ ψ) (hc : ∀ d d', (δ d).1 = (δ d').1 → d.1 = d'.1)
    (ht : ∀ c i j, δ (c, i + j) = ((δ (c, i)).1, (δ (c, i)).2 + j))
    (ho : ∀ d, P'.isOver (δ d) = P.isOver d) (he : ∀ d, P'.edge (δ d) = δ (P.edge d))
    (hn : P'.numCrossings = P.numCrossings) : A.AreHalves B P' (δ ∘ φ) (δ ∘ ψ) where
  left := h.left.comp hc ht ho he
  right := h.right.comp hc ht ho he
  ne c hlt c' hlt' e := h.ne c hlt c' hlt' (hc _ _ e)
  rim := by
    have e := congrArg (List.map δ) h.rim
    simpa [Function.comp_def, he] using e
  card := hn.trans h.card

end Disc

/-- The direction of the knot does not matter. -/
theorem Draws.reverse (h : Draws K A B) : Draws K.reverse A B := by
  obtain ⟨P, o, φ, ψ, hK, hh, hmin⟩ := h
  obtain ⟨o', ho'⟩ := o.exists_reverse
  refine ⟨P, o', φ, ψ, hK.reverse ho', hh, fun Q q hQ => ?_⟩
  obtain ⟨q', hq'⟩ := q.exists_reverse
  exact hmin Q q' (K.reverse_reverse ▸ hQ.reverse hq')

/-- **A knot that is drawn by two discs has an oriented diagram** made up of them in which a given
dart points outwards, up to the direction of the knot. -/
theorem Draws.exists_linkDiagram (h : Draws K A B) (d : ℕ) :
    ∃ K', (K' = K ∨ K' = K.reverse) ∧ ∃ (D : LinkDiagram) (hD : D.IsPlanar)
      (φ ψ : ℕ → Fin D.numCrossings × Fin 4), D.isOutgoing (φ d) = true ∧
        (PD.ofUnoriented D.toUnorientedDiagram hD).IsDiagramOfSphere (PD.ofLinkOrientation D hD)
          K' ∧
        A.AreHalves B (PD.ofUnoriented D.toUnorientedDiagram hD) φ ψ ∧
        ∀ (Q : PD) (q : Q.Orientation), Q.IsDiagramOfSphere q K' →
          D.numCrossings ≤ Q.numCrossings ∧ (Q.numCrossings = D.numCrossings → Q.IsPrime) := by
  obtain ⟨K', hK', P, o, φ, ψ, hd, hK, hh, hmin⟩ : ∃ K', (K' = K ∨ K' = K.reverse) ∧
      ∃ (P : PD) (o : P.Orientation) (φ ψ : ℕ → P.Dart), o.out (φ d) = true ∧
        P.IsDiagramOfSphere o K' ∧ A.AreHalves B P φ ψ ∧
        ∀ (Q : PD) (q : Q.Orientation), Q.IsDiagramOfSphere q K' →
          P.numCrossings ≤ Q.numCrossings ∧ (Q.numCrossings = P.numCrossings → Q.IsPrime) := by
    obtain ⟨P, o, φ, ψ, hK, hh, hmin⟩ := h
    cases hd : o.out (φ d)
    · obtain ⟨o', ho'⟩ := o.exists_reverse
      refine ⟨_, .inr rfl, P, o', φ, ψ, by rw [ho', hd]; rfl, hK.reverse ho', hh, fun Q q hQ => ?_⟩
      obtain ⟨q', hq'⟩ := q.exists_reverse
      exact hmin Q q' (K.reverse_reverse ▸ hQ.reverse hq')
    · exact ⟨K, .inl rfl, P, o, φ, ψ, hd, hK, hh, hmin⟩
  have hs := (P.slotDart o).apply_symm_apply
  refine ⟨K', hK', P.toLinkDiagram o, P.toLinkDiagram_isPlanar o, (P.slotDart o).symm ∘ φ,
    (P.slotDart o).symm ∘ ψ, ?_, isDiagramOfSphere_ofUnoriented hK _ (.refl _),
    hh.comp (fun _ _ e => e) (fun c i j => Prod.ext rfl ?_) (fun x => ?_) (fun x => ?_) rfl, hmin⟩
  · refine Eq.trans ?_ ((P.out_slotDart o _).symm.trans ((congrArg o.out (hs (φ d))).trans hd))
    rfl
  · exact add_sub_right_comm i j (P.underInPos o c)
  · refine Eq.trans ?_ ((P.isOver_slotDart o _).symm.trans (congrArg P.isOver (hs x)))
    exact beq_true _
  · exact congrArg (fun d => (P.slotDart o).symm (P.edge d)) (hs x)

/-- An oriented diagram of a knot is run through in one piece. -/
theorem numCircles_gaussDiagram_eq_one {D : LinkDiagram} {hD : D.IsPlanar}
    (hK : (PD.ofUnoriented D.toUnorientedDiagram hD).IsDiagramOfSphere (PD.ofLinkOrientation D hD)
      K) : D.gaussDiagram.numCircles = 1 := by
  obtain ⟨L, -, hL⟩ := hK
  exact D.numCircles_gaussDiagram.trans ((PD.isDiagramOf_iff_represents.1 hL).of_isIso
    (D.isIso_toLinkDiagram_ofUnoriented hD)).numComponents_eq

section Moves

variable {D : LinkDiagram} {hD : D.IsPlanar} {G : GaussDiagram}
  (hK : (PD.ofUnoriented D.toUnorientedDiagram hD).IsDiagramOfSphere (PD.ofLinkOrientation D hD) K)
  (hmin : ∀ (Q : PD) (q : Q.Orientation), Q.IsDiagramOfSphere q K →
    D.numCrossings ≤ Q.numCrossings ∧ (Q.numCrossings = D.numCrossings → Q.IsPrime))
  (h : D.gaussDiagram.IsVirtuallyEquivalent G)

include hK hmin h

/-- Moves do not lead from a diagram with the least number of crossings to fewer crossings. -/
theorem numCrossings_le_of_isVirtuallyEquivalent : D.numCrossings ≤ G.numArrows :=
  numCrossings_le_numArrows hK (fun Q q hQ => (hmin Q q hQ).1)
    (.trans _ _ _ (.rel _ _ (.inl (LinkDiagram.isIso_gaussDiagram
      (D.isIso_toLinkDiagram_ofUnoriented hD)))) h)

/-- **Moves from one drawing to another.**  If moves of Gauss diagrams lead from a diagram with the
least number of crossings to one with as many crossings that is made up of two discs, then these two
discs draw the knot, too. -/
theorem draws_of_isVirtuallyEquivalent (hG : G.numArrows ≤ D.numCrossings)
    (hh : ∀ hp : G.toLinkDiagram.IsPlanar, ∃ φ ψ,
      A.AreHalves B (PD.ofUnoriented G.toLinkDiagram.toUnorientedDiagram hp) φ ψ) :
    Draws K A B := by
  obtain ⟨hp, hGK⟩ := exists_isDiagramOfSphere_ofUnoriented hK (fun Q q hQ => (hmin Q q hQ).1) hG
    (.trans _ _ _ (.rel _ _ (.inl (LinkDiagram.isIso_gaussDiagram
      (D.isIso_toLinkDiagram_ofUnoriented hD)))) h)
  obtain ⟨φ, ψ, hh⟩ := hh hp
  refine ⟨_, _, φ, ψ, hGK, hh, ?_⟩
  rwa [show (PD.ofUnoriented G.toLinkDiagram.toUnorientedDiagram hp).numCrossings = D.numCrossings
    from hG.antisymm (numCrossings_le_of_isVirtuallyEquivalent hK hmin h)]

end Moves

end RefinedNotions.JonesUnknot
