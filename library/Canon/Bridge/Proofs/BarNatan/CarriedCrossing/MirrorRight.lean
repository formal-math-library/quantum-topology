/-
Twins with the second diagram replaced by its mirror image.
-/
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.MirrorLinks
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.TurningTwin

/-!
# A twin read in the mirror image

A twin of a diagram is one of the mirror image of the second diagram, with the complementary
crossings switched. States stand for the complementary states, and links carried to the mirror
image are carried when read in the diagram.

## Main definitions

* `LinkHomology.Twin.mirrorRight`.

## Main results

* `LinkHomology.Twin.mirrorRight_state`, `LinkHomology.Twin.IsTurning.mirrorRight`;
* `LinkHomology.Twin.CarriedLink.of_mirrorRight`.
-/

noncomputable section

namespace Canon.LinkHomology.Twin

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory
open VirtualTangleDiagram (ofLinkDiagram)
open ReidemeisterOneData (markedCircle_mirrorPoint_iff)

variable {D D' E E' : LinkDiagram}

/-- The twin of the mirror image of the second diagram: the other crossings are switched. -/
def mirrorRight (τ : Twin D E) (odd : Fin D.numCrossings → Bool) : Twin D E.mirror where
  crossing := τ.crossing
  arc := τ.arcᶜ
  odd := odd
  point := τ.point.trans (mirrorPointEquiv E).symm
  isPositive_crossing := fun c => by
    show (!E.isPositive (τ.crossing c)) = if c ∈ τ.arcᶜ then !D.isPositive c else D.isPositive c
    rw [τ.isPositive_crossing]
    by_cases hc : c ∈ τ.arc <;> simp [hc]
  markedCircle_point := fun B p q => by
    have hB : ((τ.state B)ᶜ : Finset (Fin E.numCrossings)) =
        (symmDiff B τ.arcᶜ).map τ.crossing.toEmbedding := by
      ext y
      obtain ⟨x, rfl⟩ := τ.crossing.surjective y
      simp [state_apply, Finset.mem_symmDiff]
      tauto
    have key : ∀ u v, markedCircle (mirrorPoint E u) (τ.state B) =
          markedCircle (mirrorPoint E v) (τ.state B) ↔
        markedCircle u ((τ.state B)ᶜ : Finset (Fin E.numCrossings)) =
          markedCircle v ((τ.state B)ᶜ : Finset (Fin E.numCrossings)) :=
      markedCircle_mirrorPoint_iff E (τ.state B)
    have hpt : ∀ u, mirrorPoint E ((mirrorPointEquiv E).symm u) = u := fun u =>
      (mirrorPointEquiv E).apply_symm_apply u
    have h := key ((mirrorPointEquiv E).symm (τ.point p)) ((mirrorPointEquiv E).symm (τ.point q))
    rw [hpt, hpt, hB] at h
    exact h.symm.trans (τ.markedCircle_point B p q)

variable {τ : Twin D E} {τ' : Twin D' E'} {o : Fin D.numCrossings → Bool}
  {o' : Fin D'.numCrossings → Bool}

/-- A state stands for the complement of the state of the twin. -/
theorem mirrorRight_state (B : Finset (Fin D.numCrossings)) :
    (τ.mirrorRight o).state B = ((τ.state B)ᶜ : Finset (Fin E.numCrossings)) := by
  show (symmDiff B τ.arcᶜ).map τ.crossing.toEmbedding = _
  ext y
  obtain ⟨x, rfl⟩ := τ.crossing.surjective y
  simp [state_apply, Finset.mem_symmDiff]
  tauto

/-- A point stands for the same point, read in the diagram. -/
theorem mirrorPoint_mirrorRight_point (p : MarkedPoint D.toUnorientedDiagram) :
    mirrorPoint E ((τ.mirrorRight o).point p) = τ.point p :=
  (mirrorPointEquiv E).apply_symm_apply _

/-- The twin of the mirror image turns the slots by the turn and the shift. -/
theorem IsTurning.mirrorRight {k : Fin D.numCrossings → Fin 4} (h : τ.IsTurning k) :
    (τ.mirrorRight o).IsTurning fun c => k c - mirrorShift E (τ.crossing c) where
  numFreeCircles_eq := h.numFreeCircles_eq
  point_inl := fun x => by
    show Sum.map (E.rotateSlots (mirrorShift E)).symm id (τ.point (.inl x)) = _
    rw [h.point_inl]
    refine congrArg Sum.inl (Prod.ext rfl ?_)
    show x.2 + k x.1 - mirrorShift E (τ.crossing x.1) = x.2 + _
    abel
  point_inr := fun i => by
    show Sum.map (E.rotateSlots (mirrorShift E)).symm id (τ.point (.inr i)) = _
    rw [h.point_inr]
    rfl
  edge_eq := fun x => by
    show (E.rotateSlots (mirrorShift E)).symm
        (E.edge (E.rotateSlots (mirrorShift E) (τ.crossing x.1, _))) = _
    refine (Equiv.symm_apply_eq _).2 ?_
    show E.edge (τ.crossing x.1, _) = (τ.crossing (D.edge x).1, _)
    refine Eq.trans ?_ ((h.edge_eq x).trans (Prod.ext rfl ?_))
    · refine congrArg (fun t => E.edge (τ.crossing x.1, t)) ?_
      show x.2 + (k x.1 - mirrorShift E _) + mirrorShift E _ = x.2 + k x.1
      rw [add_assoc, sub_add_cancel]
    · show (D.edge x).2 + k (D.edge x).1 = (D.edge x).2 +
        (k (D.edge x).1 - mirrorShift E (τ.crossing (D.edge x).1)) +
          mirrorShift E (τ.crossing (D.edge x).1)
      rw [add_assoc, sub_add_cancel]

/-- Links carried to the mirror images are carried, read in the diagrams. -/
theorem CarriedLink.of_mirrorRight {B : Finset (Fin D.numCrossings)}
    {C : Finset (Fin D'.numCrossings)} {l l'}
    (h : CarriedLink (τ.mirrorRight o) (τ'.mirrorRight o') B C l l') :
    CarriedLink τ τ' B C l (LinkHomology.mirrorLinks l') := by
  rcases l with _ | R <;> rcases l' with _ | R'
  · trivial
  · exact h
  · exact h
  have hE : ∀ u v, markedCircle (mirrorPoint E u) (τ.state B) =
      markedCircle (mirrorPoint E v) (τ.state B) ↔
      markedCircle u ((τ.mirrorRight o).state B) = markedCircle v ((τ.mirrorRight o).state B) :=
    fun u v => by rw [markedCircle_mirrorPoint_iff, mirrorRight_state]
  have hE' : ∀ u v, markedCircle (mirrorPoint E' u) (τ'.state C) =
      markedCircle (mirrorPoint E' v) (τ'.state C) ↔
      markedCircle u ((τ'.mirrorRight o').state C) =
        markedCircle v ((τ'.mirrorRight o').state C) :=
    fun u v => by rw [markedCircle_mirrorPoint_iff, mirrorRight_state]
  refine ⟨fun p q hR => ?_, fun p' q' ⟨p₀, q₀, hR, hp, hq⟩ => ?_⟩
  · obtain ⟨p', q', h', hp, hq⟩ := h.1 p q hR
    refine ⟨_, _, ⟨p', q', h', rfl, rfl⟩, ?_, ?_⟩
    · rw [← mirrorPoint_mirrorRight_point]
      exact (hE _ _).2 hp
    · rw [← mirrorPoint_mirrorRight_point]
      exact (hE' _ _).2 hq
  · subst hp hq
    obtain ⟨p, q, h', hp, hq⟩ := h.2 p₀ q₀ hR
    refine ⟨p, q, h', ?_, ?_⟩
    · rw [← mirrorPoint_mirrorRight_point]
      exact (hE _ _).2 hp
    · rw [← mirrorPoint_mirrorRight_point]
      exact (hE' _ _).2 hq

end Canon.LinkHomology.Twin

end
