/-
Links with a prime alternating diagram of two crossings.
-/
import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Lemmas.Diagram.HopfProjection
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Lemmas.Diagram.PrimeAlternating
import Canon.Lemmas.Knot.Isotopy
import Canon.Other.Proofs.Lemmas.Braid.CodeSoundness

/-!
# A prime alternating diagram with two crossings is a diagram of the Hopf link

Such a code is a relabelling of the standard code of the Hopf link, and each of the directions of
that code is the direction of the Hopf link with some components reversed.  Since an oriented code
determines its link up to isotopy, every link with such a diagram is the Hopf link up to directions
and numbering.

* `Diagram.PD.IsPrime.iso_hopfCode`: the relabelling.
* `Diagram.PD.IsDiagramOf.exists_unorientedEquivalent_hopfLink`: the link is the Hopf link.
-/

noncomputable section

open scoped Manifold

namespace Diagram

namespace PD

variable {P : PD}

/-- A prime alternating code with two crossings and no further components is a relabelling of the
standard code of the Hopf link. -/
theorem IsPrime.iso_hopfCode (hp : P.IsPrime) (ha : P.IsAlternating) (h2 : P.numCrossings = 2)
    (hl : P.loops = 0) : Example.hopfCode.Iso P := by
  classical
  let c : P.Crossing := ⟨0, by omega⟩
  have key := fun d => hp.edge_rot_of_numCrossings_eq_two ha h2 d
  obtain ⟨c', m, hm⟩ : ∃ c' m, P.edge (c, 0) = (c', m) := ⟨_, _, rfl⟩
  have hne : c' ≠ c := by
    have := (key (c, 0)).1
    rwa [hm] at this
  -- all four arcs at `c` go to `c'`, in reversed order
  have hall : ∀ k : ZMod 4, P.edge (c, k) = (c', m - k) := by
    have hstep : ∀ k, P.edge (c, k) = (c', m - k) → P.edge (c, k + 1) = (c', m - (k + 1)) := by
      intro k hk
      have h := (key (c, k)).2
      rw [hk] at h
      refine h.trans (Prod.ext rfl ?_)
      exact sub_sub m k 1
    have h0 : P.edge (c, 0) = (c', m - 0) := by rw [sub_zero]; exact hm
    intro k
    obtain rfl | rfl | rfl | rfl :=
      (by decide : ∀ a : ZMod 4, a = 0 ∨ a = 0 + 1 ∨ a = 0 + 1 + 1 ∨ a = 0 + 1 + 1 + 1) k
    exacts [h0, hstep _ h0, hstep _ (hstep _ h0), hstep _ (hstep _ (hstep _ h0))]
  -- turn the labels at `c` so that the odd darts pass over
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ZMod 4, ∀ j, P.isOver (c, j + r₀) = decide (j = 1 ∨ j = 3) := by
    have h : ∀ b : Bool, ∃ r : ZMod 4, ∀ j : ZMod 4,
        ((decide (j + r = 1 ∨ j + r = 3)) == b) = decide (j = 1 ∨ j = 3) := by decide
    obtain ⟨r, hr⟩ := h (P.oddOver c)
    exact ⟨r, fun j => (P.isOver_eq _ _).trans (hr j)⟩
  let f : Fin 2 → P.Crossing := ![c, c']
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by rw [Fintype.card_fin, Fintype.card_fin, h2]⟩
    intro x y
    revert x y
    simp [Fin.forall_fin_two, f, hne, Ne.symm hne]
  let r : Fin 2 → ZMod 4 := ![r₀, m - r₀ - 3]
  refine ⟨hl.symm, Equiv.ofBijective f hf, r, ?_, ?_⟩
  · intro x i
    rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) x with rfl | rfl
    · have he : ∀ i : ZMod 4, Example.hopfEdge (0, i) = (1, 3 - i) := by decide
      show P.edge (c, i + r₀) = (f (Example.hopfEdge (0, i)).1,
        (Example.hopfEdge (0, i)).2 + r (Example.hopfEdge (0, i)).1)
      rw [he, hall]
      refine Prod.ext rfl ?_
      show m - (i + r₀) = 3 - i + (m - r₀ - 3)
      ring
    · have he : ∀ i : ZMod 4, Example.hopfEdge (1, i) = (0, 3 - i) := by decide
      show P.edge (c', i + (m - r₀ - 3)) = (f (Example.hopfEdge (1, i)).1,
        (Example.hopfEdge (1, i)).2 + r (Example.hopfEdge (1, i)).1)
      rw [he]
      show P.edge (c', i + (m - r₀ - 3)) = (c, 3 - i + r₀)
      have h := congrArg P.edge (hall (3 - i + r₀))
      rw [P.edge_edge] at h
      rw [h]
      congr 2
      ring
  · intro x i
    have hov : ∀ (x : Fin 2) (i : ZMod 4),
        Example.hopfCode.isOver (x, i) = decide (i = 1 ∨ i = 3) := by decide
    refine Eq.trans ?_ (hov x i).symm
    rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) x with rfl | rfl
    · exact hr₀ i
    · show P.isOver (c', i + (m - r₀ - 3)) = decide (i = 1 ∨ i = 3)
      have h := ha (c, 3 - i + r₀)
      rw [hall, show m - (3 - i + r₀) = i + (m - r₀ - 3) by ring, hr₀] at h
      exact h.trans ((by decide : ∀ i : ZMod 4,
        (!decide (3 - i = 1 ∨ 3 - i = 3)) = decide (i = 1 ∨ i = 3)) i)

/-- Every direction of the standard code of the Hopf link is the direction of the Hopf link with
some of its components reversed. -/
theorem exists_isDiagramOf_hopfLink_reorient (o : Example.hopfCode.Orientation) :
    ∃ ε : Fin 2 → Bool, Example.hopfCode.IsDiagramOf o (Knot.hopfLink.reorient ε) := by
  let ε : Fin 2 → Bool := ![o.out ((0 : Fin 2), 0), o.out ((0 : Fin 2), 1)]
  refine ⟨ε, ?_⟩
  have hm := isMarking_hopfCode_hopfFlatPlane
  have key : ∀ d, o.out d = (Example.hopfCodeOrientation.out d != ε (HopfProjection.comp d)) := by
    have e0 : ∀ i : ZMod 4, o.out ((0 : Fin 2), i + 2) = !o.out ((0 : Fin 2), i) := fun i =>
      o.out_opp ((0 : Fin 2), i)
    have e1 : ∀ i : ZMod 4, o.out (Example.hopfEdge ((0 : Fin 2), i)) = !o.out ((0 : Fin 2), i) :=
      fun i => o.out_edge ((0 : Fin 2), i)
    have a2 : o.out ((0 : Fin 2), 2) = !o.out ((0 : Fin 2), 0) := e0 0
    have a3 : o.out ((0 : Fin 2), 3) = !o.out ((0 : Fin 2), 1) := e0 1
    have b0 : o.out ((1 : Fin 2), 3) = !o.out ((0 : Fin 2), 0) := e1 0
    have b1 : o.out ((1 : Fin 2), 2) = !o.out ((0 : Fin 2), 1) := e1 1
    have b2 : o.out ((1 : Fin 2), 1) = !o.out ((0 : Fin 2), 2) := e1 2
    have b3 : o.out ((1 : Fin 2), 0) = !o.out ((0 : Fin 2), 3) := e1 3
    intro d
    obtain ⟨x, i⟩ := d
    rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) x with rfl | rfl <;>
      obtain rfl | rfl | rfl | rfl :=
        (by decide : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) i
    all_goals
      simp +decide [ε, HopfProjection.comp, Example.hopfCodeOrientation] at a2 a3 b0 b1 b2 b3 ⊢
    all_goals simp_all
  exact ⟨hopfFlatPlane.reorient ε, ⟨_, _, hm.reorient ε key⟩,
    PlaneDiagram.IsDiagramOf.reorient ⟨Grid.Diagram.hopfFlat, Grid.Diagram.isotopic_hopfLink_hopfFlat,
      hopfFlatPlane_isProjectionOf⟩ ε⟩

/-- **A link with a prime alternating diagram of two crossings is the Hopf link.**  It has two
components and is the Hopf link up to directions and numbering. -/
theorem IsDiagramOf.exists_unorientedEquivalent_hopfLink {n : ℕ} {o : P.Orientation}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hP : P.IsDiagramOf o L)
    (hp : P.IsPrime) (ha : P.IsAlternating) (h2 : P.numCrossings = 2) (hc : P.IsConnected) :
    ∃ h : n = 2, (h ▸ L).UnorientedEquivalent Knot.hopfLink := by
  have hl : P.loops = 0 := by
    rcases hc with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  obtain ⟨e, r, hv⟩ := (iso_iff _ _).1 (hp.iso_hopfCode ha h2 hl)
  -- the direction of `P`, pulled back to the code of the Hopf link
  let oh : Example.hopfCode.Orientation :=
    { out := fun d => o.out (hv.dartEquiv d)
      out_edge := fun d => by rw [← hv.edge_dartEquiv, o.out_edge]
      out_opp := fun d => by rw [← hv.opp_dartEquiv, o.out_opp]
      loopDir := fun i => i.elim0 }
  obtain ⟨ε, hε⟩ := exists_isDiagramOf_hopfLink_reorient oh
  obtain ⟨D, hD, hDL⟩ := hε
  have hmap : hv.mapOrientation oh = o := by
    have hout : (hv.mapOrientation oh).out = o.out := funext fun d => by
      obtain ⟨x, rfl⟩ := hv.dartEquiv.surjective d
      rw [IsIsoVia.mapOrientation_out]
    have hloop : ∀ o₁ o₂ : P.Orientation, o₁.out = o₂.out → o₁ = o₂ := by
      rintro ⟨f, a, b, g⟩ ⟨f', a', b', g'⟩ (rfl : f = f')
      have hg : g = g' := funext fun i => (Fin.elim0 (hl ▸ i))
      rw [hg]
    exact hloop _ _ hout
  have hP' : P.IsDiagramOf o (Knot.hopfLink.reorient ε) := ⟨D, hmap ▸ hv.presents hD, hDL⟩
  have hn : n = 2 := by
    have h1 := exists_isDiagramOf_iff_represents.1 ⟨o, hP⟩
    have h1' := exists_isDiagramOf_iff_represents.1 ⟨o, hP'⟩
    exact h1.numComponents_eq.symm.trans h1'.numComponents_eq
  subst hn
  refine ⟨rfl, ?_⟩
  have hiso := (isDiagramOf_iff_represents.1 hP).isIsotopic (isDiagramOf_iff_represents.1 hP')
  exact (Knot.Link.isIsotopicUnoriented_toPeriodOne_iff.1 hiso.isIsotopicUnoriented).trans
    (Knot.Link.unorientedEquivalent_reorient Knot.hopfLink ε).symm

end PD

end Diagram
