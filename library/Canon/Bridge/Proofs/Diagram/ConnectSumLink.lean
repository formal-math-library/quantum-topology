/-
A connected sum of codes is a diagram of a connected sum of links.
-/
import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Bridge.Proofs.Knot.PrimeLink
import Canon.Lemmas.Diagram.ConnectSumInherit
import Canon.Lemmas.Diagram.ConnectSumSplit
import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.SplicedLink

/-!
# A connected sum of codes is a diagram of a connected sum of links

With the slot `0` at the incoming lower end of every crossing, a connected sum of oriented codes
is a splice of the two codes at the arcs of the chosen darts.  A splice draws a connected sum.

## Main results

* `Diagram.PD.isSpliceVia_toLinkDiagram_connectSum`: the translation of a connected sum is a
  splice of the translations of the summands.
* `Diagram.PD.exists_isConnectedSum_of_iso_connectSum`: a link drawn by a connected sum of codes is
  a connected sum of links drawn by the summands.
-/

noncomputable section

open scoped Manifold

namespace Diagram

namespace PD

variable {A B : PD} {a : A.Dart} {b : B.Dart} {o₁ : A.Orientation} {o₂ : B.Orientation}
  (h : o₁.out a = o₂.out b)

/-- A crossing of the first summand is turned in the sum as it is in the summand. -/
theorem underInPos_connectSum_castAdd (c : A.Crossing) :
    (A.connectSum a B b).underInPos (o₁.connectSum o₂ h) (Fin.castAdd B.numCrossings c) =
      A.underInPos o₁ c := by
  simp only [underInPos, connectSum_oddOver_castAdd]
  erw [Orientation.connectSum_out_sumInl (c, 0), Orientation.connectSum_out_sumInl (c, 1)]

/-- A crossing of the second summand is turned in the sum as it is in the summand. -/
theorem underInPos_connectSum_natAdd (c : B.Crossing) :
    (A.connectSum a B b).underInPos (o₁.connectSum o₂ h) (Fin.natAdd A.numCrossings c) =
      B.underInPos o₂ c := by
  simp only [underInPos, connectSum_oddOver_natAdd]
  erw [Orientation.connectSum_out_sumInr (c, 0), Orientation.connectSum_out_sumInr (c, 1)]

/-- The slots of the first summand are slots of the sum. -/
theorem slotDart_connectSum_castAdd (x : A.Crossing × Fin 4) :
    (A.connectSum a B b).slotDart (o₁.connectSum o₂ h) (Fin.castAdd B.numCrossings x.1, x.2) =
      sumInl a b (A.slotDart o₁ x) :=
  Prod.ext rfl (congrArg (· + _) (underInPos_connectSum_castAdd h x.1))

/-- The slots of the second summand are slots of the sum. -/
theorem slotDart_connectSum_natAdd (x : B.Crossing × Fin 4) :
    (A.connectSum a B b).slotDart (o₁.connectSum o₂ h) (Fin.natAdd A.numCrossings x.1, x.2) =
      sumInr a b (B.slotDart o₂ x) :=
  Prod.ext rfl (congrArg (· + _) (underInPos_connectSum_natAdd h x.1))

/-- A crossing of the first summand keeps its sign. -/
theorem isPositiveAt_connectSum_castAdd (c : A.Crossing) :
    (A.connectSum a B b).isPositiveAt (o₁.connectSum o₂ h) (Fin.castAdd B.numCrossings c) =
      A.isPositiveAt o₁ c := by
  simp only [isPositiveAt, connectSum_oddOver_castAdd]
  erw [Orientation.connectSum_out_sumInl (c, 0), Orientation.connectSum_out_sumInl (c, 1)]

/-- A crossing of the second summand keeps its sign. -/
theorem isPositiveAt_connectSum_natAdd (c : B.Crossing) :
    (A.connectSum a B b).isPositiveAt (o₁.connectSum o₂ h) (Fin.natAdd A.numCrossings c) =
      B.isPositiveAt o₂ c := by
  simp only [isPositiveAt, connectSum_oddOver_natAdd]
  erw [Orientation.connectSum_out_sumInr (c, 0), Orientation.connectSum_out_sumInr (c, 1)]

/-- The translation of a connected sum of oriented codes is a splice of their translations. -/
theorem isSpliceVia_toLinkDiagram_connectSum :
    Canon.LinkDiagram.IsSpliceVia ((A.connectSum a B b).toLinkDiagram (o₁.connectSum o₂ h))
      (A.toLinkDiagram o₁) (B.toLinkDiagram o₂) finSumFinEquiv ((A.slotDart o₁).symm a)
      ((B.slotDart o₂).symm b) := by
  have hl : ∀ x : A.Crossing × Fin 4,
      (A.connectSum a B b).slotDart (o₁.connectSum o₂ h)
        (Canon.LinkDiagram.spliceSlot₁ (D := (A.connectSum a B b).toLinkDiagram (o₁.connectSum o₂ h))
          (D₁ := A.toLinkDiagram o₁) (D₂ := B.toLinkDiagram o₂) finSumFinEquiv x) =
        sumInl a b (A.slotDart o₁ x) := fun x => slotDart_connectSum_castAdd h x
  have hr : ∀ x : B.Crossing × Fin 4,
      (A.connectSum a B b).slotDart (o₁.connectSum o₂ h)
        (Canon.LinkDiagram.spliceSlot₂ (D := (A.connectSum a B b).toLinkDiagram (o₁.connectSum o₂ h))
          (D₁ := A.toLinkDiagram o₁) (D₂ := B.toLinkDiagram o₂) finSumFinEquiv x) =
        sumInr a b (B.slotDart o₂ x) := fun x => slotDart_connectSum_natAdd h x
  have ha : ∀ d, sumInl a b (A.slotDart o₁ ((A.slotDart o₁).symm d)) = sumInl a b d := fun d =>
    congrArg _ ((A.slotDart o₁).apply_symm_apply d)
  have hb : ∀ d, sumInr a b (B.slotDart o₂ ((B.slotDart o₂).symm d)) = sumInr a b d := fun d =>
    congrArg _ ((B.slotDart o₂).apply_symm_apply d)
  have he : ∀ x, (A.connectSum a B b).slotDart (o₁.connectSum o₂ h)
      (((A.connectSum a B b).toLinkDiagram (o₁.connectSum o₂ h)).edge x) =
        (A.connectSum a B b).edge ((A.connectSum a B b).slotDart (o₁.connectSum o₂ h) x) :=
    slotDart_toLinkDiagram_edge _ _
  have inj := ((A.connectSum a B b).slotDart (o₁.connectSum o₂ h)).injective
  refine ⟨fun c => isPositiveAt_connectSum_castAdd h c,
    fun c => isPositiveAt_connectSum_natAdd h c, ?_, ?_, fun x h1 h2 => ?_, fun x h1 h2 => ?_⟩
  · refine inj ((he _).trans ?_)
    rw [hl, ha, connectSum_edge_sumInl_self]
    exact ((hr _).trans (congrArg _ ((slotDart_toLinkDiagram_edge B o₂ _).trans
      (congrArg B.edge ((B.slotDart o₂).apply_symm_apply b))))).symm
  · refine inj ((he _).trans ?_)
    rw [hr, hb, connectSum_edge_sumInr_self]
    exact ((hl _).trans (congrArg _ ((slotDart_toLinkDiagram_edge A o₁ _).trans
      (congrArg A.edge ((A.slotDart o₁).apply_symm_apply a))))).symm
  · refine inj ((he _).trans ?_)
    refine (congrArg (A.connectSum a B b).edge (hl x)).trans ?_
    refine (connectSum_edge_sumInl_of_ne (fun e => h1 ?_) fun e => h2 ?_).trans
      ((hl _).trans (congrArg _ (slotDart_toLinkDiagram_edge A o₁ x))).symm
    · exact (A.slotDart o₁).eq_symm_apply.2 e
    · exact (A.slotDart o₁).injective (e.trans ((slotDart_toLinkDiagram_edge A o₁ _).trans
        (congrArg A.edge ((A.slotDart o₁).apply_symm_apply a))).symm)
  · refine inj ((he _).trans ?_)
    refine (congrArg (A.connectSum a B b).edge (hr x)).trans ?_
    refine (connectSum_edge_sumInr_of_ne (fun e => h1 ?_) fun e => h2 ?_).trans
      ((hr _).trans (congrArg _ (slotDart_toLinkDiagram_edge B o₂ x))).symm
    · exact (B.slotDart o₂).eq_symm_apply.2 e
    · exact (B.slotDart o₂).injective (e.trans ((slotDart_toLinkDiagram_edge B o₂ _).trans
        (congrArg B.edge ((B.slotDart o₂).apply_symm_apply b))).symm)

variable {n : ℕ} {P : PD} {o : P.Orientation}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- A link drawn by a code isomorphic to a connected sum of two codes, the first of them connected,
is, up to renumbering and reversing components, a connected sum of links drawn by the summands. -/
theorem exists_isConnectedSum_of_iso_connectSum (hA : A.IsConnected)
    (hi : (A.connectSum a B b).Iso P) (hP : P.IsDiagramOf o L) :
    ∃ (n₁ n₂ : ℕ) (oA : A.Orientation) (oB : B.Orientation)
      (l₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁)
      (l₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂)
      (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
      A.IsDiagramOf oA l₁ ∧ B.IsDiagramOf oB l₂ ∧ l₁.IsConnectedSum l₂ L' ∧
        L'.UnorientedEquivalent L := by
  obtain ⟨D, hp, hD⟩ := hP
  obtain ⟨o', ho'⟩ := hp.of_iso hi.symm
  obtain ⟨o₁, o₂, h, rfl⟩ := exists_orientation_connectSum_eq o'
  have hrep := (isDiagramOf_iff_represents (L := L)).1 ⟨D, ho', hD⟩
  have hloops : A.loops = 0 := (hA.loops_eq_zero_and_reflTransGen a.1).1
  obtain ⟨L₁, L₂, hL₁, hL₂, hsum⟩ :=
    (isSpliceVia_toLinkDiagram_connectSum h).exists_isConnectedSum (A.toLinkDiagram_isPlanar o₁)
      (B.toLinkDiagram_isPlanar o₂) hloops
      (by simp [connectSum_loops, hloops]) hrep
  obtain ⟨n₁, n₂, l₁, l₂, l, h₁, h₂, hl, hs⟩ := Knot.Link.exists_isConnectedSum_of_toPeriodOne hsum
  exact ⟨n₁, n₂, o₁, o₂, l₁, l₂, l, isDiagramOf_iff_represents.2 (hL₁.of_isIsotopic h₁),
    isDiagramOf_iff_represents.2 (hL₂.of_isIsotopic h₂), hs,
    hl.symm.equivalent.unorientedEquivalent⟩

end PD

end Diagram
