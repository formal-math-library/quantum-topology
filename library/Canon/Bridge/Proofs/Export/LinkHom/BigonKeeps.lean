/-
Colourings that agree along the joins of a second move are kept by it.
-/
import Canon.Bridge.Proofs.BarNatan.DrawnColour
import Canon.Bridge.Proofs.BarNatan.TriangleFootprint
import Canon.Bridge.Proofs.ClarkMorrisonWalker.BigonJoins
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ColourKeeps

/-!
# Colourings that agree along the joins of a second move

Canonical colourings of the codes of the two diagrams of a step that creates a bigon that agree at
joined points take one value at a point and at its copy, so the second move of the codes keeps
them.

## Main results

* `Export.apply_keptPoint_of_bigonActJoin`: the colour at a copy;
* `Export.keepsColours_of_bigonActJoin`: the move keeps the colours.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace Export

open BarNatan BarNatan.OrientedPlanarArcCode
open BarNatan.OrientedTangleDiagram (bigon parallel)
open ClarkMorrisonWalker (bigonActJoin)
open Canon.ClarkMorrisonWalker (cutSetoid orientedPartner)
open Canon.LinkHomology (IsCanonicalColour IsColoured PointColouring ReidemeisterMove)
open Canon.VirtualTangleDiagram (ofLinkDiagram)

/-- A colouring at the oriented resolution has one colour on each cut strand. -/
theorem apply_eq_of_cutSetoid {E : Canon.LinkDiagram} {k : PointColouring E}
    (hk : IsColoured E (Finset.univ.filter fun i => E.isPositive i = false) k)
    {P : Fin E.numCrossings → Prop} {p q} (h : cutSetoid E P p q) : k p = k q := by
  induction h with
  | rel a b h =>
    obtain ⟨x, rfl, rfl | ⟨-, rfl⟩⟩ := h
    · exact (hk.edge x).symm
    · exact (hk.smoothPartner x).symm
  | refl a => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

variable {d : ℕ} {ss : Fin d → List Bool} {a c : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (parallel a c) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (parallel a c) T))) ≃
    D.SeamLoop (withActive (parallel a c) T))
  (hJ : D.IsRegionGluing (withActive (parallel a c) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (bigon a c) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (bigon a c) T))) ≃
    D.SeamLoop (withActive (bigon a c) T))
  (hJ' : D.IsRegionGluing (withActive (bigon a c) T) J')
  {k : PointColouring (D.flatComposite T J ν hJ).linkCode}
  {k' : PointColouring (D.bigonComposite T J' ν' hJ').linkCode}
  (hk : IsCanonicalColour _
    (Finset.univ.filter fun i => (D.flatComposite T J ν hJ).linkCode.isPositive i = false) k)
  (hk' : IsCanonicalColour _
    (Finset.univ.filter fun i => (D.bigonComposite T J' ν' hJ').linkCode.isPositive i = false) k')
  (hjoin : ∀ P Q, bigonActJoin D T J ν hJ J' ν' hJ' (Sum.inl P) (Sum.inr Q) → k' Q = k P)
include hk hk' hjoin

/-- **A point and its copy have one colour.** -/
theorem apply_keptPoint_of_bigonActJoin (p) : k' (D.keptPoint T J ν hJ J' ν' hJ' p) = k p := by
  let B : Finset (Fin (D.flatComposite T J ν hJ).numCrossings) :=
    Finset.univ.filter fun i => (D.flatComposite T J ν hJ).linkCode.isPositive i = false
  let B' : Finset (Fin (D.bigonComposite T J' ν' hJ').numCrossings) :=
    Finset.univ.filter fun i => (D.bigonComposite T J' ν' hJ').linkCode.isPositive i = false
  have hreg : Canon.ClarkMorrisonWalker.regionPoints B B'
      (bigonActJoin D T J ν hJ J' ν' hJ') ≤ Setoid.ker (Sum.elim k k') := by
    refine Canon.ClarkMorrisonWalker.regionPoints_le_iff.2 ⟨?_, ?_, ?_⟩
    · exact ⟨fun x => (hk.edge x).symm, fun x _ => (hk.smoothPartner x).symm⟩
    · exact ⟨fun x => (hk'.edge x).symm, fun x _ => (hk'.smoothPartner x).symm⟩
    · rintro (P | P) (Q | Q) h
      · rcases h with ⟨u, v, z, -, hq, -, -⟩ | ⟨x, -, hq⟩ | ⟨_, _, hf, -, -⟩
        exacts [absurd hq Sum.inl_ne_inr, absurd hq Sum.inl_ne_inr, hf.elim]
      · exact (hjoin P Q h).symm
      · rcases h with ⟨u, v, z, hp, -, -, -⟩ | ⟨x, hp, -⟩ | ⟨_, _, hf, -, -⟩
        exacts [absurd hp Sum.inr_ne_inl, absurd hp Sum.inr_ne_inl, hf.elim]
      · rcases h with ⟨u, v, z, hp, -, -, -⟩ | ⟨x, hp, -⟩ | ⟨_, _, hf, -, -⟩
        exacts [absurd hp Sum.inr_ne_inl, absurd hp Sum.inr_ne_inl, hf.elim]
  have houter := D.isOuter_keptPoint T J ν hJ J' ν' hJ' p
  obtain ⟨P, hP⟩ := Canon.ClarkMorrisonWalker.exists_bigonJoin houter
  have hlink : ClarkMorrisonWalker.bigonLink D T J ν hJ J' ν' hJ' (Sum.inl P)
      (Sum.inr (D.keptPoint T J ν hJ J' ν' hJ' p)) := hP
  obtain ⟨P', Q', e, e', -, hs⟩ :=
    ClarkMorrisonWalker.exists_of_bigonLink D T J ν hJ J' ν' hJ' (B := B) hlink
  obtain rfl := Sum.inl_injective e
  obtain rfl := Sum.inr_injective e'
  have h₁ : k P = k' (D.keptPoint T J ν hJ J' ν' hJ' p) :=
    hreg (ClarkMorrisonWalker.regionPoints_of_bigonLink D T J ν hJ J' ν' hJ' hlink)
  exact h₁.symm.trans (apply_eq_of_cutSetoid hk.toIsColoured
    (Quotient.exact ((D.strandBelow_keptPoint T J ν hJ J' ν' hJ' B p).symm.trans hs)).symm)

/-- **The second move of the codes keeps the colourings.** -/
theorem keepsColours_of_bigonActJoin :
    (ReidemeisterMove.two (D.bigonTwoData T J ν hJ J' ν' hJ')).KeepsColours k fun p =>
      k' (((D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
        (D.bigonLast T J ν hJ J' ν' hJ')).point p) := by
  set N := (D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
    (D.bigonLast T J ν hJ J' ν' hJ')
  set M := D.bigonTwoData T J ν hJ J' ν' hJ'
  have hl : (D.flatComposite T J ν hJ).linkCode.IsLeftColouring k := hk.isLeftColouring
  have hl' := (hk'.isLeftColouring.comp_point N).isCanonicalColour
  have hid : ∀ p, k' (N.point (M.identify p)) = k p := fun p => by
    refine Eq.trans (congrArg k' ?_)
      (apply_keptPoint_of_bigonActJoin D T J ν hJ J' ν' hJ' hk hk' hjoin p)
    refine (congrArg N.point (D.mapPoint_bigonTwoData T J ν hJ J' ν' hJ' p)).trans ?_
    rcases D.keptPoint T J ν hJ J' ν' hJ' p with ⟨e, u⟩ | e
    · exact congrArg Sum.inl (Prod.ext (Equiv.symm_apply_apply _ e) rfl)
    · rfl
  intro S hS p q hq hpq
  have hB := hl.isCanonicalColour.eq_of_isColoured hS
  obtain ⟨l, hl₁, hlq⟩ := M.exists_straight_colouring hl'
  have hmem : insert M.crossingB ((ofLinkDiagram (D.bigonCode T J ν hJ J' ν' hJ')).orientedLayer.1
      |>.erase M.crossingA) =
      M.liftState (ofLinkDiagram (D.flatComposite T J ν hJ).linkCode).orientedLayer.1 := by
    have hold : ∀ i, M.old i ∈ (ofLinkDiagram
        (D.bigonCode T J ν hJ J' ν' hJ')).orientedLayer.1 ↔
        i ∈ (ofLinkDiagram (D.flatComposite T J ν hJ).linkCode).orientedLayer.1 :=
      fun i => hl.isCanonicalColour.mem_iff_mem hl' fun u => hid (Sum.inl (i, u))
    have hab := M.mem_crossingA_iff hl'
    ext i
    by_cases ha : i = M.crossingA
    · subst ha; simp [M.crossingA_not_mem_liftState, M.crossingA_ne_crossingB]
    by_cases hb : i = M.crossingB
    · subst hb; simp [M.liftState_eq]
    obtain ⟨i, rfl⟩ := M.exists_old_of_ne ha hb
    simp [M.old_mem_liftState, ha, hb, hold]
  have hl₂ : IsColoured _ (M.liftState S) l :=
    (congrArg (IsColoured _ · l) (hmem.trans (congrArg M.liftState hB).symm)).mp hl₁
  have hinner : ∀ p, ¬ M.IsInnerPoint (M.identify p) := fun p => by
    show ¬ M.IsInnerPoint (Canon.LinkHomology.mapPoint M.old M.freeCircle p)
    rw [D.mapPoint_bigonTwoData T J ν hJ J' ν' hJ' p]
    exact D.isOuter_keptPoint T J ν hJ J' ν' hJ' p
  exact (hlq q hq).symm.trans ((Canon.ClarkMorrisonWalker.eq_of_markedCircle_eq l hl₂.edge
    hl₂.smoothPartner hpq.symm).trans ((hlq _ (hinner p)).trans (hid p)))

end Export

end
