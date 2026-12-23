import Canon.ClarkMorrisonWalker.MovieClass
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ReversedReadings
import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MovieDegrees

/-!
# Maps of degree zero of steps read by moves

A record of a link diagram has a planar code.  A step whose maps are read by a Reidemeister move
between relabellings has a homotopy equivalence made of two maps of degree zero, the forward one
being a map of the step.

## Main results

* `Export.isPlanar_linkTangle`;
* `Export.exists_degreeZero_homotopyEquiv_of_hasMoveStepReading`.
-/

noncomputable section

open CategoryTheory
open BarNatan (OrientedTangleDiagram MovieStep)
open Canon.LinkHomology (DressedStep ReidemeisterMove PointColouring)

namespace Export

/-- The code of a record of a link diagram is planar as a tangle code without ends. -/
theorem isPlanar_linkTangle (X : OrientedTangleDiagram []) : X.linkTangle.IsPlanar :=
  (Canon.UnorientedVirtualTangleDiagram.isPlanar_toUnorientedDiagram
    (C := (Canon.VirtualTangleDiagram.ofLinkDiagram
      X.linkCode).toUnorientedVirtualTangleDiagram)).1
    (Diagram.PD.toLinkDiagram_isPlanar _ _)

/-- A Reidemeister move that keeps left colourings has a map of degree zero and, for some map of
the move, an inverse map of degree zero. -/
theorem exists_degreeZero_moveMaps {S S' : Canon.LinkDiagram} (m : ReidemeisterMove S S')
    (hS : (Canon.VirtualTangleDiagram.ofLinkDiagram S).IsPlanar)
    (hS' : (Canon.VirtualTangleDiagram.ofLinkDiagram S').IsPlanar) {k : PointColouring S}
    {k' : PointColouring S'} (hk : S.IsLeftColouring k) (hk' : S'.IsLeftColouring k')
    (hkeep : m.KeepsColours k k')
    (h : Canon.ClarkMorrisonWalker.IsSquareZero GaussianInt
      Canon.ClarkMorrisonWalker.gaussianUnitI S)
    (h' : Canon.ClarkMorrisonWalker.IsSquareZero GaussianInt
      Canon.ClarkMorrisonWalker.gaussianUnitI S') :
    (∃ φ : Canon.ClarkMorrisonWalker.disorientedComplex S h ⟶
        Canon.ClarkMorrisonWalker.disorientedComplex S' h',
      m.IsDisorientedMoveMap φ ∧ Canon.ClarkMorrisonWalker.IsHomogeneous φ 0) ∧
      ∃ ψ : Canon.ClarkMorrisonWalker.disorientedComplex S' h' ⟶
          Canon.ClarkMorrisonWalker.disorientedComplex S h,
        m.IsDisorientedInverseMoveMap ψ ∧ Canon.ClarkMorrisonWalker.IsHomogeneous ψ 0 := by
  open Canon.ClarkMorrisonWalker in
  have hω : (gaussianUnitI : GaussianInt) ^ 2 = -1 := by decide
  have h2 : ∀ c : GaussianInt, 2 * c = 0 → c = 0 := fun c hc => by simpa using hc
  obtain ⟨κ, hκ⟩ := Canon.ClarkMorrisonWalker.exists_isComparisonAt hS hk.isCanonicalColour
  obtain ⟨κ', hκ'⟩ := Canon.ClarkMorrisonWalker.exists_isComparisonAt hS' hk'.isCanonicalColour
  cases m with
  | one M =>
    obtain ⟨φ, hφ, hd, hψ, -⟩ := Canon.ClarkMorrisonWalker.exists_moveMap_one_of_isColouredAt M
      (h := h) hω hκ.isColouredAt hκ'.isColouredAt hk.isCanonicalColour hk'.isCanonicalColour
      hkeep
    exact ⟨⟨φ, hφ, hd⟩, hψ⟩
  | two M =>
    obtain ⟨φ, hφ, hd, hψ, -⟩ := Canon.ClarkMorrisonWalker.exists_moveMap_two_of_isColouredAt M
      (h := h) h2 hω hκ.isColouredAt hκ'.isColouredAt hk.isCanonicalColour hk'.isCanonicalColour
      hkeep
    exact ⟨⟨φ, hφ, hd⟩, hψ⟩
  | three M =>
    obtain ⟨φ, hφ, hd, hψ⟩ := Canon.ClarkMorrisonWalker.exists_moveMap_three_of_isColouredAt
      (h := h) hω hκ.isColouredAt hκ'.isColouredAt hk.isCanonicalColour hk'.isCanonicalColour M
      hkeep
    exact ⟨⟨φ, hφ, hd⟩, hψ⟩
  | mirrorThree M =>
    obtain ⟨φ, hφ, hd, hψ⟩ :=
      Canon.ClarkMorrisonWalker.exists_moveMap_mirrorThree_of_isColouredAt
        (h := h) hω hκ.isColouredAt hκ'.isColouredAt hk.isCanonicalColour hk'.isCanonicalColour M
        hkeep
    exact ⟨⟨φ, hφ, hd⟩, hψ⟩

open ClarkMorrisonWalker in
/-- A step read by a Reidemeister move has a homotopy equivalence of two maps of degree zero whose
forward map is a map of the step. -/
theorem exists_degreeZero_homotopyEquiv_of_hasMoveStepReading {X Y : OrientedTangleDiagram []}
    {σ : MovieStep X Y} (h : HasMoveStepReading σ) :
    ∃ e : HomotopyEquiv (recordComplex GaussianInt gaussianI X)
        (recordComplex GaussianInt gaussianI Y),
      IsStepMap σ e.hom ∧
        IsHomogeneous e.hom (recordShifts GaussianInt gaussianI X)
          (recordShifts GaussianInt gaussianI Y) 0 ∧
        IsHomogeneous e.inv (recordShifts GaussianInt gaussianI Y)
          (recordShifts GaussianInt gaussianI X) 0 := by
  obtain ⟨S, S', pre, m, post, -, ho, ⟨c₁, c₂, e₁, hstep, e₂⟩, hmk, -⟩ :=
    h (isPlanar_linkTangle X) (isPlanar_linkTangle Y)
  have hl₁ := Canon.LinkHomology.isLeftColouring_of_comp_point pre
    X.isLeftColouring_leftColour e₁
  have hl₂ : S'.IsLeftColouring c₂ :=
    (funext e₂ : (fun p => Y.leftColour (post.point p)) = c₂) ▸
      Y.isLeftColouring_leftColour.comp_point post
  have hkeep : m.KeepsColours c₁ c₂ := hstep.keepsColours hl₁ hl₂ (by cases m <;> exact ho)
  have hS := Canon.LinkDiagram.SlidTriangle.isPlanar_of_relabelling pre.inverse
    (isPlanar_linkTangle X)
  have hS' := Canon.LinkDiagram.SlidTriangle.isPlanar_of_relabelling post (isPlanar_linkTangle Y)
  let sq := fun D => Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
    Canon.ClarkMorrisonWalker.gaussianUnitI D
  obtain ⟨⟨b, hb, hbd⟩, b', ⟨b₀, hb₀, ⟨H₁⟩, ⟨H₂⟩⟩, hbd'⟩ :=
    exists_degreeZero_moveMaps m hS hS' hl₁ hl₂ hkeep (sq S) (sq S')
  obtain ⟨a, ha, had⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel pre
    (sq _) (sq _)
  obtain ⟨c, hc, hcd⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel post
    (sq _) (sq _)
  obtain ⟨a', ha', had'⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel
    pre.inverse (sq _) (sq _)
  obtain ⟨c', hc', hcd'⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel
    post.inverse (sq _) (sq _)
  have hq := Canon.ClarkMorrisonWalker.quotient_map_eq_of_isDisorientedMoveMap m hS hS' hl₁ hl₂
    hkeep hb hb₀
  have hbb : (HomotopyCategory.quotient _ _).map b ≫ (HomotopyCategory.quotient _ _).map b' =
      𝟙 _ := by
    rw [hq, ← Functor.map_comp, HomotopyCategory.eq_of_homotopy _ _ H₁,
      CategoryTheory.Functor.map_id]
  have hbb' : (HomotopyCategory.quotient _ _).map b' ≫ (HomotopyCategory.quotient _ _).map b =
      𝟙 _ := by
    rw [hq, ← Functor.map_comp, HomotopyCategory.eq_of_homotopy _ _ H₂,
      CategoryTheory.Functor.map_id]
  have hFG := Canon.ClarkMorrisonWalker.quotient_map_reversed_comp
    (Canon.ClarkMorrisonWalker.relabelMap_comp_inverse pre ha ha')
    (Canon.ClarkMorrisonWalker.relabelMap_comp_inverse post hc hc') hbb
  have hGF := Canon.ClarkMorrisonWalker.quotient_map_reversed_comp
    (Canon.ClarkMorrisonWalker.relabelMap_comp_inverse post.inverse hc'
      (by rw [post.inverse_inverse]; exact hc))
    (Canon.ClarkMorrisonWalker.relabelMap_comp_inverse pre.inverse ha'
      (by rw [pre.inverse_inverse]; exact ha)) hbb'
  have hdeg : Canon.ClarkMorrisonWalker.IsHomogeneous (a ≫ b ≫ c) 0 := by
    simpa using had.comp (hbd.comp hcd)
  have hdeg' : Canon.ClarkMorrisonWalker.IsHomogeneous (c' ≫ b' ≫ a') 0 := by
    simpa using hcd'.comp (hbd'.comp had')
  refine ⟨⟨Diagram.PD.readChainMap (ω := gaussianI) (o := X.toCode.2) (o' := Y.toCode.2)
      (a ≫ b ≫ c),
    Diagram.PD.readChainMap (ω := gaussianI) (o := Y.toCode.2) (o' := X.toCode.2)
      (c' ≫ b' ≫ a'),
    (Homotopy.ofEq (Diagram.PD.readChainMap_comp _ _).symm).trans
      ((Diagram.PD.readHomotopy (ω := gaussianI) (HomotopyCategory.homotopyOfEq _ _
        ((Functor.map_comp _ _ _).trans (hFG.trans
          ((HomotopyCategory.quotient _ _).map_id _).symm)))).trans
        (Homotopy.ofEq Diagram.PD.readChainMap_id)),
    (Homotopy.ofEq (Diagram.PD.readChainMap_comp _ _).symm).trans
      ((Diagram.PD.readHomotopy (ω := gaussianI) (HomotopyCategory.homotopyOfEq _ _
        ((Functor.map_comp _ _ _).trans (hGF.trans
          ((HomotopyCategory.quotient _ _).map_id _).symm)))).trans
        (Homotopy.ofEq Diagram.PD.readChainMap_id))⟩,
    hmk _ ⟨a, b, c, ha, hb, hc, rfl⟩, ?_, ?_⟩
  · exact Diagram.PD.isHomogeneous_readChainMap hdeg
  · exact Diagram.PD.isHomogeneous_readChainMap hdeg'

end Export

end
