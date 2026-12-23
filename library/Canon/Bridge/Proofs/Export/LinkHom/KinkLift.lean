/-
The map of a first move inside a diagram as a lift of the formal one.
-/
import Canon.Bridge.Proofs.BarNatan.KinkStep
import Canon.Bridge.Proofs.ClarkMorrisonWalker.KinkChain
import Canon.Bridge.Proofs.Export.LinkHom.BigonMoveLift
import Canon.Bridge.Proofs.Export.LinkHom.RelabelComparison
import Canon.ClarkMorrisonWalker.Homogeneous
import Canon.ClarkMorrisonWalker.MovieClass
import Canon.ClarkMorrisonWalker.StepMap
import Canon.Lemmas.ClarkMorrisonWalker.KinkSplit
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MovieChangeRing
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.FirstMoveMaps

/-!
# The map of a first move inside a diagram

Let the codes of the diagrams before and after a curl is put in have coloured comparisons whose
colours agree at the move.  Carried to the renumbered codes, they make the first move there have
one map, a unit times what they make of the formal one.  Between the renumberings this is the one
map of the step, so this map has degree zero, a homotopy inverse of degree zero, and is one unit
times what the comparisons make of the formal entries of the step.

## Main results

* `Export.exists_kinkMap_of_isColouredAt`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace Export

open CategoryTheory ClarkMorrisonWalker
open BarNatan
open BarNatan.ArcDiagram BarNatan.OrientedPlanarArcCode
open BarNatan.OrientedTangleDiagram (kink strand codeEntry)
open Canon.LinkHomology (MarkedPoint PointColouring IsCanonicalColour ReidemeisterMove)
open Canon.LinkHomology.MovieStep (relabelEntry disorientedRelabelEntry)
open Canon.VirtualTangleDiagram (ofLinkDiagram)
open Canon.ClarkMorrisonWalker (FormalComparison plainFunctor dottedMap mapEntry disorientedComplex)

/-- The entries of a lift of the formal map of a first move. -/
theorem mapEntry_lift_one {R : Type} [CommRing R] {ω : Rˣ} {D D' : Canon.LinkDiagram}
    {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
    (M : Canon.LinkHomology.ReidemeisterOneData D D')
    (κ : FormalComparison (plainFunctor R ω) hD) (κ' : FormalComparison (plainFunctor R ω) hD')
    {h : Canon.ClarkMorrisonWalker.IsSquareZero R ω D}
    {h' : Canon.ClarkMorrisonWalker.IsSquareZero R ω D'} {φ₀ : _}
    (hφ₀ : (ReidemeisterMove.one M).IsFormalMoveMap R hD hD' φ₀)
    (hφ : (ReidemeisterMove.one M).IsDisorientedMoveMap (κ.lift κ' (h := h) (h' := h') φ₀))
    (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)) :
    mapEntry (κ.lift κ' (h := h) (h' := h') φ₀) B B' =
      κ.entry κ' (M.formalEntry R hD hD' B B') := by
  by_cases e : B' = Canon.ClarkMorrisonWalker.KinkPoints.kinkState M B
  · subst e
    exact (dif_pos (Canon.ClarkMorrisonWalker.KinkPoints.stateHeight_kinkState M B)).trans
      ((κ.lift_f_apply κ' φ₀ _ _ _).trans (congrArg (κ.entry κ') (hφ₀ _ ⟨B, rfl⟩
        ⟨_, Canon.ClarkMorrisonWalker.KinkPoints.stateHeight_kinkState M B⟩)))
  · rw [Canon.ClarkMorrisonWalker.KinkPoints.formalEntry_eq_zero_of_ne R M e, κ.entry_zero]
    exact (Canon.ClarkMorrisonWalker.KinkPoints.mapEntry_of_isDisorientedMoveMap M hφ B).2 B' e

variable {d : ℕ} {ss : Fin d → List Bool} {b a : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (strand a) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (strand a) T))) ≃
    D.SeamLoop (withActive (strand a) T))
  (hJ : D.IsRegionGluing (withActive (strand a) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (kink b a) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (kink b a) T))) ≃
    D.SeamLoop (withActive (kink b a) T))
  (hJ' : D.IsRegionGluing (withActive (kink b a) T) J')
  {R : Type} [CommRing R] {ω : Rˣ}
  {hX : (D.composite (withActive (strand a) T) J ν hJ).linkTangle.IsPlanar}
  {hY : (D.composite (withActive (kink b a) T) J' ν' hJ').linkTangle.IsPlanar}

/-- **Putting a curl in has one map, of degree zero and with an inverse of degree zero, a unit
times what coloured comparisons make of the formal map of the step.** -/
theorem exists_kinkMap_of_isColouredAt (hω : (ω : R) ^ 2 = -1)
    {k : PointColouring (D.composite (withActive (strand a) T) J ν hJ).linkCode}
    {k' : PointColouring (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode}
    (hk : IsCanonicalColour (D.composite (withActive (strand a) T) J ν hJ).linkCode
      (Finset.univ.filter fun c =>
        (D.composite (withActive (strand a) T) J ν hJ).linkCode.isPositive c = false) k)
    (hk' : IsCanonicalColour (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode
      (Finset.univ.filter fun c =>
        (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode.isPositive c = false) k')
    (hkk : ∀ p, k' (D.kinkImage T J ν hJ J' ν' hJ' p) = k p)
    (κ : FormalComparison (D := (D.composite (withActive (strand a) T) J ν hJ).linkCode)
      (plainFunctor R ω) hX)
    (κ' : FormalComparison (D := (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode)
      (plainFunctor R ω) hY)
    (hκ : ∀ B, κ.IsColouredAt k B) (hκ' : ∀ B, κ'.IsColouredAt k' B) :
    ∃ φ : recordComplex R ω (D.composite (withActive (strand a) T) J ν hJ) ⟶
        recordComplex R ω (D.composite (withActive (kink b a) T) J' ν' hJ'),
      (∀ φ', IsStepMap (.act D (.r1Inv b a) T J ν hJ J' ν' hJ') φ' ↔ φ' = φ) ∧
      IsHomogeneous φ (recordShifts R ω _) (recordShifts R ω _) 0 ∧
      (∃ ψ, IsStepMap (.act D (.r1 b a) T J' ν' hJ' J ν hJ) ψ ∧
        IsHomogeneous ψ (recordShifts R ω _) (recordShifts R ω _) 0) ∧
      ∃ v : Rˣ, ∀ s t, recordHom R ω _ _ s t (chainEntry φ s t) = dottedMap ((v : R) •
        κ.entry κ' ((Canon.BarNatan.UndottedCob.changeRing (Int.castRingHom R) 0).map
          (codeEntry hX hY (D.actEntry (BarNatan.LocalStep.r1Inv b a).entry T J ν hJ J' ν' hJ'
            s t)))) := by
  set M := D.kinkData T J ν hJ J' ν' hJ'
  set C := D.circleRelabelling T J ν hJ J' ν' hJ'
  set O := D.orderBack T J ν hJ J' ν' hJ'
  have hS : (ofLinkDiagram (D.kinkCode T J ν hJ J' ν' hJ')).IsPlanar :=
    D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY
  obtain ⟨κ₁, hκ₁, hrel₁⟩ := exists_formalComparison_to_relabelling hω C hk κ hκ hX
  obtain ⟨κ₂, hκ₂, hrel₂⟩ := exists_formalComparison_of_relabelling hω O hk' κ' hκ' hS
  have hk₁ := isCanonicalColour_comp_point C.inverse hk
  have hk₂ := isCanonicalColour_comp_point O hk'
  have hkeep : ∀ p, k' (O.point (M.curlPoint p)) = k (C.inverse.point p) := fun p => by
    refine Eq.trans ?_ (hkk _)
    show _ = k' (O.point (M.curlPoint (C.point (C.inverse.point p))))
    rw [C.point_point_inverse]
  let sq := fun L => Canon.ClarkMorrisonWalker.isSquareZero R ω L
  obtain ⟨φ₁, hφ₁, hd₁, ⟨ψ₁, hψ₁, hdψ⟩, huniq, v, φ₀, hφ₀, hlift⟩ :=
    κ₁.exists_moveMap_one_of_kinkEntries M κ₂ (h := sq _) (h' := sq _) hω
      (fun _ _ _ _ hx => Canon.ClarkMorrisonWalker.plainFunctor_map_mem_ofEulerChar hx) fun B => by
        obtain ⟨P, Q, hP, hhom, -⟩ := hκ₁ B
        obtain ⟨P', Q', hP', -, hinv⟩ :=
          hκ₂ (Canon.ClarkMorrisonWalker.KinkPoints.kinkState M B)
        exact κ₁.exists_unit_entry_formalEntry_one M κ₂ hω hk₁ hk₂ hkeep hP hP' hhom hinv
  obtain ⟨φ₁', hφ₁', H₁, H₂⟩ := hψ₁
  obtain rfl : φ₁' = φ₁ := huniq _ hφ₁'
  obtain ⟨H₁⟩ := H₁
  obtain ⟨H₂⟩ := H₂
  obtain ⟨ρ, hρ, hρd⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel
    (R := R) (ω := ω) C (sq _) (sq _)
  obtain ⟨ρ', hρ', hρd'⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel
    (R := R) (ω := ω) O (sq _) (sq _)
  obtain ⟨σ, hσ, hσd⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel
    (R := R) (ω := ω) C.inverse (sq _) (sq _)
  obtain ⟨σ', hσ', hσd'⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel
    (R := R) (ω := ω) O.inverse (sq _) (sq _)
  have hρσ := Canon.ClarkMorrisonWalker.relabelMap_comp_inverse C hρ hσ
  have hσρ := Canon.ClarkMorrisonWalker.relabelMap_comp_inverse C.inverse hσ
    (by rw [C.inverse_inverse]; exact hρ)
  have hρσ' := Canon.ClarkMorrisonWalker.relabelMap_comp_inverse O hρ' hσ'
  have hσρ' := Canon.ClarkMorrisonWalker.relabelMap_comp_inverse O.inverse hσ'
    (by rw [O.inverse_inverse]; exact hρ')
  have hiff : ∀ φ', IsStepMap (.act D (.r1Inv b a) T J ν hJ J' ν' hJ') φ' ↔
      φ' = Diagram.PD.readChainMap (ρ ≫ φ₁' ≫ ρ') := fun φ' =>
    (and_iff_right hω).trans ((isKinkMap_iff_isActEntry D T J ν hJ J' ν' hJ' hω).trans
      (forall_isActEntry_kink_iff D T J ν hJ J' ν' hJ' hρ hφ₁ hρ' φ'))
  refine ⟨_, hiff, Diagram.PD.isHomogeneous_readChainMap (by simpa using hρd.comp (hd₁.comp hρd')),
    ⟨Diagram.PD.readChainMap (σ' ≫ ψ₁ ≫ σ), ⟨hω, ?_⟩,
      Diagram.PD.isHomogeneous_readChainMap (by simpa using hσd'.comp (hdψ.comp hσd))⟩,
    v, fun s t => ?_⟩
  · refine ⟨⟨_, Diagram.PD.readChainMap (ρ ≫ φ₁' ≫ ρ'),
      (Homotopy.ofEq (Diagram.PD.readChainMap_comp _ _).symm).trans
        ((Diagram.PD.readHomotopy ((Homotopy.ofEq ?_).trans
          (((H₂.compRight ρ').compLeft σ').trans (Homotopy.ofEq ?_)))).trans
          (Homotopy.ofEq Diagram.PD.readChainMap_id)),
      (Homotopy.ofEq (Diagram.PD.readChainMap_comp _ _).symm).trans
        ((Diagram.PD.readHomotopy ((Homotopy.ofEq ?_).trans
          (((H₁.compRight σ).compLeft ρ).trans (Homotopy.ofEq ?_)))).trans
          (Homotopy.ofEq Diagram.PD.readChainMap_id))⟩, rfl, ((hiff _).2 rfl).2⟩
    · simp only [Category.assoc, reassoc_of% hσρ]
    · simpa only [Category.id_comp] using hσρ'
    · simp only [Category.assoc, reassoc_of% hρσ']
    · simpa only [Category.id_comp] using hρσ
  · rw [recordHom_chainEntry_readChainMap, Canon.ClarkMorrisonWalker.mapEntry_dressed C O φ₁' hρ
      hρ']
    refine congrArg dottedMap ?_
    rw [hlift] at hφ₁ ⊢
    rw [mapEntry_lift_one M κ₁ (κ₂.scale v) hφ₀ hφ₁, κ₁.entry_scale κ₂, Linear.smul_comp,
      Linear.comp_smul]
    refine congrArg ((v : R) • ·) ?_
    have himg : ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t).image
        O.crossing.symm = ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t).image
          (D.kinkOrder T J ν hJ J' ν' hJ').symm := rfl
    have hback : (((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t).image
        (D.kinkOrder T J ν hJ J' ν' hJ').symm).image O.crossing =
          (D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t :=
      (Finset.image_image ..).trans ((Finset.image_congr fun x _ =>
        Equiv.apply_symm_apply _ x).trans Finset.image_id)
    have hC : ((D.composite (withActive (strand a) T) J ν hJ).stateSet s).image C.crossing =
        (D.composite (withActive (strand a) T) J ν hJ).stateSet s := Finset.image_id
    have h₁ := hrel₁ ((D.composite (withActive (strand a) T) J ν hJ).stateSet s)
    have h₂ := hrel₂ (((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t).image
      (D.kinkOrder T J ν hJ J' ν' hJ').symm)
    rw [hback] at h₂
    refine (congrArg₂ (fun x y => x ≫ _ ≫ y) h₁ h₂).trans ?_
    rw [← FormalComparison.entry_comp, ← FormalComparison.entry_comp]
    refine congrArg (κ.entry κ') ?_
    rw [← codeEntry_actEntry_r1Inv D T J ν hJ J' ν' hJ' hX hY s t, Functor.map_comp,
      Functor.map_comp, Canon.LinkHomology.changeRing_formalEntry_one]
    rw [changeRing_relabelEntry, changeRing_relabelEntry]
    have key : ∀ {B B' : Finset _} {B₂ : Finset _} (_ : B' = B) {W : Canon.BarNatan.UndottedCob R 0}
        (x : (⟨Canon.UnorientedVirtualTangleDiagram.stateSmoothing hS B₂⟩ :
          Canon.BarNatan.UndottedCob R 0) ⟶ W),
        relabelEntry R hX hX C B B' ≫ M.formalEntry R hX hS B' B₂ ≫ x =
          relabelEntry R hX hX C B B ≫ M.formalEntry R hX hS B B₂ ≫ x := by
      intro B B' B₂ h W x
      subst h
      rfl
    exact key hC _

end Export

end
