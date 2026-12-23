/-
Coloured comparisons of one drawn code differ by one unit.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.DottedBigon
import Canon.Bridge.Proofs.Export.LinkHom.FormalOfStates
import Canon.Bridge.Proofs.Export.LinkHom.StateEntries

/-!
# Coloured comparisons of one code differ by one unit

Two comparisons coloured by one colouring differ at each state by a unit, and by the same one at
both ends of an edge, since only zero kills the value of an edge.  A coloured comparison, read over
other coefficients, comes from a coloured comparison there.

## Main results

* `Export.exists_unit_iso_hom_eq`: two coloured comparisons differ by one unit;
* `Export.exists_formalComparison_baseChange`: a coloured comparison over other coefficients.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory
open ClarkMorrisonWalker (DisCob DisorientedSmoothing)
open BarNatan (OrientedTangleDiagram Cob3l cubeEdge)
open Canon.ClarkMorrisonWalker (FormalComparison plainFunctor UndottedDisorientedCob dottedMap)
open Canon.LinkHomology (PointColouring IsCanonicalColour)
open Canon.UnorientedVirtualTangleDiagram (edgeEntry stateSmoothing)

attribute [local instance]
  ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype

namespace Export

section units

variable {R : Type} [CommRing R] {ω : Rˣ} {D : Canon.LinkDiagram}
  {hD : (Canon.VirtualTangleDiagram.ofLinkDiagram D).IsPlanar} {k : PointColouring D}
  {κ κ' : FormalComparison (plainFunctor R ω) hD}

/-- At a state two coloured comparisons differ by a unit. -/
theorem exists_unit_iso_hom_eq_at (hω : (ω : R) ^ 2 = -1) {B : Finset (Fin D.numCrossings)}
    (hκ : κ.IsColouredAt k B) (hκ' : κ'.IsColouredAt k B) :
    ∃ u : Rˣ, (κ'.iso B).hom = (u : R) • (κ.iso B).hom := by
  obtain ⟨P, Q, h, -, w, hw⟩ := hκ
  obtain ⟨P', Q', h', ⟨w', hw'⟩, -⟩ := hκ'
  have hm : Canon.ClarkMorrisonWalker.IsColouredIso
      (Canon.ClarkMorrisonWalker.markCircle hD B) (Canon.ClarkMorrisonWalker.stateColour k B)
      P' Q :=
    ⟨h'.isUndotted_hom, h.isUndotted_inv, h'.eulerChar_hom, h.eulerChar_inv, h'.spans_hom,
      h.spans_inv, h'.isColouredBy_hom, h.isColouredBy_inv, h'.isLabelledBy_hom_iff,
      h.isLabelledBy_inv_iff⟩
  obtain ⟨c, hc⟩ := hm.exists_unit_comp (fun C => by
    obtain ⟨p, rfl⟩ := Canon.UnorientedVirtualTangleDiagram.closedCircleOf_surjective hD C
    obtain ⟨x, hx⟩ := Canon.ClarkMorrisonWalker.exists_liesOn B p
    exact ⟨x.map id Prod.fst, (Canon.ClarkMorrisonWalker.markCircle_map_fst x).trans
      (Canon.ClarkMorrisonWalker.stateCircle_eq hx)⟩) hω
    (subset_refl (Canon.ClarkMorrisonWalker.dottedNeckRelations R ω))
  have hpq : UndottedDisorientedCob.ofSurface (R := R) (ω := ω)
      (X := (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩)
      (Y := ⟨Canon.ClarkMorrisonWalker.disorientedSmoothing D B,
        Canon.ClarkMorrisonWalker.stateShift D B⟩) P' h'.isUndotted_hom ≫
      UndottedDisorientedCob.ofSurface
        (X := ⟨Canon.ClarkMorrisonWalker.disorientedSmoothing D B,
          Canon.ClarkMorrisonWalker.stateShift D B⟩)
        (Y := (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩) Q h.isUndotted_inv =
      (c : R) • 𝟙 _ := Subtype.ext hc
  refine ⟨w' * w * c, ?_⟩
  have e : (κ'.iso B).hom ≫ (κ.iso B).inv = ((w' * w * c : Rˣ) : R) • 𝟙 _ := by
    rw [hw', hw, Linear.smul_comp, Linear.comp_smul, hpq, smul_smul, smul_smul, Units.val_mul,
      Units.val_mul]
  calc (κ'.iso B).hom = ((κ'.iso B).hom ≫ (κ.iso B).inv) ≫ (κ.iso B).hom := by simp
    _ = _ := by rw [e, Linear.smul_comp, Category.id_comp]

/-- **Two coloured comparisons of one code differ by one unit.** -/
theorem exists_unit_iso_hom_eq (hω : (ω : R) ^ 2 = -1) (hκ : ∀ B, κ.IsColouredAt k B)
    (hκ' : ∀ B, κ'.IsColouredAt k B) :
    ∃ u : Rˣ, ∀ B, (κ'.iso B).hom = (u : R) • (κ.iso B).hom := by
  classical
  choose u hu using fun B => exists_unit_iso_hom_eq_at hω (hκ B) (hκ' B)
  refine ⟨u ∅, fun B => ?_⟩
  suffices h : ∀ B, u B = u ∅ by rw [hu B, h B]
  intro B
  induction B using Finset.induction_on with
  | empty => rfl
  | insert a B ha ih =>
    rw [← ih]
    have hcov : B ⋖ insert a B := Finset.covBy_insert ha
    have h₁ := κ'.map_edge B (insert a B)
    rw [hu, hu, Linear.comp_smul, Linear.smul_comp, ← κ.map_edge, ← sub_eq_zero,
      ← sub_smul] at h₁
    have h₂ : (plainFunctor R ω).map
        (((u (insert a B) : R) - u B) • edgeEntry R hD B (insert a B)) = 0 := by
      refine (cancel_mono (κ.iso (insert a B)).hom).1 ?_
      rw [Functor.map_smul, Linear.smul_comp, Limits.zero_comp]
      exact h₁
    have h₃ : dottedMap ((plainFunctor R ω).map
        (((u (insert a B) : R) - u B) • edgeEntry R hD B (insert a B))) = 0 := by
      rw [h₂, Canon.ClarkMorrisonWalker.dottedMap_zero]
    exact Units.ext (sub_eq_zero.1 (Canon.LinkHomology.eq_zero_of_smul_edgeEntry R hcov
      (Canon.ClarkMorrisonWalker.localValue_eq_zero_of_dottedMap _ h₃)))

/-- One unit between two comparisons, read backwards. -/
theorem iso_inv_eq_of_iso_hom_eq {u : Rˣ} (B : Finset (Fin D.numCrossings))
    (h : (κ'.iso B).hom = (u : R) • (κ.iso B).hom) :
    (κ'.iso B).inv = ((u⁻¹ : Rˣ) : R) • (κ.iso B).inv := by
  rw [← cancel_mono (κ'.iso B).hom, Iso.inv_hom_id, h, Linear.comp_smul, Linear.smul_comp,
    smul_smul, Iso.inv_hom_id, Units.mul_inv, one_smul]

end units

variable {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} {ω : Rˣ} {ω' : Sˣ}
  (X : OrientedTangleDiagram []) {hD : X.linkTangle.IsPlanar}
  {k : PointColouring (X.toCode.1.toLinkDiagram X.toCode.2)}

/-- An equation between a seamless reading and morphisms, read over other coefficients. -/
theorem map_conj_eq (hf : f ω = ω') {A B : Cob3l 0} {z : A ⟶ B}
    {U V : DisCob R ω}
    {e : (DisCob.of (DisorientedSmoothing.ofCircles B.smoothing.Loop) : DisCob R ω) ⟶ V}
    {e' : (DisCob.of (DisorientedSmoothing.ofCircles A.smoothing.Loop) : DisCob R ω) ⟶ U}
    {d : U ⟶ V} {d' : (disCobBaseChange hf).obj U ⟶ (disCobBaseChange hf).obj V}
    (h : plainHomRead R ω z ≫ e = e' ≫ d) (hd : (disCobBaseChange hf).map d = d') :
    plainHomRead S ω' z ≫ (disCobBaseChange hf).map e =
      (disCobBaseChange hf).map e' ≫ d' := by
  have hz : (disCobBaseChange hf).map (plainHomRead R ω z) = plainHomRead S ω' z :=
    ((congrArg (disCobBaseChange hf).map (seamlessCob_map_eq_plainHomRead z).symm).trans
      (disCobBaseChange_seamlessCob hf z)).trans (seamlessCob_map_eq_plainHomRead z)
  refine (congrArg (· ≫ _) hz.symm).trans ?_
  refine ((disCobBaseChange hf).map_comp _ _).symm.trans ?_
  rw [h, Functor.map_comp, hd]

/-- **A coloured comparison over other coefficients.** -/
theorem exists_formalComparison_baseChange (hω' : (ω' : S) ^ 2 = -1) (hf : f ω = ω')
    (hk : IsCanonicalColour (X.toCode.1.toLinkDiagram X.toCode.2)
      (Finset.univ.filter fun c => (X.toCode.1.toLinkDiagram X.toCode.2).isPositive c = false) k)
    (κ : FormalComparison (D := X.toCode.1.toLinkDiagram X.toCode.2) (plainFunctor R ω) hD)
    (hκ : ∀ B, κ.IsColouredAt k B) :
    ∃ κ' : FormalComparison (D := X.toCode.1.toLinkDiagram X.toCode.2) (plainFunctor S ω') hD,
      (∀ B, κ'.IsColouredAt k B) ∧
      ∀ s, stateComparisonIso X κ' s = (disCobBaseChange hf).mapIso (stateComparisonIso X κ s) := by
  refine exists_formalComparison_of_states X hω' hk
    (fun s => (disCobBaseChange hf).mapIso (stateComparisonIso X κ s)) (fun s t => ?_) fun s => ?_
  · have key := map_conj_eq hf (plainHomRead_comp_stateComparisonIso X κ s t)
      (d' := X.toCode.1.edgeMap X.toCode.2 S ω' s t)
    have e := disCobBaseChange_edgeMap hf X.toCode.1 X.toCode.2 s t
    exact key e
  · obtain ⟨Y, w, hw, hd, hdeg, hcol, hbij, hcell⟩ :=
      exists_colouredSurface_stateComparisonIso_hom X κ hk.toIsColoured s (hκ _)
    exact ⟨Y, Units.map f.toMonoidHom w, (congrArg (disCobBaseChange hf).map hw).trans
      ((disCobBaseChange_smul hf _ _).trans
        (congrArg (f w • ·) (disCobBaseChange_ofSurface hf Y))), hd, hdeg, hcol, hbij, hcell⟩

end Export

end
