import Canon.CobordismSingularities.Proofs.Excision.LowerForget
import Canon.CobordismSingularities.Structured.Proofs.Excision.BandKan
import Canon.CobordismSingularities.Structured.Proofs.Excision.BandPush
import Canon.CobordismSingularities.Structured.Proofs.Excision.LowerWide
import Canon.CobordismSingularities.Structured.Proofs.Excision.Product

/-!
# Forgetting the band of structured configurations without deepest stratum

A push of the top radial moves the structured configurations above a distance from the wall, with
their band, above the distance one, and never brings a point nearer to the wall.  So the steps of
the chains of distances are local, with and without bands.  Above the distance one forgetting the
band is an isomorphism, so it is an equivalence on all configurations without deepest stratum,
that is on the lower part of the configurations with a band.

## Main results

* `CobordismSingularities.Structured.Excision.isExcisionClass_lowerBandSub`: the class.
* `CobordismSingularities.Structured.Excision.isEquivFor_forget_lower`: forgetting the band
  without deepest stratum is an equivalence.
* `CobordismSingularities.Structured.Excision.lowerBand_eq`: this is the lower part of the band.
* `CobordismSingularities.Structured.Excision.isEquivFor_forget_lowerBand`: the same on that part.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value)
open CobordismLow.DimensionOne (pullField)
open CobordismProgram.Retract (IsEquivFor)
open CobordismSingularities.Excision (coordPart forgetWeight anyWeight aboveSub aboveIn pushPoint
  valueSetSub isLocal_above_zero_le isLocal_aboveIn_le_succ isWeakEquivalence_aboveIn_le
  aboveIn_le_succ IsExcisionClass)

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k : ℕ} (X : ConfigShape n (k + 1)) (hk : k + 1 ≤ n)
  (hW : HasGluedSmoothWalls X) (hX : HasGluedCollarWalls X)

include hW hX in
/-- **The configurations with a band without deepest stratum form a class for excision.** -/
theorem isExcisionClass_lowerBandSub : IsExcisionClass (lowerBandSub X) :=
  IsExcisionClass.of_glued (IsGlued.inter (isGlued_bandedSub X hX)
    (isGlued_anyWeight _ (isGlued_lowerSub X hW)))
    (CobordismSingularities.Excision.IsRestrictionClosed.inter (isRestrictionClosed_bandedSub X)
      (isRestrictionClosed_anyWeight _ (isRestrictionClosed_lowerSub X)))

include hk hW in
/-- The steps without bands are local. -/
theorem isLocal_aboveIn_lower_le_succ (j : ℕ) :
    Local.IsLocal (Local.Sub.homOfLE (aboveIn_le_succ (lowerSub X) j)) := by
  refine isLocal_aboveIn_le_succ (fun i hle ↦ Local.isLocal_of_levelwise fun d ↦
    isWeakEquivalence_aboveIn_le (isExcisionClass_lowerSub X hW)
      (fun x g ↦ pushField (x : StructuredFamily (fieldStructure (configType X)) _ _ _) g)
      (fun {d L x} g _ hx ↦ ⟨IsConfig.pushField hk hx.1 g, fun p ↦ ?_⟩)
      (fun x g ↦ total_pushField _ g) (fun {d L L'} f x g ↦ ?_)
      (fun g hg _ ↦ pushField_eq_self _ g hg) hle d) j
  · obtain ⟨q, hq, hpq⟩ := (total_pushField
      (x : StructuredFamily (fieldStructure (configType X)) _ _ _) g).subset p.2
    obtain ⟨p', hp'⟩ := p
    obtain rfl : pushPoint g q = p' := hpq
    exact (congrArg codim (value_pushField
      (x : StructuredFamily (fieldStructure (configType X)) _ _ _) g ⟨q, hq⟩ hp')).trans_le
      (hx.2 ⟨q, hq⟩)
  · exact ((Stage.fieldPullbacks (configType X)).pull_map f.unop _).symm.trans <|
      (pullField_pushField (x : StructuredFamily (fieldStructure (configType X)) _ _ _) g
        (TopologicalSimplex.map f.unop)).trans <|
      congrArg (fun y : StructuredFamily (fieldStructure (configType X)) _ _ _ ↦
        pushField y (g.pull (TopologicalSimplex.map f.unop)))
        ((Stage.fieldPullbacks (configType X)).pull_map f.unop x)

include hk hW hX in
/-- The steps with bands are local. -/
theorem isLocal_aboveIn_lowerBand_le_succ (j : ℕ) :
    Local.IsLocal (Local.Sub.homOfLE (aboveIn_le_succ (lowerBandSub X) j)) := by
  refine isLocal_aboveIn_le_succ (fun i hle ↦ Local.isLocal_of_levelwise fun d ↦
    isWeakEquivalence_aboveIn_le (isExcisionClass_lowerBandSub X hW hX)
      (fun x g ↦ pushBand (x : StructuredFamily (fieldStructure (bandType X)) _ _ _) g)
      (fun {d L x} g hg hx ↦ ?_) (fun x g ↦ total_pushBand _ g) (fun {d L L'} f x g ↦ ?_)
      (fun g hg hx ↦ IsBand.pushBand_eq_self hx.1 hg) hle d) j
  · refine ⟨IsBand.pushBand hx.1 hg, IsConfig.pushField hk hx.2.1 g, fun p ↦ ?_⟩
    obtain ⟨q, hq, hpq⟩ := (total_pushBand
      (x : StructuredFamily (fieldStructure (bandType X)) _ _ _) g).subset p.2
    obtain ⟨p', hp'⟩ := p
    obtain rfl : pushPoint g q = p' := hpq
    exact (congrArg (fun v : (bandType X).Value ↦ codim v.1) (value_pushBand
      (x : StructuredFamily (fieldStructure (bandType X)) _ _ _) g ⟨q, hq⟩ hp')).trans_le
      (hx.2.2 ⟨q, hq⟩)
  · exact ((Stage.fieldPullbacks (bandType X)).pull_map f.unop _).symm.trans <|
      (pullField_pushBand (x : StructuredFamily (fieldStructure (bandType X)) _ _ _) g
        (TopologicalSimplex.map f.unop)).trans <|
      congrArg (fun y : StructuredFamily (fieldStructure (bandType X)) _ _ _ ↦
        pushBand y (g.pull (TopologicalSimplex.map f.unop)))
        ((Stage.fieldPullbacks (bandType X)).pull_map f.unop x)

include hk hW hX in
/-- **Forgetting the band without deepest stratum.** It is an equivalence for a target. -/
theorem isEquivFor_forget_lower {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : Local.IsTarget C) :
    IsEquivFor C (Local.Sub.restrictMap (forgetWeight (configType X) (ℝ × TopDatum X))
      (lowerBandSub X) (lowerSub X) (mapsInto_forget_lower X)) := by
  have hband : Local.IsLocal
      (Local.Sub.homOfLE
        (Local.Sub.inter_le_right (aboveSub (bandType X) 0) (lowerBandSub X))) := by
    refine isLocal_above_zero_le (isExcisionClass_lowerBandSub X hW hX)
      (isLocal_aboveIn_lowerBand_le_succ X hk hW hX) fun {d L x} h ↦ ?_
    obtain ⟨j, hj⟩ := exists_above_halve (x :=
      ((forgetWeight (configType X) (ℝ × TopDatum X)).app d).app L x) h.2
    exact ⟨j, hj⟩
  have hlow : Local.IsLocal
      (Local.Sub.homOfLE (Local.Sub.inter_le_right (aboveSub (configType X) 0) (lowerSub X))) :=
    isLocal_above_zero_le (isExcisionClass_lowerSub X hW)
      (isLocal_aboveIn_lower_le_succ X hk hW) fun h ↦ exists_above_halve h
  have := isIso_forget_wide X
  refine IsEquivFor.of_comp_left (.of_isLocal hband hC) ?_
  exact (Local.Sub.homOfLE_restrictMap _ (mapsInto_forget_wide X) (mapsInto_forget_lower X) _
    (Local.Sub.inter_le_right (aboveSub (configType X) 0) (lowerSub X))).symm ▸
    IsEquivFor.of_isLocal ((Local.isLocal_of_isIso (Local.Sub.restrictMap
      (forgetWeight (configType X) (ℝ × TopDatum X)) (aboveIn (lowerBandSub X) 0)
      (aboveIn (lowerSub X) 0) (mapsInto_forget_wide X))).comp hlow) hC

/-- With a band, the configurations without deepest stratum are the lower part of the band. -/
theorem lowerBand_eq :
    valueSetSub (D := bandType X) (bandLower X) (isOpen_bandLower X) (bandSub X) =
      lowerBandSub X :=
  Local.Sub.ext fun {_ _} _ ↦ ⟨fun h ↦ ⟨h.2.1, h.2.2, fun p ↦ (h.1 p).1⟩,
    fun h ↦ ⟨fun p ↦ ⟨h.2.2 p, coordPart_ne_zero h.2.1 h.2.2 p⟩, h.1, h.2.1⟩⟩

include hk hW hX in
/-- **Forgetting the band on its lower part** is an equivalence for a target. -/
theorem isEquivFor_forget_lowerBand {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : Local.IsTarget C)
    (h : Local.Sub.MapsInto (forgetWeight (configType X) (ℝ × TopDatum X))
      (valueSetSub (D := bandType X) (bandLower X) (isOpen_bandLower X) (bandSub X)) (lowerSub X)) :
    IsEquivFor C (Local.Sub.restrictMap (forgetWeight (configType X) (ℝ × TopDatum X))
      (valueSetSub (D := bandType X) (bandLower X) (isOpen_bandLower X) (bandSub X))
      (lowerSub X) h) := by
  revert h
  rw [lowerBand_eq]
  exact fun _ ↦ isEquivFor_forget_lower X hk hW hX hC

end CobordismSingularities.Structured.Excision
