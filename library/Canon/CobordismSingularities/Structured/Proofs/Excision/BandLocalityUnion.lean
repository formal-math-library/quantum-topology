import Canon.CobordismSingularities.Proofs.Excision.Export
import Canon.CobordismSingularities.Proofs.Excision.FeatureExcision
import Canon.CobordismSingularities.Structured.Proofs.Excision.BandKan
import Canon.CobordismSingularities.Structured.Proofs.Excision.BandLocality
import Canon.CobordismSingularities.Structured.Proofs.Excision.BandMove
import Canon.CobordismSingularities.Structured.Proofs.Excision.BandSplit
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigMoved
import Canon.CobordismSingularities.Structured.Proofs.Excision.Locality
import Canon.CobordismSingularities.Structured.Proofs.Excision.Product

/-!
# The union of the allowed parts in structured configurations with a band

The structured configurations with a band all of whose points lie in the lower set and those all
of whose points lie in the set of the collar form the union of two subdiagrams.  When the
configurations with a band are a class for excision, with a closed linkage along which they split,
the union includes locally in their linked narrow members, and when each member has a feature to
deform it by these include locally in all.  So the union is an equivalence into the configurations
with a band for every target.

## Main results

* `CobordismSingularities.Structured.Excision.attached_le_bandSub`: the parts lie in the class.
* `CobordismSingularities.Structured.Excision.bandParts_of_lower`, `bandParts_of_upper`: the open
  sets inside which parts are allowed.
* `CobordismSingularities.Structured.Excision.isEquivFor_attached_bandSub_of_features`: the union
  is an equivalence.
* `CobordismSingularities.Structured.Excision.respectsLinkage_bandedLinkage`: features respect the
  linkage.
* `CobordismSingularities.Structured.Excision.isEquivFor_attached_bandSub`: the union is an
  equivalence when bands have immersed models.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat CobordismLow.Local
open CobordismLow.Opens (fieldBord value)
open CobordismSingularities.Excision (coordPart valueSetSub attached_valueSetSub
  attached_valueSetSub_le isLocal_attached_valueSetSub_le Linkage HasLinkedLabels IsSplitClosed
  IsExcisionClass linkedNarrowSub HasThinningFeature isLocal_linkedNarrowSub_inter_le_of_features
  isEquivFor_attached_of_steps squareCoord halfMember configFeature RespectsLinkage
  respectsLinkage_bandLinkage isConfigFeature_configFeature
  isBandFeature_configFeature)
open CobordismSingularities.Generic (adapted IsFeatureMove HasImmersedModels)
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow
open CobordismLow.DimensionOne (pullField)
open CobordismLow.Generic (atParam Move IsChartBound)
open Collar (attached)

variable {n k : ℕ} (X : ConfigShape n (k + 1))

/-- The parts of the band lie in the configurations with a band. -/
theorem attached_le_bandSub :
    attached (valueSetSub (D := bandType X) (bandLower X) (isOpen_bandLower X) (bandSub X))
        (fun _ : Unit ↦ valueSetSub (D := bandType X) (bandUpper X) (isOpen_bandUpper X)
          (bandSub X)) ≤
      bandSub X :=
  (attached_valueSetSub (D := bandType X) (isOpen_bandLower X) (fun _ : Unit ↦ isOpen_bandUpper X)
    (bandSub X)).trans_le (Sub.inter_le_right _ _)

variable {X} {m : ℕ} {K : Fin n → ℕ}

/-- A part off the deepest stratum and its wall is allowed. -/
theorem bandParts_of_lower (y : StructuredFamily (fieldStructure (bandType X)) m K ⦋0⦌)
    (W : Set (Point n 0)) (h : ∀ p : y.family.total, p.1 ∈ W →
      codim (value y p).1 ≤ k ∧ coordPart n p.1.1.1 0 ≠ 0) : bandParts X y W :=
  Or.inr ⟨none, h⟩

/-- A part on the deepest stratum and in the band of positive weight is allowed. -/
theorem bandParts_of_upper (y : StructuredFamily (fieldStructure (bandType X)) m K ⦋0⦌)
    (W : Set (Point n 0)) (h : ∀ p : y.family.total, p.1 ∈ W →
      k < codim (value y p).1 ∨ 0 < (value y p).2.1) : bandParts X y W := by
  refine Or.inr ⟨some (), fun p hp ↦ ?_⟩
  have hle : codim (value y p).1 ≤ k + 1 := Nat.lt_succ_iff.1 (value y p).1.1.isLt
  rcases Nat.lt_or_ge k (codim (value y p).1) with hd | hd
  · exact Or.inl (le_antisymm hle hd)
  · exact Or.inr ⟨hd, (h p hp).resolve_left hd.not_gt⟩

variable (X) {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- **Excision with bands.** The union of the parts of the band is an equivalence into the
configurations with a band for every target, when they are a class for excision which splits along
a closed linkage and each of them has a feature to deform it by. -/
theorem isEquivFor_attached_bandSub_of_features (hC : IsTarget C) {R : Linkage (bandType X)}
    (hR : IsClosed R) (hZ : IsExcisionClass (bandSub X))
    (hlabel : HasLinkedLabels R (bandSub X)) (hsplit : IsSplitClosed R (bandSub X))
    (hfeature : ∀ {d : Local.Index n} {l : ℕ} (x : ((fieldBord (bandType X)).obj d) _⦋l⦌),
      (bandSub X).Mem x → HasThinningFeature (bandParts X) R (bandSub X) x) :
    IsEquivFor C (Sub.homOfLE (attached_le_bandSub X)) :=
  isEquivFor_attached_of_steps hC _ _
    (isLocal_attached_valueSetSub_le (D := bandType X) (isOpen_bandLower X)
      (fun _ : Unit ↦ isOpen_bandUpper X) hZ hlabel hsplit)
    (isLocal_linkedNarrowSub_inter_le_of_features (isPartProperty_bandParts X) hR hZ hfeature)

variable {X}

/-- **Features respect the linkage of bands.** A feature of a configuration with a band at a single
parameter which is decided by the time and the adapted coordinates takes one value at linked
points. -/
theorem respectsLinkage_bandedLinkage {y : StructuredFamily (fieldStructure (bandType X)) m K ⦋0⦌}
    (hc : IsConfig (forgetBand y)) {E : Type} {φ : Canon.Bordism.Ambient n → E} {dw ew : ℕ → ℝ}
    (hw : IsBandWidths k dw ew)
    (hφ : ∀ u ∈ halfMember y, ∀ u' ∈ halfMember y, u.2 = u'.2 →
      adapted (k + 1) dw ew (squareCoord n (k + 1) u.1) =
        adapted (k + 1) dw ew (squareCoord n (k + 1) u'.1) → φ u = φ u') :
    RespectsLinkage (bandedLinkage X) y φ :=
  RespectsLinkage.union
    (CobordismSingularities.Excision.RespectsLinkage.valuePreimage (D := bandType X)
      (E := configType X) (v := ⟨Prod.fst, continuous_fst⟩) (hv := fun _ ↦ trivial)
      (hc.respectsLinkage_coneLinkage hw.pos hw.le hφ))
    (respectsLinkage_bandLinkage hw.top.ge hφ)

variable (X)

/-- **Excision with bands.** When the configurations with a band form a class for excision and
have immersed models for the features, the union of the parts of the band is an equivalence into
them for every target. -/
theorem isEquivFor_attached_bandSub (hC : IsTarget C) (hk : k + 1 ≤ n)
    (hexc : IsExcisionClass (bandSub X))
    (hmodels : ∀ {M m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
      (σ : StructuredFamily (fieldStructure (bandType X)) m K a)
      {Kt : Set ((Fin n → ℝ) × Canon.TopologicalSimplex a.len)},
      IsBand σ → IsConfig (forgetBand σ) → k + 1 ≤ M → IsChartBound σ.family (n + 2 + M) →
      IsCompact Kt → Kt ⊆ σ.family.intervals.box →
      ∃ e₀ > 0, ∀ dw ew : ℕ → ℝ, (∀ i ∈ Finset.Icc 1 k, 0 < dw i ∧ dw i ≤ ew i ∧ ew i < e₀) →
        0 < dw (k + 1) → dw (k + 1) < e₀ → ew (k + 1) = 1 →
          ∀ s (W : Set (Fin n → ℝ)), IsOpen W → (∀ t ∈ W, (t, s) ∈ Kt) →
            HasImmersedModels (configFeature (k + 1) dw ew n M)
              {v | inclPoint (n + 2 + M) (v, s) ∈ σ.family.total ∧ v.2 ∈ W}) :
    IsEquivFor C (Sub.homOfLE (attached_le_bandSub X)) := by
  refine isEquivFor_attached_bandSub_of_features X hC (isClosed_bandedLinkage X) hexc
    (hasLinkedLabels_bandSub X) (isSplitClosed_bandSub X hk) fun {d l} x hx ↦ ?_
  let xs : StructuredFamily (fieldStructure (bandType X)) _ _ ⦋l⦌ := x
  obtain ⟨hb, hc⟩ := (mem_bandSub_iff x).1 hx
  refine hasThinningFeature_band (X := X) (fun x h ↦ (mem_bandSub_iff x).1 h)
    (fun y W _ h ↦ bandParts_of_lower y W h) (fun y W _ h ↦ bandParts_of_upper y W h)
    (fun _ hcy hw hφ ↦ respectsLinkage_bandedLinkage hcy hw hφ) x
    (fun u F h ↦ moveBand (pullField u xs) h) (fun _ _ _ ↦ rfl)
    (fun u F h v ↦ pullField_moveBand _ h v) (fun u F h hF ↦ moveBand_eq_self _ h hF)
    (fun {a M dw ew} u F h hw _ hF ↦ ?_) fun hM hN hK hKbox ↦ hmodels xs hb hc hM hN hK hKbox
  obtain ⟨hbu, hcu⟩ := (mem_bandSub_iff _).1 (hexc.pull u hx)
  exact (mem_bandSub_iff _).2 ⟨hbu.moveBand hk hcu h hF
      (isBandFeature_configFeature hw.top.ge) (isConfigFeature_configFeature hw.pos hw.le),
    IsConfig.moveConfig hk hcu (isConfigFeature_configFeature hw.pos hw.le) hF h⟩

end CobordismSingularities.Structured.Excision
