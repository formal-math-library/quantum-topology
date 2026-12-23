import Canon.CobordismSingularities.Proofs.Excision.FeatureExcision
import Canon.CobordismSingularities.Proofs.Excision.LinkedClasses
import Canon.CobordismSingularities.Proofs.Excision.PartsKan
import Canon.CobordismSingularities.Proofs.Excision.ValueParts

/-!
# Excision over a space to which the values map

Let the values of the fields map to a space `B`.  In a class with a linkage whose members have
linked labels, which splitting along linked colourings keeps, and whose members over a subset `T`
covered by two open sets `U` and `V` have features to deform them by into colours over `U` and over
`V`, the members over `U ∩ T` and those over `V ∩ T` together include locally in those over `T`.

## Main definitions

* `CobordismSingularities.Collar.overBase base Z S`: the members of a class over a subset.
* `CobordismSingularities.Collar.baseParts base U V`: the parts over one of two sets.

## Main results

* `CobordismSingularities.Collar.isExcisionClass_overBase`.
* `CobordismSingularities.Collar.overBase_cover_le`, `isLocal_overBase_cover`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Tower (PartProperty IsPartProperty singleSub)
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n : ℕ} {D : FieldType n} {B : Type} [TopologicalSpace B] (base : C(D.Value, B))
  (Z : Local.Sub (fieldBord D))

/-- The members of a class all of whose values lie over a subset. -/
def overBase (S : Set B) : Local.Sub (fieldBord D) :=
  Local.Sub.inter Z (Opens.valueSub D fun v ↦ base v ∈ S)

/-- The members over a larger subset are more. -/
theorem overBase_mono : Monotone (overBase base Z) :=
  fun _ _ h _ _ _ hx ↦ ⟨hx.1, fun p ↦ h (hx.2 p)⟩

/-- The members over two traces on a subset lie over it. -/
theorem overBase_cover_le (U V T : Set B) :
    Local.Sub.union (overBase base Z (U ∩ T)) (overBase base Z (V ∩ T)) ≤ overBase base Z T :=
  fun _ _ z h ↦ h.elim (overBase_mono base Z inter_subset_right z)
    (overBase_mono base Z inter_subset_right z)

variable {Z}

/-- The members over a subset form a banded class. -/
theorem isBandedClass_overBase (hZ : IsBandedClass Z) (S : Set B) :
    IsBandedClass (overBase base Z S) :=
  hZ.inter (isMemberwise_valueSub _).isBandedClass

/-- The members over a subset are kept by restrictions. -/
theorem isRestrictionClosed_overBase (hZ : IsRestrictionClosed Z) (S : Set B) :
    IsRestrictionClosed (overBase base Z S) :=
  hZ.inter (isMemberwise_valueSub _).isRestrictionClosed

/-- **The members over a subset form a class for excision.** -/
theorem isExcisionClass_overBase (hb : IsBandedClass Z) (hr : IsRestrictionClosed Z) (S : Set B) :
    IsExcisionClass (overBase base Z S) :=
  .of_banded (isBandedClass_overBase base hb S) (isRestrictionClosed_overBase base hr S)

variable {R : Linkage D}

/-- Linked labels pass to the members over a subset. -/
theorem hasLinkedLabels_overBase (hZ : HasLinkedLabels R Z) (S : Set B) :
    HasLinkedLabels R (overBase base Z S) :=
  hZ.anti fun _ _ _ (h : (overBase base Z S).Mem _) ↦ h.1

/-- Closedness under linked splittings passes to the members over a subset. -/
theorem isSplitClosed_overBase (hZ : IsSplitClosed R Z) (S : Set B) :
    IsSplitClosed R (overBase base Z S) := by
  refine fun {L d} σ hσ N c hc hlink ↦ ⟨hZ σ hσ.1 c hc hlink, fun p ↦ ?_⟩
  have hp := Tower.isPiece_splitField (σ : StructuredFamily (fieldStructure D) _ _ _) c hc
  exact (congrArg (fun v ↦ base v ∈ S) (hp.value_eq p.1 p.2)).mpr (hσ.2 _)

variable (R)

/-- The parts all of whose values lie over `U`, or all over `V`. -/
abbrev baseParts (U V : Set B) : PartProperty D :=
  valueParts fun b : Bool ↦ (fun w ↦ base w.2) ⁻¹' bif b then U else V

/-- The parts over one of two open sets form a property of parts. -/
theorem isPartProperty_baseParts {U V : Set B} (hU : IsOpen U) (hV : IsOpen V) :
    IsPartProperty (baseParts base U V) :=
  isPartProperty_valueParts fun b ↦ (b.rec hV hU : IsOpen (bif b then U else V)).preimage
    (base.continuous.comp continuous_snd)

variable (Z)

/-- Inside one allowed set means over one of the two traces. -/
theorem singleSub_inter_overBase {U V : Set B} (hU : IsOpen U) (hV : IsOpen V) (T : Set B) :
    Local.Sub.inter (singleSub (isPartProperty_baseParts base hU hV)) (overBase base Z T) =
      Local.Sub.union (overBase base Z (U ∩ T)) (overBase base Z (V ∩ T)) := by
  refine Local.Sub.ext fun {d L} σ ↦ ?_
  constructor
  · rintro ⟨h, hC, hT⟩
    rcases (mem_singleSub_valueParts (fun b ↦ (b.rec hV hU : IsOpen
        (bif b then U else V)).preimage (base.continuous.comp continuous_snd)) σ).1 h with
      he | ⟨b, hb⟩
    · exact Or.inl ⟨hC, fun p ↦ he.elim p⟩
    · cases b
      exacts [Or.inr ⟨hC, fun p ↦ ⟨hb p, hT p⟩⟩, Or.inl ⟨hC, fun p ↦ ⟨hb p, hT p⟩⟩]
  · rintro (⟨hC, h⟩ | ⟨hC, h⟩)
    · exact ⟨(mem_singleSub_valueParts (fun b ↦ (b.rec hV hU : IsOpen
        (bif b then U else V)).preimage (base.continuous.comp continuous_snd)) σ).2
          (Or.inr ⟨true, fun p ↦ (h p).1⟩), hC, fun p ↦ (h p).2⟩
    · exact ⟨(mem_singleSub_valueParts (fun b ↦ (b.rec hV hU : IsOpen
        (bif b then U else V)).preimage (base.continuous.comp continuous_snd)) σ).2
          (Or.inr ⟨false, fun p ↦ (h p).1⟩), hC, fun p ↦ (h p).2⟩

variable {Z R}

/-- **Excision over two open sets.** When the members over `T` have features to deform them by
for the parts over `U` and over `V`, those over the two traces include locally in those over
`T`. -/
theorem isLocal_overBase_cover (hR : IsClosed R) (hb : IsBandedClass Z)
    (hr : IsRestrictionClosed Z) (hlabel : HasLinkedLabels R Z) (hsplit : IsSplitClosed R Z)
    {U V T : Set B} (hU : IsOpen U) (hV : IsOpen V)
    (hfeature : ∀ {d : Local.Index n} {l : ℕ} (x : ((fieldBord D).obj d) _⦋l⦌),
      (overBase base Z T).Mem x →
        HasThinningFeature (baseParts base U V) R (overBase base Z T) x) :
    Local.IsLocal (Local.Sub.homOfLE (overBase_cover_le base Z U V T)) := by
  let hG := isPartProperty_baseParts base hU hV
  have hC := isExcisionClass_overBase base hb hr T
  have hle : Local.Sub.inter (singleSub hG) (overBase base Z T) ≤
      Local.Sub.inter (linkedNarrowSub R hG) (overBase base Z T) :=
    fun _ _ σ h ↦ ⟨linkedPartSub_le_linkedNarrowSub R hG σ
      ⟨1, _, h.1, fun _ _ _ _ _ ↦ rfl⟩, h.2⟩
  have h₁ := (isLocal_singleSub_le_linkedNarrowSub_of_split hG hC
    (hasLinkedLabels_overBase base hlabel T) (isSplitClosed_overBase base hsplit T) hle).comp
    (isLocal_linkedNarrowSub_inter_le_of_features hG hR hC hfeature)
  rw [Local.Sub.homOfLE_comp] at h₁
  suffices ∀ A, A = Local.Sub.inter (singleSub hG) (overBase base Z T) →
      ∀ h : A ≤ overBase base Z T, Local.IsLocal (Local.Sub.homOfLE h) from
    this _ (singleSub_inter_overBase base Z hU hV T).symm _
  rintro _ rfl _
  exact h₁

end CobordismSingularities.Collar
