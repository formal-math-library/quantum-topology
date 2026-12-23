import Canon.CobordismSingularities.Proofs.Excision.BandForget
import Canon.CobordismSingularities.Proofs.Excision.CollarParts
import Canon.CobordismSingularities.Proofs.Excision.ConfigKan
import Canon.CobordismSingularities.Proofs.Excision.Memberwise

/-!
# The parts of the model are classes for excision

Being without top stratum, being a collar part at a label and avoiding the odd coordinates of the
top stratum are conditions on the members of a family.  So each of these parts of the
configurations is kept by pullbacks, trimmings and insertions of cuts,
is decided near each parameter and is glued over horns: it is a class for excision and its levels
are Kan complexes.

## Main results

* `CobordismSingularities.Excision.isProductPart_atParam_iff`: collar parts are seen on members.
* `isExcisionClass_lowerSub`: the configurations without top stratum form a class for excision.
* `isBandedClass_collarPartSub`, `isRestrictionClosed_collarPartSub`: so are the collar parts.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Generic (atParam)
open CobordismLow (Opens.fieldBord Opens.value)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

section Config

variable {n k : ℕ} (X : SingularityShape n k)

/-- Configurations are kept by restrictions of families part by part. -/
theorem isRestrictionClosed_configSub : IsRestrictionClosed (configSub X) :=
  fun _ _ _ _ h hσ ↦ IsConfig.of_restriction h hσ

end Config

variable {n k : ℕ} {X : SingularityShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- A part of a family is a collar part exactly when each of its members is one. -/
theorem isProductPart_atParam_iff (x : X.Label (Fin.last k).succ)
    (σ : StructuredFamily (fieldStructure (configType X)) m K a) :
    (∀ β, IsProductPart x σ β) ↔ ∀ s β, IsProductPart x (atParam σ s) β := by
  refine ⟨fun h s β ↦ ?_, fun h β ↦ ?_⟩
  · refine IsProductPart.of_pullback h (atParam σ s) (ContinuousMap.const _ s) (fun γ ↦ {γ})
      (fun γ p ↦ ?_) (fun _ _ ↦ rfl) β
    exact ⟨fun hp ↦ ⟨((atParam σ s).family.isBordismFamily γ).mem_box p hp, γ,
      Finset.mem_singleton_self _, hp⟩, fun ⟨_, _, hβ, hp⟩ ↦ Finset.mem_singleton.1 hβ ▸ hp⟩
  · choose hlabel W hW hprod using fun s ↦ h s β
    let down : Point n a.len × (Fin n → Bordism.Ambient n) →
        Point n 0 × (Fin n → Bordism.Ambient n) := fun w ↦ ((w.1.1, stdSimplex.vertex 0), w.2)
    refine ⟨fun z hz hk ↦ ?_, {w | down w ∈ W w.1.2}, fun w hw ↦ hW w.1.2 _ hw, fun z hz ↦ ?_⟩
    · exact hlabel z.1.2 _ ((mem_strata_atParam σ z.1.2 β z.1.1.2 (z.1.1.1, z.2)).2 hz) hk
    refine ((mem_strata_atParam σ z.1.2 β z.1.1.2 (z.1.1.1, z.2)).symm.trans
      (hprod z.1.2 (memberPoint X z.1.1.2 (z.1.1.1, z.2)) hz)).trans ?_
    constructor
    · rintro ⟨⟨⟨e, s₀⟩, f⟩, hw, j, zE, hE, h₁, h₂, h₃⟩
      obtain rfl : s₀ = stdSimplex.vertex 0 := (congrArg Prod.snd h₁).symm
      exact ⟨((e, z.1.2), f), hw, j, zE, hE, Prod.ext (congrArg (·.1) h₁ :) rfl, h₂, h₃⟩
    · rintro ⟨⟨⟨e, s⟩, f⟩, hw, j, zE, hE, h₁, h₂, h₃⟩
      obtain rfl : z.1.2 = s := congrArg Prod.snd h₁
      exact ⟨((e, stdSimplex.vertex 0), f), hw, j, zE, hE, Prod.ext (congrArg (·.1) h₁ :) rfl,
        h₂, h₃⟩

variable (X)

/-- Being a collar part at a label is a condition on members. -/
theorem isMemberwise_of_productPart (x : X.Label (Fin.last k).succ)
    {C : Local.Sub (Opens.fieldBord (configType X))}
    (hC : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
      (z : ((Opens.fieldBord (configType X)).obj d).obj L), C.Mem z ↔ ∀ β, IsProductPart x
        (z : StructuredFamily (fieldStructure (configType X)) _ _ _) β) :
    IsMemberwise C := by
  refine ⟨fun _ _ y ↦ ∀ β, IsProductPart x y β, fun {m m' k k' y y' φ} h hy γ ↦ ?_,
    fun z ↦ (hC z).trans (isProductPart_atParam_iff x _)⟩
  exact IsProductPart.of_pullback hy y' (ContinuousMap.id _)
    (fun γ ↦ Finset.univ.filter fun β ↦ φ β = some γ)
    (fun γ p ↦ (h.part γ p).trans ⟨fun ⟨hb, β, hφ, hp⟩ ↦
      ⟨hb, β, Finset.mem_filter.2 ⟨Finset.mem_univ _, hφ⟩, hp⟩,
      fun ⟨hb, β, hβ, hp⟩ ↦ ⟨hb, β, (Finset.mem_filter.1 hβ).2, hp⟩⟩)
    (fun p hp ↦ h.value_eq p.1 p.2 hp) γ

/-- The configurations without top stratum form a banded class. -/
theorem isBandedClass_lowerSub : IsBandedClass (lowerSub X) :=
  (isBandedClass_configSub X).inter (isMemberwise_valueSub _).isBandedClass

/-- The configurations without top stratum are kept by restrictions. -/
theorem isRestrictionClosed_lowerSub : IsRestrictionClosed (lowerSub X) :=
  IsRestrictionClosed.inter (isRestrictionClosed_configSub X)
    (isMemberwise_valueSub _).isRestrictionClosed

/-- **The configurations without top stratum form a class for excision.** -/
theorem isExcisionClass_lowerSub : IsExcisionClass (lowerSub X) :=
  .of_banded (isBandedClass_lowerSub X) (isRestrictionClosed_lowerSub X)

/-- The collar parts at a label form a banded class. -/
theorem isBandedClass_collarPartSub (x : X.Label (Fin.last k).succ) :
    IsBandedClass (collarPartSub X x) :=
  (isBandedClass_configSub X).inter (isMemberwise_of_productPart X x fun _ ↦ Iff.rfl).isBandedClass

/-- The collar parts at a label are kept by restrictions. -/
theorem isRestrictionClosed_collarPartSub (x : X.Label (Fin.last k).succ) :
    IsRestrictionClosed (collarPartSub X x) :=
  IsRestrictionClosed.inter (isRestrictionClosed_configSub X)
    (isMemberwise_of_productPart X x fun _ ↦ Iff.rfl).isRestrictionClosed

end CobordismSingularities.Excision
