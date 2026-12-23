/-
Exactness of horizontal composition in a componentwise-signature bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Signature.ShiftHSplit

/-!
# Exact shifts: horizontal composition

For a model of a presentation in a componentwise-signature bordism bicategory, horizontal
composition is exact: every cell over the class of a composite is a composite of cells over the
classes of the factors, and over a tame class two such factorisations differ by a loop of the
seam, provided that the loops realise the functions of the circles.

## Main results

* `BordismPresentation.Signature.hcomp_split_sameClass`.
* `BordismPresentation.Signature.hcomp_unique_sameClass`.
-/

open scoped CategoryTheory.Prod
open CategoryTheory Bicategory Set

noncomputable section

universe w v u₁ u

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism Planar

variable {P : SymmetricMonoidalPresentation.{u}}
  {B : Bordism.ComponentwiseSignatureBordismBicategory} {ψ : P.Model B.toSymMonBicat}
  {N : SymMonBicat.{w, v, u₁}} {φ : P.Model N}

/-- **Totality of horizontal composition.** -/
theorem hcomp_split_sameClass (hdet : ∀ A A', WeightsDetermine A A')
    (hloc : ∀ A A' A'', HorizontalGluingLocality A A' A'') (hall : ∀ A A', HasAllShifts A A')
    ⦃a b c : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ b c⦄
    ⦃f' g' : BinarySentence P.gen₁ a b⦄ (α : ψ.sentence f' ⟶ ψ.sentence g')
    (β : ψ.sentence f ⟶ ψ.sentence g) (γ : ψ.sentence (f.comp f') ⟶ ψ.sentence (g.comp g'))
    (hγ : @SameClass P B ψ a c (f.comp f') (g.comp g')
      (α ▷ ψ.sentence f ≫ ψ.sentence g' ◁ β) γ) :
    ∃ α' β', SameClass ψ α α' ∧ SameClass ψ β β' ∧
      α' ▷ ψ.sentence f ≫ ψ.sentence g' ◁ β' = γ := by
  obtain ⟨a', b', ha, hb, hd⟩ := exists_hfactors (hdet _ _) (hloc _ _ _) (hall _ _) (hall _ _)
    (B.bicategoryCells.isHComp α β) hγ.symm
  refine ⟨B.hom₂.symm a', B.hom₂.symm b', ?_, ?_, B.hom₂.injective (hd _ ?_)⟩
  · show (B.hom₂ α).bordismClass = (B.hom₂ (B.hom₂.symm a')).bordismClass
    rw [B.hom₂.apply_symm_apply, ha]
  · show (B.hom₂ β).bordismClass = (B.hom₂ (B.hom₂.symm b')).bordismClass
    rw [B.hom₂.apply_symm_apply, hb]
  · have h := B.bicategoryCells.isHComp (B.hom₂.symm a') (B.hom₂.symm b')
    rwa [B.hom₂.apply_symm_apply, B.hom₂.apply_symm_apply] at h

/-- **Uniqueness of horizontal composition over tame classes.** -/
theorem hcomp_unique_sameClass (hdet : ∀ A A', WeightsDetermine A A')
    (hloc : ∀ A A', GluingLocality A A') (hhloc : ∀ A A' A'', HorizontalGluingLocality A A' A'')
    {π : ModelComparison φ ψ} {L : ∀ x : P.gen₀, Set (𝟙 (φ.obj x) ⟶ 𝟙 (φ.obj x))}
    (hreal : RealisesLoops π L)
    ⦃a b c : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ b c⦄
    ⦃f' g' : BinarySentence P.gen₁ a b⦄ (α α' : ψ.sentence f' ⟶ ψ.sentence g')
    (β β' : ψ.sentence f ⟶ ψ.sentence g)
    (hT : @TameClass P B ψ a c (f.comp f') (g.comp g')
      (α ▷ ψ.sentence f ≫ ψ.sentence g' ◁ β))
    (hα : SameClass ψ α α') (hβ : SameClass ψ β β')
    (he : α ▷ ψ.sentence f ≫ ψ.sentence g' ◁ β = α' ▷ ψ.sentence f ≫ ψ.sentence g' ◁ β') :
    ∃ z ∈ wordShifts φ L b, α' = α ≫ π.map (outLoop (φ.sentence g') z) ∧
      β = π.map (inLoop z (φ.sentence f)) ≫ β' := by
  obtain ⟨x, y, z, hx, hy, hz, hg⟩ := B.bicategoryCells.isHComp α β
  obtain ⟨x', y', z', hx', hy', hz', hg'⟩ := B.bicategoryCells.isHComp α' β'
  obtain ⟨X, hX, hXt⟩ := hT
  have htame : IsTame z.bordism := hXt.of_equiv
    (TwoBordism.Class.mk_eq_mk_iff.1 (hX.trans (congrArg TwoClass.bordismClass hz).symm))
  unfold SameClass at hα hβ
  rw [← hx, ← hx'] at hα
  rw [← hy, ← hy'] at hβ
  obtain ⟨ψ₁, hψ₁⟩ := TwoBordism.Class.mk_eq_mk_iff.1 hα
  obtain ⟨ψ₂, hψ₂⟩ := TwoBordism.Class.mk_eq_mk_iff.1 hβ
  obtain ⟨s, hs⟩ := exists_shiftsBy x x' ψ₁ hψ₁
  obtain ⟨t, ht⟩ := exists_shiftsBy y y' ψ₂ hψ₂
  obtain ⟨u, hu₁, hu₂⟩ := exists_hseam (hhloc _ _ _) hg hg' htame
    (hz.trans ((congrArg B.hom₂ he).trans hz'.symm)) hs ht
  obtain ⟨l, hl, hlout, hlin⟩ := hreal u
  refine ⟨l, hl, B.hom₂.injective ?_, B.hom₂.injective ?_⟩
  · refine hx'.symm.trans (eq_of_isVComp_seamShift_right (hdet _ _) (hloc _ _) (hlout g')
      (fun e he0 hcl => ?_) hu₁
      (hx.symm ▸ B.bicategoryCells.isVComp α (π.map (outLoop (φ.sentence g') l)))).symm
    rw [mk_eq_hom₂_id hdet _ he0 hcl, hx]
    simpa using B.bicategoryCells.isVComp α (𝟙 (ψ.sentence g'))
  · refine hy.symm.trans (eq_of_isVComp_seamShift_left (hdet _ _) (hloc _ _) (hlin f)
      (fun e he0 hcl => ?_) (hu₂.symm.congr fun V hV => ?_)
      (hy'.symm ▸ B.bicategoryCells.isVComp (π.map (inLoop l (φ.sentence f))) β')).symm
    · rw [mk_eq_hom₂_id hdet _ he0 hcl, hy']
      simpa using B.bicategoryCells.isVComp (𝟙 (ψ.sentence f)) β'
    · have hV' := (isClopen_trace y' hV).preimage ψ₂.continuous
      rw [componentSum_pushComponents (continuous_sourcePoint y') (isClopen_trace y' hV),
        componentSum_neg, componentSum_pushComponents ψ₂.continuous (isClopen_trace y' hV),
        componentSum_neg, componentSum_pushComponents (continuous_sourcePoint y) hV', neg_neg]
      refine congrArg (componentSum _) (Set.ext fun p => ?_)
      exact iff_of_eq (congrArg (· ∈ boundingTrace y' V) (hu₂.1.apply_endPoints.1 p).symm)

end BordismPresentation.Signature
