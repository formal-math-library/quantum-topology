import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.Assembly
import Canon.Lemmas.InfinityCat.PresentableTensor.Proofs.Localised
import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowEquivalence
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# The universal evaluation, along an equivalence

A universal arrow to a composite with an equivalence first is universal to the second functor.
So a universal map `b : C ⊗ D ⟶ T` with a universal family of arrows to an evaluation
`Θ : Cᵒᵖ ⊗ T ⟶ D` gives one to `RFun(Cᵒᵖ, D)` as soon as the curried `Θ` is an equivalence
with that quasicategory.

See more: Lurie, *Higher algebra*, Proposition 4.8.1.17.

## Main results

* `InfinityCat.exists_universalEvaluation_of_isEquivalence`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial Opposite SSet
open Truncated.HomotopyCategory (homMk)
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

variable {C D T : SSet.{w + 1}} [Quasicategory D] [Quasicategory T]

/-- **The universal evaluation, from an equivalent universal map.** -/
theorem exists_universalEvaluation_of_isEquivalence (hT : IsPresentable.{w} T) {b : C ⊗ D ⟶ T}
    (hb : diagramVertex b ∈ separatelyCocontinuousMaps.{w} C D T)
    (hU : ∀ (E : SSet.{w + 1}) [Quasicategory E],
      (∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        RestrictsToEquivalence b (cocontinuousMaps.{w} T E)
          (separatelyCocontinuousMaps.{w} C D E))
    {Θ : C.op ⊗ T ⟶ D} {φ : edgewiseSubdivision.obj (C ⊗ D) ⟶ edgewiseSubdivision.obj D}
    (hφ : IsArrowFamily (snd C D) (evalPair Θ) b φ)
    (hu : IsUniversalFamily (snd C D) (evalPair Θ) b φ)
    {Θhat : T ⟶ (rightAdjointFunctors C.op D : SSet.{w + 1})}
    (hι : Θhat ≫ (rightAdjointFunctors C.op D).ι = curry Θ) (hΘ : IsEquivalence Θhat) :
    ∃ (_ : SSet.Quasicategory (rightAdjointFunctors C.op D : SSet.{w + 1}))
      (_ : IsPresentable.{w} (rightAdjointFunctors C.op D : SSet.{w + 1}))
      (P : C ⊗ D ⟶ (rightAdjointFunctors C.op D : SSet.{w + 1}))
      (φ : edgewiseSubdivision.obj (C ⊗ D) ⟶ edgewiseSubdivision.obj D),
      IsArrowFamily (snd C D) (evalPair (uncurry (rightAdjointFunctors C.op D).ι)) P φ ∧
      IsUniversalFamily (snd C D) (evalPair (uncurry (rightAdjointFunctors C.op D).ι)) P φ ∧
      diagramVertex P ∈ separatelyCocontinuousMaps.{w} C D
        (rightAdjointFunctors C.op D : SSet.{w + 1}) ∧
      ∀ (E : SSet.{w + 1}) [Quasicategory E],
        (∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
          RestrictsToEquivalence P
            (cocontinuousMaps.{w} (rightAdjointFunctors C.op D : SSet.{w + 1}) E)
            (separatelyCocontinuousMaps.{w} C D E) := by
  obtain ⟨-, hq, -⟩ := id hΘ
  have : Quasicategory (rightAdjointFunctors C.op D : SSet.{w + 1}) := hq
  have hg : evalPair Θ = Θhat ▷ (C ⊗ D).op ≫
      evalPair (uncurry (rightAdjointFunctors C.op D).ι) := by
    rw [whiskerRight_evalPair, ← uncurry_natural_left, hι, uncurry_curry]
  refine ⟨inferInstance, hΘ.isPresentable_iff.1 hT, b ≫ Θhat, φ, ⟨hφ.1, ?_⟩,
    fun y e he => ?_, ?_, fun E _ hE => ?_⟩
  · rw [hφ.2, hg, ← Category.assoc (lift _ _), lift_whiskerRight, Category.assoc]
  · have hsl : sliceAt (evalPair Θ) y =
        Θhat ≫ sliceAt (evalPair (uncurry (rightAdjointFunctors C.op D).ι)) y := by
      rw [hg, sliceAt_whiskerRight]
    obtain ⟨e₀, he₀⟩ := hφ.exists_edge y
    let e₁ : Edge ((snd C D).app _ y)
        ((Θhat ≫ sliceAt (evalPair (uncurry (rightAdjointFunctors C.op D).ι)) y).app _
          (b.app _ y)) :=
      Edge.mk e₀.edge e₀.src_eq (e₀.tgt_eq.trans (by rw [hsl]))
    have h₁ : IsUniversalArrow _ e₁ := (hu y e₀ he₀).of_eq hsl.symm rfl rfl
    exact (h₁.of_isEquivalence_comp hΘ).of_eq rfl rfl (he.trans he₀.symm)
  · change _ ∧ _ at hb ⊢
    rw [homOfVertex_diagramVertex_eq] at hb ⊢
    have hpres := IsEquivalence.preservesSmallColimits.{w} hΘ
    exact ⟨fun d => by
      rw [← Category.assoc]
      exact PresentableObj.preservesSmallColimits_comp (hb.1 d) hpres, fun c => by
      rw [← Category.assoc]
      exact PresentableObj.preservesSmallColimits_comp (hb.2 c) hpres⟩
  · exact (hΘ.restrictsToEquivalence_cocontinuousMaps (E := E)).comp (hU E hE)

end InfinityCat
