/-
The action of the mapping class group of a component through handle twists, lifting the cylinders.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.Component
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.Configuration

/-!
# The lifted action on a component

Let twists along the handles with the relations of a closed surface lie in the automorphisms of
the value of a closed sentence in a model `φ`, and let the classes of those which Humphries'
labels name be, under `φ₀`, the mapping cylinders of twists about the curves of a Humphries system
of the connected value, all of one handedness.  Then the mapping class group acts through them and
the action lifts every mapping cylinder.

## Main results

* `BordismPresentation.exists_liftedAction`: the action.
-/

open CategoryTheory Bicategory BordismB
open Lyubashenko.MappingClass

noncomputable section

universe w v u₁

namespace BordismPresentation

open Generation

variable {φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}
  {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {k : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit .unit}

/-- **The lifted action.** -/
theorem exists_liftedAction [IsEmpty (φ₀.word .unit).as.carrier]
    (hle : ∀ p p' : Paragraph anomalyFreeModularPresentation.{0}.gen₂ k k,
      φ.paragraph p = φ.paragraph p' → φ₀.paragraph p = φ₀.paragraph p')
    (hsurj : Function.Surjective
      fun p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ k k => φ.paragraph p)
    {g : ℕ} (hS : Surface.IsOfType (valueBordism φ₀.obj φ₀.hom k).carrier g 0 0) (hg : 1 ≤ g)
    {c : ℕ → Set (valueBordism φ₀.obj φ₀.hom k).carrier} (hc : Surface.IsHumphriesSystem g c)
    {T : HandleData (Aut (φ.sentence k))} (hT : T.IsClosedHandleTwists g) (s : Bool)
    (hgen : ∀ i ∈ Surface.humphriesIndices g, ∃ q,
      Surface.IsDehnTwist (valueBordism φ₀.obj φ₀.hom k).orientation ∅ (c i)
        (if s then QuotientGroup.mk (toMember q) else (QuotientGroup.mk (toMember q))⁻¹) ∧
      IsLift φ₀ φ (T.chainTwist i) q) :
    ∃ ρ : Surface.Mod (valueBordism φ₀.obj φ₀.hom k).orientation
        (∅ : Set (valueBordism φ₀.obj φ₀.hom k).carrier) →* Aut (φ.sentence k),
      (∀ q, IsLift φ₀ φ (ρ (QuotientGroup.mk (toMember q))) q) ∧
      ∀ i ∈ Surface.humphriesIndices g, ∀ q,
        Surface.IsDehnTwist (valueBordism φ₀.obj φ₀.hom k).orientation ∅ (c i)
            (if s then QuotientGroup.mk (toMember q) else (QuotientGroup.mk (toMember q))⁻¹) →
          ρ (QuotientGroup.mk (toMember q)) = T.chainTwist i := by
  obtain ⟨X, _, _, _, _, Sg, Φ, hΦ⟩ := exists_closedOriented_model hS
  have hc' := hc.image Φ.toHomeomorph
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ : Surface.Mod Sg.orientation (∅ : Set X) →* Aut (φ.sentence k),
      ∀ i ∈ Surface.humphriesIndices g, ∀ t,
        Surface.IsDehnTwist Sg.orientation ∅ (Φ '' c i) t →
          ρ (if s then t else t⁻¹) = T.chainTwist i := by
    cases s
    · exact Action.exists_systemAction_inv Sg hg hc' hT
    · exact Action.exists_systemAction Sg hg hc' hT
  let ρ := ρ₀.comp (Surface.modCongr Φ hΦ).toMonoidHom
  have hval : ∀ i ∈ Surface.humphriesIndices g, ∀ q,
      Surface.IsDehnTwist (valueBordism φ₀.obj φ₀.hom k).orientation ∅ (c i)
          (if s then QuotientGroup.mk (toMember q) else (QuotientGroup.mk (toMember q))⁻¹) →
        ρ (QuotientGroup.mk (toMember q)) = T.chainTwist i := fun i hi q hq => by
    have h := hρ₀ i hi _ (isDehnTwist_modCongr Φ hΦ hq)
    cases s
    · exact (congrArg ρ₀ (by simp)).trans h
    · exact h
  refine ⟨ρ, fun q => ?_, hval⟩
  cases s
  · refine isLift_of_humphries hle hsurj hS hg hc ρ (fun i hi => ?_) q
    obtain ⟨r, hr, hl⟩ := hgen i hi
    refine ⟨r.symm, ?_, ?_⟩
    · rw [mk_toMember_symm]
      exact hr
    · rw [mk_toMember_symm, map_inv, hval i hi r hr]
      exact hl.symm hle hsurj
  · refine isLift_of_humphries hle hsurj hS hg hc ρ (fun i hi => ?_) q
    obtain ⟨r, hr, hl⟩ := hgen i hi
    exact ⟨r, hr, by rw [hval i hi r hr]; exact hl⟩

end BordismPresentation
