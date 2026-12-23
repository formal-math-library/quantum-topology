import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties

/-!
# Coherent transformations read along an involution of the indices

Restriction of coherent transformations along a functor of the indices that is its own inverse is
a weak equivalence into diagrams of Kan complexes: twice it is homotopic to an isomorphism.

## Main results

* `CobordismProgram.isWeakEquivalence_reindex_involution`
-/

universe u

open CategoryTheory HigherCat HigherCat.Bridge

namespace CobordismProgram

variable {D : Type} [SmallCategory D]

/-- Two composable maps whose composites with their neighbours are weak equivalences. -/
theorem isWeakEquivalence_of_comp_comp {X Y Z W : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W}
    (hfg : HigherCat.IsWeakEquivalence (f ≫ g)) (hgh : HigherCat.IsWeakEquivalence (g ≫ h)) :
    HigherCat.IsWeakEquivalence f := by
  have hg : HigherCat.IsWeakEquivalence g := fun V _ ↦ by
    have h₁ := hfg V
    have h₂ := hgh V
    rw [HomotopyClass.precomp_comp] at h₁ h₂
    exact ⟨h₁.1.of_comp, h₂.2.of_comp⟩
  exact hg.of_comp_right hfg

variable {Φ : D ⥤ D} (e : Φ ⋙ Φ ≅ 𝟭 D)

include e

/-- Restricting twice along an involution is a weak equivalence. -/
theorem isWeakEquivalence_reindex_reindex (F G : D ⥤ SSet.{u})
    (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    IsWeakEquivalence (coherentNat.reindex Φ F G ≫ coherentNat.reindex Φ (Φ ⋙ F) (Φ ⋙ G)) := by
  have hpost : IsWeakEquivalence
      (coherentNat.postcomp ((Φ ⋙ Φ) ⋙ F) (Functor.whiskerRight e.hom G)) :=
    isWeakEquivalence_postcomp _ (fun d ↦ isWeakEquivalence_of_isIso _) (fun _ ↦ hG _) hG
  have hpre : IsWeakEquivalence
      (coherentNat.precomp (Functor.whiskerRight e.hom F) (𝟭 D ⋙ G)) :=
    isWeakEquivalence_precomp (fun d ↦ isWeakEquivalence_of_isIso _) hG
  refine hpost.of_comp_right ?_
  exact ((isWeakEquivalence_id _).comp hpre).of_homotopyClass_eq
    (homotopyClass_reindex e.hom F G).symm

/-- **Restriction along an involution of the indices is a weak equivalence.** -/
theorem isWeakEquivalence_reindex_involution (F G : D ⥤ SSet.{u})
    (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    IsWeakEquivalence (coherentNat.reindex Φ F G) :=
  isWeakEquivalence_of_comp_comp (isWeakEquivalence_reindex_reindex e F G hG)
    (isWeakEquivalence_reindex_reindex e (Φ ⋙ F) (Φ ⋙ G) fun _ ↦ hG _)

end CobordismProgram
