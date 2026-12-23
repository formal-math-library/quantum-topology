import Canon.CobordismGeneral.Values.Proofs.CapHalves.Components
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.ComponentPairs
import Canon.HigherCat.HomotopyClass
import Canon.Lemmas.HigherCat.HomotopyClass

/-!
# A map onto a full subcomplex on some components

A map homotopic to a weak equivalence followed by one onto chosen components lands in the
simplicial subset on the vertices in these components and is a weak equivalence onto it.

## Main results

* `CobordismProgram.Noncompact.isHomotopic_of_homotopyClass_eq`
* `CobordismProgram.Noncompact.LiftsTo.exists_lift`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open Canon (componentsSubcomplex componentsLift)


namespace CobordismProgram.Noncompact

variable {A A' K : SSet.{0}}

/-- Maps into a Kan complex with one homotopy class are homotopic. -/
theorem isHomotopic_of_homotopyClass_eq {f g : A ⟶ K}
    (h : HomotopyClass.mk f = HomotopyClass.mk g) : Canon.IsHomotopic f g := by
  induction HomotopyClass.mk_eq_mk_iff.1 h with
  | rel a b e => exact e.elim fun H ↦ Canon.IsHomotopic.of_homotopy H.h H.h₀ H.h₁
  | refl a => exact Canon.IsHomotopic.of_eq rfl
  | symm a b hab ih => exact (ih (HomotopyClass.mk_eq_mk_iff.2 hab)).symm
  | trans a b c hab hbc ih₁ ih₂ =>
    exact (ih₁ (HomotopyClass.mk_eq_mk_iff.2 hab)).trans
      (ih₂ (HomotopyClass.mk_eq_mk_iff.2 hbc))

/-- **Lifting to the vertices in some components.** A map in the homotopy class of a weak
equivalence followed by one onto the components in `H` factors as a weak equivalence through the
simplices with all vertices in `H`. -/
theorem LiftsTo.exists_lift [SSet.KanComplex K] {H : Set (SSet.π₀ K)} {t : A' ⟶ K}
    (ht : LiftsTo H t) (S : K.Subcomplex)
    (hS : ∀ (Δ : SimplexCategoryᵒᵖ) (s : K.obj Δ),
      s ∈ S.obj Δ ↔ ∀ v : ⦋0⦌ ⟶ Δ.unop, SSet.π₀.mk (K.map v.op s) ∈ H)
    {E : A ⟶ A'} (hE : Canon.IsWeakEquivalence E) {f : A ⟶ K}
    (hf : HomotopyClass.mk f = HomotopyClass.mk (E ≫ t)) :
    ∃ φ : A ⟶ (S : SSet.{0}), φ ≫ S.ι = f ∧ HigherCat.IsWeakEquivalence φ := by
  obtain rfl : S = componentsSubcomplex K H := by
    refine Subfunctor.ext (funext fun Δ ↦ Set.ext fun s ↦ (hS Δ s).trans ⟨fun h i ↦ h _, ?_⟩)
    exact fun h v ↦ by rw [SimplexCategory.eq_const_of_zero v]; exact h _
  obtain ⟨hT, hw⟩ :=
    CobordismGeneral.Values.exists_isWeakEquivalence_componentsLift_of_isHomotopic
      (isHomotopic_of_homotopyClass_eq hf) ((liftsTo_comp_iff hE t).2 ht)
  exact ⟨componentsLift H f hT, Canon.componentsLift_ι _ _ _,
    (HigherCat.Bridge.isWeakEquivalence_iff _).1 hw⟩

end CobordismProgram.Noncompact
