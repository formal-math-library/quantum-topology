import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.PushforwardStructure

/-!
# Pushforward of D-modules along a surjective open immersion

A surjective open immersion, that is an isomorphism, restricts every module to itself, so that
the pushforward of D-modules along it is an equivalence.

## Main results

* `ClassicalLanglands.isEquivalence_pushforwardDModule`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

section

variable {k : Type u} [CommRing k] {V Y : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y)
  [IsOpenImmersion j.left]

attribute [local instance] sectionsAlgebra

/-- A module is the pushforward of its restriction when the immersion is surjective. -/
theorem isIso_unit_restrictDModulesAdjunction (hj : j.left.opensRange = ⊤) :
    IsIso (restrictDModulesAdjunction j).unit := by
  suffices ∀ M, IsIso ((restrictDModulesAdjunction j).unit.app M) from
    NatIso.isIso_of_isIso_app _
  intro M
  have (W : (Opens Y.left)ᵒᵖ) :
      IsIso (((restrictDModulesAdjunction j).unit.app M).val.app W) := by
    have hle : W.unop ≤ j.left ''ᵁ (j.left ⁻¹ᵁ W.unop) := by
      rw [j.left.image_preimage_eq_opensRange_inf, hj, top_inf_eq]
    have : IsIso (j.left.opensFunctorAdjunction.counit.app W.unop) :=
      ⟨homOfLE hle, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ConcreteCategory.bijective_of_isIso
      (M.val.presheaf.map (j.left.opensFunctorAdjunction.counit.app W.unop).op)
  have : IsIso ((SheafOfModules.forget _).map ((restrictDModulesAdjunction j).unit.app M)) :=
    (PresheafOfModules.isoMk
      (fun W => asIso (((restrictDModulesAdjunction j).unit.app M).val.app W))
      fun {_ _} i => ((restrictDModulesAdjunction j).unit.app M).val.naturality i).isIso_hom
  exact isIso_of_reflects_iso _ (SheafOfModules.forget _)

end

variable {k : Type u} [Field k] [CharZero k] {V Y : Over (Spec (CommRingCat.of k))}
  [Smooth V.hom] [Smooth Y.hom] (j : V ⟶ Y) [IsOpenImmersion j.left]

/-- Along a surjective open immersion the pushforward of D-modules is an equivalence. -/
theorem isEquivalence_pushforwardDModule (hj : j.left.opensRange = ⊤) :
    (pushforwardDModule j).IsEquivalence :=
  have := isIso_unit_restrictDModulesAdjunction j hj
  have : (pushforwardDModules j).IsEquivalence :=
    (restrictDModulesAdjunction j).toEquivalence.isEquivalence_inverse
  Functor.isEquivalence_of_iso (pushforwardDModuleOpenIso j).symm

end ClassicalLanglands
