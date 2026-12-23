/-
Equivalences reflected by restriction along the evaluation of a presentation.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.EvaluationEquivalence
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Restriction.Biequivalence

/-!
# Homomorphisms determined by their restriction along an evaluation

Restriction along an evaluation that is a biequivalence is a biequivalence, so it reflects
equivalence of homomorphisms. Hence a homomorphism is equivalent to evaluation of the inverse in
every model that its restriction is equivalent to.

* `BordismPresentation.Universal.areEquivalentObjects_of_map`: biequivalences reflect equivalence
  of objects.
* `BordismPresentation.Universal.areEquivalentObjects_restrict_evaluate`: the restriction of the
  inverse followed by evaluation.
* `BordismPresentation.Universal.areEquivalentObjects_evaluate`: the homomorphism from its
  restriction.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ u

open CategoryTheory Bicategory CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Universal

open Canon Canon.SymmetricMonoidalPresentation.Free

section Reflect

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {F : A ⥤ᵖ B}

/-- A biequivalence reflects internal equivalences. -/
theorem isInternalEquivalence_of_map (hF : Canon.IsBiequivalence F) {a b : A} {f : a ⟶ b}
    (h : IsInternalEquivalence (F.map f)) : IsInternalEquivalence f := by
  obtain ⟨g', ⟨u⟩, ⟨c⟩⟩ := h
  have := hF.isEquivalence_mapFunctor b a
  have := hF.isEquivalence_mapFunctor a a
  have := hF.isEquivalence_mapFunctor b b
  let g := (F.mapFunctor b a).objPreimage g'
  let j : F.map g ≅ g' := (F.mapFunctor b a).objObjPreimageIso g'
  exact ⟨g, ⟨(F.mapFunctor a a).preimageIso
      (F.mapId a ≪≫ u ≪≫ whiskerLeftIso _ j.symm ≪≫ (F.mapComp f g).symm)⟩,
    ⟨(F.mapFunctor b b).preimageIso
      (F.mapComp g f ≪≫ whiskerRightIso j _ ≪≫ c ≪≫ (F.mapId b).symm)⟩⟩

/-- A biequivalence reflects equivalence of objects. -/
theorem areEquivalentObjects_of_map (hF : Canon.IsBiequivalence F) {a b : A}
    (h : AreEquivalentObjects (F.obj a) (F.obj b)) : AreEquivalentObjects a b := by
  obtain ⟨f', g', ⟨u⟩, ⟨c⟩⟩ := h
  have := hF.isEquivalence_mapFunctor a b
  let f := (F.mapFunctor a b).objPreimage f'
  let j : F.map f ≅ f' := (F.mapFunctor a b).objObjPreimageIso f'
  exact ⟨f, isInternalEquivalence_of_map hF
    ⟨g', ⟨u ≪≫ whiskerRightIso j.symm g'⟩, ⟨whiskerLeftIso g' j ≪≫ c⟩⟩⟩

end Reflect

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategory B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [SymmetricMonoidalBicategory C]

/-- The components of an equivalence of homomorphisms are internal equivalences. -/
theorem isInternalEquivalence_app {H K : Canon.SymmetricMonoidalHomomorphism B C} {θ : H ⟶ K}
    (h : IsInternalEquivalence θ) (a : B) : IsInternalEquivalence (θ.app a) := by
  obtain ⟨κ, ⟨u⟩, ⟨c⟩⟩ := h
  exact ⟨κ.app a,
    ⟨⟨u.hom.app a, u.inv.app a,
      congrArg (fun m : SymmetricMonoidalModification _ _ => m.app a) u.hom_inv_id,
      congrArg (fun m : SymmetricMonoidalModification _ _ => m.app a) u.inv_hom_id⟩⟩,
    ⟨⟨c.hom.app a, c.inv.app a,
      congrArg (fun m : SymmetricMonoidalModification _ _ => m.app a) c.hom_inv_id,
      congrArg (fun m : SymmetricMonoidalModification _ _ => m.app a) c.inv_hom_id⟩⟩⟩

omit [SymmetricMonoidalBicategory B] in
/-- An internal equivalence is the 1-cell of an equivalence. -/
theorem exists_equivalence_hom {a b : B} {f : a ⟶ b} (h : IsInternalEquivalence f) :
    ∃ e : a ≌ b, e.hom = f := by
  obtain ⟨g, ⟨u⟩, ⟨c⟩⟩ := h
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit u c, rfl⟩

variable {P : Canon.SymmetricMonoidalPresentation.{u}} {I : P.Model B}

/-- Evaluation of the inverse in a model, restricted along the evaluation it inverts, is
equivalent to evaluation in that model. -/
theorem areEquivalentObjects_restrict_evaluate (hI : Canon.IsBiequivalence (evalPseudofunctor I))
    (J : P.Model C) :
    AreEquivalentObjects (restrict I (evaluate J (inverseHomomorphism hI)))
      (evalHomomorphism J) := by
  obtain ⟨θ, hθ⟩ := exists_restrict_evaluate hI J
  refine ⟨θ, θ.isInternalEquivalence_of_components fun x => ?_⟩
  obtain ⟨e, he⟩ := hθ x
  exact he ▸ ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩

/-- A homomorphism whose restriction along an evaluation that is a biequivalence is equivalent
to evaluation in a model is equivalent to evaluation of the inverse in that model. -/
theorem areEquivalentObjects_evaluate (hI : Canon.IsBiequivalence (evalPseudofunctor I))
    {T : Canon.SymmetricMonoidalHomomorphism B C} {J : P.Model C}
    (h : AreEquivalentObjects (restrict I T) (evalHomomorphism J)) :
    AreEquivalentObjects (evaluate J (inverseHomomorphism hI)) T := by
  obtain ⟨θ, hθ⟩ := areEquivalentObjects_restrict_evaluate hI J
  obtain ⟨φ, ψ, ⟨u⟩, ⟨c⟩⟩ := h
  obtain ⟨θ₀, ⟨u₀⟩, ⟨c₀⟩⟩ := hθ
  exact areEquivalentObjects_of_map (F := restrictionPseudofunctor I C)
    (isBiequivalence_restrictionPseudofunctor (I := I) C hI)
    ⟨θ ≫ ψ, φ ≫ θ₀,
      ⟨((WeakInverse.mk u₀ c₀).comp (WeakInverse.mk c.symm u.symm)).unit⟩,
      ⟨((WeakInverse.mk u₀ c₀).comp (WeakInverse.mk c.symm u.symm)).counit⟩⟩

end BordismPresentation.Universal
