import Canon.AlgebraicTopology.Spectrum.Symmetric.StableModelStructure.Monoidal

universe u

open CategoryTheory MonoidalCategory

namespace SSet.SymmetricSpectrum

namespace MonoidalSanity

/-- Bimorphisms are determined by their components. -/
lemma bimorphism_ext {X Y Z : SSet.SymmetricSpectrum.{u}} {β β' : Bimorphism X Y Z}
    (h : β.b = β'.b) : β = β' := by
  cases β
  cases β'
  cases h
  rfl

/-- Precomposing a bimorphism on the left with an identity does nothing. -/
lemma precompLeft_id {X A Z : SSet.SymmetricSpectrum.{u}} (β : Bimorphism X A Z) :
    β.precompLeft (𝟙 X) = β :=
  bimorphism_ext <| funext fun p => funext fun q => funext fun k => funext fun h => by
    change (𝟙 (X.X p) ▷ A.X q) ≫ β.b p q k h = β.b p q k h
    rw [id_whiskerRight, Category.id_comp]

/-- `𝟙_A ∧ X = 𝟙_{A ∧ X}`. -/
lemma smashWhiskerRight_id (A X : SSet.SymmetricSpectrum.{u})
    [(bimorphisms A X).IsCorepresentable] : smashWhiskerRight (𝟙 A) X = 𝟙 (smash A X) :=
  (congrArg (bimorphisms A X).corepresentableBy.homEquiv.symm
    (precompLeft_id (smashBimorphism A X : Bimorphism A X (smash A X)))).trans
    ((bimorphisms A X).corepresentableBy.homEquiv.symm_apply_apply (𝟙 _))

/-- Identities are stable equivalences. -/
lemma isStableEquivalence_id (A : SSet.SymmetricSpectrum.{u}) : IsStableEquivalence (𝟙 A) :=
  fun _ _ _ => ⟨fun a => ⟨a, by rw [Category.id_comp]⟩,
    fun b b' h => by simpa only [Category.id_comp] using h⟩

/-- Characterisation (generators): for every stable trivial cofibration `f : A → B` and every
symmetric spectrum `X`, cofibrant or not, the map `f ∧ X : A ∧ X → B ∧ X` lies in `K`.
Catalogue: ht-def-the-class-k-of-maps-f-x-for-f-a-stable-trivial-cofibration. -/
theorem smashWhiskerRight_mem_smashStableTrivialCofibrations {A B : SSet.SymmetricSpectrum.{u}}
    (f : A ⟶ B) (hf : stableTrivialCofibrations f) (X : SSet.SymmetricSpectrum.{u})
    [(bimorphisms A X).IsCorepresentable] [(bimorphisms B X).IsCorepresentable] :
    smashStableTrivialCofibrations (smashWhiskerRight f X) :=
  ⟨A, B, f, X, inferInstance, inferInstance, hf, ⟨Iso.refl _⟩⟩

/-- Characterisation: `K` is closed under isomorphism of arrows, so it does not depend on the
chosen smash products.
Catalogue: ht-def-the-class-k-of-maps-f-x-for-f-a-stable-trivial-cofibration. -/
theorem smashStableTrivialCofibrations_respectsIso :
    (smashStableTrivialCofibrations.{u}).RespectsIso :=
  MorphismProperty.RespectsIso.of_respects_arrow_iso _ fun _ _ e ⟨A, B, f, X, i₁, i₂, hf, ⟨e'⟩⟩ =>
    ⟨A, B, f, X, i₁, i₂, hf, ⟨e.symm ≪≫ e'⟩⟩

/-- Agreement with the source's wording in HSS's primitives: `g ∈ K` iff `g` is, up to
isomorphism of arrows, `f ∧ X` for a map `f` that has the left lifting property against every
level trivial fibration (HSS 3.4.1) and is a stable equivalence.
Catalogue: ht-def-the-class-k-of-maps-f-x-for-f-a-stable-trivial-cofibration. -/
theorem mem_smashStableTrivialCofibrations_iff {P Q : SSet.SymmetricSpectrum.{u}} (g : P ⟶ Q) :
    smashStableTrivialCofibrations g ↔
      ∃ (A B : SSet.SymmetricSpectrum.{u}) (f : A ⟶ B) (X : SSet.SymmetricSpectrum.{u})
        (_ : (bimorphisms A X).IsCorepresentable) (_ : (bimorphisms B X).IsCorepresentable),
        levelTrivialFibrations.llp f ∧ IsStableEquivalence f ∧
          Nonempty (Arrow.mk g ≅ Arrow.mk (smashWhiskerRight f X)) :=
  ⟨fun ⟨A, B, f, X, i₁, i₂, hf, e⟩ => ⟨A, B, f, X, i₁, i₂, hf.1, hf.2, e⟩,
    fun ⟨A, B, f, X, i₁, i₂, hc, hw, e⟩ => ⟨A, B, f, X, i₁, i₂, ⟨hc, hw⟩, e⟩⟩

/-- Degenerate case `f = 𝟙_A`: the identity of every smash product `A ∧ X` lies in `K`.
Catalogue: ht-def-the-class-k-of-maps-f-x-for-f-a-stable-trivial-cofibration. -/
theorem id_smash_mem_smashStableTrivialCofibrations (A X : SSet.SymmetricSpectrum.{u})
    [(bimorphisms A X).IsCorepresentable] :
    smashStableTrivialCofibrations (𝟙 (smash A X)) :=
  ⟨A, A, 𝟙 A, X, inferInstance, inferInstance,
    ⟨MorphismProperty.llp_of_isIso _ _, isStableEquivalence_id A⟩,
    ⟨eqToIso (by rw [smashWhiskerRight_id])⟩⟩

end MonoidalSanity

end SSet.SymmetricSpectrum
