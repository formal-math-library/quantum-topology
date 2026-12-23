import Canon.AlgebraicTopology.Spectrum.Symmetric.Triangulated

open CategoryTheory CartesianMonoidalCategory

universe u

namespace SSet.SymmetricSpectrum.TriangulatedSanity

open Localization

variable {D : Type*} [Category* D] (L : SSet.SymmetricSpectrum.{u} ⥤ D)
  [L.IsLocalization stableEquivalences]

open MonoidalCategory Simplicial

/-- Precomposition of a simplicial homotopy `a ≃ b : P → K` with `s : W → P`. -/
noncomputable def homotopyPrecomp {W P K : SSet.{u}} (s : W ⟶ P) {a b : P ⟶ K}
    (H : SSet.Homotopy a b) : SSet.Homotopy (s ≫ a) (s ≫ b) :=
  RelativeMorphism.Homotopy.precomp H (RelativeMorphism.botEquiv.symm s)
    (Subcomplex.isInitialBot.hom_ext _ _)

/-- `homotopyPrecomp s H` is `s ▷ Δ[1]` followed by `H`. -/
theorem homotopyPrecomp_h {W P K : SSet.{u}} (s : W ⟶ P) {a b : P ⟶ K}
    (H : SSet.Homotopy a b) : (homotopyPrecomp s H).h = s ▷ _ ≫ H.h := rfl

/-- A homotopy `H : b ≃ b'` of morphisms `B → E` of symmetric spectra, precomposed with
`f : A → B`, is a homotopy `f ≫ b ≃ f ≫ b'` (levelwise `(fₙ ▷ Δ[1]) ≫ Hₙ`). -/
noncomputable def precompHomotopy {A B E : SSet.SymmetricSpectrum.{u}} (f : A ⟶ B)
    {b b' : B ⟶ E} (H : Homotopy b b') : Homotopy (f ≫ b) (f ≫ b') :=
  { app := fun n => homotopyPrecomp (Hom.app f n) (H.app n)
    base := fun n => by
      simp only [homotopyPrecomp_h]
      rw [← comp_whiskerRight_assoc, Hom.base, H.base]
    act := fun n γ => by
      simp only [homotopyPrecomp_h]
      rw [← comp_whiskerRight_assoc, Hom.act, comp_whiskerRight_assoc, H.act, Category.assoc]
    σ := fun n => by
      simp only [homotopyPrecomp_h, comp_whiskerRight, Category.assoc, H.σ]
      rw [← comp_whiskerRight_assoc (A.σ n), Hom.σ, comp_whiskerRight]
      simp only [← Category.assoc]
      congr 1 }

/-- The induced map `[f, E] : [B, E] → [A, E]`, `[b] ↦ [f ≫ b]`, on homotopy classes. -/
noncomputable def precompClass {A B : SSet.SymmetricSpectrum.{u}} (f : A ⟶ B)
    (E : SSet.SymmetricSpectrum.{u}) : HomotopyClasses B E → HomotopyClasses A E :=
  Quot.lift (fun b => (Quot.mk _ (f ≫ b) : HomotopyClasses A E))
    (fun _ _ ⟨H⟩ => Quot.sound ⟨precompHomotopy f H⟩)

/-- Lemma: precomposition with `f : A → B` descends to homotopy classes: for every symmetric
spectrum `E` there is exactly one map from homotopy classes of maps `B → E` to homotopy classes
of maps `A → E` sending the class of `b` to the class of `f ≫ b` (a homotopy `b ≃ b'`
precomposes to a homotopy `f ≫ b ≃ f ≫ b'`).
Catalogue: ht-def-stable-equivalence-of-symmetric-spectra. -/
theorem precomp_descends {A B : SSet.SymmetricSpectrum.{u}} (f : A ⟶ B)
    (E : SSet.SymmetricSpectrum.{u}) :
    ∃! φ : HomotopyClasses B E → HomotopyClasses A E,
      ∀ b : B ⟶ E, φ (Quot.mk _ b) = Quot.mk _ (f ≫ b) := by
  refine ⟨precompClass f E, fun _ => rfl, fun φ hφ => funext fun c => ?_⟩
  induction c using Quot.ind with
  | mk b => exact hφ b

/-- Characterisation (Definition 4.11, first clause, as printed): `f` is in `stableEquivalences`
iff for every injective Ω-spectrum `E` the map induced by precomposition with `f`, from homotopy
classes of maps `B → E` to homotopy classes of maps `A → E`, is bijective.
Catalogue: ht-def-stable-equivalence-of-symmetric-spectra. -/
theorem stableEquivalences_iff_bijective {A B : SSet.SymmetricSpectrum.{u}} (f : A ⟶ B) :
    stableEquivalences f ↔ ∀ E : SSet.SymmetricSpectrum.{u}, IsInjective E → IsOmegaSpectrum E →
      ∃ φ : HomotopyClasses B E → HomotopyClasses A E,
        (∀ b : B ⟶ E, φ (Quot.mk _ b) = Quot.mk _ (f ≫ b)) ∧ Function.Bijective φ := by
  constructor
  · intro hf E hE hO
    obtain ⟨h1, h2⟩ := hf E hE hO
    refine ⟨precompClass f E, fun _ => rfl, fun c c' h => ?_, fun c => ?_⟩
    · induction c using Quot.ind with
      | mk b =>
        induction c' using Quot.ind with
        | mk b' => exact h2 b b' h
    · induction c using Quot.ind with
      | mk a =>
        obtain ⟨b, hb⟩ := h1 a
        exact ⟨Quot.mk _ b, hb⟩
  · intro h E hE hO
    obtain ⟨φ, hφ, hinj, hsurj⟩ := h E hE hO
    refine ⟨fun a => ?_, fun b b' hb => hinj ?_⟩
    · obtain ⟨c, hc⟩ := hsurj (Quot.mk _ a)
      induction c using Quot.ind with
      | mk b => exact ⟨b, (hφ b).symm.trans hc⟩
    · rw [hφ, hφ]
      exact hb

/-- Characterisation: `stableEquivalences` contains the identities and is closed under
composition (precomposition being well defined on homotopy classes), as the class of morphisms
inverted by a localization is.
Catalogue: ht-def-stable-equivalence-of-symmetric-spectra. -/
theorem stableEquivalences_isMultiplicative :
    (stableEquivalences : MorphismProperty SSet.SymmetricSpectrum.{u}).IsMultiplicative :=
  { id_mem := fun _ _ _ _ => ⟨fun a => ⟨a, by rw [Category.id_comp]⟩,
      fun b b' h => by simpa only [Category.id_comp] using h⟩
    comp_mem := fun f g hf hg E hE hO => by
      obtain ⟨hf1, hf2⟩ := hf E hE hO
      obtain ⟨hg1, hg2⟩ := hg E hE hO
      refine ⟨fun a => ?_, fun c c' h => ?_⟩
      · obtain ⟨b, hb⟩ := hf1 a
        obtain ⟨c, hc⟩ := hg1 b
        refine ⟨c, ?_⟩
        have h' := congrArg (precompClass f E) hc
        rw [Category.assoc]
        exact h'.trans hb
      · exact hg2 c c' (hf2 _ _ (by simpa only [Category.assoc] using h)) }

end SSet.SymmetricSpectrum.TriangulatedSanity
