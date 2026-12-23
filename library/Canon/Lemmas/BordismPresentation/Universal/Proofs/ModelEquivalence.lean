/-
Homomorphisms given by models, up to equivalence, by evaluations.
-/
import Canon.Lemmas.BordismPresentation.Universal.Proofs.Factor
import Canon.Lemmas.BordismPresentation.Universal.Proofs.RestrictCoordinates

/-!
# Homomorphisms out of a free bicategory and evaluations

Let the homomorphisms given by models in coordinates of a free bicategory `F` carry a generating
model `κ` to these models, and let `I` match `κ` over the equations that hold in `κ`. Then every
model is matched by one over the same equations, models with equivalent evaluations give
equivalent homomorphisms, and every homomorphism out of `F` is given by a model up to equivalence.

* `BordismPresentation.Universal.exists_matching_model`: the matching models.
* `BordismPresentation.Universal.isEquivalentTo_homomorphism_of_matches`: equivalent evaluations
  give equivalent homomorphisms.
* `BordismPresentation.Universal.exists_isEquivalentTo_homomorphism`: the model of a homomorphism.
-/

universe w v t w₁ v₁ u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalPresentation.Free

noncomputable section

namespace BordismPresentation.Universal

open Canon.Bridge

attribute [local instance] symMon

variable {Q : SymmetricMonoidalPresentation.{u}}

/-- The translated generators of `Q` with the equations that hold in a model as relations. -/
abbrev translatedKernel {M : SymMonBicat.{w₁, v₁, u₁}}
    (I : (translatedComputad Q).freePresentation.Model M.carrier) :
    Canon.SymmetricMonoidalPresentation.{u} :=
  kernelPresentation I

/-- A model as a model of its translated kernel. -/
abbrev kernelModel {M : SymMonBicat.{w₁, v₁, u₁}}
    (I : (translatedComputad Q).freePresentation.Model M.carrier) :
    (translatedKernel I).Model M.carrier :=
  ⟨I.toInterpretation, fun h => h⟩

variable {F : SymMonBicat.{u, u, u}} {N : SymMonBicat.{w, v, t}} {κ : Q.Model F}
  (hκ : κ.IsBiequivalence) {I : (translatedComputad Q).freePresentation.Model F.carrier}
  (hI : Matches (P := (translatedComputad Q).freePresentation) id (translatedHom Q)
    (translatedCell Q) κ I)

include hI in
/-- Relations of `Q` hold among the equations of the translated kernel. -/
theorem translatedKernel_rel {a b : FreeMonoidalCategory Q.gen₀}
    {f g : BinarySentence Q.gen₁ a b} {p q : Paragraph Q.gen₂ f g} (h : Q.rel p q) :
    I.toInterpretation.eval₂ (toParagraph id (translatedHom Q) (translatedCell Q) p) =
      I.toInterpretation.eval₂ (toParagraph id (translatedHom Q) (translatedCell Q) q) :=
  eq_of_heq ((hI.paragraph p).symm.trans ((heq_of_eq (congrArg
    (F.normCell κ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) κ.hom) (κ.rel_eq p q h))).trans
      (hI.paragraph q)))

include hκ hI in
/-- Evaluation of the translated kernel in a generating model is a biequivalence. -/
theorem isBiequivalence_kernelModel : Canon.IsBiequivalence (evalPseudofunctor (kernelModel I)) :=
  isBiequivalence_of_matches (h₂ := translatedCell Q) translatedWord_bijective
    translatedSentence_bijective (J := kernelModel I) ⟨hI.obj, hI.hom, hI.hom₂⟩ hκ
    fun _ _ e => cellMk_eq_of_rel (a := ⟨_⟩) (b := ⟨_⟩) e

include hκ hI in
/-- Every model is matched by a model of the translated kernel of a generating one. -/
theorem exists_matching_model (φ : Q.Model N) :
    ∃ J : (translatedKernel I).Model N.carrier,
      Matches id (translatedHom Q) (translatedCell Q) φ J := by
  obtain ⟨J, hJ⟩ := exists_translatedModel φ
  exact ⟨⟨J.toInterpretation, fun h => eval_eq_of_eval_eq hI hJ hκ h⟩,
    hJ.obj, hJ.hom, hJ.hom₂⟩

variable {c : Coordinates Q F} (hc : ∀ φ : Q.Model N, CarriesComposites (c.homomorphism φ) κ φ)

include hκ hI hc in
/-- Models whose evaluations are equivalent give equivalent homomorphisms. -/
theorem isEquivalentTo_homomorphism_of_matches {φ φ' : Q.Model N}
    {J J' : (translatedKernel I).Model N.carrier}
    (hJ : Matches id (translatedHom Q) (translatedCell Q) φ J)
    (hJ' : Matches id (translatedHom Q) (translatedCell Q) φ' J')
    (h : Canon.AreEquivalentObjects (evalHomomorphism J) (evalHomomorphism J')) :
    (c.homomorphism φ).IsEquivalentTo (c.homomorphism φ') := by
  have hK : Matches id (translatedHom Q) (translatedCell Q) κ (kernelModel I) :=
    ⟨hI.obj, hI.hom, hI.hom₂⟩
  rw [← restrict_homomorphism (hc φ) hK hJ, ← restrict_homomorphism (hc φ') hK hJ'] at h
  have e := SymmetricMonoidalHomomorphism.equivalence_isEquivalentTo (M := F) (M' := N)
  exact e.trans (e.symm (isEquivalentTo_ofHom ⟨_, Bicategory.IsEquivalence.id _⟩))
    (isEquivalentTo_ofHom (areEquivalentObjects_of_map
      (F := restrictionPseudofunctor (kernelModel I) N.carrier)
      (isBiequivalence_restrictionPseudofunctor (I := kernelModel I) N.carrier
        (isBiequivalence_kernelModel hκ hI)) h))

include hκ hc in
/-- Every homomorphism out of a free bicategory is given by a model up to equivalence. -/
theorem exists_isEquivalentTo_homomorphism (G : SymmetricMonoidalHomomorphism F N) :
    ∃ φ : Q.Model N, G.IsEquivalentTo (c.homomorphism φ) := by
  obtain ⟨I, hI⟩ := exists_translatedModel κ
  obtain ⟨J, hJ⟩ := exists_model_areEquivalentObjects (restrict (kernelModel I) (Hom.hom G))
  obtain ⟨φ, hφ⟩ := exists_matches (Q := Q) (P := translatedKernel I) id (translatedHom Q)
    (translatedCell Q) (N := N) J fun _ _ h => J.rel (translatedKernel_rel hI h)
  rw [← restrict_homomorphism (hc φ) (I := kernelModel I) ⟨hI.obj, hI.hom, hI.hom₂⟩ hφ] at hJ
  have e := SymmetricMonoidalHomomorphism.equivalence_isEquivalentTo (M := F) (M' := N)
  exact ⟨φ, e.trans (e.symm (isEquivalentTo_ofHom ⟨_, Bicategory.IsEquivalence.id _⟩))
    (isEquivalentTo_ofHom (areEquivalentObjects_of_map
      (F := restrictionPseudofunctor (kernelModel I) N.carrier)
      (isBiequivalence_restrictionPseudofunctor (I := kernelModel I) N.carrier
        (isBiequivalence_kernelModel hκ hI)) hJ))⟩

end BordismPresentation.Universal
