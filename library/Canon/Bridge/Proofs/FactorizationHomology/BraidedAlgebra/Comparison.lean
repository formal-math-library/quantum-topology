/-
Cocones on the half plane are compared through the whole disc.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.HalfPlane
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternModel.FrontLoopExtension
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Pattern.Representable
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Transformations

/-!
# Comparisons of cocones on the half plane

The pattern without handles has no loops to respect: an isomorphism of two cocones at the whole
disc extends uniquely to an isomorphism of the cocones.

## Main results

* `FactorizationHomology.Bridge.HalfPlane.homOfWhole`: the extension.
* `HalfPlane.transformation_ext`: transformations are known at the whole disc.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u uE

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E]
  {ρ ρ' : DiscCocone k A E orientation}

/-- Transformations which agree at the whole disc agree. -/
theorem transformation_ext {t t' : ρ.Transformation ρ'}
    (h : t.atOneDisc whole = t'.atOneDisc whole) : t = t' :=
  have := pattern.pathConnectedSpace_discEmbeddings_pattern
  DiscCocone.Transformation.ext_oneDisc whole h

/-- The values at one disc moved along a path class. -/
def oneDiscMove (τ : DiscCocone k A E orientation) {e e' : DiscEmbeddings orientation 1}
    (p : (FundamentalGroupoid.mk e) ⟶ FundamentalGroupoid.mk e') : τ.oneDisc e ≅ τ.oneDisc e' :=
  Functor.isoWhiskerLeft _ ((τ.value 1).mapIso (asIso p))

/-- An isomorphism at the whole disc extends to the cocones. -/
theorem exists_hom_of_whole (ζ : ρ.oneDisc whole ≅ ρ'.oneDisc whole) :
    ∃ f : ρ.Hom ρ', f.toTransformation.atOneDisc whole = ζ.hom := by
  have := pattern.pathConnectedSpace_discEmbeddings_pattern 1
  let p : (FundamentalGroupoid.mk pattern.frontDisc) ⟶ FundamentalGroupoid.mk whole :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath pattern.frontDisc whole)
  obtain ⟨f, hf⟩ := GluingPattern.exists_hom_of_frontLoop
    (oneDiscMove ρ p ≪≫ ζ ≪≫ (oneDiscMove ρ' p).symm) (fun a => a.elim0)
  refine ⟨f, ?_⟩
  have hn : (oneDiscMove ρ p).hom ≫ f.toTransformation.atOneDisc whole =
      f.toTransformation.atOneDisc pattern.frontDisc ≫ (oneDiscMove ρ' p).hom :=
    NatTrans.ext (funext fun x => congr_app ((f.toTransformation.app 1).naturality p) _)
  rw [hf] at hn
  simpa using hn

/-- The isomorphism of cocones extending one at the whole disc. -/
def homOfWhole (ζ : ρ.oneDisc whole ≅ ρ'.oneDisc whole) : ρ.Hom ρ' :=
  (exists_hom_of_whole ζ).choose

/-- It extends the given one. -/
theorem homOfWhole_atOneDisc (ζ : ρ.oneDisc whole ≅ ρ'.oneDisc whole) :
    (homOfWhole ζ).toTransformation.atOneDisc whole = ζ.hom :=
  (exists_hom_of_whole ζ).choose_spec

end FactorizationHomology.Bridge.HalfPlane

end
