import Canon.AlgebraicGeometry.IndScheme.Basic
import Canon.AlgebraicGeometry.IndScheme.IndClosed
import Mathlib.Algebra.Category.Grp.Limits

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

/-- A presentation of a prestack `Y` as a pseudo-indscheme: `Y ≃ colim_{I ∈ S} Z(I)` in prestacks
for a functor `Z : S → IndSch` from an arbitrary small category of indices `S`, every transition
`Z(I₁) → Z(I₂)` ind-proper; `ι` is the family of tautological maps `e(I) : Z(I) → Y`.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.2.1, unnumbered.
Catalogue: rt-def-pseudo-indscheme. -/
structure PseudoIndPresentation (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) where
  /-- The category of indices `S`. -/
  I : Type u
  /-- The category structure on `S` (arbitrary: possibly empty, not necessarily filtered). -/
  [cat : SmallCategory I]
  /-- The functor `Z : S → IndSch`. -/
  Z : I ⥤ AffineScheme.{u}ᵒᵖ ⥤ Type u
  /-- Every `Z(I)` is an ind-scheme. -/
  isIndScheme (i : I) : IsIndScheme (Z.obj i)
  /-- Every transition `Z(I₁) → Z(I₂)` is ind-proper. -/
  isIndProper_map ⦃i j : I⦄ (f : i ⟶ j) : AffineScheme.IsIndProper (Z.map f)
  /-- The tautological maps `e(I) : Z(I) → Y`. -/
  ι : Z ⟶ (Functor.const I).obj Y
  /-- `Y = colim_{I ∈ S} Z(I)` in prestacks. -/
  isColimit : IsColimit (Cocone.mk Y ι)

attribute [instance] PseudoIndPresentation.cat

/-- A prestack `Y` is a pseudo-indscheme if it can be written as `Y ≃ colim_{I ∈ S} Z(I)` in
prestacks for some functor `Z : S → IndSch` whose transition maps are ind-proper.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.2.1, unnumbered.
Catalogue: rt-def-pseudo-indscheme. -/
def IsPseudoIndScheme (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  Nonempty (PseudoIndPresentation Y)

/-- A pseudo-indscheme `p : Y → S` over a scheme `S` is pseudo ind-proper over `S` if some
presentation `Y = colim_I Z(I)` has every composite `Z(I) → Y → S` ind-proper.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.2.5, unnumbered.
Catalogue: rt-def-pseudo-ind-proper-pseudo-indscheme. -/
def IsPseudoIndProperOver {S : Scheme.{u}} {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (p : Y ⟶ Scheme.affinePoints.obj S) : Prop :=
  ∃ P : PseudoIndPresentation Y, ∀ i, AffineScheme.IsIndProper (P.ι.app i ≫ p)

namespace PseudoIndPresentation

variable {Y Y₁ : AffineScheme.{u}ᵒᵖ ⥤ Type u}

/-- The map `f : Y → Y₁` of pseudo-indschemes `Y = colim_S Z`, `Y₁ = colim_{S₁} Z'` induced by a
functor `f_S : S → S₁` of categories of indices and a natural transformation
`f_Z : Z ⇒ Z' ∘ f_S`: the map out of the colimit whose composite with `e(I)` is
`e'(f_S(I)) ∘ f(I)`.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.5.4, unnumbered.
Catalogue: rt-con-map-pseudo-indschemes-compatible-data-indexing-categories. -/
noncomputable def map (P : PseudoIndPresentation Y) (P₁ : PseudoIndPresentation Y₁)
    (fS : P.I ⥤ P₁.I) (fZ : P.Z ⟶ fS ⋙ P₁.Z) : Y ⟶ Y₁ :=
  P.isColimit.desc ((Cocone.precompose fZ).obj ((Cocone.mk Y₁ P₁.ι).whisker fS))

end PseudoIndPresentation

namespace AffineScheme

/-- A map `f : Y₁ → Y₂` of prestacks is pseudo ind-schematic if for every affine test scheme
`S → Y₂` the base change `S ×_{Y₂} Y₁` is a pseudo-indscheme.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.2.5, unnumbered.
Catalogue: rt-def-pseudo-ind-schematic-map. -/
def IsPseudoIndSchematic : MorphismProperty (AffineScheme.{u}ᵒᵖ ⥤ Type u) := fun _ Y₂ f =>
  ∀ ⦃S : Scheme.{u}⦄ [IsAffine S] (s : Scheme.affinePoints.obj S ⟶ Y₂),
    IsPseudoIndScheme (pullback f s)

/-- A map `f : Y₁ → Y₂` of prestacks is pseudo ind-proper if for every affine test scheme
`S → Y₂` the base change `S ×_{Y₂} Y₁ → S` is a pseudo-indscheme pseudo ind-proper over `S` (in
particular `f` is pseudo ind-schematic).
See more: Gaitsgory, The contractibility of the space of rational maps, §1.2.5, unnumbered.
Catalogue: rt-def-pseudo-ind-proper-map. -/
def IsPseudoIndProper : MorphismProperty (AffineScheme.{u}ᵒᵖ ⥤ Type u) := fun _ Y₂ f =>
  ∀ ⦃S : Scheme.{u}⦄ [IsAffine S] (s : Scheme.affinePoints.obj S ⟶ Y₂),
    IsPseudoIndProperOver (pullback.snd f s)

end AffineScheme

/-- The category of closed subschemes `Y ⊂ Z` of a prestack `Z`: schemes `Y` with a
closed embedding `Y → Z` of prestacks, and maps of schemes over `Z`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§5.3.24, prose.
Catalogue: rt-def-ad-hoc-de-rham-cohomology-ind-scheme. -/
abbrev ClosedSubscheme (Z : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun T : CostructuredArrow Scheme.affinePoints Z =>
    AffineScheme.IsClosedEmbedding T.hom

/-- The ad hoc de Rham cohomology of an ind-scheme `Z`: the inverse limit of `H(Y)` over all
closed subschemes `Y ⊂ Z` (the category `ClosedSubscheme Z`), where `H = H^a_DR(−, Ω)` is the
(naive, non-derived) de Rham cohomology of schemes in degree `a`, a parameter.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§5.3.24, prose.
Catalogue: rt-def-ad-hoc-de-rham-cohomology-ind-scheme. -/
noncomputable def adHocDeRhamCohomology (H : Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u})
    (Z : AffineScheme.{u}ᵒᵖ ⥤ Type u) : AddCommGrpCat.{u + 1} :=
  limit ((ObjectProperty.ι _).op ⋙ (CostructuredArrow.proj Scheme.affinePoints Z).op ⋙ H ⋙
    AddCommGrpCat.uliftFunctor.{u + 1, u} : (ClosedSubscheme Z)ᵒᵖ ⥤ AddCommGrpCat.{u + 1})

end AlgebraicGeometry
