import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.CategoryTheory.MorphismProperty.Representable

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

variable {𝒟 : Type*} [Category 𝒟]

/-- A morphism `f : X → Y` of derived schemes is a closed embedding when the induced map of
classical truncations `ᶜˡX → ᶜˡY` is a closed embedding of classical schemes. Here the derived
schemes form a category `𝒟` with classical truncation `cl : 𝒟 ⥤ Scheme`, and the closed
embeddings of `𝒟` are the inverse image of Mathlib's closed immersions under `cl`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.1.1, unnumbered.
Catalogue: rt-def-closed-embedding-2. -/
def closedEmbeddingAlong (cl : 𝒟 ⥤ Scheme.{u}) : MorphismProperty 𝒟 :=
  MorphismProperty.inverseImage @IsClosedImmersion cl

/-- Auxiliary: the inverse image of Mathlib's `IsImmersion` under an arbitrary functor
`cl : 𝒟 ⥤ Scheme`. It is GR's locally closed embedding only when `cl` is the classical truncation;
the declaration with that binder is `locallyClosedEmbedding`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Definition 1.2.6 (auxiliary;
the printed notion is a locally closed embedding of derived schemes over `k`).
Catalogue: ht-def-locally-closed-immersion. -/
def locallyClosedEmbeddingAlong (cl : 𝒟 ⥤ Scheme.{u}) : MorphismProperty 𝒟 :=
  MorphismProperty.inverseImage @IsImmersion cl

/-- The data that make `cl' : 𝒟 ⥤ Sch_k` a classical truncation, as far as open subschemes go.
Here `Sch_k = Over (Spec k)` is the category of classical schemes over the field `k`, and the
truncation into Mathlib's `Scheme` is `cl = cl' ⋙ Over.forget`. The class asks: `𝒟` carries a
class `IsOpen` of open embeddings, sent by `cl` to open immersions; `cl'` is right adjoint to a
fully faithful inclusion `ι : Sch_k ⥤ 𝒟`; every open of `cl Y` is the image under `cl` of an open
embedding into `Y`; and a map `f` factors through an open embedding `j`, uniquely, as soon as
`cl f` lands in the image of `cl j`. This class is ours. `IsOpen`, `isOpenImmersion_map`, `lift`,
`factor` are what the comparison with Definition 1.2.6 uses; `ι`, `adj`, `fullyFaithful` only tie
`cl'`. `𝒟` is a 1-category: GR's `Sch` enters through its homotopy category.
Not claimed: that every such `cl'` comes from derived schemes; derived schemes are not built here.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Definition 1.2.6 (auxiliary;
the printed notion is a locally closed embedding of derived schemes over `k`).
Catalogue: ht-def-locally-closed-immersion. -/
class IsClassicalTruncation {k : Type u} [Field k]
    (cl' : 𝒟 ⥤ Over (Spec (CommRingCat.of k))) where
  /-- The open embeddings of `𝒟`. -/
  IsOpen : MorphismProperty 𝒟
  /-- The truncation of an open embedding is an open immersion. -/
  isOpenImmersion_map {V Y : 𝒟} (j : V ⟶ Y) : IsOpen j →
    IsOpenImmersion ((cl' ⋙ Over.forget _).map j)
  /-- The inclusion of classical schemes over `k`. -/
  ι : Over (Spec (CommRingCat.of k)) ⥤ 𝒟
  /-- The classical truncation `cl'` is right adjoint to the inclusion. -/
  adj : ι ⊣ cl'
  /-- The inclusion is fully faithful. -/
  fullyFaithful : ι.FullyFaithful
  /-- Every open of `cl Y` is the image of an open embedding into `Y`. -/
  lift {Y : 𝒟} (U : ((cl' ⋙ Over.forget _).obj Y).Opens) :
    ∃ (V : 𝒟) (j : V ⟶ Y), IsOpen j ∧
      Set.range ((cl' ⋙ Over.forget _).map j) = (U : Set ((cl' ⋙ Over.forget _).obj Y))
  /-- Factorisation through an open embedding is detected by `cl`, and is unique. -/
  factor {X V Y : 𝒟} (j : V ⟶ Y) (f : X ⟶ Y) : IsOpen j →
    Set.range ((cl' ⋙ Over.forget _).map f) ⊆ Set.range ((cl' ⋙ Over.forget _).map j) →
      ∃! g : X ⟶ V, g ≫ j = f

/-- A morphism `f : X → Y` of derived schemes is a locally closed embedding if `Y` contains an open
subscheme `Y°` such that `f` is a closed embedding `X → Y°`. Here `cl' : 𝒟 ⥤ Sch_k` carries the data
of a classical truncation (`IsClassicalTruncation`) and `cl = cl' ⋙ Over.forget`; open subschemes
of `Y` are then those of `cl Y`, and `f` is a locally closed embedding iff `cl f` is an immersion:
the inverse image of Mathlib's `IsImmersion` under `cl`. This is GR's notion only at the classical
truncation of derived schemes over `k`, which is not built here; the one instance in this file is
the degenerate one `𝒟 = Sch_k`, `cl' = 𝟭`, where it is the classical notion.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Definition 1.2.6.
Catalogue: ht-def-locally-closed-immersion. -/
def locallyClosedEmbedding {k : Type u} [Field k] (cl' : 𝒟 ⥤ Over (Spec (CommRingCat.of k)))
    [IsClassicalTruncation cl'] : MorphismProperty 𝒟 :=
  locallyClosedEmbeddingAlong (cl' ⋙ Over.forget _)

/-- Classical schemes over `k`: the identity of `Sch_k` is a classical truncation, with the maps
whose underlying map is an open immersion as open embeddings. This term is degenerate: `𝒟 = Sch_k`,
the inclusion is the identity and the adjunction is the identity adjunction; it is no model of
derived schemes.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Definition 1.2.6 (auxiliary;
the printed notion is a locally closed embedding of derived schemes over `k`).
Catalogue: ht-def-locally-closed-immersion. -/
noncomputable instance IsClassicalTruncation.id (k : Type u) [Field k] :
    IsClassicalTruncation (𝟭 (Over (Spec (CommRingCat.of k)))) where
  IsOpen := fun _ _ j => IsOpenImmersion j.left
  isOpenImmersion_map _ h := h
  ι := 𝟭 _
  adj := Adjunction.id
  fullyFaithful := Functor.FullyFaithful.id _
  lift {Y} U := ⟨Over.mk (U.ι ≫ Y.hom), Over.homMk U.ι, (inferInstance : IsOpenImmersion U.ι),
    U.range_ι⟩
  factor {X V Y} j f h hf := by
    have : IsOpenImmersion j.left := h
    replace hf : Set.range f.left ⊆ Set.range j.left := hf
    refine ⟨Over.homMk (IsOpenImmersion.lift j.left f.left hf) ?_, ?_, ?_⟩
    · rw [← Over.w j, ← Category.assoc, IsOpenImmersion.lift_fac, Over.w f]
    · exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac j.left f.left hf)
    · intro g hg
      exact Over.OverMorphism.ext
        (IsOpenImmersion.lift_uniq j.left f.left hf g.left (congrArg CommaMorphism.left hg))

/-- A factorisation `X --ι--> Z --j--> Y` of `f = ι ≫ j` exhibits `Z` as the closure of the image
of `f` (written `f(X)`) if it is an initial object of `Sch_{X/, closed in Y}`: `j` is a closed
embedding and for every factorisation `X --ι'--> Z' --j'--> Y` of `f` with `j'` a closed embedding
there is a unique `u : Z → Z'` under `X` and over `Y`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.2.1, formula (1.4).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.2.1, unnumbered.
Catalogue: ht-def-scheme-theoretic-image. -/
def IsClosureOfImageAlong (cl : 𝒟 ⥤ Scheme.{u}) {X Z Y : 𝒟} (ι : X ⟶ Z) (j : Z ⟶ Y) : Prop :=
  closedEmbeddingAlong cl j ∧
    ∀ ⦃Z' : 𝒟⦄ (ι' : X ⟶ Z') (j' : Z' ⟶ Y), closedEmbeddingAlong cl j' → ι' ≫ j' = ι ≫ j →
      ∃! v : Z ⟶ Z', ι ≫ v = ι' ∧ v ≫ j' = j

namespace AffineScheme

/-- A map `f : Y₁ → Y₂` of prestacks is a closed embedding if for every affine test scheme `S`
and every map `s : S → Y₂` the base change `S ×_{Y₂} Y₁ → S` is a closed embedding of schemes; in
particular `S ×_{Y₂} Y₁` is a scheme. Stated for classical prestacks `AffineSchemeᵒᵖ ⥤ Type u`,
as Mathlib's `MorphismProperty.presheaf` of the closed immersions of affine schemes: every base
change along a map from a representable `S` is representable by an affine `Z`, and `Z → S` is a
closed immersion.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.1.3, unnumbered.
Catalogue: rt-def-closed-embedding. -/
def IsClosedEmbedding : MorphismProperty (AffineScheme.{u}ᵒᵖ ⥤ Type u) :=
  (MorphismProperty.inverseImage @IsClosedImmersion forgetToScheme).presheaf

end AffineScheme

end AlgebraicGeometry
