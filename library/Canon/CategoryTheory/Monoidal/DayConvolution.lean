import Mathlib.CategoryTheory.Monoidal.DayConvolution.Closed
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Enriched.FunctorCategory

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

universe u v w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {V : Type w} [Category.{v} V]
  [MonoidalCategory V] [MonoidalClosed V]

/-- `Hom(F, G) : c ↦ ∫_j [F j, G(j ⊗ c)]`, the internal hom of Day convolution, as a functor.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.2.5, p. 9.
Catalogue: qt-def-powering-tensor-cotensor-enrichment. -/
def MonoidalCategory.dayInternalHom [∀ F : Cᵒᵖ ⥤ C ⥤ V, HasEnd F] (F G : C ⥤ V) : C ⥤ V :=
  (dayConvolutionInternalHomDiagramFunctor F).obj G ⋙ endFunctor C V

/-- The powering `Map(X, Y) = Hom(p*X, Y)` of `Y ∈ PSh(L × R)` by `X ∈ PSh(L)`, `p` the
projection.
Definition 2.2.5 of the source is stated for simplicial presheaves on symmetric monoidal
categories; here `X` and `Y` are functors into any monoidal closed category `V` (simplicial sets
are not required) and `C`, `R` are monoidal with no symmetry required, so this is more general.
The source's roman `Map(X, Y) ∈ s𝒮et`, its simplicial enrichment, is not this declaration.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.2.5, p. 9.
Catalogue: qt-def-powering-tensor-cotensor-enrichment. -/
def MonoidalCategory.powering {R : Type u} [Category.{v} R] [MonoidalCategory R]
    [∀ F : (C × R)ᵒᵖ ⥤ C × R ⥤ V, HasEnd F] (X : C ⥤ V) (Y : C × R ⥤ V) : C × R ⥤ V :=
  dayInternalHom (Prod.fst _ _ ⋙ X) Y

attribute [local instance] Enriched.FunctorCategory.enrichedOrdinaryCategory

open MonoidalClosed in
/-- `Map_M(X, Y) = ∫_{m ∈ M} Map(X(m), Y(m))`,
`(a, b) ↦ ∫_{(m, a', b')} [X(m, a'), Y(m, a' ⊗ a, b' ⊗ b)]` for `X ∈ PSh(M × L/M)`,
`Y ∈ PSh((M × L/M) × R/L)`; the value is in `PSh(L/M × R/L)`.
The `HasEnrichedHom` hypothesis is about the self-enrichment of `V`, which is the scoped instance
`MonoidalClosed.enrichedOrdinaryCategorySelf`: state anything about `mappingObject` after
`open MonoidalClosed` (or `open MonoidalClosed in`).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.2.6, p. 9.
Catalogue: qt-def-mapping-object-map-m-x-y. -/
def MonoidalCategory.mappingObject {M A B : Type u} [Category.{v} M] [Category.{v} A]
    [Category.{v} B] [MonoidalCategory A] [MonoidalCategory B]
    [∀ F₁ F₂ : (M × A) × B ⥤ V, Enriched.FunctorCategory.HasEnrichedHom V F₁ F₂]
    (X : M × A ⥤ V) (Y : (M × A) × B ⥤ V) : A × B ⥤ V :=
  ((Functor.const (A × B)).obj (op (Prod.fst _ _ ⋙ X))).prod' (Functor.curry.obj (Functor.prod'
      (Functor.prod' (Prod.snd _ _ ⋙ Prod.fst _ _ ⋙ Prod.fst _ _) (Functor.prod' (Prod.snd _ _ ⋙
        Prod.fst _ _ ⋙ Prod.snd _ _) (Prod.fst _ _ ⋙ Prod.fst _ _) ⋙ tensor A))
      (Functor.prod' (Prod.snd _ _ ⋙ Prod.snd _ _) (Prod.fst _ _ ⋙ Prod.snd _ _) ⋙ tensor B) ⋙
        Y)) ⋙
    Functor.uncurry.obj (eHomFunctor V ((M × A) × B ⥤ V))

end CategoryTheory
