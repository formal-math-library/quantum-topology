import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.HomotopyComplete
import Canon.AlgebraicTopology.Quasicategory.HomotopyGroups
import Canon.AlgebraicTopology.SimplicialCategory.CoherentDiagram
/-!
# Presheaves of sets and presheaves of spaces

Discrete spaces, the embedding of presheaves of sets into presheaves of spaces, the comparison
functors that it gives, and fibrewise localizations.
-/

universe w u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  SimplicialCategory Opposite

namespace SSet

/-- The Kan complex at the object `i` of an `n`-simplex of `S = N_Δ(Kan)`; for `n = 0`, the
Kan complex `K` classified by the object (the Kan fibration `K ⟶ Δ⁰`).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.8.1.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040; Groth, A short course on ∞-categories,
arXiv:1007.2925, Definition 1.5; Riehl and Verity, ∞-Cosmoi for Lean, Definition 1.2.14.
See more: Lurie, Higher Algebra, p. 12, prose (Notation and Terminology).
Catalogue: ht-def-discrete-groupoid-0-truncated-object. -/
def simplexSpace {n : ℕ} (σ : infinityCategoryOfSpaces.{w} _⦋n⦌) (i : Fin (n + 1)) : SSet.{w} :=
  ((show EnrichedFunctor SSet (SimplicialThickening (ULift (Fin (n + 1))))
    (ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{w})) from σ).obj ⟨⟨i⟩⟩).obj

/-- An object `x` of `S` is *discrete* (a `0`-truncated space): the Kan complex `K` it classifies
has `πₙ(K, v) = π₀(Ωⁿ(K, v))` trivial for every vertex `v` and every `n ≥ 1`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.8.1.
See more: Lurie, Kerodon, Proposition 3.5.7.7 (tag 054V), n = 0; Construction 5.5.1.1 for S; Lurie,
Higher Topos Theory, arXiv:math/0608040, Definition 5.5.6.1.
See more: Lurie, Higher Algebra, p. 12, prose (Notation and Terminology).
Catalogue: ht-def-discrete-groupoid-0-truncated-object. -/
def infinityCategoryOfSpaces.IsDiscrete (x : infinityCategoryOfSpaces.{w} _⦋0⦌) : Prop :=
  ∀ (v : (simplexSpace x 0) _⦋0⦌) (n : ℕ), Subsingleton
    (PointedSSet.homotopyGroup (Under.mk ((simplexSpace x 0).unitHomEquiv.symm v)) (n + 1)).X

/-- The path `{0, 1}` from `0` to `1` in `Fin 2`, the vertex of the mapping space of the
simplicial thickening that an edge of `N_Δ(Kan)` sends to its underlying map.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.8.5.
See more: Lurie, Kerodon, Construction 5.5.1.1.
Catalogue: ht-con-embedding-of-set-valued-presheaves-into-s-valued-presheaves. -/
def edgePath : SimplicialThickening.Path (ULift.up (0 : Fin 2)) (ULift.up 1) where
  I := Set.univ
  left := trivial
  right := trivial
  left_le k _ := show (0 : Fin 2) ≤ k.down from Fin.zero_le _
  le_right k _ := show k.down ≤ 1 from Fin.le_last _

/-- The map of Kan complexes `K₀ ⟶ K₁` underlying an edge of `S = N_Δ(Kan)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.8.5.
See more: Lurie, Kerodon, Construction 5.5.1.1.
Catalogue: ht-con-embedding-of-set-valued-presheaves-into-s-valued-presheaves. -/
noncomputable def infinityCategoryOfSpaces.edgeMap (σ : infinityCategoryOfSpaces.{w} _⦋1⦌) :
    simplexSpace σ 0 ⟶ simplexSpace σ 1 :=
  ((homEquiv' _ _).symm (((show EnrichedFunctor SSet (SimplicialThickening (ULift (Fin 2)))
    (ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{w})) from σ).map
      ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) (nerveEquiv.symm edgePath))).hom

/-- `j : N(set) ⟶ S` is *the embedding `ȷ` of sets as discrete ∞-groupoids*: for every map of sets
`f : I ⟶ J`, the edge `j(f)` is, up to isomorphisms of its ends, `N(Discrete f)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.8.5.
See more: Lurie, Kerodon, Construction 5.5.1.1.
Catalogue: ht-con-embedding-of-set-valued-presheaves-into-s-valued-presheaves. -/
def IsDiscreteSpacesEmbedding (j : nerve (Type w) ⟶ infinityCategoryOfSpaces.{w}) : Prop :=
  ∀ ⦃I J : Type w⦄ (f : I ⟶ J),
    ∃ (e₀ : simplexSpace (j.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) 0 ≅ nerve (Discrete I))
      (e₁ : simplexSpace (j.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) 1 ≅ nerve (Discrete J)),
      e₀.inv ≫ infinityCategoryOfSpaces.edgeMap (j.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) ≫
        e₁.hom = nerveMap (Discrete.functor fun i => Discrete.mk (f i))

/-- Evaluation of presheaves on nerves, `N(Aᵒᵖ) × N(Fun(Aᵒᵖ, set)) ⟶ N(set)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.8.5.
See more: Lurie, Kerodon, Construction 5.5.1.1.
Catalogue: ht-con-embedding-of-set-valued-presheaves-into-s-valued-presheaves. -/
def nerveEvaluation (A : Type (w + 1)) [SmallCategory A] :
    nerve Aᵒᵖ ⊗ nerve (Aᵒᵖ ⥤ Type w) ⟶ nerve (Type w) where
  app n := ↾fun (x : (nerve Aᵒᵖ).obj n × (nerve (Aᵒᵖ ⥤ Type w)).obj n) =>
    x.1.prod' x.2 ⋙ evaluationUncurried Aᵒᵖ (Type w)
  naturality _ _ _ := rfl

/-- The *embedding of set-valued into `S`-valued presheaves*,
`ȷ : N(Hom(Aᵒᵖ, set)) ⟶ Hom(N(A)ᵒᵖ, S)`, induced levelwise by `j : N(set) ⟶ S`: the curried
composite of evaluation and `j`. The usual `ȷ` is the case `IsDiscreteSpacesEmbedding j`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.8.5.
See more: Lurie, Kerodon, Construction 5.5.1.1.
Catalogue: ht-con-embedding-of-set-valued-presheaves-into-s-valued-presheaves. -/
noncomputable def presheafEmbedding (A : Type (w + 1)) [SmallCategory A]
    (j : nerve (Type w) ⟶ infinityCategoryOfSpaces.{w}) :
    nerve (Aᵒᵖ ⥤ Type w) ⟶ (ihom (nerve Aᵒᵖ)).obj infinityCategoryOfSpaces.{w} :=
  curry (nerveEvaluation A ≫ j)

/-- The map `D ⟶ E` of a vertex of `Fun(D, E)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.8.7.
See more: Ramero, ∞-Categories and Homotopical Algebra; Lurie, Kerodon.
Catalogue: ht-con-the-comparison-functor-from-set-valued-presheaves-over-x-to. -/
noncomputable def ihomVertexMap {D E : SSet.{u}} (Φ : ((ihom D).obj E) _⦋0⦌) : D ⟶ E :=
  lift (𝟙 D) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ uncurry (yonedaEquiv.symm Φ)

/-- The component `Δ¹ × D ⟶ E` at a vertex `Φ` of a transformation
`η : Δ¹ × Fun(D, E) ⟶ Fun(D, E)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.8.7.
See more: Ramero, ∞-Categories and Homotopical Algebra; Lurie, Kerodon.
Catalogue: ht-con-the-comparison-functor-from-set-valued-presheaves-over-x-to. -/
noncomputable def ihomTransformationAt {D E : SSet.{u}}
    (η : Δ[1] ⊗ (ihom D).obj E ⟶ (ihom D).obj E) (Φ : ((ihom D).obj E) _⦋0⦌) : Δ[1] ⊗ D ⟶ E :=
  lift (snd _ _) (fst _ _) ≫ uncurry (lift (𝟙 Δ[1]) (const Φ) ≫ η)

/-- `ρ` is the *comparison functor* `(τ)_! ∘ ȷ : N(Hom(Aᵒᵖ, set)) ⟶ Hom(Y, S)`:
`ρ = ȷ ≫ L` for a functor `L : Hom(N(Aᵒᵖ), S) ⟶ Hom(Y, S)` and a unit `η : 1 ⟶ τ^* ∘ L`, a natural
transformation on all of `Hom(N(Aᵒᵖ), S)` (its ends `{0} × Hom` and `{1} × Hom` are the identity
and `τ^* ∘ L`, with `τ^*` restriction along `τ`), whose component at every `Φ` is universal among
the maps from `Φ` to values of `τ^*` (`IsUniversalUnit`): `L Φ` is the left Kan extension of `Φ`
along `τ`, for any simplicial set `Y`. Usual case: `A = Δ/X`, `τ = τ_Xᵒᵖ`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.8.7.
See more: Ramero, ∞-Categories and Homotopical Algebra; Lurie, Kerodon.
Catalogue: ht-con-the-comparison-functor-from-set-valued-presheaves-over-x-to. -/
def IsComparisonFunctor (A : Type (w + 1)) [SmallCategory A] {Y : SSet.{w + 1}}
    (j : nerve (Type w) ⟶ infinityCategoryOfSpaces.{w}) (τ : nerve Aᵒᵖ ⟶ Y)
    (ρ : nerve (Aᵒᵖ ⥤ Type w) ⟶ (ihom Y).obj infinityCategoryOfSpaces.{w}) : Prop :=
  ∃ (L : (ihom (nerve Aᵒᵖ)).obj infinityCategoryOfSpaces.{w} ⟶
      (ihom Y).obj infinityCategoryOfSpaces.{w})
    (η : Δ[1] ⊗ (ihom (nerve Aᵒᵖ)).obj infinityCategoryOfSpaces.{w} ⟶
      (ihom (nerve Aᵒᵖ)).obj infinityCategoryOfSpaces.{w}),
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ η = 𝟙 _ ∧
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ η =
      L ≫ eHomWhiskerRight SSet τ infinityCategoryOfSpaces.{w} ∧
    (∀ Φ, IsUniversalUnit τ (ihomVertexMap Φ) (ihomVertexMap (L.app _ Φ))
      (ihomTransformationAt η Φ)) ∧ ρ = presheafEmbedding A j ≫ L

namespace FibrationData

variable {C : SSet.{u}}

/-- The *fibrewise weak equivalences* `W(X, C)` of `Hom(X, C)`, for weak equivalences on `C` given
as fibration data `T` on `C.op`: the edges whose value at every vertex of `X` lies in `W`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.9.1.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Theorem 1.1; Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009,
Definition 9.2.1.
Catalogue: ht-con-localisation-of-hom-x-c-by-fibrewise-weak-equivalences. -/
def fibrewiseWeakEquivalencesOp (T : FibrationData C.op) (X : SSet.{u}) :
    Set (((ihom X).obj C) _⦋1⦌) :=
  {φ | ∀ x : X _⦋0⦌, opObjEquiv.symm ((evalAt C x).app _ φ) ∈ T.weakEquivalences}

/-- `γ : Hom(X, C) ⟶ L` is *the localisation `γ^X` by the fibrewise weak equivalences* (7.9.1.1):
it exhibits `L` as `Hom(X, C)[W(X, C)⁻¹]`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.9.1.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Theorem 1.1; Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009,
Definition 9.2.1.
Catalogue: ht-con-localisation-of-hom-x-c-by-fibrewise-weak-equivalences. -/
def IsFibrewiseLocalization (T : FibrationData C.op) (X : SSet.{u}) [C.Quasicategory]
    {L : QCat.{u}} (γ : (⟨(ihom X).obj C, inferInstance⟩ : QCat.{u}) ⟶ L) : Prop :=
  QCat.IsLocalization γ (T.fibrewiseWeakEquivalencesOp X)

end FibrationData

end SSet
