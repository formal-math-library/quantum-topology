import Canon.AlgebraicTopology.Quasicategory.Stable.Morita
import Canon.AlgebraicTopology.Quasicategory.Stable.VerdierQuotient.StableSubcategory

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite HomotopicalAlgebra

noncomputable section

namespace SSet

/-- The *tensor product* `A ⊗̂ B`: stable idempotent complete, with a bi-exact `A × B ⟶ A ⊗̂ B`
inducing `h Fun^ex(A ⊗̂ B, E) ≃ h Fun^{ex,ex}(A × B, E)` for stable idempotent-complete `E`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §3.1, unnumbered.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers, Proposition 4.4, proof.
Catalogue: ht-def-tensor-product-of-stable-categories. -/
structure StableTensorProduct (A B : SSet.{u}) where
  isStable : IsStableCategory A ∧ IsStableCategory B
  /-- The ∞-category `A ⊗̂ B`. -/
  carrier : SSet.{u}
  isStableCategory : IsStableCategory carrier
  isIdempotentComplete : IsIdempotentComplete carrier
  /-- The bi-exact functor `A × B ⟶ A ⊗̂ B`. -/
  mul : A ⊗ B ⟶ carrier
  isBiexact : IsBiexact mul
  universal (E : SSet.{u}) : IsStableCategory E → IsIdempotentComplete E →
    (∀ G G' : ((ihom carrier).obj E) _⦋0⦌, IsExactFunctor (homOfVertex G) →
      IsExactFunctor (homOfVertex G') → Function.Bijective
        ((hoFunctor.map ((pre mul).app E)).toFunctor.map : (hoObj G ⟶ hoObj G') → _)) ∧
    ∀ H : ((ihom (A ⊗ B)).obj E) _⦋0⦌, IsBiexact (homOfVertex H) → ∃ G,
      IsExactFunctor (homOfVertex G) ∧
        Nonempty ((hoFunctor.map ((pre mul).app E)).toFunctor.obj (hoObj G) ≅ hoObj H)

/-- `A` is *smooth*: the bimodule `map : Aᵒᵖ × A ⟶ S∞` is a perfect `Aᵒᵖ ⊗̂ A`-module: it
factors through `Aᵒᵖ ⊗̂ A` by a compact object `M` of `Fun^ex(Aᵒᵖ ⊗̂ A, S∞)`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §1.3, unnumbered.
Catalogue: ht-def-smooth-stable-category. -/
def IsSmooth {A : SSet.{u}} (S : MappingSpectrumFunctor A) : Prop :=
  ∃ (T : StableTensorProduct (uliftFunctor.{u + 1, u}.obj A).op (uliftFunctor.{u + 1, u}.obj A))
    (M : (funEx T.carrier infinityCategoryOfSpectra.{u} : SSet.{u + 1}) _⦋0⦌),
    Nonempty (hoObj (diagramVertex (T.mul ≫ homOfVertex M.1)) ≅ hoObj (diagramVertex S.map)) ∧
      IsCompactObject.{u} M

end SSet

namespace CategoryTheory.SpectralCategory

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  [MonoidalClosed V]

variable [CategoryWithWeakEquivalences V]

/-- Each `A(a, a') ⟶ B(Fa, Fa')` is a weak equivalence and each `B(-, b)` is, up to
isomorphism, in the triangulated hull of the `B(-, Fa)` in `D(B)`, for any supplied pretriangulated
structure on `D(B)`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 2.7
(auxiliary; the printed notion is `IsPuppeTriangulatedEquivalence`).
Catalogue: ht-def-triangulated-equivalence. -/
structure IsTriangulatedEquivalence {A B : Type w} [EnrichedCategory V A] [EnrichedCategory V B]
    (F : EnrichedFunctor V A B) [HasZeroObject (DerivedCategory V B)]
    [HasShift (DerivedCategory V B) ℤ] [Preadditive (DerivedCategory V B)]
    [∀ n : ℤ, (shiftFunctor (DerivedCategory V B) n).Additive]
    [Pretriangulated (DerivedCategory V B)] : Prop where
  quasiFullyFaithful (a a' : A) : WeakEquivalence (F.map a a')
  generates (b : B) (P : ObjectProperty (DerivedCategory V B)) [P.IsTriangulated] :
    (∀ a, P ((pointwiseWeakEquivalences V B).Q.obj (Modules.representable (F.obj a)))) →
      P.isoClosure ((pointwiseWeakEquivalences V B).Q.obj (Modules.representable b))

/-- The pretriangulated structure of `D(B)` is asked to have distinguished, for some third
map, the cofibre sequences of a supplied model structure on `B̂` with pointwise weak equivalences
(not asked projective): for each cofibration `f : M ⟶ N` with `M` cofibrant,
`M ⟶ N ⟶ N ⊔_M * ⟶ M⟦1⟧` (`*` terminal) is distinguished for some third map.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 10.
Catalogue: ht-def-triangulated-equivalence. -/
def IsPuppeTriangulated (B : Type w) [EnrichedCategory V B] [HasZeroObject (DerivedCategory V B)]
    [HasShift (DerivedCategory V B) ℤ] [Preadditive (DerivedCategory V B)]
    [∀ n : ℤ, (shiftFunctor (DerivedCategory V B) n).Additive]
    [Pretriangulated (DerivedCategory V B)] [ModelCategory (Modules V B)] : Prop :=
  weakEquivalences (Modules V B) = pointwiseWeakEquivalences V B ∧
    ∀ {M N : Modules V B} (f : M ⟶ N), Cofibration f → IsCofibrant M →
      ∃ δ : (pointwiseWeakEquivalences V B).Q.obj (pushout f (terminal.from M)) ⟶
          ((pointwiseWeakEquivalences V B).Q.obj M)⟦(1 : ℤ)⟧,
        Pretriangulated.Triangle.mk ((pointwiseWeakEquivalences V B).Q.map f)
          ((pointwiseWeakEquivalences V B).Q.map (pushout.inl f (terminal.from M))) δ ∈
          Pretriangulated.distinguishedTriangles

/-- `F` is a *triangulated equivalence* (`F_!^cf : Â_tri ⟶ B̂_tri` a DK-equivalence), read on
`D(B)` with a supplied pretriangulated structure tied to the cofibre sequences
(`IsPuppeTriangulated`): each `A(a, a') ⟶ B(Fa, Fa')` is a weak equivalence and each `B(-, b)` is,
up to isomorphism, in the triangulated hull of the `B(-, Fa)`. `A` and `B` are any `Type w`: no
smallness is asked.
Not claimed: that this is `F_!^cf` a DK-equivalence, or `LF_! : D_tri(A) ⟶ D_tri(B)` an
equivalence (Proposition 2.9); neither is proved here.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 2.7.
Catalogue: ht-def-triangulated-equivalence. -/
def IsPuppeTriangulatedEquivalence {A B : Type w} [EnrichedCategory V A] [EnrichedCategory V B]
    (F : EnrichedFunctor V A B) [HasZeroObject (DerivedCategory V B)]
    [HasShift (DerivedCategory V B) ℤ] [Preadditive (DerivedCategory V B)]
    [∀ n : ℤ, (shiftFunctor (DerivedCategory V B) n).Additive]
    [Pretriangulated (DerivedCategory V B)] [ModelCategory (Modules V B)] : Prop :=
  IsPuppeTriangulated V B ∧ IsTriangulatedEquivalence V F

end CategoryTheory.SpectralCategory
