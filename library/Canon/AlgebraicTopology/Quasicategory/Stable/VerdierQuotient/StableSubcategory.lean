import Canon.AlgebraicTopology.Quasicategory.Stable.VerdierQuotient

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

noncomputable section

namespace SSet

/-- The class `D` of vertices of `X` spans a *stable subcategory*: it contains a zero object
and is closed under cofibers and fibers (computed in `X`).
See more: Lurie, Higher Algebra, Definition 1.1.3.2.
See more: Nikolaus–Scholze, On topological cyclic homology, Theorem I.3.3(i), p. 19.
Catalogue: ht-def-stable-subcategory, ht-con-verdier-quotient. -/
structure IsStableSubcategory (X : SSet.{u}) (D : X _⦋0⦌ → Prop) : Prop where
  /-- `D` contains a zero object. -/
  zero_mem : ∃ z, IsZeroVertex X z ∧ D z
  /-- A cofiber of an edge between objects of `D` lies in `D`. -/
  cofiber_mem ⦃x'' x y : X _⦋0⦌⦄ (g'' : Edge x'' x) : IsCofiberOf g'' y → D x'' → D x → D y
  /-- A fiber of an edge between objects of `D` lies in `D`. -/
  fiber_mem ⦃x'' x y'' y : X _⦋0⦌⦄ ⦃f'' : Edge x'' y''⦄ ⦃g : Edge y'' y⦄ ⦃g'' : Edge x'' x⦄
    ⦃f : Edge x y⦄ ⦃h : Edge x'' y⦄ (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h) : IsZeroVertex X y'' → IsPullbackSquare τ₁ τ₂ →
      D x → D y → D x''

/-- The *Verdier quotient* `C/D` of a stable ∞-category `C` by a stable subcategory `D`: a
quasi-category with a map `C ⟶ C/D` exhibiting it as the Dwyer–Kan localization `C[W⁻¹]` at
the edges whose cofiber lies in `D` (a fixed choice; unique up to equivalence).
See more: Nikolaus–Scholze, On topological cyclic homology, Theorem I.3.3(i), p. 19.
Catalogue: ht-con-verdier-quotient. -/
structure VerdierQuotient (C : SSet.{u}) (D : C _⦋0⦌ → Prop) where
  isStableCategory : IsStableCategory C
  isStableSubcategory : IsStableSubcategory C D
  /-- The quasi-category `C/D`. -/
  quotient : SSet.{u}
  quasicategory : quotient.Quasicategory
  /-- The localization functor `C ⟶ C/D`. -/
  loc : C ⟶ quotient
  isLocalization : IsLocalizationAt (verdierWeakEquivalences D) loc

/-- A stable subcategory `D` of a stably symmetric monoidal stable ∞-category `p` is a
*⊗-ideal*: `x ⊗ y ∈ D` for every object `x` and every `y ∈ D` (`⊗` the tensor functor `T`).
See more: Nikolaus–Scholze, On topological cyclic homology, Definition I.3.2(ii).
Catalogue: ht-def-tensor-ideal. -/
structure IsTensorIdeal {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u}) (T : TensorFunctor p)
    (D : (underlyingCategory p) _⦋0⦌ → Prop) : Prop where
  isStablySymmetricMonoidal : IsStablySymmetricMonoidal p
  isStableSubcategory : IsStableSubcategory (underlyingCategory p) D
  /-- `D` absorbs tensoring with any object. -/
  tensor_mem (x y : (underlyingCategory p) _⦋0⦌) : D y → D (T.tensor.app _ (x, y))

/-- The *mapping spectrum functor* `map : Cᵒᵖ × C ⟶ Sp` of a stable ∞-category `C`, with
`Sp = S∞`: each `map(x, -)` is exact, and `Ω^∞ ∘ map ≃ Map_C` naturally in `(x, y)`, as one
isomorphism `Ω^∞ ∘ curry(map) ≅ y` in `h Fun(C, Pre(C))` for a Yoneda embedding `y`; so
`map(x, -)` is the exact lift of `Map_C(x, -)` through `Ω^∞`.
See more: Nikolaus–Scholze, On topological cyclic homology, §II.1, before Definition II.1.8.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Def. 2.15.
Catalogue: ht-con-mapping-spectrum-functor-of-a-stable-category. -/
structure MappingSpectrumFunctor (C : SSet.{u}) where
  isStableCategory : IsStableCategory C
  /-- The Yoneda embedding `y : C ⟶ Pre(C)`, `y(b)(a) ≃ Map_C(a, b)`. -/
  yoneda : YonedaEmbedding.{u} (uliftFunctor.{u + 1, u}.obj C)
  /-- `map : Cᵒᵖ × C ⟶ Sp`. -/
  map : (uliftFunctor.{u + 1, u}.obj C).op ⊗ uliftFunctor.{u + 1, u}.obj C ⟶
    infinityCategoryOfSpectra.{u}
  /-- `map(x, -) : C ⟶ Sp` is exact. -/
  isExact (x : C _⦋0⦌) : IsExactFunctor
    (lift (const (opObjEquiv.symm (ULift.up x : (uliftFunctor.{u + 1, u}.obj C) _⦋0⦌)))
      (𝟙 _) ≫ map)
  /-- `Ω^∞ ∘ map ≃ Map_C`: `Ω^∞ ∘ curry(map) ≅ y` in `h Fun(C, Pre(C))`. -/
  omegaInfty : Nonempty (hoObj (diagramVertex (curry map ≫ (ihom _).map
    (stabilizationEval infinityCategoryOfPointedSpaces.{u} 0 ≫
      pointedObjectCategory.forget _))) ≅ hoObj (diagramVertex yoneda.yo))

end SSet
