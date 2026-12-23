import Canon.Algebra.Homology.TensorProduct
import Canon.AlgebraicTopology.DoldKan.Basic
import Mathlib.Algebra.Homology.Bifunctor
import Mathlib.Algebra.Homology.CochainComplexOpposite
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

universe w v u

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology

namespace CategoryTheory.Functor

variable {ι : Type w} [DecidableEq ι] {A : ι → Type u} [∀ i, Category.{v} (A i)]
  [∀ i, Preadditive (A i)] {B : Type*} [Category* B] [Preadditive B]

/-- A functor `F : ∏ᵢ Aᵢ → B` is *multi-additive* if it is additive in each variable separately.
`F` sends `(φ_j)_{j≠i}` together with `f + g` in slot `i` to the sum of its values on `f` and
`g`. Joint additivity in all variables at once is not asked, and is false for the tensor product.
See more: Lurie, Higher Algebra, Definition 1.2.3.19.
Catalogue: ht-def-multi-additive-functor. -/
def IsMultiAdditive (F : (∀ i, A i) ⥤ B) : Prop :=
  ∀ (X Y : ∀ i, A i) (φ : X ⟶ Y) (i : ι) (f g : X i ⟶ Y i),
    F.map (Function.update (β := fun j ↦ X j ⟶ Y j) φ i (f + g)) =
      F.map (Function.update (β := fun j ↦ X j ⟶ Y j) φ i f) +
        F.map (Function.update (β := fun j ↦ X j ⟶ Y j) φ i g)

end CategoryTheory.Functor

namespace CategoryTheory.SimplicialObject

open HomologicalComplex

section AlexanderWhitney

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Preadditive C₁] [Preadditive C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D)
  [F.PreservesZeroMorphisms] [∀ X, (F.obj X).PreservesZeroMorphisms]
  (X : SimplicialObject C₁) (Y : SimplicialObject C₂)

/-- The Alexander–Whitney map `AW_p : F(X_p, Y_p) → Ch(F)(C_*(X), C_*(Y))_p` of a bifunctor.
It is the sum over `p = a + b` of `F(α₁^*, α₂^*)`, where `α₁ : [a] → [p]` is the front face
`{0, …, a}` and `α₂ : [b] → [p]` is the back face `{a, …, p}`.
See more: Lurie, Higher Algebra, Construction 1.2.3.22.
Catalogue: ht-con-alexander-whitney-map-2. -/
noncomputable def alexanderWhitneyApp
    [HasMapBifunctor ((alternatingFaceMapComplex C₁).obj X)
      ((alternatingFaceMapComplex C₂).obj Y) F (ComplexShape.down ℕ)] (p : ℕ) :
    (F.obj (X _⦋p⦌)).obj (Y _⦋p⦌) ⟶ (mapBifunctor ((alternatingFaceMapComplex C₁).obj X)
      ((alternatingFaceMapComplex C₂).obj Y) F (ComplexShape.down ℕ)).X p :=
  ∑ i : Fin (p + 1),
    (F.map (X.map (SimplexCategory.subinterval 0 i (by have := i.isLt; omega)).op)).app
        (Y _⦋p⦌) ≫
      (F.obj (X _⦋i⦌)).map (Y.map (SimplexCategory.subinterval i (p - i)
        (by have := i.isLt; omega)).op) ≫
      ιMapBifunctor ((alternatingFaceMapComplex C₁).obj X) ((alternatingFaceMapComplex C₂).obj Y)
        F (ComplexShape.down ℕ) i (p - i) p (show (i : ℕ) + (p - i) = p by omega)

variable [IsIdempotentComplete C₁] [IsIdempotentComplete C₂] [IsIdempotentComplete D]
  [HasFiniteCoproducts C₁] [HasFiniteCoproducts C₂] [HasFiniteCoproducts D]

open CategoryTheory.Idempotents.DoldKan in
/-- The normalized Alexander–Whitney map `N_p(F(X, Y)) → Ch(F)(N_*(X), N_*(Y))_p`. It is
`u ≫ AW_p ≫ Ch(F)(v, v)`, with `u : N_* → C_*` the inclusion and `v : C_* → N_*` its left
inverse, the map the source induces on normalized complexes.
See more: Lurie, Higher Algebra, Construction 1.2.3.22.
Catalogue: ht-con-alexander-whitney-map-2. -/
noncomputable def normalizedAlexanderWhitneyApp
    [HasMapBifunctor ((alternatingFaceMapComplex C₁).obj X)
      ((alternatingFaceMapComplex C₂).obj Y) F (ComplexShape.down ℕ)]
    [HasMapBifunctor (N.obj X) (N.obj Y) F (ComplexShape.down ℕ)] (p : ℕ) :
    (N.obj (X.prod' Y ⋙ Functor.uncurry.obj F)).X p ⟶
      (mapBifunctor (N.obj X) (N.obj Y) F (ComplexShape.down ℕ)).X p :=
  (inclusionOfN (X.prod' Y ⋙ Functor.uncurry.obj F)).f p ≫ alexanderWhitneyApp F X Y p ≫
    (mapBifunctorMap (projectionToN X) (projectionToN Y) F (ComplexShape.down ℕ)).f p

end AlexanderWhitney

variable {B : Type u} [Category.{v} B] [Preadditive B] [HasFiniteBiproducts B]

/-- The tensor `ℤK ⊗ P` of a simplicial object `P` with a degreewise finite simplicial set `K`.
Degree `n` is `(ℤK_n) ⊗ P_n = ⨁_{σ ∈ K_n} P_n`, and `θ^*` sends the summand `σ` to the summand
`θ^*σ` by `P(θ)`.
See more: Lurie, Higher Algebra, §1.3.2, unnumbered, p. 94.
See more: Lurie, Higher Algebra, p. 94, prose (preceding Proposition 1.3.2.22).
Catalogue: ht-con-tensoring-simplicial-objects-in-an-additive-category-over-fi. -/
@[simps obj]
noncomputable def tensorSSet (K : SSet.{w}) [∀ n, Finite (K.obj n)] (P : SimplicialObject B) :
    SimplicialObject B where
  obj n := ⨁ fun _ : K.obj n ↦ P.obj n
  map {n m} θ :=
    biproduct.desc fun σ ↦ P.map θ ≫ biproduct.ι (fun _ : K.obj m ↦ P.obj m) (K.map θ σ)
  map_id n := by
    ext; simp only [Functor.map_id, id_apply, Category.id_comp, biproduct.ι_desc_assoc]
  map_comp θ θ' := by
    ext; simp only [Functor.map_comp, comp_apply, Category.assoc, biproduct.ι_desc_assoc]

/-- The functoriality of `ℤK ⊗ P` in `P`, for a fixed degreewise finite simplicial set `K`: a map
`f : P ⟶ P'` acts on the summand `σ` of `⨁_{σ ∈ K_n} P_n` by `f_n`.
See more: Lurie, Higher Algebra, §1.3.2, unnumbered, p. 94.
Catalogue: ht-con-tensoring-simplicial-objects-in-an-additive-category-over-fi. -/
@[simps obj]
noncomputable def tensorSSetFunctor (K : SSet.{w}) [∀ n, Finite (K.obj n)] :
    SimplicialObject B ⥤ SimplicialObject B where
  obj P := tensorSSet K P
  map {P P'} f :=
    { app n := biproduct.map fun _ : K.obj n ↦ f.app n
      naturality n m θ := by
        refine biproduct.hom_ext' _ _ fun σ ↦ ?_
        simp only [tensorSSet, biproduct.ι_desc_assoc, Category.assoc, biproduct.ι_map,
          NatTrans.naturality_assoc, biproduct.map_desc, biproduct.ι_desc] }
  map_id P := by
    ext n : 2
    refine biproduct.hom_ext' _ _ fun σ ↦ ?_
    simp only [tensorSSet, NatTrans.id_app, biproduct.ι_map, Category.id_comp, Category.comp_id]
  map_comp f g := by
    ext n : 2
    refine biproduct.hom_ext' _ _ fun σ ↦ ?_
    simp only [tensorSSet, NatTrans.comp_app, biproduct.ι_map, Category.assoc,
      biproduct.ι_map_assoc]

/-- The functoriality of `ℤK ⊗ P` in `K`, for maps of degreewise finite simplicial sets: a map
`g : K ⟶ K'` sends the summand `σ` of `⨁_{σ ∈ K_n} P_n` to the summand `g(σ)` by the identity.
See more: Lurie, Higher Algebra, §1.3.2, unnumbered, p. 94.
Catalogue: ht-con-tensoring-simplicial-objects-in-an-additive-category-over-fi. -/
noncomputable def tensorSSetMap {K K' : SSet.{w}} [∀ n, Finite (K.obj n)]
    [∀ n, Finite (K'.obj n)] (g : K ⟶ K') (P : SimplicialObject B) :
    tensorSSet K P ⟶ tensorSSet K' P where
  app n := biproduct.desc fun σ ↦ biproduct.ι (fun _ : K'.obj n ↦ P.obj n) (g.app n σ)
  naturality n m θ := by
    refine biproduct.hom_ext' _ _ fun σ ↦ ?_
    simp only [tensorSSet, biproduct.ι_desc_assoc, Category.assoc, biproduct.ι_desc,
      NatTrans.naturality_apply]

end CategoryTheory.SimplicialObject

namespace ChainComplex

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- The mapping complex `Map_{Ch(A)}(M, N)`. Degree `p` is `∏ₙ Hom(Mₙ, N_{n+p})`, with
`df = d ∘ f - (-1)^p f ∘ d`. It is Mathlib's `HomComplex` of the cochain complexes `n ↦ M_{-n}`
and `n ↦ N_{-n}`, reindexed by `p ↦ -p`.
See more: Lurie, Higher Algebra, Definition 1.3.2.1.
See more: Groth, A short course on ∞-categories, Examples 1.40(iii).
Catalogue: ht-con-enrichment-of-ch-a-over-ch-z. -/
noncomputable def homComplex (M N : ChainComplex A ℤ) : ChainComplex AddCommGrpCat.{v} ℤ :=
  (CochainComplex.HomComplex ((cochainComplexEquivalence A).functor.obj M)
    ((cochainComplexEquivalence A).functor.obj N)).restriction
    ComplexShape.embeddingDownIntUpInt

variable (A)

/-- `Ch⁻(A)`: the right-bounded chain complexes, those with `M_n ≃ 0` for `n ≪ 0`.
See more: Lurie, Higher Algebra, Notation 1.3.2.6.
Catalogue: ht-not-right-bounded-and-left-bounded-chain-complex-subcategories. -/
def isRightBounded : ObjectProperty (ChainComplex A ℤ) :=
  fun K ↦ ∃ n, isStrictlyGE A n K

/-- `Ch⁺(A)`: the left-bounded chain complexes, those with `M_n ≃ 0` for `n ≫ 0`.
See more: Lurie, Higher Algebra, Notation 1.3.2.6.
Catalogue: ht-not-right-bounded-and-left-bounded-chain-complex-subcategories. -/
def isLeftBounded : ObjectProperty (ChainComplex A ℤ) :=
  fun K ↦ ∃ n, isStrictlyLE A n K

end ChainComplex
