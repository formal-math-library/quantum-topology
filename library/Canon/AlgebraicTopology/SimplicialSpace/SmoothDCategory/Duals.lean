import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Globular
import Canon.AlgebraicTopology.TQFT.Local
import Canon.Geometry.Manifold.Bordism.Local.GeometricStructure
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

namespace CategoryTheory

namespace SimplicialCategory

variable {C : Type} [SmallCategory C] [SimplicialCategory C]
  (P : ∀ (a b : C) (n : ℕ), Set (NArrow a b n)) (hP : ∀ (a b : C) {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    (x : NArrow a b n), x ∈ P a b n → (sHom a b).map α.op x ∈ P a b m)

/-- `N P ⊂ N C`: the chains of `C_n` all of whose composites lie in `P`, for `P` closed under the
simplicial operators (for `P` a simplicial subcategory, its levelwise nerve).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.3.6, p. 12.
Catalogue: qt-def-the-d-categories-adj-m-m-m-f-m-encoding-adjoints-for-k-morph. -/
def levelwiseSubnerve : Subfunctor ((Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op.prod'
    (Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).op ⋙
      Functor.uncurry.obj
        (levelCat C ⋙ nerveFunctor : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Type)) where
  obj x := Set.ofPred fun s : ComposableArrows (Level C (x.unop 1).len) (x.unop 0).len =>
    ∀ (i j : Fin ((x.unop 0).len + 1)) (h : i ≤ j), s.map (homOfLE h) ∈ P (s.obj i) (s.obj j) _
  map {x y} f _ hs _ _ _ :=
    hP _ _ (m := (y.unop 1).len) (n := (x.unop 1).len) (f.unop 1) _ (hs _ _ _)

/-- The inclusion `N P ↪ N C` of levelwise nerves.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.3.6, p. 12.
Catalogue: qt-def-the-d-categories-adj-m-m-m-f-m-encoding-adjoints-for-k-morph. -/
def levelwiseSubnerveι :
    (levelwiseSubnerve P hP).toFunctor ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ levelwiseNerve C :=
  Functor.whiskerRight (levelwiseSubnerve P hP).ι _

end SimplicialCategory

/-- `j_{Δ^{×(k−1)}}(m) ⊠ p₂^* : PSh_Δ(Δ^{×2}) → PSh_Δ(Δ^{×d})`, `1 ≤ k ≤ d − 1`:
`(j(m) ⊠ p₂^*N)(n) = Hom(n_{<k−1}, m) × N(n_{k−1}, n_k)`, constant in the directions `> k`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.3.6, p. 12.
Catalogue: qt-def-the-d-categories-adj-m-m-m-f-m-encoding-adjoints-for-k-morph. -/
def Multisimplex.adjointEmbedding {d : ℕ} (k : ℕ) (hk : 0 < k ∧ k < d)
    (m : {i | ((i : Fin d) : ℕ) + 1 < k} → SimplexCategory) :
    ((Multisimplex 2)ᵒᵖ ⥤ SSet.{0}) ⥤ (Multisimplex d)ᵒᵖ ⥤ SSet.{0} :=
  (Functor.whiskeringLeft _ _ _).obj (Pi.comap (fun _ : Fin d => SimplexCategory)
      ![(⟨k - 1, by omega⟩ : Fin d), ⟨k, hk.2⟩] : Multisimplex d ⥤ Multisimplex 2).op ⋙
    tensorLeft ((restrict {i | ((i : Fin d) : ℕ) + 1 < k}).op ⋙ discreteCorepr (op m))

namespace FreeAdjunction

variable {B : Type} [EnrichedCategory Cat.{0, 0} B] (A : FreeAdjunction B) {d : ℕ} (k : ℕ)
  (hk : 0 < k ∧ k < d) (m : {i | ((i : Fin d) : ℕ) + 1 < k} → SimplexCategory)

/-- `Adj_m = j(m) ⊠ p₂^* N(Adj)`, encoding adjoints for `k`-morphisms.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.3.6, p. 12.
Catalogue: qt-def-the-d-categories-adj-m-m-m-f-m-encoding-adjoints-for-k-morph. -/
@[nolint unusedArguments]
def adjMultisimplicial (_ : FreeAdjunction B) : (Multisimplex d)ᵒᵖ ⥤ SSet.{0} :=
  (Multisimplex.adjointEmbedding k hk m).obj (SimplicialCategory.levelwiseNerve (HomNerve B))

/-- `f_m = j(m) ⊠ p₂^* N(f)`, `f ⊂ Adj` the subcomputad on the left adjoint.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.3.6, p. 12.
Catalogue: qt-def-the-d-categories-adj-m-m-m-f-m-encoding-adjoints-for-k-morph. -/
def leftMultisimplicial : (Multisimplex d)ᵒᵖ ⥤ SSet.{0} :=
  (Multisimplex.adjointEmbedding k hk m).obj
    ((SimplicialCategory.levelwiseSubnerve A.leftSubcomputad fun _ _ _ _ α _ hx Q hQ hS =>
      hQ.map_mem α (hx Q hQ hS)).toFunctor ⋙ Functor.const _)

/-- `η_m = j(m) ⊠ p₂^* N(η)`, `η ⊂ Adj` the subcomputad on `f`, `g` and the unit.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.3.6, p. 12.
Catalogue: qt-def-the-d-categories-adj-m-m-m-f-m-encoding-adjoints-for-k-morph. -/
def unitMultisimplicial : (Multisimplex d)ᵒᵖ ⥤ SSet.{0} :=
  (Multisimplex.adjointEmbedding k hk m).obj
    ((SimplicialCategory.levelwiseSubnerve A.unitSubcomputad fun _ _ _ _ α _ hx Q hQ hS =>
      hQ.map_mem α (hx Q hQ hS)).toFunctor ⋙ Functor.const _)

/-- `ε_m = j(m) ⊠ p₂^* N(ε)`, `ε ⊂ Adj` the subcomputad on `f`, `g` and the counit.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.3.6, p. 12.
Catalogue: qt-def-the-d-categories-adj-m-m-m-f-m-encoding-adjoints-for-k-morph. -/
def counitMultisimplicial : (Multisimplex d)ᵒᵖ ⥤ SSet.{0} :=
  (Multisimplex.adjointEmbedding k hk m).obj
    ((SimplicialCategory.levelwiseSubnerve A.counitSubcomputad fun _ _ _ _ α _ hx Q hQ hS =>
      hQ.map_mem α (hx Q hQ hS)).toFunctor ⋙ Functor.const _)

/-- The localizing morphism `f_m → Adj_m`, `j(m) ⊠ p₂^*N` applied to `f ↪ Adj`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.3.7(vi), p. 12.
Catalogue: qt-def-localizing-morphism-f-m-adj-m-for-the-model-structure-with-d. -/
def leftToAdj : A.leftMultisimplicial k hk m ⟶ A.adjMultisimplicial k hk m :=
  (Multisimplex.adjointEmbedding k hk m).map (SimplicialCategory.levelwiseSubnerveι _ _)

/-- `η_m → Adj_m`, `j(m) ⊠ p₂^*N` applied to `η ↪ Adj`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.3.14, p. 13.
Catalogue: qt-def-the-unit-subobject-unit-m-c-map-m-c. -/
def unitToAdj : A.unitMultisimplicial k hk m ⟶ A.adjMultisimplicial k hk m :=
  (Multisimplex.adjointEmbedding k hk m).map (SimplicialCategory.levelwiseSubnerveι _ _)

/-- `ε_m → Adj_m`, `j(m) ⊠ p₂^*N` applied to `ε ↪ Adj`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.3.6, p. 12.
Catalogue: qt-def-the-d-categories-adj-m-m-m-f-m-encoding-adjoints-for-k-morph. -/
def counitToAdj : A.counitMultisimplicial k hk m ⟶ A.adjMultisimplicial k hk m :=
  (Multisimplex.adjointEmbedding k hk m).map (SimplicialCategory.levelwiseSubnerveι _ _)

end FreeAdjunction

/-- Segal's machine on a category `C` generated by one object `∗`: a
Γ-category `⟨ℓ⟩ ↦ Segal(C)(⟨ℓ⟩)` with the Segal condition, `C = Segal(C)(⟨1⟩)` rigid symmetric
monoidal with `⊗` induced by the fold map (a natural isomorphism `φ_* ≅ ⊗ ∘ (δ₀, δ₁)`) and the
symmetry induced by the swap of `⟨2⟩`, and free on `∗`: braided monoidal functors to a rigid
symmetric monoidal `E` are, up to unique monoidal isomorphism, the objects of `E`.
The cited Definition 2.3.11 names both the category and its Γ-category but constructs neither;
this structure specifies the pair by laws instead. This differs from the printed definition:
here the pair is any data consisting of a Γ-category `gamma` together with a monoidal, symmetric
and rigid structure on `C = gamma.obj ⟨1⟩` satisfying the conditions above.
Catalogue: qt-def-localizing-morphism-f-dual-for-the-model-structure-with-dual. -/
structure FreeDualsGammaCategory where
  /-- The Γ-category `⟨ℓ⟩ ↦ Segal(C)(⟨ℓ⟩)`. -/
  gamma : FinPointed ⥤ Cat.{0, 0}
  /-- The monoidal structure of `C = Segal(C)(⟨1⟩)`. -/
  [monoidal : MonoidalCategory (gamma.obj (FinPointed.of 1))]
  /-- `C` is symmetric. -/
  [symmetric : SymmetricCategory (gamma.obj (FinPointed.of 1))]
  /-- `C` has duals. -/
  [rigid : RigidCategory (gamma.obj (FinPointed.of 1))]
  /-- The generator `∗`. -/
  star : gamma.obj (FinPointed.of 1)
  /-- `(δ_i)_i : Segal(C)(⟨ℓ⟩) → C^ℓ` is an equivalence. -/
  segal (l : ℕ) :
    (Functor.pi' fun i : Fin l => (gamma.map (FinPointed.proj l i)).toFunctor).IsEquivalence
  /-- `φ_⟨2⟩ : ⟨2⟩ → ⟨1⟩` induces `⊗`: `φ_* ≅ ⊗ ∘ (δ₀, δ₁)`, natural on `Segal(C)(⟨2⟩)`. -/
  fold : (gamma.map (FinPointed.fold 2)).toFunctor ≅
    (gamma.map (FinPointed.proj 2 0)).toFunctor.prod' (gamma.map (FinPointed.proj 2 1)).toFunctor ⋙
      tensor (gamma.obj (FinPointed.of 1))
  /-- The symmetry of `C` is induced by the swap `τ` of `⟨2⟩` (`τ ≫ φ = φ`, `τ ≫ δ₀ = δ₁`):
  `β_{δ₀x, δ₁x}` is `δ₀x ⊗ δ₁x ≅ φ_*x = φ_*(τx) ≅ δ₀(τx) ⊗ δ₁(τx) = δ₁x ⊗ δ₀x`. -/
  braiding_eq (x : gamma.obj (FinPointed.of 2)) :
    (β_ ((gamma.map (FinPointed.proj 2 0)).toFunctor.obj x)
        ((gamma.map (FinPointed.proj 2 1)).toFunctor.obj x)).hom =
      (fold.app x).inv ≫ eqToHom (by
        rw [← Functor.comp_obj, ← Cat.Hom.comp_toFunctor, ← gamma.map_comp,
          show FinPointed.ofPartial (fun i : Fin 2 => some i.rev) ≫ FinPointed.fold 2 =
            FinPointed.fold 2 by ext (_ | i) <;> [rfl; fin_cases i <;> rfl]]) ≫
        (fold.app ((gamma.map (FinPointed.ofPartial fun i : Fin 2 => some i.rev)).toFunctor.obj
          x)).hom ≫ eqToHom (by
        dsimp only [Functor.comp_obj, Functor.prod'_obj, tensor_obj]
        rw [← Functor.comp_obj, ← Functor.comp_obj, ← Cat.Hom.comp_toFunctor,
          ← Cat.Hom.comp_toFunctor, ← gamma.map_comp, ← gamma.map_comp,
          show FinPointed.ofPartial (fun i : Fin 2 => some i.rev) ≫ FinPointed.proj 2 0 =
            FinPointed.proj 2 1 by ext (_ | i) <;> [rfl; fin_cases i <;> rfl],
          show FinPointed.ofPartial (fun i : Fin 2 => some i.rev) ≫ FinPointed.proj 2 1 =
            FinPointed.proj 2 0 by ext (_ | i) <;> [rfl; fin_cases i <;> rfl]])
  /-- Freeness: every object of `E` is the image of `∗` under a braided monoidal functor. -/
  exists_braided (E : Type) [SmallCategory E] [MonoidalCategory E] [SymmetricCategory E]
    [RigidCategory E] (x : E) :
    ∃ (F : gamma.obj (FinPointed.of 1) ⥤ E) (_ : F.Braided), Nonempty (F.obj star ≅ x)
  /-- Freeness: such a functor is unique up to a unique monoidal isomorphism given at `∗`. -/
  unique_braided (E : Type) [SmallCategory E] [MonoidalCategory E] [SymmetricCategory E]
    [RigidCategory E] (F G : gamma.obj (FinPointed.of 1) ⥤ E) [F.Braided] [G.Braided]
    (e : F.obj star ≅ G.obj star) : ∃! θ : F ≅ G, NatTrans.IsMonoidal θ.hom ∧ θ.app star = e

attribute [instance] FreeDualsGammaCategory.monoidal FreeDualsGammaCategory.symmetric
  FreeDualsGammaCategory.rigid

namespace FreeDualsGammaCategory

variable (D : FreeDualsGammaCategory) (d : ℕ) [NeZero d]

/-- `Dual⊗` before promotion: `(⟨ℓ⟩, n) ↦ N(Segal(C)(⟨ℓ⟩))_{n₀}`, the nerve of the Γ-category
pulled back along `Γ × Δ^{×d} → Γ × Δ`.
This differs from the printed definition, which takes a particular category on the single
object `∗` and its Γ-object: here `D` is any term of `FreeDualsGammaCategory`; the docstring of
that structure says what its fields ask.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.3.11(vii), p. 13.
Catalogue: qt-def-localizing-morphism-f-dual-for-the-model-structure-with-dual. -/
def dualNerve : FinPointed × (Multisimplex d)ᵒᵖ ⥤ Type :=
  Functor.prod' (Prod.snd _ _ ⋙ (Pi.eval (fun _ : Fin d => SimplexCategory) 0).op)
    (Prod.fst _ _ ⋙ D.gamma ⋙ nerveFunctor) ⋙ evaluationUncurried _ _

/-- `f⊗ ⊂ Dual⊗`: the subobject generated by the vertex `∗` at `(⟨1⟩, [0]^d)`.
DIFFERS FROM THE PRINT in `D`, as the docstring of `dualNerve` says.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.3.11(vii), p. 13.
Catalogue: qt-def-localizing-morphism-f-dual-for-the-model-structure-with-dual. -/
def generators : Subfunctor (D.dualNerve d) :=
  sInf {G | (ComposableArrows.mk₀ D.star : (D.dualNerve d).obj (FinPointed.of 1, op fun _ => ⦋0⦌)) ∈
    G.obj (FinPointed.of 1, op fun _ => ⦋0⦌)}

/-- The localizing morphism `f⊗ → Dual⊗` of simplicial presheaves on `Γ × Δ^{×d}` (discrete).
DIFFERS FROM THE PRINT in `D`, as the docstring of `dualNerve` says.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.3.11(vii), p. 13.
Catalogue: qt-def-localizing-morphism-f-dual-for-the-model-structure-with-dual. -/
def localizer : (D.generators d).toFunctor ⋙ Functor.const SimplexCategoryᵒᵖ ⟶
    D.dualNerve d ⋙ Functor.const SimplexCategoryᵒᵖ := Functor.whiskerRight (D.generators d).ι _

end FreeDualsGammaCategory

namespace SmoothMultisimplicialPresheaf

variable {B : Type} [EnrichedCategory Cat.{0, 0} B] (A : FreeAdjunction B)
  (D : FreeDualsGammaCategory) (d : ℕ) [NeZero d]

/-- The localizing set of `C∞Cat⊗,∨_{∞,d}`: `S_glob`, `j(V,⟨ℓ⟩) ⊠ (f_m → Adj_m)` for all
`1 ≤ k ≤ d − 1` and `m`, and `j(V) ⊠ (f⊗ → Dual⊗)`.
DIFFERS FROM THE PRINT in `D`, as the docstring of `dualNerve` says.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.3.12, p. 13.
Catalogue: qt-def-symmetric-monoidal-n-category-with-duals. -/
def dualsLocalizingSet : MorphismProperty (SmoothMultisimplicialPresheaf (Fin d)) :=
  globularLocalizingSet d ⊔ MorphismProperty.externalProducts (Prod.fst _ _) (Prod.snd _ _)
    discreteCorepr (MorphismProperty.ofHoms fun p : Σ k : {k : ℕ // 0 < k ∧ k < d},
      ({i | ((i : Fin d) : ℕ) + 1 < k.1} → SimplexCategory) => A.leftToAdj p.1.1 p.1.2 p.2) ⊔
  MorphismProperty.externalProducts (Prod.fst _ _ ⋙ Prod.fst _ _)
    ((Prod.fst _ _ ⋙ Prod.snd _ _).prod' (Prod.snd _ _)) discreteCorepr
    (MorphismProperty.ofHoms fun _ : Unit => D.localizer d)

/-- Weak equivalences of `C∞Cat⊗,∨_{∞,d}`, the localisation at `dualsLocalizingSet`.
DIFFERS FROM THE PRINT in `D`, as the docstring of `dualNerve` says.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.3.12, p. 13.
Catalogue: qt-def-symmetric-monoidal-n-category-with-duals. -/
def dualsWeakEquivalences : MorphismProperty (SmoothMultisimplicialPresheaf (Fin d)) :=
  SimplicialPresheaf.localWeakEquivalences (dualsLocalizingSet A D d)

/-- Fibrations of `C∞Cat⊗,∨_{∞,d}`.
DIFFERS FROM THE PRINT in `D`, as the docstring of `dualNerve` says.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.3.12, p. 13.
Catalogue: qt-def-symmetric-monoidal-n-category-with-duals. -/
def dualsFibrations : MorphismProperty (SmoothMultisimplicialPresheaf (Fin d)) :=
  SimplicialPresheaf.localFibrations (dualsLocalizingSet A D d)

/-- A smooth symmetric monoidal (∞,d)-category with duals: a fibrant object of
`C∞Cat⊗,∨_{∞,d}`.
DIFFERS FROM THE PRINT in `D`, as the docstring of `dualNerve` says.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.3.12, p. 13.
Catalogue: qt-def-symmetric-monoidal-n-category-with-duals. -/
abbrev SmoothDualsCategory : Type 1 :=
  {C : SmoothMultisimplicialPresheaf (Fin d) // dualsFibrations A D d (terminal.from C)}

attribute [local instance] Enriched.FunctorCategory.enrichedOrdinaryCategory

variable {d}

/-- The powering `Map(X, C)(U, ⟨ℓ⟩, n) = Map(X × Y_n, C(U, ⟨ℓ⟩, −))` of `C` by
`X ∈ PSh_Δ(Δ^{×d})`, contravariant in `X`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.3.14, p. 13.
Catalogue: qt-def-the-unit-subobject-unit-m-c-map-m-c. -/
def cotensor (C : SmoothMultisimplicialPresheaf (Fin d)) :
    ((Multisimplex d)ᵒᵖ ⥤ SSet.{0})ᵒᵖ ⥤ SmoothMultisimplicialPresheaf (Fin d) :=
  Functor.curry.obj (Functor.prod' (Functor.prod' (Prod.fst _ _) (Prod.snd _ _ ⋙ Prod.snd _ _ ⋙
      (coyoneda ⋙
        (Functor.whiskeringRight _ _ _).obj (Functor.const SimplexCategoryᵒᵖ)).rightOp) ⋙
      (prodOpEquiv (C := (Multisimplex d)ᵒᵖ ⥤ SSet.{0})
        (D := (Multisimplex d)ᵒᵖ ⥤ SSet.{0})).inverse ⋙ (tensor _).op)
    (Prod.snd _ _ ⋙ Prod.fst _ _ ⋙ Functor.curry.obj C) ⋙
    Functor.uncurry.obj (eHomFunctor SSet.{0} ((Multisimplex d)ᵒᵖ ⥤ SSet.{0})))

variable {A D} (k : ℕ) (hk : 0 < k ∧ k < d)
  (m : {i | ((i : Fin d) : ℕ) + 1 < k} → SimplexCategory)

/-- `unit_m(C) ⊂ Map(η_m, C)`, `C` fibrant with duals: the largest subobject whose vertices (at
`[0]^d`) lie in the essential image of `Map(Adj_m, C) → Map(η_m, C)`, i.e. are joined by a
zigzag of edges to the image.
DIFFERS FROM THE PRINT in `D`, as the docstring of `dualNerve` says.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.3.14, p. 13.
Catalogue: qt-def-the-unit-subobject-unit-m-c-map-m-c. -/
def unitSubobject (C : SmoothDualsCategory A D d) :
    Subfunctor (Functor.uncurry.obj ((cotensor C.1).obj (op (A.unitMultisimplicial k hk m)))) :=
  sSup {G | ∀ (a : SmoothMultisimplicialIndex (Fin d)) (q : SimplexCategoryᵒᵖ)
    (σ : (((cotensor C.1).obj (op (A.unitMultisimplicial k hk m))).obj a).obj q),
    σ ∈ G.obj (a, q) → ∀ (φ : (fun _ => ⦋0⦌ : Multisimplex d) ⟶ a.2.unop) (ψ : ⦋0⦌ ⟶ q.unop),
      ∃ w, SSet.π₀.mk ((((cotensor C.1).obj (op (A.unitMultisimplicial k hk m))).map
        (Prod.mkHom (𝟙 a.1) φ.op)).app (op ⦋0⦌)
          ((((cotensor C.1).obj (op (A.unitMultisimplicial k hk m))).obj a).map ψ.op σ)) =
        SSet.π₀.mk ((((cotensor C.1).map (A.unitToAdj k hk m).op).app
          (a.1, op fun _ => ⦋0⦌)).app (op ⦋0⦌) w)}

end SmoothMultisimplicialPresheaf

end CategoryTheory

namespace StructuredManifoldSite

open SmoothMultisimplicialPresheaf

variable {S : StructuredManifoldSite} {d : ℕ} [NeZero d]
  (R : GlobularFibrantReplacement CartesianSpace.goodOpenCover d) {B : Type} [EnrichedCategory Cat.{0, 0} B]
  {A : FreeAdjunction B} {D : FreeDualsGammaCategory}

/-- The core presheaf `C×_d : FEmb_dᵒᵖ → PSh_Δ(Cart × Γ)` of the source,
`(ℝ^d × U → U) ↦ Fun⊗(Bord_d^{ℝ^d×U→U}, C)×`, for `C` fibrant with duals, rendered here
relative to given data: the library's `corePresheaf` (Definition 1.0.3) of `C`.
`Bord` is a given bordism category in the sense of the axioms (`SmoothBordismCategory`). `Fun⊗` is
`globularFunctorObject`, the internal hom of the Day convolution over `Θ_d`. The core is taken
through a chosen fibrant replacement `R`.
`R` also replaces both arguments of `Fun⊗`. The site `S` and the witnesses `A`, `D` of
⸤with duals⸥ are given too; `FreeDualsGammaCategory` has no term.
Not claimed: that the value is the source's `Fun⊗(Bord_d^{ℝ^d×U→U}, C)×`.
Here `d ≥ 1` (`[NeZero d]`): the source's case `d = 0` is lost.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 4.1.3, p. 24.
Catalogue: qt-def-core-presheaf-c-d-on-femb-d. -/
def dualsCorePresheaf {j₀ : S.CartesianEmbedding}
    (Bord : S.SmoothBordismCategory d j₀) (C : SmoothDualsCategory A D d) :
    (S.FEmb d)ᵒᵖ ⥤ CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0} :=
  corePresheaf R Bord C.1

end StructuredManifoldSite
