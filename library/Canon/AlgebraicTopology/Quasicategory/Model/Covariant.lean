import Canon.CategoryTheory.Enriched.Tensoring
import Canon.AlgebraicTopology.Quasicategory.Model.SegalSpace
import Canon.AlgebraicTopology.SimplicialCategory.Computad
import Canon.AlgebraicTopology.Quasicategory.Cocartesian
import Mathlib.AlgebraicTopology.ModelCategory.Over

universe u v

open CategoryTheory Limits Opposite Simplicial

namespace HomotopicalAlgebra

variable {M : Type u} [Category.{v} M] (K : M)

/-- Cofibrations of `M_{K/}` are created by the forgetful functor: `f` is one iff `f.right` is.
See more: Groth, A short course on ∞-categories, p. 21, prose.
Catalogue: ht-con-canonical-model-structure-on-simplicial-sets-under-k. -/
instance Under.categoryWithCofibrations [CategoryWithCofibrations M] :
    CategoryWithCofibrations (Under K) :=
  ⟨(cofibrations M).under⟩

/-- Fibrations of `M_{K/}` are created by the forgetful functor: `f` is one iff `f.right` is.
See more: Groth, A short course on ∞-categories, p. 21, prose.
Catalogue: ht-con-canonical-model-structure-on-simplicial-sets-under-k. -/
instance Under.categoryWithFibrations [CategoryWithFibrations M] :
    CategoryWithFibrations (Under K) :=
  ⟨(fibrations M).under⟩

/-- Weak equivalences of `M_{K/}` are created by the forgetful functor.
See more: Groth, A short course on ∞-categories, p. 21, prose.
Catalogue: ht-con-canonical-model-structure-on-simplicial-sets-under-k. -/
instance Under.categoryWithWeakEquivalences [CategoryWithWeakEquivalences M] :
    CategoryWithWeakEquivalences (Under K) :=
  ⟨(weakEquivalences M).under⟩

variable [ModelCategory M]

/-- A simplicial resolution of `Y` (dual of `CosimplicialResolution`): a Reedy fibrant
replacement `cY ⟶ Ŷ` of the constant simplicial object, levelwise weak equivalences with every
matching map `Ŷ_n ⟶ M_n Ŷ` a fibration.
See more: Groth, A short course on ∞-categories, p. 21, prose.
Catalogue: ht-def-cosimplicial-resolution. -/
structure SimplicialResolution (Y : M) where
  /-- the simplicial object `Ŷ` -/
  obj : SimplicialObject M
  [hasMatching : ∀ n : ℕ, HasWeightedLimit (∂Δ[n] : SSet.{0}) obj]
  /-- the coaugmentation `cY ⟶ Ŷ` -/
  ι : (SimplicialObject.const M).obj Y ⟶ obj
  weakEquivalence_ι (n : SimplexCategoryᵒᵖ) : WeakEquivalence (ι.app n)
  fibration_matchingMap (n : ℕ) : Fibration (SimplicialObject.matchingMap n obj)

attribute [instance] SimplicialResolution.hasMatching

end HomotopicalAlgebra

namespace SSet

open HomotopicalAlgebra

/-- Simplicial sets with the Joyal classes: cofibrations the monomorphisms, weak equivalences the
categorical equivalences, fibrations the right lifting class of the trivial cofibrations.
Original citation: Riehl, Categorical Homotopy Theory, Remark 15.4.5.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Theorem 2.2.5.1; Verity, Weak complicial
sets I, arXiv:math/0604414, 6.5.
Catalogue: ht-def-simplicial-sets-with-two-distinguished-vertices-with-the-joy. -/
def Joyal : Type (u + 1) := SSet.{u}

/-- The category structure of `SSet.Joyal`, that of `SSet`.
Original citation: Riehl, Categorical Homotopy Theory, Remark 15.4.5.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Theorem 2.2.5.1; Verity, Weak complicial
sets I, arXiv:math/0604414, 6.5.
Catalogue: ht-def-simplicial-sets-with-two-distinguished-vertices-with-the-joy. -/
instance : Category.{u} Joyal.{u} := inferInstanceAs (Category SSet.{u})

/-- Joyal cofibrations: the monomorphisms.
Original citation: Riehl, Categorical Homotopy Theory, Remark 15.4.5.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Theorem 2.2.5.1; Verity, Weak complicial
sets I, arXiv:math/0604414, 6.5.
Catalogue: ht-def-simplicial-sets-with-two-distinguished-vertices-with-the-joy. -/
instance : CategoryWithCofibrations Joyal.{u} := ⟨MorphismProperty.monomorphisms SSet.{u}⟩

/-- Joyal weak equivalences: the categorical equivalences.
Original citation: Riehl, Categorical Homotopy Theory, Remark 15.4.5.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Theorem 2.2.5.1; Verity, Weak complicial
sets I, arXiv:math/0604414, 6.5.
Catalogue: ht-def-simplicial-sets-with-two-distinguished-vertices-with-the-joy. -/
instance : CategoryWithWeakEquivalences Joyal.{u} :=
  ⟨fun _ _ f ↦ IsWeakCategoricalEquivalence (X := _) (Y := _) f⟩

/-- Joyal fibrations: the right lifting class of the trivial cofibrations.
Original citation: Riehl, Categorical Homotopy Theory, Remark 15.4.5.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Theorem 2.2.5.1; Verity, Weak complicial
sets I, arXiv:math/0604414, 6.5.
Catalogue: ht-def-simplicial-sets-with-two-distinguished-vertices-with-the-joy. -/
instance : CategoryWithFibrations Joyal.{u} := ⟨(trivialCofibrations Joyal.{u}).rlp⟩

/-- `sSet_{*,*} = sSet_{∂Δ¹/}`, simplicial sets with two distinguished vertices, with the Joyal
structure created by `sSet_{∂Δ¹/} ⥤ sSet`.
See more: Groth, A short course on ∞-categories, p. 21, prose.
Original citation: Riehl, Categorical Homotopy Theory, Remark 15.4.5.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Theorem 2.2.5.1; Verity, Weak complicial
sets I, arXiv:math/0604414, 6.5.
Original citation: Riehl, Categorical Homotopy Theory, p. 216.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §1 (overcategory
paragraph); §4.3, notation before Proposition 4.4; Groth, A short course on ∞-categories,
arXiv:1007.2925.
Catalogue: ht-def-simplicial-sets-with-two-distinguished-vertices-with-the-joy. -/
def TwoPointed : Type (u + 1) := Under (T := Joyal.{u}) (∂Δ[1] : SSet.{u})

/-- The category structure of `sSet_{*,*}`, that of `Joyal_{∂Δ¹/}`.
See more: Groth, A short course on ∞-categories, p. 21, prose.
Catalogue: ht-def-simplicial-sets-with-two-distinguished-vertices-with-the-joy. -/
instance : Category.{u} TwoPointed.{u} :=
  @CategoryTheory.instCategoryUnder Joyal.{u} _ (∂Δ[1] : SSet.{u})

/-- Cofibrations of `sSet_{*,*}`: created from the Joyal cofibrations (monomorphisms).
See more: Groth, A short course on ∞-categories, p. 21, prose.
Catalogue: ht-def-simplicial-sets-with-two-distinguished-vertices-with-the-joy. -/
instance : CategoryWithCofibrations TwoPointed.{u} := ⟨(cofibrations Joyal.{u}).under⟩

/-- Fibrations of `sSet_{*,*}`: created from the Joyal fibrations.
See more: Groth, A short course on ∞-categories, p. 21, prose.
Catalogue: ht-def-simplicial-sets-with-two-distinguished-vertices-with-the-joy. -/
instance : CategoryWithFibrations TwoPointed.{u} := ⟨(fibrations Joyal.{u}).under⟩

/-- Weak equivalences of `sSet_{*,*}`: created from the categorical equivalences.
See more: Groth, A short course on ∞-categories, p. 21, prose.
Catalogue: ht-def-simplicial-sets-with-two-distinguished-vertices-with-the-joy. -/
instance : CategoryWithWeakEquivalences TwoPointed.{u} :=
  ⟨(HomotopicalAlgebra.weakEquivalences Joyal.{u}).under⟩

/-- The classifying map `(x, y) : ∂Δ¹ ⟶ C`: a simplex of `∂Δ¹` is a constant map
`[m] ⟶ [1]`, sent to the degenerate simplex on `x` (value `0`) or on `y` (value `1`).
See more: Groth, A short course on ∞-categories, p. 21, prose.
Catalogue: ht-con-pair-object-c-x-y-of-an-category-at-two-objects. -/
def boundaryOneLift {C : SSet.{u}} (x y : C _⦋0⦌) : (∂Δ[1] : SSet.{u}) ⟶ C where
  app m := TypeCat.ofHom fun s ↦ C.map (SimplexCategory.isTerminalZero.from m.unop).op
    (![x, y] (stdSimplex.asOrderHom s.1 0))
  naturality m m' g := by
    ext ⟨s, hs⟩
    have hc (i j) : stdSimplex.asOrderHom s i = stdSimplex.asOrderHom s j := by
      by_contra h
      refine hs fun b ↦ ?_
      rcases (by decide : ∀ a c b : Fin 2, a ≠ c → b = a ∨ b = c) _ _ b h with rfl | rfl
      exacts [⟨i, rfl⟩, ⟨j, rfl⟩]
    change C.map (SimplexCategory.isTerminalZero.from m'.unop).op
        (![x, y] (stdSimplex.asOrderHom (Δ[1].map g s) 0)) = C.map g
          (C.map (SimplexCategory.isTerminalZero.from m.unop).op
            (![x, y] (stdSimplex.asOrderHom s 0)))
    rw [← Functor.map_comp_apply]
    exact congrArg₂ (fun f k ↦ C.map f (![x, y] k))
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)) (hc _ _)

/-- The pair object `C_{x,y} ∈ sSet_{*,*}`: `C` under `∂Δ¹` via `(x, y)`.
See more: Groth, A short course on ∞-categories, p. 21, prose.
Catalogue: ht-con-pair-object-c-x-y-of-an-category-at-two-objects. -/
def TwoPointed.pair (C : SSet.{u}) (x y : C _⦋0⦌) : TwoPointed.{u} :=
  Under.mk (T := Joyal.{u}) (X := (∂Δ[1] : SSet.{u})) (Y := C) (boundaryOneLift x y)

/-- `Δ¹ ∈ sSet_{*,*}` via the boundary inclusion `∂Δ¹ ⟶ Δ¹`.
See more: Groth, A short course on ∞-categories, p. 21, prose.
Catalogue: ht-con-pair-object-c-x-y-of-an-category-at-two-objects. -/
def TwoPointed.interval : TwoPointed.{u} :=
  Under.mk (T := Joyal.{u}) (X := (∂Δ[1] : SSet.{u})) (Y := Δ[1]) (∂Δ[1]).ι

/-- Left fibrant objects over `C`: the objects `F ⟶ C` of `sSet_{/C}` that are left fibrations.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 4.4.13.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815, §2.2,
L(B); Theorem 2.2.
Catalogue: ht-def-left-fibrant-object-over-c-and-fibrewise-equivalence. -/
def leftFibrantOver (C : SSet.{u}) : ObjectProperty (Over C) := fun F ↦ IsLeftFibration F.hom

/-- `f : F ⟶ G` over `C` is a fibrewise equivalence: for each vertex `c` the induced map of
fibres `F_c ⟶ G_c` is a weak equivalence (between left fibrations, of `∞`-groupoids).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 4.4.13.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815, §2.2,
L(B); Theorem 2.2.
Catalogue: ht-def-left-fibrant-object-over-c-and-fibrewise-equivalence. -/
def IsFibrewiseEquivalence {C : SSet.{u}} {F G : Over C} (f : F ⟶ G) : Prop :=
  ∀ c : C _⦋0⦌, IsWeakEquivalence (pullback.map F.hom (const (X := Δ[0]) c) G.hom
    (const (X := Δ[0]) c) f.left (𝟙 _) (𝟙 _) ((Category.comp_id _).trans (Over.w f).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) : fiber F.hom c ⟶ fiber G.hom c)

section TFibration

variable {T C D : SSet.{u}} (pC : C ⟶ T.op) (pD : D ⟶ T.op)

/-- A `T`-functor between `T`-`∞`-categories `pC`, `pD` (coCartesian fibrations over `Tᵒᵖ`): a
functor over `Tᵒᵖ` carrying `pC`-coCartesian edges to `pD`-coCartesian edges.
See more: Barwick–Dotto–Glasman–Nardin–Shah, Exposé I, Definition 8.2.
Catalogue: ht-def-cocartesian-t-fibration-and-left-t-fibration. -/
def IsTFunctor (F : C ⟶ D) : Prop :=
  F ≫ pD = pC ∧ ∀ e : C _⦋1⦌, IsCocartesianEdge pC e → IsCocartesianEdge pD (F.app _ e)

/-- A coCartesian `T`-fibration: a `T`-functor that is a coCartesian fibration.
See more: Barwick–Dotto–Glasman–Nardin–Shah, Exposé I, Definition 8.2.
Catalogue: ht-def-cocartesian-t-fibration-and-left-t-fibration. -/
def IsCocartesianTFibration (F : C ⟶ D) : Prop := IsTFunctor pC pD F ∧ IsCocartesianFibration F

/-- A left `T`-fibration: a `T`-functor that is a left fibration.
See more: Barwick–Dotto–Glasman–Nardin–Shah, Exposé I, Definition 8.2.
Catalogue: ht-def-cocartesian-t-fibration-and-left-t-fibration. -/
def IsLeftTFibration (F : C ⟶ D) : Prop := IsTFunctor pC pD F ∧ IsLeftFibration F

end TFibration

/-- A cosimplicial object `X : N(Δ) ⟶ C` is a cogroupoid object: for every `[n] = S ∪ S'` with
`S ∩ S' = {k}` (`S`, `S'` the images of `a`, `b`), the square `X{k} ⟶ X(S), X(S') ⟶ X[n]` is a
pushout square. `N(Δ)` is the nerve of `AsSmall.{u} SimplexCategory`, so `C : SSet.{u}` may be
large.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 5.2.3.
Catalogue: ht-def-cogroupoid-object. -/
def IsCogroupoidObject {C : SSet.{u}} (X : nerve (AsSmall.{u} SimplexCategory) ⟶ C) : Prop :=
  ∀ ⦃m m' n : ℕ⦄ (a : ⦋m⦌ ⟶ ⦋n⦌) (b : ⦋m'⦌ ⟶ ⦋n⦌) (i : ⦋0⦌ ⟶ ⦋m⦌)
    (j : ⦋0⦌ ⟶ ⦋m'⦌) (h : ⦋0⦌ ⟶ ⦋n⦌), Mono a → Mono b →
    Set.range a.toOrderHom ∪ Set.range b.toOrderHom = Set.univ →
    Set.range a.toOrderHom ∩ Set.range b.toOrderHom = Set.range h.toOrderHom →
    ∀ (τ₁ : Edge.CompStruct (nerve.edgeMk (AsSmall.up.map j)) (nerve.edgeMk (AsSmall.up.map b))
        (nerve.edgeMk (AsSmall.up.map h)))
      (τ₂ : Edge.CompStruct (nerve.edgeMk (AsSmall.up.map i)) (nerve.edgeMk (AsSmall.up.map a))
        (nerve.edgeMk (AsSmall.up.map h))),
      IsPushoutSquare (τ₁.map X) (τ₂.map X)

/-- The completion `Ŵ = |W^{E•}|` of a simplicial space `W`:
`Ŵ_{m,k} = Hom(Δ[m] × 𝕀[k], W_{•,k})`, the diagonal of `[n] ↦ W^{𝕀[n]}` (Rezk's formula;
`𝕀[n]` the codiscrete groupoid nerve).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 5.6.1.
Catalogue: ht-def-rezk-completion. -/
def rezkCompletion (W : SimplicialObject SSet.{0}) : SimplicialObject SSet.{0} :=
  (W.flip ⋙ rezkNerve).flip ⋙
    Functor.uncurry (C := SimplexCategoryᵒᵖ) (D := SimplexCategoryᵒᵖ) (E := Type) ⋙
      (Functor.whiskeringLeft _ _ Type).obj (Functor.diag SimplexCategoryᵒᵖ)

end SSet

namespace CategoryTheory.SimplicialObject

/-- A level of Simpson's iteration: a category, its discrete objects, and its (trivial) fibrations.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 549.
See more: Simpson, Homotopy Theory of Higher Categories, arXiv:1001.4071, Preface, §5.3.4 and Chapter
7.
Catalogue: ht-con-segal-n-category. -/
structure SegalModelData where
  /-- the category of the level (Segal `n`-precategories) -/
  obj : Type 1
  [cat : Category.{0} obj]
  /-- the discrete object on a set -/
  disc : Type ⥤ obj
  /-- the fibrations of the level -/
  fib : MorphismProperty obj
  /-- the trivial fibrations of the level -/
  trivFib : MorphismProperty obj

attribute [instance] SegalModelData.cat

/-- The Segal precategories over a level `P`: the simplicial objects `X` of `P` whose object of
objects `X_0` is discrete.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition E.2.4.
See more: Hirschowitz–Simpson, Descente pour les n-champs, arXiv:math/9807049, §2, définition des
n-précats de Segal, for the spaces of level `0`; Bergner–Rezk, Comparison of models for
(∞,n)-categories, I, arXiv:1204.2013, Definition 4.1; Joyal–Tierney, Quasi-categories vs Segal
spaces, arXiv:math/0607820, 5.
Catalogue: ht-con-segal-n-category. -/
def _root_.ComplementaryLemmas.segalPrecategories (P : SegalModelData) :
    ObjectProperty (SimplicialObject P.obj) := fun X ↦
  ∃ S : Type, Nonempty (X.obj (op ⦋0⦌) ≅ P.disc.obj S)

/-- Segal condition over a level `P`: `X` is a Segal precategory over `P`, that is `X_0` is
discrete, and a Segal object for `P`'s classes.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 549.
See more: Simpson, Homotopy Theory of Higher Categories, arXiv:1001.4071, Preface, §5.3.4 and Chapter
7.
Catalogue: ht-con-segal-n-category. -/
def SegalModelData.IsSegal (P : SegalModelData) (X : SimplicialObject P.obj) : Prop :=
  ComplementaryLemmas.segalPrecategories P X ∧ X.IsSegalObjectFor P.fib P.trivFib

/-- One step of Simpson's iteration: the level of the Segal precategories over `P`.  Its trivial
fibrations are the maps with the right lifting property for the monomorphisms of Segal
precategories, and its fibrations are those with this property for the monomorphisms in `W`, the
maps inducing coherent equivalences of mapping spaces into every Segal object over `P` with discrete
`X_0`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 549.
See more: Simpson, Homotopy Theory of Higher Categories, arXiv:1001.4071, Preface, §5.3.4 and Chapter
7.
Catalogue: ht-con-segal-n-category. -/
def _root_.ComplementaryLemmas.nextSegalLevel (P : SegalModelData) : SegalModelData where
  obj := (ComplementaryLemmas.segalPrecategories P).FullSubcategory
  disc := ObjectProperty.lift _ (P.disc ⋙ SimplicialObject.const _) fun S ↦ ⟨S, ⟨Iso.refl _⟩⟩
  fib := (MorphismProperty.monomorphisms _ ⊓ fun _ _ w ↦ ∀ X, P.IsSegal X →
    SSet.IsCoherentEquivalence
      (eHomWhiskerRight SSet ((ComplementaryLemmas.segalPrecategories P).ι.map w) X)).rlp
  trivFib := (MorphismProperty.monomorphisms _).rlp

/-- Simpson's iteration: level `0` is Kan–Quillen `sSet`, and each next level is that of the Segal
precategories over the one before.  Not claimed: that the classes of a level form a model
structure.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 549.
See more: Simpson, Homotopy Theory of Higher Categories, arXiv:1001.4071, Preface, §5.3.4 and Chapter
7.
Catalogue: ht-con-segal-n-category. -/
def segalNModel (n : ℕ) : SegalModelData := match n with
  | 0 => ⟨SSet.{0}, SimplicialObject.const Type, SSet.modelCategoryQuillen.J.rlp,
      SSet.trivialFibrations⟩
  | n + 1 => ComplementaryLemmas.nextSegalLevel (segalNModel n)

/-- Segal `n`-categories, in the Reedy fibrant form: Kan complexes for `n = 0`; for `n + 1`, the
Segal precategories over level `n` that are Segal objects and whose every `X_m` is a Segal
`n`-category.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 549.
See more: Simpson, Homotopy Theory of Higher Categories, arXiv:1001.4071, Preface, §5.3.4 and Chapter
7.
Catalogue: ht-con-segal-n-category. -/
def IsSegalNCategory (n : ℕ) (X : (segalNModel n).obj) : Prop := match n, X with
  | 0, X => SSet.KanComplex X
  | n + 1, X =>
    let Y : SimplicialObject (segalNModel n).obj := (ComplementaryLemmas.segalPrecategories _).ι.obj X
    (segalNModel n).IsSegal Y ∧ ∀ m, IsSegalNCategory n (Y.obj m)

end CategoryTheory.SimplicialObject
