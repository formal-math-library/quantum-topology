import Canon.AlgebraicTopology.Reedy.Latching
import Mathlib.CategoryTheory.Category.Factorisation
import Mathlib.CategoryTheory.Functor.Hom
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Monoidal.ExternalProduct.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.Data.Nat.SuccPred

universe w' w v u v' u'

open CategoryTheory Limits Opposite MorphismProperty
open scoped MonoidalCategory.ExternalProduct

namespace HomotopicalAlgebra

/-- An inverse category: a degree `deg : ℐ → ℕ` under which every nonidentity morphism strictly
lowers degree, i.e. a functor `ℐ → ωᵒᵖ` reflecting identities; recorded as a Reedy structure whose
degree-lowering class is all morphisms and whose degree-raising class is the identities.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition C.1.16.
See more: Shulman, Univalence for inverse diagrams and homotopy canonicity, arXiv:1203.3253,
Definition 11.1 and following paragraph; Riehl, Homotopical categories: from model categories to
(∞,1)-categories, arXiv:1904.00886, Definition 5.3.1; Ozornova–Rovelli, Model structures for
(∞,n)-categories on (pre)stratified simplicial sets and prestratified simplicial spaces,
arXiv:1809.10621.
Catalogue: ht-def-inverse-category. -/
abbrev InverseStructure (C : Type u) [Category.{v} C] :=
  ReedyStructure (⊤ : MorphismProperty C) (identities C) ℕ

namespace InverseStructure

variable {C : Type u} [Category.{v} C] (r : InverseStructure C) {D : Type u'} [Category.{v'} D]

/-- The boundary object `∂ᵢX = lim_{i → j, j ≠ i} X_j` of a diagram `X` given on the objects of
degree `< deg i` (the usual `ℐ_{≤n-1}`, `n = deg i`; empty when `n = 0`): the limit of
`X ∘ cod` over the slice `i / ℐ_{<deg i}`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §C.1.
See more: Shulman, Univalence for inverse diagrams and homotopy canonicity, arXiv:1203.3253, §11,
after Definition 11.1 (matching object).
Catalogue: ht-con-matching-object. -/
noncomputable abbrev boundaryObject (i : C)
    (X : (ObjectProperty.FullSubcategory fun j : C ↦ r.deg j < r.deg i) ⥤ D)
    [HasLimit (StructuredArrow.proj i (ObjectProperty.ι _) ⋙ X)] : D :=
  limit (StructuredArrow.proj i (ObjectProperty.ι _) ⋙ X)

/-- For an `ℐ`-structure `M : ℐ ⥤ Type`, the fibre over `y` of the matching map
`m_K : M K → ∂_K M = lim_{p : K → K_p, p ≠ id} M K_p`; these fibres partition `M K`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, 11.2.8.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory, §1,
formulas (1) p. 16 and (3) pp. 23–24; Dugger, A primer on homotopy colimits.
Catalogue: ht-def-matching-object-matching-map-reedy-category-theory. -/
def matchingFiber (M : C ⥤ Type w') (K : C) [HasLimit (r.matchingForget K ⋙ M)]
    (y : limit (r.matchingForget K ⋙ M)) : Set (M.obj K) :=
  {x | r.matchingMap M K x = y}

/-- A fibrant natural transformation `f : X ⟶ Y` over an inverse category: `X` and `Y` are fibrant
(every matching map `X_i ⟶ ∂ᵢX` is a fibration) and every relative matching map
`X_i ⟶ ∂ᵢX ×_{∂ᵢY} Y_i` is a fibration.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition C.1.19.
See more: Shulman, Univalence for inverse diagrams and homotopy canonicity, arXiv:1203.3253,
Definition 11.3; Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, Definition
9.2.2.
Catalogue: ht-def-fibrant-diagram-and-fibrant-natural-transformation. -/
def IsFibrantNatTrans [CategoryWithFibrations D] {X Y : C ⥤ D} (f : X ⟶ Y)
    [∀ i, HasLimit (r.matchingForget i ⋙ X)] [∀ i, HasLimit (r.matchingForget i ⋙ Y)]
    [∀ i, HasPullback (limMap (Functor.whiskerLeft (r.matchingForget i) f)) (r.matchingMap Y i)] :
    Prop :=
  r.IsReedyFibrant X ∧ r.IsReedyFibrant Y ∧ ∀ i, fibrations D (r.relativeMatchingMap i f)

/-- A natural transformation `ρ : M ⟶ N` of `ℐ`-structures is fiberwise surjective (a Reedy
epimorphism) when every relative matching map `M K ⟶ ∂_K M ×_{∂_K N} N K` is surjective.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.2.21.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory, §5,
pp. 59–60.
Catalogue: ht-def-reedy-epimorphism. -/
def IsFiberwiseSurjective {M N : C ⥤ Type w'} (ρ : M ⟶ N)
    [∀ K, HasLimit (r.matchingForget K ⋙ M)] [∀ K, HasLimit (r.matchingForget K ⋙ N)]
    [∀ K, HasPullback (limMap (Functor.whiskerLeft (r.matchingForget K) ρ)) (r.matchingMap N K)] :
    Prop :=
  ∀ K, Function.Surjective (r.relativeMatchingMap K ρ)

end InverseStructure

namespace ReedyStructure

variable {C : Type u} [Category.{v, u} C]
variable {W₁ : MorphismProperty C} {W₂ : MorphismProperty C}
  [MorphismProperty.IsMultiplicative W₁] [MorphismProperty.IsMultiplicative W₂]
variable {α : Type w} [LinearOrder α] [OrderBot α]
  [SuccOrder α] [WellFoundedLT α]
  (r : ReedyStructure W₁ W₂ α) {D : Type u'} [Category.{v'} D]

/-- The `n`-skeleton `sk_n 𝒜` of the hom bifunctor: the subfunctor of `𝒜(-,-)` of the arrows of
degree at most `n`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition C.4.9.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Observation 6.1;
Riehl, Inductive presentations of generalized Reedy categories.
Catalogue: ht-def-skeletal-filtration-of-a-reedy-category-s-hom-functor. -/
def skHom (n : α) : Subfunctor (Functor.hom C) where
  obj _ := {f | r.degHom f ≤ n}
  map _ _ hf := ((r.degHom_comp_le_right _ _).trans (r.degHom_comp_le_left _ _)).trans hf

/-- `Fact_{≤n} f`: the factorizations of `f` through an object of degree at most `n`, as a
full subcategory (an `ObjectProperty`) of the category `Factorisation f` of factorizations
of `f`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §C.4.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Definition 2.8,
Observation 3.7 (factorisations); Observation 6.2 (composition map); Riehl, Inductive presentations
of generalized Reedy categories.
Catalogue: ht-not-n-restricted-category-of-factorizations-of-a-morphism. -/
def factorisationDegLE {X Y : C} (f : X ⟶ Y) (n : α) : ObjectProperty (Factorisation f) :=
  fun F ↦ r.deg F.mid ≤ n

/-- The composition map `∐_{deg a = n} 𝒜_a ⊠ 𝒜^a ⟶ sk_n 𝒜`, `(g, h) ↦ h ∘ g`, where
`𝒜_a = 𝒜(-, a)` and `𝒜^a = 𝒜(a, -)`; a composite through `a` has degree at most `deg a`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §C.4.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Definition 2.8,
Observation 3.7 (factorisations); Observation 6.2 (composition map); Riehl, Inductive presentations
of generalized Reedy categories.
Catalogue: ht-con-composition-map-for-representables-of-fixed-degree. -/
noncomputable def skCompositionMap (n : α)
    [HasCoproduct fun a : {a : C // r.deg a = n} ↦ yoneda.obj a.1 ⊠ coyoneda.obj (op a.1)] :
    ∐ (fun a : {a : C // r.deg a = n} ↦ yoneda.obj a.1 ⊠ coyoneda.obj (op a.1)) ⟶
      (r.skHom n).toFunctor :=
  Sigma.desc fun a ↦ Subfunctor.lift
    { app p := TypeCat.ofHom fun (x : (Opposite.unop p.1 ⟶ a.1) × (a.1 ⟶ p.2)) ↦ x.1 ≫ x.2
      naturality _ _ f := by
        ext x
        change (f.1.unop ≫ x.1) ≫ (x.2 ≫ f.2) = f.1.unop ≫ (x.1 ≫ x.2) ≫ f.2
        simp only [Category.assoc] }
    (by rintro _ _ ⟨x, rfl⟩; exact (r.degHom_le _ _).trans a.2.le)

/-- The boundary `∂𝒜_a ⊆ 𝒜(-, a)` of the contravariant representable, `sk_{n-1}𝒜_a` for
`n = deg a`: the arrows into `a` of degree `< deg a`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition C.4.10.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Observation
3.15, Lemma 3.17.
Catalogue: ht-def-boundary-of-a-representable-presheaf-latching-matching-bound. -/
def boundaryYoneda (a : C) : Subfunctor (yoneda.obj a) where
  obj _ := {g | r.degHom g < r.deg a}
  map _ _ hg := lt_of_le_of_lt (r.degHom_comp_le_right _ _) hg

/-- The boundary `∂𝒜^a ⊆ 𝒜(a, -)` of the covariant representable, `sk_{n-1}𝒜^a` for
`n = deg a`: the arrows out of `a` of degree `< deg a`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition C.4.10.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Observation
3.15, Lemma 3.17.
Catalogue: ht-def-boundary-of-a-representable-presheaf-latching-matching-bound. -/
def boundaryCoyoneda (a : C) : Subfunctor (coyoneda.obj (op a)) where
  obj _ := {h | r.degHom h < r.deg a}
  map _ _ hh := lt_of_le_of_lt (r.degHom_comp_le_left _ _) hh

/-- The `n`-skeleton `sk_n X = colim^{sk_n 𝒜} X` of a diagram, `b ↦ colim^{sk_n 𝒜(-, b)} X`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Lemma 3.5,
Observation 6.1; Goerss–Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537.
Catalogue: ht-not-n-skeleton-and-n-coskeleton-of-a-diagram. -/
noncomputable def skeleton [∀ (W : Cᵒᵖ ⥤ Type v) (F : C ⥤ D), HasWeightedColimit W F] (n : α) :
    (C ⥤ D) ⥤ C ⥤ D :=
  ((Functor.curry.obj (r.skHom n).toFunctor).flip ⋙ weightedColim C D).flip

/-- The `n`-coskeleton `cosk_n X = lim_{sk_n 𝒜} X` of a diagram, `b ↦ lim^{sk_n 𝒜(b, -)} X`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Lemma 3.5,
Observation 6.1; Goerss–Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537.
Catalogue: ht-not-n-skeleton-and-n-coskeleton-of-a-diagram. -/
noncomputable def coskeleton [∀ (W : C ⥤ Type v) (F : C ⥤ D), HasWeightedLimit W F] (n : α) :
    (C ⥤ D) ⥤ C ⥤ D :=
  ((Functor.curry.obj (r.skHom n).toFunctor).rightOp ⋙ weightedLim C D).flip

/-- The comparison `τ_n : sk_n ⇒ cosk_n` between `lan ∘ res` and `ran ∘ res` along the inclusion
`𝒜_{≤n} ↪ 𝒜`: the counit `sk_n X ⟶ X` followed by the unit `X ⟶ cosk_n X`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §C.5.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Observation 3.9
(with Recall 3.1); Stacks Project, Tag 0AMA.
Catalogue: ht-con-canonical-comparison-map-between-skeleton-and-coskeleton. -/
noncomputable def skToCosk (n : α)
    [∀ F : (ObjectProperty.FullSubcategory fun a : C ↦ r.deg a ≤ n) ⥤ D,
      (ObjectProperty.ι fun a : C ↦ r.deg a ≤ n).HasLeftKanExtension F]
    [∀ F : (ObjectProperty.FullSubcategory fun a : C ↦ r.deg a ≤ n) ⥤ D,
      (ObjectProperty.ι fun a : C ↦ r.deg a ≤ n).HasRightKanExtension F] :
    (Functor.whiskeringLeft _ _ D).obj (ObjectProperty.ι fun a : C ↦ r.deg a ≤ n) ⋙
        (ObjectProperty.ι fun a : C ↦ r.deg a ≤ n).lan ⟶
      (Functor.whiskeringLeft _ _ D).obj (ObjectProperty.ι fun a : C ↦ r.deg a ≤ n) ⋙
        (ObjectProperty.ι fun a : C ↦ r.deg a ≤ n).ran :=
  ((ObjectProperty.ι _).lanAdjunction D).counit ≫ ((ObjectProperty.ι _).ranAdjunction D).unit

/-- The left class `L[𝒜]` of the Reedy weak factorization system on `D^𝒜`: the maps `f : X ⟶ Y`
whose relative latching map at every `a` (from the pushout of `X_a` and `L_a Y` over `L_a X`
to `Y_a`) lies in `L`; such maps are called Reedy in `L`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition C.5.5.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
§5.3, paragraph after Theorem 5.3.6; Riehl, Inductive presentations of generalized Reedy categories,
Definition 5.1.
Catalogue: ht-def-reedy-weak-factorization-system. -/
def reedyLeft (L : MorphismProperty D) [∀ (X : C ⥤ D) i, HasColimit (r.latchingForget i ⋙ X)]
    [∀ {X Y : C ⥤ D} (f : X ⟶ Y) i,
      HasPushout (r.latchingMap X i) (colimMap (Functor.whiskerLeft (r.latchingForget i) f))] :
    MorphismProperty (C ⥤ D) :=
  fun _ _ f ↦ ∀ i, L (r.relativeLatchingMap i f)

/-- The right class `R[𝒜]` of the Reedy weak factorization system on `D^𝒜`: the maps `f` all of
whose relative matching maps lie in `R` (called Reedy in `R`). At each `a`, the relative
matching map goes from `X_a` to the pullback of the induced map `M_a X ⟶ M_a Y` of matching
objects along the matching map `Y_a ⟶ M_a Y`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition C.5.5.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
§5.3, paragraph after Theorem 5.3.6; Riehl, Inductive presentations of generalized Reedy categories,
Definition 5.1.
Catalogue: ht-def-reedy-weak-factorization-system. -/
def reedyRight (R : MorphismProperty D) [∀ (X : C ⥤ D) i, HasLimit (r.matchingForget i ⋙ X)]
    [∀ {X Y : C ⥤ D} (f : X ⟶ Y) i,
      HasPullback (limMap (Functor.whiskerLeft (r.matchingForget i) f)) (r.matchingMap Y i)] :
    MorphismProperty (C ⥤ D) :=
  fun _ _ f ↦ ∀ i, R (r.relativeMatchingMap i f)

end ReedyStructure

end HomotopicalAlgebra
