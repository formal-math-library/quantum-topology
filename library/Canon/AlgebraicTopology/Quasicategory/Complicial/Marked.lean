import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
/-!
# Marked simplicial sets and complicial sets

Simplicial sets with marked simplices, their regular and entire inclusions, the elementary marked
anodyne extensions, and the complicial sets and isofibrations that lift against them.
-/

universe u

open CategoryTheory Simplicial MorphismProperty

namespace SSet

/-- A *marked simplicial set*: a simplicial set with a set of thin positive-dimensional simplices
containing every degenerate simplex; `thin n` holds the thin `(n + 1)`-simplices.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.1.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.3.1; Riehl, Verity,
Cartesian exponentiation and monadicity, arXiv:2101.09853, Definition 6.1.1; Verity, Weak complicial
sets I, arXiv:math/0604414, Definition 5.
Catalogue: ht-def-marked-simplicial-set-2. -/
structure Stratified where
  /-- The underlying simplicial set. -/
  toSSet : SSet.{u}
  /-- The thin (marked) `(n + 1)`-simplices. -/
  thin (n : ℕ) : Set (toSSet _⦋n + 1⦌)
  degenerate_subset (n : ℕ) : toSSet.degenerate (n + 1) ⊆ thin n

namespace Stratified

/-- A map of marked simplicial sets: a simplicial map carrying thin simplices to thin simplices.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.1.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.3.1; Riehl, Verity,
Cartesian exponentiation and monadicity, arXiv:2101.09853, Definition 6.1.1; Verity, Weak complicial
sets I, arXiv:math/0604414, Definition 5.
Catalogue: ht-def-marked-simplicial-set-2. -/
@[ext]
structure Hom (X Y : Stratified.{u}) where
  /-- The underlying simplicial map. -/
  hom : X.toSSet ⟶ Y.toSSet
  map_thin (n : ℕ) (x : X.toSSet _⦋n + 1⦌) : x ∈ X.thin n → hom.app _ x ∈ Y.thin n

/-- The category `sSet⁺` of marked simplicial sets and marking-preserving simplicial maps.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.1.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.3.1; Riehl, Verity,
Cartesian exponentiation and monadicity, arXiv:2101.09853, Definition 6.1.1; Verity, Weak complicial
sets I, arXiv:math/0604414, Definition 5.
Catalogue: ht-def-marked-simplicial-set-2. -/
instance : Category Stratified.{u} where
  Hom := Hom
  id X := ⟨𝟙 X.toSSet, fun _ _ h ↦ h⟩
  comp f g := ⟨f.hom ≫ g.hom, fun n x h ↦ g.map_thin n _ (f.map_thin n x h)⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

/-- The underlying simplicial map of an identity is the identity.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.1.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.3.1; Riehl, Verity,
Cartesian exponentiation and monadicity, arXiv:2101.09853, Definition 6.1.1; Verity, Weak complicial
sets I, arXiv:math/0604414, Definition 5.
Catalogue: ht-def-marked-simplicial-set-2. -/
@[simp] lemma id_hom (X : Stratified.{u}) : Hom.hom (𝟙 X) = 𝟙 X.toSSet := rfl

/-- The underlying simplicial map of a composite is the composite.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.1.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.3.1; Riehl, Verity,
Cartesian exponentiation and monadicity, arXiv:2101.09853, Definition 6.1.1; Verity, Weak complicial
sets I, arXiv:math/0604414, Definition 5.
Catalogue: ht-def-marked-simplicial-set-2. -/
@[simp] lemma comp_hom {X Y Z : Stratified.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.hom (f ≫ g) = f.hom ≫ g.hom := rfl

/-- The minimal marking `X♭`: only the degenerate simplices are thin.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.1.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.3.1; Riehl, Verity,
Cartesian exponentiation and monadicity, arXiv:2101.09853, Definition 6.1.1; Verity, Weak complicial
sets I, arXiv:math/0604414, Definition 5.
Catalogue: ht-def-marked-simplicial-set-2. -/
def minimal (X : SSet.{u}) : Stratified.{u} where
  toSSet := X
  thin n := X.degenerate (n + 1)
  degenerate_subset _ := subset_rfl

/-- The maximal marking `X♯`: every positive-dimensional simplex is thin.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.1.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.3.1; Riehl, Verity,
Cartesian exponentiation and monadicity, arXiv:2101.09853, Definition 6.1.1; Verity, Weak complicial
sets I, arXiv:math/0604414, Definition 5.
Catalogue: ht-def-marked-simplicial-set-2. -/
def maximal (X : SSet.{u}) : Stratified.{u} where
  toSSet := X
  thin _ := Set.univ
  degenerate_subset _ := Set.subset_univ _

/-- The regular marked simplicial subset on a subcomplex `A`: a simplex of `A` is thin exactly when
it is thin in `X`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.3.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.3.3.
Catalogue: ht-def-regular-and-entire-inclusions-of-marked-simplicial-sets. -/
def restrict (X : Stratified.{u}) (A : X.toSSet.Subcomplex) : Stratified.{u} where
  toSSet := A
  thin n := {x | A.ι.app _ x ∈ X.thin n}
  degenerate_subset n _ hx := X.degenerate_subset n (degenerate_app_apply hx A.ι)

/-- The inclusion `A ↪_r X` of the regular marked simplicial subset on a subcomplex.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.3.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.3.3.
Catalogue: ht-def-regular-and-entire-inclusions-of-marked-simplicial-sets. -/
def restrictι (X : Stratified.{u}) (A : X.toSSet.Subcomplex) : X.restrict A ⟶ X :=
  ⟨A.ι, fun _ _ h ↦ h⟩

/-- Regular inclusions `U ↪_r V`: monomorphisms under which a simplex of `U` is thin exactly when
its image is thin in `V` (the converse is automatic for a map).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.3.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.3.3.
Catalogue: ht-def-regular-and-entire-inclusions-of-marked-simplicial-sets. -/
def regularInclusions : MorphismProperty Stratified.{u} := fun X Y f ↦
  Mono f.hom ∧ ∀ n (x : X.toSSet _⦋n + 1⦌), f.hom.app _ x ∈ Y.thin n → x ∈ X.thin n

/-- Entire inclusions `U ↪_e V`: maps that are isomorphisms of underlying simplicial sets, so that
`U` and `V` differ only in their markings.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.3.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.3.3.
Catalogue: ht-def-regular-and-entire-inclusions-of-marked-simplicial-sets. -/
def entireInclusions : MorphismProperty Stratified.{u} := fun _ _ f ↦ IsIso f.hom

/-- The `k`-admissible `n`-simplex `Δ_k[n]`, with the codimension-one faces opposite the vertices
in `S` additionally thin: a simplex is thin if it is degenerate, contains every vertex of
`{k - 1, k, k + 1} ∩ [n]`, or has vertex set `[n] ∖ {j}` for some `j ∈ S`. `S = ∅` is `Δ_k[n]`,
`S = {k - 1, k + 1} ∩ [n]` is `Δ_k[n]'`, and `S = [n]` is `Δ_k[n]''`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.7.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.4.1; Riehl, Verity,
Cartesian exponentiation and monadicity, arXiv:2101.09853, 6.1.4; Verity, Weak complicial sets I,
arXiv:math/0604414.
Catalogue: ht-def-k-admissible-simplex. -/
def admissibleSimplex (n : ℕ) (k : Fin (n + 1)) (S : Set (Fin (n + 1)) := ∅) :
    Stratified.{u} where
  toSSet := Δ[n]
  thin m := {x | x ∈ Δ[n].degenerate (m + 1) ∨
    (∀ i : Fin (n + 1), (i : ℕ) + 1 = k ∨ i = k ∨ (i : ℕ) = k + 1 → i ∈ Set.range x) ∨
    ∃ j ∈ S, Set.range x = {j}ᶜ}
  degenerate_subset _ _ hx := Or.inl hx

/-- The complicial horn extensions `Λ_k[n] ↪_r Δ_k[n]`, `n ≥ 1`, `0 ≤ k ≤ n`: the regular
inclusion of the `k`-th horn, marked as a regular subset of the `k`-admissible `n`-simplex.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.9(i).
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.4.2(i); Riehl, Verity,
Cartesian exponentiation and monadicity, arXiv:2101.09853; Ozornova, Rovelli, Model structures for
(∞,n)-categories, arXiv:1809.10621, Definition 1.19.
Catalogue: ht-def-complicial-horn-extension-2. -/
def complicialHornExtensions : MorphismProperty Stratified.{u} :=
  ofHoms fun p : (n : ℕ) × Fin (n + 2) ↦ (admissibleSimplex (p.1 + 1) p.2).restrictι Λ[p.1 + 1, p.2]

/-- The complicial thinness extensions `Δ_k[n]' ↪_e Δ_k[n]''`, `n ≥ 2`, `0 ≤ k ≤ n`: the identity of
`Δ[n]`, from `Δ_k[n]` with its `(k - 1)`-st and `(k + 1)`-st faces thin to `Δ_k[n]` with every
codimension-one face thin.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.9(ii).
See more: Verity, Weak complicial sets, a simplicial weak ω-category theory. Part I: basic homotopy
theory, arXiv:math/0604414, Notation 9 and Definition 14; Ozornova, Rovelli, Model structures for
(∞,n)-categories, arXiv:1809.10621, Definition 1.19.
Catalogue: ht-def-complicial-thinness-extension. -/
def complicialThinnessExtensions : MorphismProperty Stratified.{u} :=
  ofHoms fun p : (n : ℕ) × Fin (n + 3) ↦
    (⟨𝟙 _, fun _ _ h ↦ Or.imp_right (Or.imp_right fun ⟨j, _, hj⟩ ↦ ⟨j, trivial, hj⟩) h⟩ :
      admissibleSimplex (p.1 + 2) p.2 {j | (j : ℕ) + 1 = p.2 ∨ (j : ℕ) = p.2 + 1} ⟶
        admissibleSimplex (p.1 + 2) p.2 Set.univ)

/-- The elementary marked anodyne extensions: the complicial horn extensions together with the
complicial thinness extensions.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.9.
See more: Verity, Weak complicial sets, a simplicial weak ω-category theory. Part I: basic homotopy
theory, arXiv:math/0604414, Definition 14; Ozornova–Rovelli, Model structures for (∞,n)-categories
on (pre)stratified simplicial sets and prestratified simplicial spaces, arXiv:1809.10621.
Catalogue: ht-def-elementary-marked-anodyne-extension. -/
def elementaryMarkedAnodyneExtensions : MorphismProperty Stratified.{u} :=
  complicialHornExtensions ⊔ complicialThinnessExtensions

/-- The marked anodyne extensions: the maps that are built from the elementary ones as transfinite
composites of pushouts of coproducts of them (no retracts).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §D.1.
See more: Verity, Weak complicial sets, a simplicial weak ω-category theory. Part I: basic homotopy
theory, arXiv:math/0604414, Definition 20 with Notation 19; Riehl–Verity, The theory and practice of
Reedy categories, arXiv:1304.6871, 5.4.
Catalogue: ht-def-marked-anodyne-extension. -/
def markedAnodyneExtensions : MorphismProperty Stratified.{u} :=
  transfiniteCompositions.{u} (coproducts.{u} elementaryMarkedAnodyneExtensions).pushouts

/-- A *complicial set*: a marked simplicial set with the extension property against every
elementary marked anodyne extension.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.9.
See more: Verity, Weak complicial sets, a simplicial weak ω-category theory. Part I: basic homotopy
theory, arXiv:math/0604414, Definition 14; Ozornova–Rovelli, Model structures for (∞,n)-categories
on (pre)stratified simplicial sets and prestratified simplicial spaces, arXiv:1809.10621.
Catalogue: ht-def-complicial-set-street-roberts-verity. -/
def IsComplicial (X : Stratified.{u}) : Prop :=
  ∀ ⦃A B : Stratified.{u}⦄ (j : A ⟶ B), elementaryMarkedAnodyneExtensions j →
    ∀ f : A ⟶ X, ∃ g : B ⟶ X, j ≫ g = f

/-- Complicial isofibrations: maps between complicial sets with the right lifting property against
the elementary marked anodyne extensions.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.14.
See more: Verity, Weak complicial sets, a simplicial weak ω-category theory. Part I: basic homotopy
theory, arXiv:math/0604414, Definition 20; Riehl–Verity, Cartesian exponentiation and monadicity,
arXiv:2101.09853.
Catalogue: ht-def-complicial-isofibration. -/
def complicialIsofibrations : MorphismProperty Stratified.{u} := fun X Y p ↦
  X.IsComplicial ∧ Y.IsComplicial ∧ elementaryMarkedAnodyneExtensions.rlp p

end Stratified

end SSet
