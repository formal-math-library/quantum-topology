import Canon.FactorizationHomology.Models.ComponentsMonoidal
import Canon.InfinityCat.Models.TypeProductsFree
import Canon.Lemmas.FactorizationHomology.FinsuppColimit

/-!
# Connected components followed by a functor to sets with the cartesian product

A functor `Φ` from the finite families of types with the morphisms of the disjoint union to
the finite families of types with the morphisms of the cartesian product, such as the one that
sends a set `S` to the finitely supported functions from `S` to a commutative monoid, turns the
map of connected components into a map from `MfldOp n` to the nerve of the second category.
When `Φ` restricts on one-member families to a functor `L` from types to types, this map sends
a cocone of manifolds to a colimit cocone of the underlying ∞-category exactly when `L` of the
sets of connected components is a colimit cocone of sets.

## Main results

* `FactorizationHomology.nerveCocone_comp_components_comp_nerveMap`: the image of a cocone of
  manifolds, viewed in the underlying ∞-category of sets with the cartesian product.
* `FactorizationHomology.exists_isColimitCocone_components_comp_nerveMap_iff`: the criterion
  for this image to be a colimit cocone.
* `FactorizationHomology.isSymMonFunctor_components_comp_nerveMap_free`: for a commutative
  monoid `A`, the map `M ↦ (π₀ M →₀ A)` is a symmetric monoidal functor from `MfldOp n` to sets
  with the cartesian product.
* `FactorizationHomology.exists_isColimitCocone_components_comp_nerveMap_free_iff`: it sends a
  cocone of manifolds to a colimit cocone exactly when the sets of finitely supported
  functions on the sets of connected components form a colimit cocone of sets.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Topology
  InfinityCat

namespace FactorizationHomology

section Colimit

open Limits

variable {n : ℕ} {J : Type 1} [Category.{0} J] {G : J ⥤ Mfld.{0} n} (c : Cocone G)
  {Φ : TypeFam ⥤ TypeProd} {L : Type ⥤ Type}

/-- The map of connected components, followed by the nerve of a functor `Φ` to the families of
types with the cartesian product that restricts to `L` on one-member families, sends a cocone
of manifolds and embeddings to the nerve of the cocone of the values of `L` on the sets of
connected components, viewed in the underlying ∞-category. -/
theorem nerveCocone_comp_components_comp_nerveMap
    (hL : TypeFam.single ⋙ Φ = L ⋙ TypeProd.single) :
    nerveCocone c ≫ MfldOp.ofNerve n ≫ MfldOp.components n ≫ nerveMap Φ =
      (nerveCocone ((Mfld.components n ⋙ L).mapCocone c) ≫ TypeProd.underlyingIso.hom) ≫
        (underlying TypeProd.proj).ι := by
  have h1 : MfldOp.ofNerve n ≫ MfldOp.components n ≫ nerveMap Φ =
      nerveMap ((Mfld.components n ⋙ L) ⋙ TypeProd.single) := by
    rw [← Category.assoc, MfldOp.ofNerve_comp_components]
    change nerveMap ((Mfld.components n ⋙ TypeFam.single) ⋙ Φ) = _
    rw [Functor.assoc, hL]
    rfl
  rw [h1, Category.assoc, TypeProd.underlyingIso_hom_ι, nerveCocone_comp_nerveMap,
    nerveCocone_comp_nerveMap]
  rfl

/-- The map of connected components, followed by the nerve of a functor `Φ` to the families of
types with the cartesian product that restricts to `L` on one-member families, sends a cocone
of manifolds and embeddings, over a non-empty diagram, to a colimit cocone of the underlying
∞-category of sets with the cartesian product exactly when the values of `L` on the sets of
connected components of the members of the diagram have its value on the set of connected
components of the vertex as their colimit. -/
theorem exists_isColimitCocone_components_comp_nerveMap_iff [Nonempty J]
    (hL : TypeFam.single ⋙ Φ = L ⋙ TypeProd.single) :
    (∃ (h : nerve J ⊗ Δ[1] ⟶ (underlying TypeProd.proj : SSet.{1}))
      (x : (underlying TypeProd.proj : SSet.{1}) _⦋0⦌),
      h ≫ (underlying TypeProd.proj).ι =
        nerveCocone c ≫ MfldOp.ofNerve n ≫ MfldOp.components n ≫ nerveMap Φ ∧
          IsColimitCocone h x) ↔
      Nonempty (IsColimit ((Mfld.components n ⋙ L).mapCocone c)) := by
  constructor
  · rintro ⟨h, x, he, hcol⟩
    rw [nerveCocone_comp_components_comp_nerveMap c hL, cancel_mono] at he
    subst he
    obtain ⟨hx, -⟩ := id hcol
    obtain ⟨j⟩ := ‹Nonempty J›
    let k : (nerve J) _⦋0⦌ := nerveEquiv.symm j
    let v : (nerve Type) _⦋0⦌ := nerveEquiv.symm ((Mfld.components n ⋙ L).mapCocone c).pt
    have h1 : (const v ≫ TypeProd.underlyingIso.hom : nerve J ⟶ _) = const x :=
      (ι₁_nerveCocone_assoc ((Mfld.components n ⋙ L).mapCocone c) _).symm.trans hx
    have hx' : x = TypeProd.underlyingIso.hom.app (op ⦋0⦌) v :=
      ((const_app_vertex x k).symm.trans (congrArg (fun φ => φ.app (op ⦋0⦌) k) h1).symm).trans
        ((congrArg (fun φ => φ.app (op ⦋0⦌) k) (const_comp v _)).trans (const_app_vertex _ k))
    subst hx'
    exact (isColimitCocone_nerveCocone_iff _).1
      ((isColimitCocone_comp_iso_iff TypeProd.underlyingIso.hom _ _).1 hcol)
  · intro hc
    exact ⟨_, _, (nerveCocone_comp_components_comp_nerveMap c hL).symm,
      ((isColimitCocone_nerveCocone_iff _).2 hc).comp_iso TypeProd.underlyingIso⟩

end Colimit

section Free

open Limits

variable (n : ℕ) (A : Type) [AddCommMonoid A]

/-- On one-member families, the functor of a commutative monoid `A` to the families of types
with the cartesian product is the functor `S ↦ (S →₀ A)` on types. -/
theorem single_comp_free :
    TypeFam.single ⋙ TypeProd.free A = finsuppFunctor A ⋙ TypeProd.single :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ g =>
    heq_of_eq (TypeProd.free_map_single_map A g)

/-- For a commutative monoid `A`, the map `M ↦ (π₀ M →₀ A)` from `MfldOp n` to the nerve of
the families of types with the cartesian product is a symmetric monoidal functor: connected
components turn disjoint unions of manifolds into disjoint unions of sets, and these go to
products of sets of finitely supported functions. -/
theorem isSymMonFunctor_components_comp_nerveMap_free :
    IsSymMonFunctor (MfldOp.proj n) TypeProd.proj
      (MfldOp.components n ≫ nerveMap (TypeProd.free A)) :=
  ⟨rfl, fun e he => (TypeProd.isSymMonFunctor_nerveMap_free A).2 _
    ((isSymMonFunctor_components n).2 e he)⟩

/-- The map `M ↦ (π₀ M →₀ A)` sends the vertex of a manifold `M` to the family with the one
member `π₀ M →₀ A`. -/
theorem components_comp_nerveMap_free_app_pt (M : Mfld.{0} n) :
    (MfldOp.components n ≫ nerveMap (TypeProd.free A)).app _ (MfldOp.pt M) =
      nerveEquiv.symm (TypeProd.single.obj (ConnectedComponents M →₀ A)) :=
  (congrArg (fun x => (nerveMap (TypeProd.free A)).app (op ⦋0⦌) x)
    (MfldOp.components_app_pt n M)).trans (ComposableArrows.ext₀ rfl)

variable {n} {J : Type 1} [Category.{0} J] {G : J ⥤ Mfld.{0} n} (c : Cocone G)

/-- The map `M ↦ (π₀ M →₀ A)` sends a cocone of manifolds and embeddings, over a non-empty
diagram, to a colimit cocone of the underlying ∞-category of sets with the cartesian product
exactly when the sets of finitely supported functions on the sets of connected components of
the members of the diagram have the set of finitely supported functions on the set of
connected components of the vertex as their colimit. -/
theorem exists_isColimitCocone_components_comp_nerveMap_free_iff [Nonempty J] :
    (∃ (h : nerve J ⊗ Δ[1] ⟶ (underlying TypeProd.proj : SSet.{1}))
      (x : (underlying TypeProd.proj : SSet.{1}) _⦋0⦌),
      h ≫ (underlying TypeProd.proj).ι =
        nerveCocone c ≫ MfldOp.ofNerve n ≫ MfldOp.components n ≫ nerveMap (TypeProd.free A) ∧
          IsColimitCocone h x) ↔
      Nonempty (IsColimit ((Mfld.components n ⋙ finsuppFunctor A).mapCocone c)) :=
  exists_isColimitCocone_components_comp_nerveMap_iff c (single_comp_free A)

end Free

end FactorizationHomology
