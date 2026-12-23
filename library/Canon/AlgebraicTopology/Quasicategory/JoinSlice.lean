import Canon.AlgebraicTopology.Quasicategory.InnerFibration
import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan
import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Op
/-!
# Slices of simplicial sets

The slices of a simplicial set over and under a map, with the slices over and under a vertex as
special cases, and colimits as vertices of a slice.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion inl inr inl_comp_tensorHom
  inr_comp_tensorHom)

namespace SSet

set_option quotPrecheck false in
/-- `X` trivially augmented (by the terminal set), as a presheaf on `Δ₊`. -/
local notation "⟪" X "⟫" => equivAugmentedSimplicialObject.inverse.obj
  ((SimplicialObject.trivAugmentation _).obj X)

set_option quotPrecheck false in
/-- `p : X ⟶ Y` on trivial augmentations, as a map of presheaves on `Δ₊`. -/
local notation "⟪" p "⟫ₘ" => equivAugmentedSimplicialObject.inverse.map
  ((SimplicialObject.trivAugmentation _).map p)

/-- The slice `C/p` of `p : L ⟶ C` (cones on `p`, the objects over `p`): its `n`-simplices are
the maps `Δⁿ ⋆ L ⟶ C` restricting to `p` on `L`, presented as families `L_b ⟶ C_{[n] ⊗ b}`
natural in `b ∈ Δ₊` whose composite with `b ↪ [n] ⊗ b` is `p`.
Here `C` is any simplicial set; Groth takes `C` an ∞-category. `nonempty_sliceOver_iso_slice`
identifies it, for every map `p`, with the slice whose simplices are printed in (2.18).
See more: Groth, A short course on ∞-categories, Proposition 2.17 with (2.18).
Catalogue: ht-def-slice-category-at-an-object. -/
noncomputable def sliceOver {L C : SSet.{u}} (p : L ⟶ C) : SSet.{u} :=
  Subcomplex.toSSet (X := (inclusion ⋙ curriedTensor _).op ⋙ Functor.opHom _ _ ⋙
      (Functor.whiskeringRight _ _ _).obj ⟪C⟫ ⋙ coyoneda.obj (op ⟪L⟫))
    { obj n := {η | ∀ b σ, ⟪C⟫.map (inr (inclusion.obj n.unop) b.unop).op (η.app b σ) =
        (⟪p⟫ₘ).app b σ}
      map {n m} θ η hη b σ := by
        have key : inr (inclusion.obj m.unop) b.unop ≫ inclusion.map θ.unop ▷ b.unop =
            inr _ _ := by
          rw [← tensorHom_id, inr_comp_tensorHom, Category.id_comp]
        refine Eq.trans ?_ (hη b σ)
        change ⟪C⟫.map _ (⟪C⟫.map _ (η.app b σ)) = _
        rw [← Functor.map_comp_apply]
        exact congrArg (fun g ↦ ⟪C⟫.map g (η.app b σ)) (congrArg Quiver.Hom.op key) }

/-- The slice `C_{p/}` of `p : L ⟶ C` (cocones on `p`, the objects under `p`): its
`n`-simplices are the maps `L ⋆ Δⁿ ⟶ C` restricting to `p` on `L`, presented as families
`L_b ⟶ C_{b ⊗ [n]}` natural in `b ∈ Δ₊` whose composite with `b ↪ b ⊗ [n]` is `p`.
The printed remark takes `C` an ∞-category; here `C` is an arbitrary simplicial set, that
hypothesis dropped. The join is encoded by Day convolution on `Δ₊` (`AugmentedSimplexCategory`)
with the terminal augmentation, `L` the left factor.
See more: Groth, A short course on ∞-categories, Remark 2.19(ii).
Catalogue: ht-def-slice-category-cocones. -/
noncomputable def sliceUnder {L C : SSet.{u}} (p : L ⟶ C) : SSet.{u} :=
  Subcomplex.toSSet (X := (inclusion ⋙ (curriedTensor _).flip).op ⋙ Functor.opHom _ _ ⋙
      (Functor.whiskeringRight _ _ _).obj ⟪C⟫ ⋙ coyoneda.obj (op ⟪L⟫))
    { obj n := {η | ∀ b σ, ⟪C⟫.map (inl b.unop (inclusion.obj n.unop)).op (η.app b σ) =
        (⟪p⟫ₘ).app b σ}
      map {n m} θ η hη b σ := by
        have key : inl b.unop (inclusion.obj m.unop) ≫ b.unop ◁ inclusion.map θ.unop =
            inl _ _ := by
          rw [← id_tensorHom, inl_comp_tensorHom, Category.id_comp]
        refine Eq.trans ?_ (hη b σ)
        change ⟪C⟫.map _ (⟪C⟫.map _ (η.app b σ)) = _
        rw [← Functor.map_comp_apply]
        exact congrArg (fun g ↦ ⟪C⟫.map g (η.app b σ)) (congrArg Quiver.Hom.op key) }

/-- The slice `C/x` of objects over a vertex `x`: the slice over `κ_x : Δ⁰ ⟶ C`. Its
vertices are the edges of `C` with target `x`, its edges the `2`-simplices with last vertex `x`.
The vertex description is `sliceOverVertex_vertex_iff`.
See more: Groth, A short course on ∞-categories, Example 2.21.
Catalogue: ht-def-slice-category-at-an-object. -/
noncomputable def sliceOverVertex {C : SSet.{u}} (x : C _⦋0⦌) : SSet.{u} :=
  sliceOver (const x : Δ[0] ⟶ C)

/-- The slice `C_{x/}` of objects under a vertex `x`: the slice under `κ_x : Δ⁰ ⟶ C`. Its
vertices are the edges of `C` with source `x`. `sliceUnderVertex_vertex_iff` gives the vertices and
`nonempty_sliceUnderVertex_iso_coslice` the simplices, the maps `Δ⁰ ⋆ Δⁿ ⟶ C` under `Δ⁰`.
See more: Groth, A short course on ∞-categories, Example 2.21.
Catalogue: ht-def-slice-category-at-an-object. -/
noncomputable def sliceUnderVertex {C : SSet.{u}} (x : C _⦋0⦌) : SSet.{u} :=
  sliceUnder (const x : Δ[0] ⟶ C)

/-- A cocone `c` on `p : K ⟶ C` (a vertex of `C_{p/}`) is a *colimit* of `p` if every
mapping space `Map(c, d)` of `C_{p/}` is weakly contractible.
This is the mapping-space form, licensed by Groth, Proposition 2.23(ii) dualised, and
matching Barwick, 2.1; it is not the form of Groth, Definition 2.22.
Barwick, Recollection 2.4, opens with a colimit as an initial object and then prints a
terminal object of the undercategory `C_{p/}` for a colimit diagram, where our formal reading takes initial;
the body takes the initial form, weakly contractible mapping spaces out of a vertex of `C_{p/}`.
The printed definition takes `C` an ∞-category; here `C` is an arbitrary simplicial set and
the quasi-category hypothesis is not assumed.
See more: Groth, A short course on ∞-categories, Definition 2.27.
See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.4.
Catalogue: ht-def-colimit. -/
def IsColimitVertex {K C : SSet.{u}} {p : K ⟶ C} (c : (sliceUnder p) _⦋0⦌) : Prop :=
  ∀ d : (sliceUnder p) _⦋0⦌, IsWeakEquivalence (toUnit (homSpace (sliceUnder p) c d))

end SSet
