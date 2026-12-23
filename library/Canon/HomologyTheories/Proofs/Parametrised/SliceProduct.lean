/-
The part of a slice over a vertex of a product with a parameter simplicial set.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.HomEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SiftedTransfer
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.VertexSlices

/-!
# Slices in a product with a parameter

Let `X` and `C` be simplicial sets and `P` a property of the vertices of `X`.  The slice over
`(x, c)` in `X ⊗ C` on the vertices whose first coordinate has the property is the product of the
slice over `x` on the vertices with the property and the slice over `c`.  The latter has the
identity of `c` as a right anodyne point, so the former has the slice over `x`, put at `c`, as a
right anodyne part.

## Main definitions

* `HomologyTheories.prodVertices`: the property of a vertex of `X ⊗ C` that its first coordinate
  has the property `P`.
* `HomologyTheories.fullSubcomplexProdIso`: the full part on these vertices is the product of the
  full part with `C`.
* `HomologyTheories.sliceProdIso`: the slice over `(x, c)` is the product of the slices.
* `HomologyTheories.sliceAt`: the slice over `x` inside the slice over `(x, c)`.

## Main results

* `HomologyTheories.rightAnodyne_sliceAt`
* `HomologyTheories.sliceAt_val_eq_app`: the slice over `x` put at `c` is induced by `x ↦ (x, c)`.
* `HomologyTheories.rightAnodyne_comp_sliceAt`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open Canon.RelativeExtension (slice forget_mem)

noncomputable section

namespace HomologyTheories

variable {X C : SSet.{u}} (P : X _⦋0⦌ → Prop)

/-- The vertices of `X ⊗ C` whose first coordinate has the property `P`. -/
abbrev prodVertices (C : SSet.{u}) (v : (X ⊗ C) _⦋0⦌) : Prop :=
  P ((fst X C).app _ v)

/-- The part of `X ⊗ C` on the vertices whose first coordinate has the property `P` is the product
of the part of `X` with `C`. -/
def fullSubcomplexProdIso :
    ((X ⊗ C).fullSubcomplex_o (prodVertices P C) : SSet.{u}) ≅
      (X.fullSubcomplex_o P : SSet.{u}) ⊗ C where
  hom := CartesianMonoidalCategory.lift
    (Subfunctor.lift (((X ⊗ C).fullSubcomplex_o (prodVertices P C)).ι ≫ fst X C) (by
      rintro m - ⟨σ, rfl⟩
      exact σ.2))
    (((X ⊗ C).fullSubcomplex_o (prodVertices P C)).ι ≫ snd X C)
  inv := Subfunctor.lift ((X.fullSubcomplex_o P).ι ▷ C) (by
    rintro m - ⟨σ, rfl⟩
    exact σ.1.2)
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The inverse of the product decomposition of the part on `prodVertices` is the inclusion. -/
theorem fullSubcomplexProdIso_inv_ι :
    (fullSubcomplexProdIso P).inv ≫ ((X ⊗ C).fullSubcomplex_o (prodVertices P C)).ι =
      (X.fullSubcomplex_o P).ι ▷ C :=
  rfl

variable (x : X _⦋0⦌) (c : C _⦋0⦌)

/-- The slice over a vertex of a product on the vertices with a property of the first coordinate
is the product of the slice on these vertices and the slice over the second coordinate. -/
def sliceProdIso :
    (slice (prodVertices P C) ((x, c) : (X ⊗ C) _⦋0⦌) : SSet.{u}) ≅
      (slice P x : SSet.{u}) ⊗ SSet.overVertex c where
  hom := CartesianMonoidalCategory.lift
    (Subfunctor.lift ((slice (prodVertices P C) ((x, c) : (X ⊗ C) _⦋0⦌)).ι ≫
        SSet.overVertex.mapTo (fst X C) ((x, c) : (X ⊗ C) _⦋0⦌)) (by
      rintro m - ⟨σ, rfl⟩
      exact σ.2))
    ((slice (prodVertices P C) ((x, c) : (X ⊗ C) _⦋0⦌)).ι ≫
      SSet.overVertex.mapTo (snd X C) ((x, c) : (X ⊗ C) _⦋0⦌))
  inv :=
    { app := fun m ↦ ↾fun στ ↦
        ⟨⟨(στ.1.1.1, στ.2.1), Prod.ext στ.1.1.2 στ.2.2⟩, στ.1.2⟩
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The slice over `x` at the vertex `c`, inside the slice over `(x, c)`: a simplex of the slice
over `x` paired with the identity of `c`. -/
def sliceAt : (slice P x : SSet.{u}) ⟶
    (slice (prodVertices P C) ((x, c) : (X ⊗ C) _⦋0⦌) : SSet.{u}) :=
  (ρ_ _).inv ≫ (slice P x : SSet.{u}) ◁ (SSet.stdSimplex.isTerminalObj₀.from _) ≫
    (slice P x : SSet.{u}) ◁ SSet.overVertex.idAt c ≫ (sliceProdIso P x c).inv

/-- The slice over `x` put at `c` is right anodyne in the slice over `(x, c)`. -/
theorem rightAnodyne_sliceAt : SSet.rightAnodyne (sliceAt P x c) := by
  refine SSet.rightAnodyne.comp_mem _ _ (SSet.rightAnodyne.of_isIso _) ?_
  refine SSet.rightAnodyne.comp_mem _ _ ?_ ?_
  · have : IsIso (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})) :=
      ⟨toUnit _, Limits.IsTerminal.hom_ext isTerminalTensorUnit _ _,
        Limits.IsTerminal.hom_ext SSet.stdSimplex.isTerminalObj₀ _ _⟩
    exact SSet.rightAnodyne.of_isIso _
  refine SSet.rightAnodyne.comp_mem _ _ ?_ (SSet.rightAnodyne.of_isIso _)
  rw [← MonoidalCategory.id_tensorHom]
  exact SSet.rightAnodyne_tensorHom (SSet.rightAnodyne.of_isIso _)
    (SSet.overVertex.rightAnodyne_idAt c)

/-- A right anodyne part of the slice over `x`, put at `c`, is right anodyne in the slice over
`(x, c)`. -/
theorem rightAnodyne_comp_sliceAt {K : SSet.{u}} (i : K ⟶ (slice P x : SSet.{u}))
    (hi : SSet.rightAnodyne i) : SSet.rightAnodyne (i ≫ sliceAt P x c) :=
  SSet.rightAnodyne.comp_mem _ _ hi (rightAnodyne_sliceAt P x c)

/-- The map `x ↦ (x, c)` sends a vertex `x` to `(x, c)`. -/
theorem lift_id_const_app_vertex :
    (CartesianMonoidalCategory.lift (𝟙 X) (SSet.const c)).app _ x = ((x, c) : (X ⊗ C) _⦋0⦌) := by
  refine Prod.ext rfl ?_
  show C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op c = c
  rw [SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
  exact C.map_id_apply _ c

/-- The slice over `x` put at `c` is the map of slices induced by `x ↦ (x, c)`: it sends a
simplex to its image under this map. -/
theorem sliceAt_val_eq_app {m : SimplexCategoryᵒᵖ} (σ : (slice P x : SSet.{u}).obj m) :
    ((sliceAt P x c).app m σ).1.1 =
      (CartesianMonoidalCategory.lift (𝟙 X) (SSet.const c)).app _ σ.1.1 := by
  refine Prod.ext rfl ?_
  show C.map _ (C.map _ c) = C.map (SimplexCategory.const ⦋m.unop.len + 1⦌ ⦋0⦌ 0).op c
  rw [← Functor.map_comp_apply, ← op_comp]
  exact congrArg (fun k ↦ C.map (Quiver.Hom.op k) c) (SimplexCategory.isTerminalZero.hom_ext _ _)

end HomologyTheories

end
