import Canon.CategoryTheory.Basic
import Canon.CategoryTheory.Limits.Basic
import Canon.CategoryTheory.Groupoid.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Op

namespace CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CostructuredArrow

open Limits

variable {I : Type u₁} [Category.{v₁} I] {J : Type u₂} [Category.{v₂} J]
  {C : Type u₃} [Category.{v₃} C]

/-- Dugger's functor `u_j : (α ↓ j) ⥤ J`, sending `[i, α(i) → j]` to `α(i)`: the forgetful
functor `CostructuredArrow.proj α j` followed by `α`.

See more: Dugger, A primer on homotopy colimits, §6.5, unnumbered (p. 27).
Catalogue: ht-con-forgetful-functor-u-j-and-canonical-map-colim-u-j-x-x-j. -/
abbrev projComp (α : I ⥤ J) (j : J) : CostructuredArrow α j ⥤ J :=
  proj α j ⋙ α

/-- The cocone on `u_j*X = projComp α j ⋙ X` with vertex `X_j` whose leg at `[i, f : α(i) → j]`
is `X(f) : X(α(i)) ⟶ X_j`. Naturality comes from `CostructuredArrow.w`, the commuting triangle
of a morphism of `(α ↓ j)`.

See more: Dugger, A primer on homotopy colimits, §6.5, unnumbered (p. 27).
Catalogue: ht-con-forgetful-functor-u-j-and-canonical-map-colim-u-j-x-x-j. -/
def coconeObj (α : I ⥤ J) (X : J ⥤ C) (j : J) : Cocone (projComp α j ⋙ X) where
  pt := X.obj j
  ι :=
    { app f := X.map f.hom
      naturality f g φ := by
        simp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
          Functor.const_obj_map, Category.comp_id]
        rw [← CostructuredArrow.w φ]
        exact (X.map_comp _ _).symm }

/-- The canonical map `colim_{(α ↓ j)} u_j*X ⟶ X_j`, induced by the cocone `coconeObj α X j`.

See more: Dugger, A primer on homotopy colimits, §6.5, unnumbered (p. 27).
Catalogue: ht-con-forgetful-functor-u-j-and-canonical-map-colim-u-j-x-x-j. -/
noncomputable def colimitToObj (α : I ⥤ J) (X : J ⥤ C) (j : J)
    [HasColimit (projComp α j ⋙ X)] : colimit (projComp α j ⋙ X) ⟶ X.obj j :=
  colimit.desc _ (coconeObj α X j)

end CostructuredArrow

end CategoryTheory

namespace SSet

open CategoryTheory MorphismProperty Simplicial

universe u

/-- The right horn inclusions `Λ[n, k] ⟶ Δ[n]` with `0 < k ≤ n` (written `n + 1` and `k + 1`),
the generators of Cisinski's right anodyne extensions. Cisinski (Definition 3.4.1) calls maps
with the right lifting property against them right fibrations, and maps with the left lifting
property against right fibrations right anodyne extensions.

Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 3.4.1.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Definition 2.0.0.3; Lurie, Kerodon.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 4.4.13.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Definition 2.0.0.3; Lurie, Kerodon.
Catalogue: ht-def-cofinal-functor. -/
def rightHornInclusions : MorphismProperty SSet.{u} :=
  ⨆ n : ℕ, .ofHoms (fun k : Fin (n + 1) ↦ (horn.{u} (n + 1) k.succ).ι)

/-- A morphism `u : A ⟶ B` of simplicial sets is *final* if it factors as `u = i ≫ q` with `i` a
right anodyne extension (`rightHornInclusions.rlp.llp`) and `q` a trivial fibration (right
lifting against the boundary inclusions `∂Δ[n] ⟶ Δ[n]`, `modelCategoryQuillen.I.rlp`).

Cisinski defines a final morphism (Definition 4.1.8) as a weak equivalence of the contravariant
model structure over every base, and proves (Corollary 4.1.9) that a morphism is final if and
only if it has such a factorisation. The factorisation is taken as definition here, because the
contravariant model structure is not available.

Not claimed: the equivalence with Definition 4.1.8 (Cisinski's corollary, not proved here), or
agreement with any other notion of final map, in particular Mathlib's `Functor.Final` for
nerves of functors.

Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 4.1.8.
See more: Nguyen, Covariant & Contravariant Homotopy Theories, arXiv:1908.06879, Proposition 3.11;
Lurie, Kerodon; Groth, A short course on ∞-categories, arXiv:1007.2925.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 4.4.13.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Definition 2.0.0.3; Lurie, Kerodon.
Catalogue: ht-def-cofinal-functor. -/
def finalMorphisms : MorphismProperty SSet.{u} := fun A B u ↦
  ∃ (A' : SSet.{u}) (i : A ⟶ A') (q : A' ⟶ B),
    rightHornInclusions.rlp.llp i ∧ modelCategoryQuillen.I.rlp q ∧ i ≫ q = u

/-- A morphism `u : X ⟶ Y` of simplicial sets is *cofinal* if `uᵒᵖ : Xᵒᵖ ⟶ Yᵒᵖ` is final
(`finalMorphisms` applied to `opFunctor.map u`). The name is Cisinski's. Lurie's ⸢cofinal⸣ maps
(Higher Topos Theory) are Cisinski's *final* maps, that is `finalMorphisms`, not this class.

Not claimed: agreement with Mathlib's `Functor.Initial` for nerves of functors; that is a
different notion.

Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 4.4.13.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Definition 2.0.0.3; Lurie, Kerodon.
Catalogue: ht-def-cofinal-functor. -/
def cofinalMorphisms : MorphismProperty SSet.{u} := fun _ _ u ↦
  finalMorphisms (opFunctor.map u)

/-- A vertex `x` of a simplicial set `X` is *initial* if the map `x : Δ[0] ⟶ X`
(`SSet.const x`, the map classified by `x`) is cofinal. Here `X` is any simplicial
set, not only an ∞-category.

Not claimed: agreement with initiality by mapping spaces (every `Map(x, y)` contractible) when
`X` is an ∞-category.

Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 4.4.13.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Definition 2.0.0.3; Lurie, Kerodon.
Catalogue: ht-def-cofinal-functor. -/
def IsInitialVertex {X : SSet.{u}} (x : X _⦋0⦌) : Prop :=
  cofinalMorphisms (const x : Δ[0] ⟶ X)

end SSet
