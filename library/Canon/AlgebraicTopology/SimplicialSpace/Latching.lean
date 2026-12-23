import Canon.Topology.Homotopy.WellPointed
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Topology.Category.TopCat.Limits.Basic

universe u

open CategoryTheory
open Limits Opposite Simplicial

namespace SimplexCategory

variable (m : ℕ)

/-- The property of an object of `Under [m]` that its structure map is an epimorphism of `Δ`.
The objects satisfying it are the weakly monotone surjections `σ : [m] → [k]`.

See more: Schwede, Global homotopy theory, Construction A.39.
Catalogue: ht-def-the-category-n-of-weakly-monotone-surjections-out-of-n. -/
def surjectionsFrom : ObjectProperty (Under ⦋m⦌) := fun p ↦ Epi p.hom

/-- The category `Δ(m)` of weakly monotone surjections `σ : [m] → [k]`, where `k` may vary. A
morphism from `σ` to `σ' : [m] → [k']` is a map `α : [k] → [k']` of `Δ` with `α ∘ σ = σ'`; such
an `α` is unique if it exists, and is itself surjective. It is defined here as the full
subcategory of `Under [m]` given by `surjectionsFrom m`.

See more: Schwede, Global homotopy theory, Construction A.39.
Catalogue: ht-def-the-category-n-of-weakly-monotone-surjections-out-of-n. -/
abbrev SurjectionsFrom : Type := (surjectionsFrom m).FullSubcategory

/-- The property of a surjection `σ : [m] → [k]` in `Δ(m)` of not being an isomorphism. The only
isomorphism of `Δ` with source `[m]` is the identity, so this rules out the identity of `[m]` and
nothing else; equivalently, `k < m`.

See more: Schwede, Global homotopy theory, Construction A.39.
Catalogue: ht-def-the-full-subcategory-n-excluding-the-identity. -/
def isNonIdentity : ObjectProperty (SurjectionsFrom m) := fun p ↦ ¬ IsIso p.obj.hom

/-- The category `Δ(m)°`, the full subcategory of `Δ(m)` on all objects other than the identity
of `[m]`.

See more: Schwede, Global homotopy theory, Construction A.39.
Catalogue: ht-def-the-full-subcategory-n-excluding-the-identity. -/
abbrev NonIdentitySurjectionsFrom : Type := (isNonIdentity m).FullSubcategory

/-- The functor `Δ(m)° → Δ` sending a surjection `σ : [m] → [k]` to its target `[k]` and a
morphism `α` to itself. Its opposite is the functor `u : Δ(m)°ᵒᵖ → Δᵒᵖ` along which a simplicial
space is restricted when its latching space is formed.

See more: Schwede, Global homotopy theory, Construction A.39.
See more: Nikolaus–Scholze, On topological cyclic homology, Appendix C, unnumbered (before
Proposition C.3).
Catalogue: ht-def-latching-object-3. -/
def NonIdentitySurjectionsFrom.target :
    NonIdentitySurjectionsFrom m ⥤ SimplexCategory :=
  (isNonIdentity m).ι ⋙
    (surjectionsFrom m).ι ⋙
      Under.forget ⦋m⦌

end SimplexCategory

namespace CategoryTheory

namespace SimplicialObject

open SimplexCategory

section Latching

/-- The latching space `L_m Y` of a simplicial space `Y` in degree `m`, defined as the colimit of
`Y ∘ u` over `Δ(m)°ᵒᵖ`. It is glued from copies of the spaces `Y_k`, one for each non-identity
surjection `σ : [m] → [k]`.

See more: Schwede, Global homotopy theory, Construction A.39.
See more: Nikolaus–Scholze, On topological cyclic homology, Appendix C, unnumbered (before
Proposition C.3).
Catalogue: ht-def-latching-object-3. -/
noncomputable abbrev latchingSpace (m : ℕ) (Y : SimplicialObject TopCat.{u}) : TopCat.{u} :=
  colimit <| (NonIdentitySurjectionsFrom.target m).op ⋙ Y

/-- The latching map `l_m : L_m Y → Y_m` in degree `m`. On the copy of `Y_k` belonging to
`σ : [m] → [k]` in `Δ(m)°` it is the map `σ^* : Y_k → Y_m`.

See more: Schwede, Global homotopy theory, Construction A.39.
See more: Nikolaus–Scholze, On topological cyclic homology, Appendix C, unnumbered (before
Proposition C.3).
Catalogue: ht-def-latching-object-3. -/
noncomputable def latchingSpaceMap (m : ℕ) (Y : SimplicialObject TopCat.{u}) :
    latchingSpace m Y ⟶ Y _⦋m⦌ :=
  colimit.desc
    ((NonIdentitySurjectionsFrom.target m).op ⋙ Y)
    { pt := Y _⦋m⦌,
      ι := {
        app p := Y.map p.unop.obj.obj.hom.op
        naturality p q f := by
          delta NonIdentitySurjectionsFrom.target
          dsimp
          refine Eq.trans ?_ (Category.comp_id _).symm
          -- What is left is `Y` applied to a commuting triangle under `[m]`.
          rw [← Y.map_comp, ← op_comp, Under.w] } }

end Latching

/-- A simplicial space `Y` is *good*, in the sense of Segal, if every degeneracy map
`s_i : Y_n → Y_{n+1}` with `0 ≤ i ≤ n` is a closed h-cofibration, that is, if it has the homotopy
extension property and closed image.

See more: Schwede, Global homotopy theory, Remark A.45.
Catalogue: ht-def-good-simplicial-space-2. -/
def IsGood (Y : SimplicialObject TopCat.{u}) :
    Prop :=
  ∀ (n : ℕ) (i : Fin (n + 1)),
    (Y.σ i).hom.IsHCofibration ∧ IsClosed (Set.range (Y.σ i).hom)

end SimplicialObject

end CategoryTheory

namespace ContinuousMap

/-- The data `(h, u)` exhibiting `(T, B)` as a *DR-pair*: an NDR-pair representation in which the
function `u` is everywhere less than `1`. It follows that the homotopy ends inside `B`, i.e.
`h(1, t) ∈ B` for all `t ∈ T`. The statement that `(T, B)` is a DR-pair is
`Nonempty (DRPair B)`.

See more: May, The geometry of iterated loop spaces, Definition A.1.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.21.
See more: May, A Concise Course in Algebraic Topology, Chapter 6, §4, Definition.
See more: May, A concise course in algebraic topology, Definition, §4, unnumbered (p. 45).
Catalogue: ht-def-deformation-retract-pair. -/
structure DRPair {T : Type u} [TopologicalSpace T] (B : Set T)
    extends NDRPair B where
  /-- The function `u` takes only values strictly below `1`. -/
  u_lt_one : ∀ t, u t < 1

end ContinuousMap
