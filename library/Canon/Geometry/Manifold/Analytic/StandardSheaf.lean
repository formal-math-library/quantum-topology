import Canon.AlgebraicGeometry.Perverse.Extension
import Canon.Geometry.Manifold.Analytic.DefiningFunction
import Canon.Geometry.Manifold.Analytic.GeometricCategory
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Topology.LocallyClosed

universe w u

open CategoryTheory Topology TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace TopCat.Sheaf

variable {M : Type u} [TopologicalSpace M] (R : Type u) [Ring R]

/-- The `!`-pushforward `i_! : Sh(Y) ⥤ Sh(M)` along the inclusion `i : Y ↪ M` of a locally closed
subset: the pushforward along the closed embedding `c : Y ↪ coborder Y` followed by the extension
by zero along the open embedding `u : coborder Y ↪ M`, where `coborder Y = M ∖ (Ȳ ∖ Y)` is open
because `Y` is locally closed. So `i_!F` restricts to `F` on `Y` and has zero stalks off `Y`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.1, unnumbered (p. 14).
Catalogue: rt-def-standard-costandard-sheaves. -/
def extendByZeroOfIsLocallyClosed {Y : Set M} (hY : IsLocallyClosed Y) :
    (TopCat.of Y).Sheaf (ModuleCat.{u} R) ⥤ (TopCat.of M).Sheaf (ModuleCat.{u} R) :=
  pushforward (ModuleCat.{u} R)
      (TopCat.ofHom ⟨inclusion subset_coborder, continuous_inclusion subset_coborder⟩ :
        TopCat.of Y ⟶ TopCat.of (coborder Y)) ⋙
    extendByZero R (j := (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of (coborder Y) ⟶ TopCat.of M))
      hY.isOpen_coborder.isOpenEmbedding_subtypeVal

variable [HasDerivedCategory.{w} ((TopCat.of M).Sheaf (ModuleCat.{u} R))]

/-- The standard object `i_*F := Ri_*(F[0])` of a sheaf `F` on a subset `Y ⊆ M` with its subspace
topology, `i : Y ↪ M` the inclusion: the derived pushforward of `F` placed in degree `0`. For a
local system `L_Y` on a submanifold `Y` this is the standard sheaf `Ri_*L_Y`; for `Y` open and
`F = R_Y` it is the standard object `i_*R_Y` of `Open(X)`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.1, unnumbered (p. 14).
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §1.2, unnumbered (p. 7).
Catalogue: rt-def-standard-costandard-sheaves,
rt-con-standard-sheaf-ri-l-y-arbitrary-submanifold. -/
def standardSheaf (Y : Set M) [HasDerivedCategory.{w} ((TopCat.of Y).Sheaf (ModuleCat.{u} R))] :
    (TopCat.of Y).Sheaf (ModuleCat.{u} R) ⥤
      DerivedCategory.Plus ((TopCat.of M).Sheaf (ModuleCat.{u} R)) :=
  DerivedCategory.Plus.singleFunctor _ 0 ⋙
    derivedPushforward (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of Y ⟶ TopCat.of M)

/-- The costandard object `i_!F` of a sheaf `F` on a locally closed subset `Y ⊆ M` (every embedded
submanifold is one), `i : Y ↪ M` the inclusion: the extension by zero
`extendByZeroOfIsLocallyClosed`, placed in degree `0` (`i_!` is exact, so `Ri_! = i_!`).
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.1, unnumbered (p. 14).
Catalogue: rt-def-standard-costandard-sheaves. -/
def costandardSheaf {Y : Set M} (hY : IsLocallyClosed Y) :
    (TopCat.of Y).Sheaf (ModuleCat.{u} R) ⥤
      DerivedCategory.Plus ((TopCat.of M).Sheaf (ModuleCat.{u} R)) :=
  extendByZeroOfIsLocallyClosed R hY ⋙ DerivedCategory.Plus.singleFunctor _ 0

end TopCat.Sheaf

namespace Manifold

variable (S : AnalyticManifoldSetSystem.{u}) {E : Type u} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type u} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless] (M : Type u) [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I ω M]

/-- An object `Y = (Y, m, n)` of Nadler–Zaslow's dg category `Sub(X)` relative to a set system
`S`, for `X = M` a Hausdorff real analytic manifold without boundary modelled on a
finite-dimensional real space: a subset `Y ⊆ M` which, with its subspace topology, is a smooth
manifold without boundary, modelled on a finite-dimensional real space, whose inclusion is a
smooth embedding; `Y` belongs to `S(M)`; `m` is a defining function for the boundary
`∂Y = Ȳ ∖ Y` and `n` one for the closure `Ȳ` (`IsDefiningFunction`). Both are
continuous, smooth where positive (so `dm`, `dn` and the `Λ`-critical values of Lemma 7.1.1 make
sense, and the sublevel sets cutting out the tubes of §7.1 are open), and
`S`-functions: their graphs lie in `S(M × ℝ)` (Proposition 3.2.6). The source's `Sub(X)`
relative to an analytic-geometric category `C` is `SubmanifoldWithDefiningFunctions C.sets I M`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §7.1, unnumbered
(following Proposition 7.1.2).
Catalogue: rt-def-dg-functor-p-sub-sh. -/
structure SubmanifoldWithDefiningFunctions where
  /-- The submanifold `Y ⊆ M`. -/
  carrier : Set M
  isSubmanifold : ∃ (F G : Type u) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
    (_ : FiniteDimensional ℝ F) (_ : TopologicalSpace G) (J : ModelWithCorners ℝ F G)
    (_ : J.Boundaryless) (_ : ChartedSpace G carrier) (_ : IsManifold J ∞ carrier),
      IsSmoothEmbedding J I ∞ (Subtype.val : carrier → M)
  mem_sets : carrier ∈ S I M
  /-- `m`, a defining function for the boundary `∂Y = Ȳ ∖ Y`. -/
  boundaryDefiningFunction : M → ℝ
  /-- `n`, a defining function for the closure `Ȳ`. -/
  closureDefiningFunction : M → ℝ
  /-- `m ≥ 0` and its zero set is `∂Y = Ȳ ∖ Y`. -/
  isDefiningFunction_boundary : (∀ x, 0 ≤ boundaryDefiningFunction x) ∧
    boundaryDefiningFunction ⁻¹' {0} = closure carrier \ carrier
  /-- `n ≥ 0` and its zero set is `Ȳ`. -/
  isDefiningFunction_closure : (∀ x, 0 ≤ closureDefiningFunction x) ∧
    closureDefiningFunction ⁻¹' {0} = closure carrier
  /-- `m` is continuous; so it is a defining function for `∂Y` (`IsDefiningFunction`). -/
  continuous_boundaryDefiningFunction : Continuous boundaryDefiningFunction
  /-- `n` is continuous; so it is a defining function for `Ȳ` (`IsDefiningFunction`). -/
  continuous_closureDefiningFunction : Continuous closureDefiningFunction
  /-- `m` is smooth on `{m > 0}`. -/
  contMDiffOn_boundaryDefiningFunction :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ boundaryDefiningFunction {x | 0 < boundaryDefiningFunction x}
  /-- `n` is smooth on `{n > 0}`. -/
  contMDiffOn_closureDefiningFunction :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ closureDefiningFunction {x | 0 < closureDefiningFunction x}
  /-- `m` is an `S`-function: its graph lies in `S(M × ℝ)`. -/
  graph_boundaryDefiningFunction_mem_sets :
    range (fun x => (x, boundaryDefiningFunction x)) ∈ S (I.prod 𝓘(ℝ, ℝ)) (M × ℝ)
  /-- `n` is an `S`-function: its graph lies in `S(M × ℝ)`. -/
  graph_closureDefiningFunction_mem_sets :
    range (fun x => (x, closureDefiningFunction x)) ∈ S (I.prod 𝓘(ℝ, ℝ)) (M × ℝ)

namespace SubmanifoldWithDefiningFunctions

variable {S I M} (R : Type u) [Ring R]
  [HasDerivedCategory.{w} ((TopCat.of M).Sheaf (ModuleCat.{u} R))]
  [∀ Y : Set M, HasDerivedCategory.{w} ((TopCat.of Y).Sheaf (ModuleCat.{u} R))]

/-- The value `P(Y) = i_*R_Y` of the dg functor `P : Sub(X) → Sh(X)` on an object
`Y = (Y, m, n)`: the standard object `Ri_*` of the constant sheaf `R_Y` (`ℂ_Y` in the source),
`i : Y ↪ M` the inclusion. The action of `P` on morphisms is not defined here.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §7.1, unnumbered
(following Proposition 7.1.2).
Catalogue: rt-def-dg-functor-p-sub-sh. -/
def standardSheaf (Y : SubmanifoldWithDefiningFunctions S I M) :
    DerivedCategory.Plus ((TopCat.of M).Sheaf (ModuleCat.{u} R)) :=
  (TopCat.Sheaf.standardSheaf R Y.carrier).obj
    ((constantSheaf (Opens.grothendieckTopology (TopCat.of Y.carrier)) (ModuleCat.{u} R)).obj
      (ModuleCat.of R R))

end SubmanifoldWithDefiningFunctions

end Manifold
