import Canon.AlgebraicTopology.CellularHomology.Basic
import Canon.Topology.Homotopy.Basic
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Topology.Category.TopCat.Sphere
import Mathlib.CategoryTheory.RepresentedBy
import Mathlib.CategoryTheory.SmallObject.Construction

universe u v w

open CategoryTheory Limits Opposite Set Topology unitInterval

noncomputable section

/-- `Y` is *dominated by* `X`: there are maps `i : Y → X`, `r : X → Y` with `r ∘ i ≃ 1_Y`.
See more: Friedl, Algebraic Topology I–VI, §85.5, first definition; Guilbault, Ends, shapes, and
boundaries, arXiv:1210.6741, 3.4.
Catalogue: ht-def-dominated-by-a-space. -/
def ContinuousMap.IsDominatedBy (Y : Type u) (X : Type v) [TopologicalSpace Y]
    [TopologicalSpace X] : Prop :=
  ∃ (i : C(Y, X)) (r : C(X, Y)), (r.comp i).Homotopic (ContinuousMap.id Y)

namespace PointedTopCat

/-- The homotopy category of connected based CW complexes: the full subcategory of based spaces
and based homotopy classes (universe `0`) on the connected spaces homeomorphic to a CW complex
(a CW structure on a subset of a Hausdorff space).
Original citation: Hatcher, Algebraic Topology, §4.E.
See more: Putman, Classifying spaces and Brown representability, p. 1 and Theorem 0.3.
Catalogue: ht-def-n-universal-and-universal-pair. -/
abbrev ConnectedCWHomotopyCat : Type 1 :=
  ObjectProperty.FullSubcategory fun X : HomotopyCat.{0} ↦
    (∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z) (K : Set Z) (_ : CWComplex K),
      Nonempty (X.as.right ≃ₜ K)) ∧ ConnectedSpace X.as.right

namespace ConnectedCWHomotopyCat

/-- The based sphere `(Sⁱ, e₀)`, `i ≥ 1`: Mathlib's `𝕊 i ⊆ ℝⁱ⁺¹` based at the first basis vector.
Original citation: Hatcher, Algebraic Topology, §4.E.
See more: Putman, Classifying spaces and Brown representability, p. 1 and Theorem 0.3.
Catalogue: ht-def-n-universal-and-universal-pair. -/
def sphere (i : ℕ) (hi : 1 ≤ i) : ConnectedCWHomotopyCat :=
  ⟨⟨PointedTopCat.of (TopCat.sphere.{0} i) (ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩)⟩,
    ⟨EuclideanSpace ℝ (Fin (i + 1)), inferInstance, inferInstance, Metric.sphere 0 1,
      EuclideanSpace.instCWComplexSphere i, ⟨Homeomorph.ulift⟩⟩,
    haveI : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (i + 1))) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
        exact_mod_cast (by omega : 1 < i + 1)) 0 zero_le_one)
    Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous⟩

/-- `(K, u)` is *`n`-universal*: `T_u : πᵢ(K) = [Sⁱ, K]_* → h(Sⁱ)`, `f ↦ f^*(u)`, is bijective for
`1 ≤ i < n` and surjective for `i = n` (Hatcher's ⸢isomorphism⸣: `T_u` is a homomorphism).
Original citation: Hatcher, Algebraic Topology, §4.E.
See more: Putman, Classifying spaces and Brown representability, p. 1 and Theorem 0.3.
Catalogue: ht-def-n-universal-and-universal-pair. -/
def IsNUniversal (h : ConnectedCWHomotopyCatᵒᵖ ⥤ Type w) (K : ConnectedCWHomotopyCat)
    (u : h.obj (op K)) (n : ℕ) : Prop :=
  ∀ i (hi : 1 ≤ i), (i < n → Function.Bijective fun f : sphere i hi ⟶ K ↦ h.map f.op u) ∧
    (i = n → Function.Surjective fun f : sphere i hi ⟶ K ↦ h.map f.op u)

/-- `(K, u)` is *`π*`-universal*: `n`-universal for every `n`.
Original citation: Hatcher, Algebraic Topology, §4.E.
See more: Putman, Classifying spaces and Brown representability, p. 1 and Theorem 0.3.
Catalogue: ht-def-n-universal-and-universal-pair. -/
def IsPiStarUniversal (h : ConnectedCWHomotopyCatᵒᵖ ⥤ Type w) (K : ConnectedCWHomotopyCat)
    (u : h.obj (op K)) : Prop :=
  ∀ n, IsNUniversal h K u n

end ConnectedCWHomotopyCat

end PointedTopCat

namespace TopCat

/-- `Y ∪ ⋃ e^{q+1}`: a `(q + 1)`-cell attached along every map `∂D^{q+1} = S^q → Y`, which kills
`π_q(Y, y)` at every basepoint. It is Mathlib's small-object step `SmallObject.functorObj` for the
one-map family `∂D^{q+1} ⟶ D^{q+1}` over the terminal object (the pushout of
`∐ ∂D^{q+1} → ∐ D^{q+1}` along all maps `∂D^{q+1} → Y`), with inclusion
`SmallObject.ιFunctorObj _ _ : Y ⟶ attachCells Y q`.
See more: May, A Concise Course in Algebraic Topology, §4, unnumbered, within proof (p. 183).
Catalogue: ht-con-killing-higher-homotopy-groups-by-attaching-cells. -/
def attachCells (Y : TopCat.{u}) (q : ℕ) : TopCat.{u} :=
  SmallObject.functorObj (fun _ : PUnit.{u + 1} ↦ diskBoundaryInclusion.{u} (q + 1))
    (terminal.from Y)

/-- The stages `Y = Y₀ ⊆ Y₁ ⊆ ⋯`, `Y_{k+1}` killing `π_{m+k+1}(Y_k)` by `(m + k + 2)`-cells.
See more: May, A Concise Course in Algebraic Topology, §4, unnumbered, within proof (p. 183).
Catalogue: ht-con-killing-higher-homotopy-groups-by-attaching-cells. -/
def killingStage (Y : TopCat.{u}) (m : ℕ) : ℕ → TopCat.{u}
  | 0 => Y
  | k + 1 => attachCells (killingStage Y m k) (m + k + 1)

/-- The tower `Y₀ → Y₁ → ⋯` of cell attachments.
See more: May, A Concise Course in Algebraic Topology, §4, unnumbered, within proof (p. 183).
Catalogue: ht-con-killing-higher-homotopy-groups-by-attaching-cells. -/
def killingTower (Y : TopCat.{u}) (m : ℕ) : ℕ ⥤ TopCat.{u} :=
  Functor.ofSequence (X := killingStage Y m) fun k ↦
    (SmallObject.ιFunctorObj _ _ :
      killingStage Y m k ⟶ attachCells (killingStage Y m k) (m + k + 1))

/-- `j : Y → colim Y_k`, killing `π_q` for `q > m` and (the source's result) an isomorphism on
`π_q`, `q ≤ m`. For May's `Y = C(αₙ)`, `m = n + 2`, the target is `K(π_{n+1}X, n + 2)`.
See more: May, A Concise Course in Algebraic Topology, §4, unnumbered, within proof (p. 183).
Catalogue: ht-con-killing-higher-homotopy-groups-by-attaching-cells. -/
def killHigherHomotopy (Y : TopCat.{u}) (m : ℕ) : Under Y :=
  Under.mk (colimit.ι (killingTower Y m) 0 : Y ⟶ _)

end TopCat

namespace Topology.RelCWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D]
  {Y : Type v} [TopologicalSpace Y]

/-- The obstruction cochain `θⁿ⁺¹(f)` of `f : Xⁿ ∪ A → Y` (a section of `X × Y`): on an
`(n+1)`-cell `e` of `X ∖ A`, the free homotopy class of `f ∘ Φₑ|∂D^{n+1}` in `[Sⁿ, Y]`
(`= πₙ(Y)` for `Y` path-connected and `n`-simple).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 7.2.
See more: Miller, Lectures on Algebraic Topology (18.905/906, 2021), Lecture 53 (before Proposition
53.2); Cohen, Bundles, Manifolds, and Homotopy; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-obstruction-cochain. -/
def obstructionCochain {n : ℕ} (f : C(skeletonLT C (n + 1 : ℕ), Y)) (j : cell C (n + 1)) :
    Quot (@ContinuousMap.Homotopic (Metric.sphere (0 : Fin (n + 1) → ℝ) 1) Y _ _) :=
  Quot.mk _ (f.comp ⟨fun p ↦ ⟨map (n + 1) j p,
    cellFrontier_subset_skeletonLT (n + 1) j ⟨p, p.2, rfl⟩⟩,
    ((continuousOn (n + 1) j).comp_continuous continuous_subtype_val fun p ↦
      Metric.sphere_subset_closedBall p.2).subtype_mk _⟩)

end Topology.RelCWComplex
