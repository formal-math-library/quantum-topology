import Canon.AlgebraicTopology.TQFT.Extended.Duals
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Looping
import Canon.AlgebraicTopology.SimplicialCategory.FreeAdjunction
import Canon.CategoryTheory.Bicategory.Basic
import Canon.AlgebraicTopology.TQFT.Extended.CobordismHypothesis
import Canon.AlgebraicTopology.SingularCohomology.Basic
import Canon.Geometry.Manifold.Bordism.Cobordism
import Canon.Topology.ThreeManifold.Lagrangian.Surface
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Topology.UnitInterval
import Canon.CategoryTheory.Bicategory.HomotopyFixedPoint
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Homotopy.HSpaces

open Bundle ContinuousMap
open scoped Manifold ContDiff

universe u

namespace Manifold

variable (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- A combing of a manifold `M`: a continuous nowhere-vanishing vector field `v` (a tangential
`SO(2)`-structure is topological data). A combed `3`-manifold is a `3`-manifold with a combing;
for oriented `M` of dimension `3` (a gloss in prose, not in the Lean) a combing is the same as an
`SO(2)`-structure; for unoriented
`M` it gives only an `O(2)`-reduction. This orientation qualification is ours; that it differs
from Douglas–Schommer-Pries–Snyder, Remark 3.5.7, is by our reading; not on the cited pages.
The combing is unstabilised (a
section of `TM`, not of `TM ⊕ ℝ^{3-m}`): the empty manifold has exactly one combing and a
nonempty `0`-manifold has none.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, p. 9, parenthetical remark.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Remark 3.5.7.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, §1.5.1, prose.
Catalogue: qt-def-combed-manifold. -/
structure Combing where
  /-- The vector field `v`. -/
  toFun : ∀ m : M, TangentSpace I m
  continuous_toFun : Continuous fun m => (⟨m, toFun m⟩ : TangentBundle I M)
  ne_zero : ∀ m, toFun m ≠ 0

end Manifold

/-- A homotopy action of an H-space `G` on a space `Y`: an action of `G` on `Y` in the homotopy
category. It is a map `a : G × Y → Y` for which the unit `e` of `G` acts by a map homotopic to
the identity of `Y`, and a product acts as a composite: the maps `(g, h, y) ↦ a (g ⋀ h, y)` and
`(g, h, y) ↦ a (g, a (h, y))` from `G × G × Y` to `Y` are homotopic. The two homotopies are
only asked to exist.

A continuous action of a topological group is a homotopy action, and a homotopy action on a
space induces one on every homotopy equivalent space. This is how the source obtains its
homotopy action of `O(n)` on the space of fully dualizable objects: `O(n)` acts on the framed
field theories by rotating the framings of the bordisms, and by the cobordism hypothesis the
space of these theories is equivalent to that of the fully dualizable objects.

See more: dsps-dualizable-tensor-categories p.91
See more: dsps-dualizable-tensor-categories p.90
See more: dsps-dualizable-tensor-categories p.91
Convention: an action in the homotopy category: the unit and product laws hold up to homotopy, the homotopies are not data and no higher coherence is asked; `G` is any H-space, such as a topological group or a loop space under concatenation; a product `g ⋀ h` acts as `h` followed by `g`. -/
structure HomotopyAction (G : Type*) (Y : Type*) [TopologicalSpace G] [HSpace G]
    [TopologicalSpace Y] where
  /-- The action map `a : G × Y → Y`. -/
  act : C(G × Y, Y)
  /-- The unit of `G` acts by a map homotopic to the identity. -/
  one_act : (act.comp ⟨fun y => (HSpace.e, y), by fun_prop⟩).Homotopic (ContinuousMap.id Y)
  /-- A product `g ⋀ h` acts by a map homotopic to the action of `h` followed by that of `g`. -/
  mul_act : (act.comp ⟨fun p : G × G × Y => (HSpace.hmul (p.1, p.2.1), p.2.2),
      by fun_prop⟩).Homotopic
    (act.comp ⟨fun p : G × G × Y => (p.1, act (p.2.1, p.2.2)), by fun_prop⟩)

namespace HomotopyAction

variable {G : Type*} {Y : Type*} [TopologicalSpace G] [HSpace G] [TopologicalSpace Y]

/-- The map `Ωξ : ΩX → ΩB` of loop spaces induced by a map `ξ : X → B`, taking a loop at `x₀` to
its image, a loop at `ξ x₀`. -/
noncomputable def loopMap {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] (ξ : C(X, B))
    (x₀ : X) : C(LoopSpace X x₀, LoopSpace B (ξ x₀)) :=
  ⟨fun γ => γ.map ξ.continuous, continuous_induced_rng.2
    ((ξ.continuous_postcomp (X := unitInterval)).comp continuous_induced_dom)⟩

/-- The homotopy action of the loop space `ΩX` on `Y` pulled back from a homotopy action `a` of
an H-space `G` on `Y` along a map `ξ : X → B`, where the equivalence `θ : ΩB ≃ G` identifies the loops of
`B` with `G` as H-spaces: the loop `γ` acts on `Y` as the element `θ (ξ ∘ γ)` of `G` does.

For `B = BO(n)`, `G = O(n)`, `θ` the equivalence `ΩBO(n) ≃ O(n)` and `a` the homotopy action of
`O(n)` on the space of fully dualizable objects, this is the homotopy action of `ΩX` on the space
of fully dualizable objects given by `ξ : X → BO(n)`.

See more: dsps-dualizable-tensor-categories p.91
See more: dsps-dualizable-tensor-categories p.90
See more: dsps-dualizable-tensor-categories p.91
Convention: loops are Mathlib's paths from the base point `x₀` to itself, and from `ξ x₀` to itself in `B`; `θ` is a homotopy equivalence `ΩB ≃ G` of H-spaces, respecting unit and products up to homotopy, so `B` is any classifying space of an H-space `G`, the source's case being `BO(n)` with `ΩBO(n) ≃ O(n)`. -/
noncomputable def loopRestrict (a : HomotopyAction G Y) {X B : Type*} [TopologicalSpace X]
    [TopologicalSpace B] (ξ : C(X, B)) (x₀ : X) (θ : LoopSpace B (ξ x₀) ≃ₕ G)
    (map_e : Joined (θ (Path.refl (ξ x₀))) HSpace.e)
    (map_hmul : (θ.toFun.comp HSpace.hmul).Homotopic (HSpace.hmul.comp (θ.toFun.prodMap θ.toFun))) :
    HomotopyAction (LoopSpace X x₀) Y where
  act := a.act.comp ((θ.toFun.comp (loopMap ξ x₀)).prodMap (ContinuousMap.id Y))
  one_act := by
    obtain ⟨p⟩ := map_e
    have h : (a.act.comp ⟨fun y => (θ (Path.refl (ξ x₀)), y), by fun_prop⟩).Homotopic
        (a.act.comp ⟨fun y => (HSpace.e, y), by fun_prop⟩) :=
      ⟨{ toFun := fun q => a.act (p q.1, q.2)
         map_zero_left := fun y => by simp
         map_one_left := fun y => by simp }⟩
    convert h.trans a.one_act using 1
    ext y
    exact congrArg (fun g => a.act (θ g, y)) (Path.ext rfl)
  mul_act := by
    let W : C(LoopSpace X x₀, G) := θ.toFun.comp (loopMap ξ x₀)
    have hW : (W.comp HSpace.hmul).Homotopic (HSpace.hmul.comp (W.prodMap W)) := by
      convert map_hmul.comp (ContinuousMap.Homotopic.refl ((loopMap ξ x₀).prodMap (loopMap ξ x₀)))
        using 1
      swap
      · rfl
      ext q
      exact congrArg θ (Path.map_trans q.1 q.2 ξ.continuous)
    let S : C(LoopSpace X x₀ × LoopSpace X x₀ × Y, (LoopSpace X x₀ × LoopSpace X x₀) × Y) :=
      ⟨fun p => ((p.1, p.2.1), p.2.2), by fun_prop⟩
    let T : C(LoopSpace X x₀ × LoopSpace X x₀ × Y, G × G × Y) :=
      W.prodMap (W.prodMap (ContinuousMap.id Y))
    refine ((ContinuousMap.Homotopic.refl a.act).comp <| ContinuousMap.Homotopic.comp
      (hW.prodMap (ContinuousMap.Homotopic.refl (ContinuousMap.id Y)))
      (ContinuousMap.Homotopic.refl S)).trans ?_
    exact a.mul_act.comp (ContinuousMap.Homotopic.refl T)

end HomotopyAction
