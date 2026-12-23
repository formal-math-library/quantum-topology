/-
Smooth families of curves with finitely many parameters, and what general position avoids in them.
-/
import Canon.Lemmas.BareCurves.GenericPath

/-!
# General position of curves with finitely many parameters

The curves near a given one that solve an equation with parameters are a smooth family of maps
`w z`.  Those with the coefficients `c` are given by an equation `y z = c`.  For almost all `c` they
have no defects but isolated nodes.  The defects are removed one after the other, since finitely
many parameters move a curve freely only at the points of a compact set of configurations.

## Main definitions

* `BareCurves.Equations`: regular equations for a parameter and the points of another space.
* `BareCurves.IsMapFamily`: smooth families of maps of a surface with boundary on the threefold.
* `BareCurves.HasVelocities`: the maps of a family move freely at given points.
* `BareCurves.defects`: the defects of a curve, in the order in which they are removed.
* `BareCurves.nodes`, `BareCurves.IsMovingNode`: nodes, and curves with one node that comes apart.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Equations

variable (V Q : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Regular equations** for a parameter and `a` further numbers, which hold for certain pairs of a
parameter and a point of `Q` with these numbers as coordinates. -/
structure Equations where
  /-- The number of coordinates. -/
  a : ℕ
  /-- The number of equations. -/
  b : ℕ
  /-- The coordinates. -/
  coord : Q → Fin a → ℝ
  /-- The equations. -/
  map : V × (Fin a → ℝ) → Fin b → ℝ
  /-- Where the equations are smooth and regular. -/
  domain : Set (V × (Fin a → ℝ))
  /-- The pairs. -/
  pairs : Set (V × Q)
  isOpen_domain : IsOpen domain
  contDiffOn : ContDiffOn ℝ ∞ map domain
  surjective : ∀ q ∈ domain, map q = 0 → Surjective (fderiv ℝ map q)
  mem : ∀ x ∈ pairs, (x.1, coord x.2) ∈ domain ∧ map (x.1, coord x.2) = 0

end Equations

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

section Families

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The maps `w z` of a surface depend smoothly on the parameter `z` in the open set `U`.  They have
their boundary on the closed, totally real threefold `i` and are holomorphic for the structure `J z`
there.  Their derivatives are injective or zero. -/
structure IsMapFamily (J : V → EndoField E X) (i : M → X) (U : Set V) (w : V → S → X) : Prop where
  finrank_eq : Module.finrank ℝ E = 6
  isSmoothEmbedding : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i
  isClosed_range : IsClosed (range i)
  isOpen : IsOpen U
  isSmoothFamily : ∀ z ∈ U, IsSmoothFamily J z
  isTotallyReal : ∀ z ∈ U, ∀ m v v',
    threefoldDeriv (E := E) i m v = structureAt (J z) (i m) (threefoldDeriv i m v') → v = 0
  contMDiffOn : ContMDiffOn (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : V × S => w q.1 q.2)
    (U ×ˢ univ)
  mapsTo : ∀ z ∈ U, MapsTo (w z) ((𝓡∂ 2).boundary S) (range i)
  isHolomorphic : ∀ z ∈ U, ∀ p ∈ (𝓡∂ 2).boundary S, ∃ b : EuclideanSpace ℝ (Fin 2), b 0 ≠ 0 ∧
    curveDeriv (w z) p b =
      structureAt (J z) (w z p) (curveDeriv (w z) p (EuclideanSpace.single 1 (1 : ℝ)))
  injective_or : ∀ z ∈ U, ∀ p, Injective (curveDeriv (E := E) (w z) p) ∨
    curveDeriv (E := E) (w z) p = 0

variable (E) in
/-- The velocity of the maps `w z` when the parameter `z` moves by `v`. -/
def familyVelocity (w : V → S → X) (z v : V) (p : S) : E :=
  mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => w z p) z v

/-- Each smooth field `ξ` along `w z` agrees at the points of `Q` with a velocity of the maps
`w z`, up to a vector field `η` of the surface, and so do the derivatives in given directions `c`.
At the boundary `ξ` is tangent to the threefold, and `c` and `η` to the boundary. -/
def HasVelocities [IsManifold (𝓡∂ 2) ∞ S] (i : M → X) (w : V → S → X) (z : V) (Q : Set S) :
    Prop :=
  ∀ (ξ : S → E) (c : S → EuclideanSpace ℝ (Fin 2)), IsSmoothAlong (w z) ξ →
    (∀ p ∈ (𝓡∂ 2).boundary S, c p 0 = 0 ∧ ∃ m, i m = w z p ∧ ∃ a, ξ p = threefoldDeriv i m a) →
      ∃ (v : V) (η : S → EuclideanSpace ℝ (Fin 2)),
        ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ (fun p => (⟨p, η p⟩ : TangentBundle (𝓡∂ 2) S)) ∧
        (∀ p ∈ (𝓡∂ 2).boundary S, η p 0 = 0) ∧
        let ξ' (p : S) : E := familyVelocity E w z v p + curveDeriv (w z) p (η p)
        ∀ p ∈ Q, ξ' p = ξ p ∧ alongDeriv (w z) ξ' p (c p) = alongDeriv (w z) ξ p (c p)

end Families

variable (E) in
/-- The derivative of the curve `u` along the boundary. -/
def edgeDeriv (u : S → X) (p : S) : E :=
  curveDeriv (E := E) u p (EuclideanSpace.single 1 (1 : ℝ))

/-- **The defects** of a curve, in the order in which they are removed: the points where it is not
immersed, on the boundary and inside; the double points on the boundary with one tangent; the double
points with one point inside; those with two, and the inner points where the curve is not transverse
to the threefold; the triple points on the boundary. -/
def defects (i : M → X) (u : S → X) : ℕ → Set (Set S)
  | 0 => {Q | ∃ p ∈ (𝓡∂ 2).boundary S, Q = {p} ∧ curveDeriv (E := E) u p = 0}
  | 1 => {Q | ∃ p, Q = {p} ∧ curveDeriv (E := E) u p = 0}
  | 2 => {Q | ∃ p ∈ (𝓡∂ 2).boundary S, ∃ q ∈ (𝓡∂ 2).boundary S, Q = {p, q} ∧ p ≠ q ∧ u p = u q ∧
      ¬ LinearIndependent ℝ ![edgeDeriv E u p, edgeDeriv E u q]}
  | 3 => {Q | ∃ p ∈ (𝓡∂ 2).interior S, ∃ q ∈ (𝓡∂ 2).boundary S, Q = {p, q} ∧ u p = u q}
  | 4 => {Q | ∃ p ∈ (𝓡∂ 2).interior S, ∃ q ∈ (𝓡∂ 2).interior S, Q = {p, q} ∧ u p = u q ∧
      (p = q → ∃ m, i m = u p ∧ ∃ b ≠ 0, curveDeriv (E := E) u p b ∈ range (threefoldDeriv i m))}
  | 5 => {Q | ∃ P : Fin 3 → S, Injective P ∧ range P ⊆ (𝓡∂ 2).boundary S ∧ Q = range P ∧
      ∀ j, u (P j) = u (P 0)}
  | _ => ∅

omit [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The points at which the curve `u` has a node: its double points, and the inner points on the
threefold. -/
def nodes (i : M → X) (u : S → X) : Set S :=
  {p | (∃ q, q ≠ p ∧ u q = u p) ∨ p ∈ (𝓡∂ 2).interior S ∧ u p ∈ range i}

/-- The curve `u` has one node, which comes apart when `u` moves with the velocity `η`: see
`IsHyperbolic` and `IsElliptic`. -/
def IsMovingNode (i : M → X) (u : S → X) (η : S → E) : Prop :=
  (∃ p ∈ (𝓡∂ 2).boundary S, ∃ q ∈ (𝓡∂ 2).boundary S, p ≠ q ∧ u p = u q ∧ nodes i u = {p, q} ∧
    LinearIndependent ℝ ![edgeDeriv E u p, edgeDeriv E u q, η p - η q]) ∨
  ∃ p ∈ (𝓡∂ 2).interior S, nodes i u = {p} ∧ ∀ m, i m = u p → LinearIndependent ℝ
    ![curveDeriv u p (EuclideanSpace.single 0 (1 : ℝ)), edgeDeriv E u p,
      threefoldDeriv i m (EuclideanSpace.single 0 (1 : ℝ)),
      threefoldDeriv i m (EuclideanSpace.single 1 (1 : ℝ)),
      threefoldDeriv i m (EuclideanSpace.single 2 (1 : ℝ)), η p]

end BareCurves
