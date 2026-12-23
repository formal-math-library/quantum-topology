/-
Nodal discs with sphere and disc bubbles, and Gromov convergence to them.
-/
import Canon.Geometry.Manifold.SmoothConvergence
import Canon.Geometry.Manifold.Symplectic.HolomorphicDisc
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Stable discs and Gromov convergence

A nodal disc is a finite tree of discs and spheres.  The discs form a subtree, two neighbouring
discs are joined at boundary points and a disc and a neighbouring sphere at an interior point of
the disc.  The reparametrisations in Gromov convergence are Möbius transformations, elements of
`GL₂(ℂ)` acting on `ℂ ∪ {∞}`, those of disc components preserving the closed disc.

## Main definitions

* `JHolomorphic.NodalDisc M`: nodal discs in `M`.
* `JHolomorphic.NodalDisc.IsHolomorphic`, `IsStable`, `IsCollapsed`: holomorphic, stable and
  collapsed nodal discs.
* `JHolomorphic.NodalDisc.energy`, `homologyClass`: the sums over the components.
* `JHolomorphic.IsGromovLimit σ u T`: the discs `u n` converge to `T` in Gromov's sense.
-/

open Set Metric Filter AlgebraicTopology Matrix
open Canon.Models.RiemannSphereOnePoint (sphereInv)
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace JHolomorphic

/-- A **nodal disc** in `M`: finitely many maps of the closed disc and of the sphere, the
components, and a tree with these as vertices.  For neighbours `α, β` there is a node
`z_αβ = node α β` on `α`, different for different neighbours, and the two maps agree at
`z_αβ` and `z_βα`.  The discs form a connected, nonempty part of the tree; a node towards a
neighbouring disc lies on the boundary of a disc, one towards a neighbouring sphere in its
interior.  So spheres bubble off at interior points and discs at boundary points.

The usual stable discs are the nodal discs that are holomorphic and stable as well: this
structure has the tree and the nodes, `NodalDisc.IsHolomorphic J L` says that the components are
`J`-holomorphic and the discs have their boundaries on `L`, and `NodalDisc.IsStable` is stability.

Original citation: Frauenfelder, Gromov convergence of pseudoholomorphic disks; McDuff, Salamon, J-holomorphic Curves and Symplectic Topology.
See more: Frauenfelder, Zehmisch, Gromov compactness for holomorphic discs with totally real boundary
conditions, arXiv:1403.6139, §1.3; Wendl, Lectures on Holomorphic Curves in Symplectic and Contact
Geometry, arXiv:1011.1690 (after Frauenfelder, 2008)
Convention: no marked points; only the values of disc maps on the closed disc and of `node` on neighbours matter; the components may be any maps, as the usual conditions that they are `J`-holomorphic with boundary on `L` and that the tree is stable are the separate predicates `IsHolomorphic` and `IsStable`. -/
structure NodalDisc (M : Type*) where
  /-- The number of discs. -/
  numDiscs : ℕ
  /-- The number of spheres. -/
  numSpheres : ℕ
  /-- The disc components. -/
  disc : Fin numDiscs → ℂ → M
  /-- The sphere components. -/
  sphere : Fin numSpheres → OnePoint ℂ → M
  /-- Which components meet. -/
  tree : SimpleGraph (Fin numDiscs ⊕ Fin numSpheres)
  /-- The components form a tree. -/
  isTree : tree.IsTree
  /-- The discs form a subtree. -/
  connected_discs : (tree.induce (range Sum.inl)).Connected
  /-- The point of the first component where it meets the second. -/
  node : Fin numDiscs ⊕ Fin numSpheres → Fin numDiscs ⊕ Fin numSpheres → OnePoint ℂ
  /-- Nodes between discs lie on the boundary. -/
  node_disc_disc : ∀ i j, tree.Adj (Sum.inl i) (Sum.inl j) →
    ∃ z : ℂ, ‖z‖ = 1 ∧ node (Sum.inl i) (Sum.inl j) = z
  /-- Nodes of a disc towards a sphere lie in the interior. -/
  node_disc_sphere : ∀ i j, tree.Adj (Sum.inl i) (Sum.inr j) →
    ∃ z : ℂ, ‖z‖ < 1 ∧ node (Sum.inl i) (Sum.inr j) = z
  /-- Different neighbours are met at different points. -/
  node_injOn : ∀ α, InjOn (node α) (tree.neighborSet α)
  /-- Neighbours agree at their node. -/
  node_value : ∀ α β, tree.Adj α β →
    Sum.elim (fun i x => disc i (x.elim 0 id)) sphere α (node α β) =
      Sum.elim (fun i x => disc i (x.elim 0 id)) sphere β (node β α)

/-- The closed unit disc in the Riemann sphere. -/
def closedDisc : Set (OnePoint ℂ) := OnePoint.some '' closedBall 0 1

/-- The Möbius transformation `g` is an **automorphism of the closed disc**: it maps the closed
unit disc of the Riemann sphere onto itself.

See more: standard textbooks -/
def IsDiscAutomorphism (g : GL (Fin 2) ℂ) : Prop := (fun x => g • x) '' closedDisc = closedDisc

/-- The map `u` of the closed disc composed with the Möbius transformation `g`, to be used at
the points `x` with `g x` in the disc. -/
def reparametrise {M : Type*} (u : ℂ → M) (g : GL (Fin 2) ℂ) (x : OnePoint ℂ) : M :=
  u ((g • x).elim 0 id)

/-- The ball of radius `ε` about a point of the sphere, in the coordinate `z` about a point of
the plane and in the coordinate `1 / z` about `∞`. -/
def nodeBall (x : OnePoint ℂ) (ε : ℝ) : Set (OnePoint ℂ) :=
  x.elim (insert OnePoint.infty (OnePoint.some '' {z : ℂ | ε⁻¹ < ‖z‖})) fun z => OnePoint.some '' ball z ε

namespace NodalDisc

variable {M : Type u} (T : NodalDisc M)

/-- The component `α` is a constant map, a **ghost**: a disc component constant on the closed
disc, or a constant sphere component.

See more: standard textbooks -/
def IsConstant : Fin T.numDiscs ⊕ Fin T.numSpheres → Prop
  | Sum.inl i => ∃ p : M, ∀ z ∈ closedBall (0 : ℂ) 1, T.disc i z = p
  | Sum.inr j => ∃ p : M, ∀ x, T.sphere j x = p

/-- The set of the nodes on the component `α`. -/
def nodes (α : Fin T.numDiscs ⊕ Fin T.numSpheres) : Set (OnePoint ℂ) :=
  T.node α '' T.tree.neighborSet α

/-- The sphere `j` is stable: it is not constant or has at least three nodes. -/
def IsStableSphere (j : Fin T.numSpheres) : Prop :=
  ¬ T.IsConstant (Sum.inr j) ∨ 3 ≤ (T.tree.neighborSet (Sum.inr j)).ncard

/-- The nodal disc is **stable**: a constant sphere has at least three nodes, and for a constant
disc the number of boundary nodes plus twice the number of interior nodes is at least three.

Original citation: Frauenfelder, Gromov convergence of pseudoholomorphic disks.
See more: Frauenfelder, Zehmisch, Gromov compactness for holomorphic discs with totally real boundary
conditions, arXiv:1403.6139, §1.3 (after Frauenfelder, 2008); Andersen, Ueno, Geometric construction
of modular functors from conformal field theory, arXiv:math/0306235, Definition 14.1
Convention: no marked points; the components that need three special points are the constant ones (ghosts). For components that are holomorphic for a tame almost complex structure these are the ones of zero symplectic area. -/
def IsStable : Prop :=
  (∀ j, T.IsStableSphere j) ∧
    ∀ i, ¬ T.IsConstant (Sum.inl i) ∨
      3 ≤ {i' | T.tree.Adj (Sum.inl i) (Sum.inl i')}.ncard +
        2 * {j | T.tree.Adj (Sum.inl i) (Sum.inr j)}.ncard

/-- The nodal disc is **collapsed at `p`**: it has a single disc, which is constant at `p`, and
its spheres, which then hang on that disc, are stable as spheres.  The disc may be unstable, and it
may be the only component; where it meets two or more spheres it is stable as well.

See more: standard textbooks
Convention: this is the second kind of limit of discs in Gromov compactness; stability of every sphere is part of it. -/
def IsCollapsed (p : M) : Prop :=
  T.numDiscs = 1 ∧ (∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, T.disc i z = p) ∧ ∀ j, T.IsStableSphere j

variable [TopologicalSpace M]

/-- The **homology class** of a nodal disc with boundary in `L`: the sum in `H_2(M, L; ℤ)` of the
classes of its discs and the images of the classes of its spheres under
`H_2(M; ℤ) → H_2(M, L; ℤ)`.

Original citation: Frauenfelder, Gromov convergence of pseudoholomorphic disks.
See more: Liu, Moduli of J-holomorphic curves with Lagrangian boundary conditions, arXiv:math/0210257,
§5.1-5.2 (after Frauenfelder, 2008) -/
def homologyClass (L : Set M) : relativeHomology ℤ (univ : Set M) L (subset_univ L) 2 :=
  (∑ i, discClass L (T.disc i)) +
    ∑ j, (relativeHomology.map ℤ (ContinuousMap.id M) (subset_univ ∅) (subset_univ L)
      (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom (sphereClass (T.sphere j))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

/-- A **`J`-holomorphic nodal disc** with boundary on `L`: every disc component is a
`J`-holomorphic disc with boundary on `L` and every sphere component a `J`-holomorphic sphere.

Original citation: Frauenfelder, Gromov convergence of pseudoholomorphic disks.
See more: Frauenfelder, Zehmisch, Gromov compactness for holomorphic discs with totally real boundary
conditions, arXiv:1403.6139, §1.3 (after Frauenfelder, 2008); Andersen, Ueno, Geometric construction
of modular functors from conformal field theory, arXiv:math/0306235, Definition 14.1 -/
def IsHolomorphic (J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (L : Set M) : Prop :=
  (∀ i, IsDisc J L (T.disc i)) ∧ ∀ j, IsSphere J (T.sphere j)

/-- The energy of the component `α`. -/
def componentEnergy (σ : SymplecticForm I M) : Fin T.numDiscs ⊕ Fin T.numSpheres → ℝ
  | Sum.inl i => σ.area (T.disc i) (closedBall 0 1)
  | Sum.inr j => σ.area (fun z : ℂ => T.sphere j z) univ

/-- The **energy** of a nodal disc: the sum of the symplectic areas of all its components.

Original citation: Frauenfelder, Gromov convergence of pseudoholomorphic disks.
See more: Liu, Moduli of J-holomorphic curves with Lagrangian boundary conditions, arXiv:math/0210257,
§5.1-5.2 (after Frauenfelder, 2008) -/
def energy (σ : SymplecticForm I M) : ℝ := ∑ α, T.componentEnergy σ α

open Classical in
/-- The energy `m_αβ` of the branch at `β` seen from its neighbour `α`: the sum over the
components that stay connected to `β` when the edge between `α` and `β` is removed. -/
def branchEnergy (σ : SymplecticForm I M) (α β : Fin T.numDiscs ⊕ Fin T.numSpheres) : ℝ :=
  ∑ γ with (T.tree.deleteEdges {s(α, β)}).Reachable β γ, T.componentEnergy σ γ

end NodalDisc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The discs `u n` **converge in Gromov's sense** to the nodal disc `T`: there are Möbius
transformations `φ α n`, automorphisms of the disc for disc components `α`, such that

* (map) `u n ∘ φ α n` converges to the component `α` in `C^∞` on compact parts of its domain
  less its nodes, a compact part of a sphere less its nodes being eventually carried into the
  disc;
* (rescaling) for neighbours `α, β` the transformations `(φ α n)⁻¹ φ β n` converge to the
  constant `z_αβ` uniformly on compact parts of the sphere less `z_βα`;
* (energy) for neighbours `α, β` the energy `m_αβ` of the branch at `β` is the limit for `ε → 0`
  of the limit for `n → ∞` of the energy of `u n ∘ φ α n` on the `ε`-ball about `z_αβ`.

Original citation: Frauenfelder, Gromov convergence of pseudoholomorphic disks; McDuff, Salamon, J-holomorphic Curves and Symplectic Topology.
See more: Frauenfelder, Zehmisch, Gromov compactness for holomorphic discs with totally real boundary
conditions, arXiv:1403.6139, §1.5
Convention: no marked points; uniform convergence to a constant on compact parts is given as continuous convergence; the energy on a ball is the symplectic area of `u n` over its image under `φ α n` within the disc, equal to that of the composite by change of variables. -/
def IsGromovLimit (σ : SymplecticForm I M) (u : ℕ → ℂ → M) (T : NodalDisc M) : Prop :=
  ∃ φ : Fin T.numDiscs ⊕ Fin T.numSpheres → ℕ → GL (Fin 2) ℂ,
    (∀ i n, IsDiscAutomorphism (φ (Sum.inl i) n)) ∧
    (∀ i, Manifold.TendstoSmoothlyOn I
      (fun n (z : ℂ) => reparametrise (u n) (φ (Sum.inl i) n) (z : OnePoint ℂ)) (T.disc i) atTop
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ (z : OnePoint ℂ) ∉ T.nodes (Sum.inl i)}) ∧
    (∀ j, ∀ x ∉ T.nodes (Sum.inr j), ∀ᶠ q : ℕ × OnePoint ℂ in atTop ×ˢ 𝓝 x,
      φ (Sum.inr j) q.1 • q.2 ∈ closedDisc) ∧
    (∀ j, Manifold.TendstoSmoothlyOn I
      (fun n (z : ℂ) => reparametrise (u n) (φ (Sum.inr j) n) (z : OnePoint ℂ))
      (fun z : ℂ => T.sphere j z) atTop {z : ℂ | (z : OnePoint ℂ) ∉ T.nodes (Sum.inr j)}) ∧
    (∀ j, Manifold.TendstoSmoothlyOn I
      (fun n (z : ℂ) => reparametrise (u n) (φ (Sum.inr j) n) (sphereInv (z : OnePoint ℂ)))
      (fun z : ℂ => T.sphere j (sphereInv (z : OnePoint ℂ))) atTop
      {z : ℂ | sphereInv (z : OnePoint ℂ) ∉ T.nodes (Sum.inr j)}) ∧
    (∀ α β, T.tree.Adj α β → ∀ x, x ≠ T.node β α →
      Tendsto (fun q : ℕ × OnePoint ℂ => ((φ α q.1)⁻¹ * φ β q.1) • q.2) (atTop ×ˢ 𝓝 x)
        (𝓝 (T.node α β))) ∧
    ∀ α β, T.tree.Adj α β → ∃ ε₀ > (0 : ℝ), ∃ m : ℝ → ℝ,
      (∀ ε ∈ Ioo 0 ε₀, Tendsto
        (fun n => σ.area (u n) {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧
          (φ α n)⁻¹ • (z : OnePoint ℂ) ∈ nodeBall (T.node α β) ε}) atTop (𝓝 (m ε))) ∧
        Tendsto m (𝓝[>] 0) (𝓝 (T.branchEnergy σ α β))

end JHolomorphic
