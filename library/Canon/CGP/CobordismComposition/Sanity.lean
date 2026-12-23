/-
Tests for the composition of decorated cobordisms.
-/
import Canon.CGP.CobordismComposition
import Canon.CGP.CobordismGluing.Sanity
import Canon.CGP.Sphere

/-!
# Tests for `CGP.DecoratedCobordism.IsComposition`

* Examples: the identity cylinder of a decorated sphere with two marked points, of weight `0`,
  composed with itself; the cylinders over the sphere and over the torus; a ball with a strand
  after an empty cobordism.
* Values: the weights of the cylinders over the sphere add; over the torus the weight is
  corrected by the Maslov index of three lines, which is `-1` for the lines of the two winding
  classes and of their sum.
* Non-examples: the cylinders with any other weight.
* Properties: the manifold is glued from the two pieces and the graph is the union of the two
  graphs; the classes of the pieces are read off the class of the composition; the weights add
  along a sphere and when the Lagrangian subspaces match.
-/

namespace CGP.CobordismCompositionSanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 Set
open DecoratedCobordism DecoratedCobordism.Sanity CobordismGluing.Sanity

variable {r : ℕ} [NeZero r]

/-! ### The link with the gluing relation -/

section Properties

variable {S S' S'' : DecoratedSurface r} {M₁ : DecoratedCobordism S S'}
  {M₂ : DecoratedCobordism S' S''} {X : DecoratedCobordism S S''}

/-- Link. A composition is a gluing of the two decorated cobordisms along the middle surface. -/
theorem isComposition_iff_isGluing : M₁.IsComposition M₂ X ↔ M₁.IsGluing M₂ X :=
  Iff.rfl

/-- Property (1), (2). The manifold of a composition is glued from the manifolds of the two
pieces, and the points of its graph are those of the graphs of the two pieces. -/
theorem exists_isGluing_toBordism_of_isComposition (h : M₁.IsComposition M₂ X) :
    ∃ (j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier),
      BordismB.IsGluing M₁.toBordismB M₂.toBordismB X.toBordismB j₁ j₂ ∧
        X.graph.support = j₁ '' M₁.graph.support ∪ j₂ '' M₂.graph.support :=
  exists_isGluing_toBordism h

/-- Property (4). The classes of both pieces are read off the class of a composition: the class
of the composition takes on the image of a closed curve of either piece the value of the class
of that piece. -/
theorem loopValue_of_isComposition (h : M₁.IsComposition M₂ X) :
    ∃ (j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier),
      BordismB.IsGluing M₁.toBordismB M₂.toBordismB X.toBordismB j₁ j₂ ∧
      (∀ p v, IsLoopValue M₁ p v → IsLoopValue X (j₁ ∘ p) v) ∧
      ∀ p v, IsLoopValue M₂ p v → IsLoopValue X (j₂ ∘ p) v :=
  loopValue_of_isGluing h

/-- Property (4). Along a path through the middle surface the values of the two classes add: a
path of `M₁` from a base point of `S` to the base point over `y` in `S'`, followed by a path of
`M₂` from there to a base point of `S''`, is a path of the composition on which its class takes
the sum of the two values. -/
theorem pathValue_add_of_isComposition (h : M₁.IsComposition M₂ X) :
    ∃ (j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier),
      BordismB.IsGluing M₁.toBordismB M₂.toBordismB X.toBordismB j₁ j₂ ∧
      ∀ (p₁ : unitInterval → M₁.toBordismB.carrier) (p₂ : unitInterval → M₂.toBordismB.carrier)
        (v₁ v₂ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (y : S'.surface.carrier),
        IsPathValue M₁ p₁ v₁ → IsPathValue M₂ p₂ v₂ →
        p₁ 0 ∈ M₁.toBordismB.inEnd '' range S.base → p₁ 1 = M₁.toBordismB.outEnd y →
        p₂ 0 = M₂.toBordismB.inEnd y → p₂ 1 ∈ M₂.toBordismB.outEnd '' range S''.base →
        IsPathValue X (concat (j₁ ∘ p₁) (j₂ ∘ p₂)) (v₁ + v₂) :=
  pathValue_add_of_isGluing h

/-- Property (5). Along a surface without first cohomology, as a sphere, the Maslov index
vanishes and the weights add. -/
theorem weight_of_isComposition_of_subsingleton (h : M₁.IsComposition M₂ X)
    [Subsingleton (singularCohomologyB ℝ S'.surface.carrier ℝ 1)] :
    X.weight = M₁.weight + M₂.weight :=
  weight_eq_add_of_subsingleton h

/-- Property (5). The weights add when `M₁` carries the Lagrangian subspace of `S` to that of
`S'`, or `M₂` carries the Lagrangian subspace of `S''` back to that of `S'`. -/
theorem weight_of_isComposition_of_lagrangian_eq (h : M₁.IsComposition M₂ X)
    (hL : M₁.toBordismB.pushLagrangian S.lagrangian = S'.lagrangian ∨
      M₂.toBordismB.pullLagrangian S''.lagrangian = S'.lagrangian) :
    X.weight = M₁.weight + M₂.weight :=
  weight_eq_add_of_lagrangian_eq h hL

end Properties

/-! ### Examples and values -/

/-- Example of the source. For the decorated sphere `Ŝ_0`, with its two marked points coloured
by `V_0`, the identity cylinder of weight `0` composed with itself is itself:
`Id ∘ Id = Id`, with `n = 0 + 0 - μ = 0`. -/
theorem exists_isComposition_identity_sphere (r : ℕ) [NeZero r] :
    ∃ M : DecoratedCobordism (sphere r 0) (sphere r 0),
      M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (sphere r 0).surface.carrier ∞) ∧
        M.weight = 0 ∧ M.IsComposition M M := by
  obtain ⟨M, hM, hG⟩ := exists_isGluing_identity (sphere r 0)
  obtain ⟨ψ, h1, h2, h3, hw⟩ := hM
  exact ⟨M, ⟨ψ, h1, h2, h3, hw⟩, hw, hG⟩

/-- Example. Every decorated surface has an identity cylinder which is a composition of itself
with itself: the vertical ribbons of the two copies are joined at the marked points. -/
theorem exists_isComposition_identity (S : DecoratedSurface r) :
    ∃ M : DecoratedCobordism S S,
      M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) ∧ M.IsComposition M M :=
  exists_isGluing_identity S

/-- Value. The cylinder of weight `n` over the sphere without marked points is a composition of
the cylinders of weights `n₁` and `n₂` exactly when `n = n₁ + n₂`. -/
theorem isComposition_sphereCylinder_iff (n₁ n₂ n : ℤ) :
    (sphereCylinder r n₁).IsComposition (sphereCylinder r n₂) (sphereCylinder r n) ↔
      n = n₁ + n₂ :=
  isGluing_sphereCylinder_iff n₁ n₂ n

section Torus

open Manifold Manifold.FlatTorus

variable {u₁ u₂ u₃ : singularCohomologyB ℝ (FlatTorus 2) ℝ 1}

/-- Value, the Maslov index. The cylinder over the torus from the line of `u₁` to the line of
`u₃`, of weight `n`, is a composition of the cylinders from the line of `u₁` to the line of
`u₂`, of weight `n₁`, and from the line of `u₂` to the line of `u₃`, of weight `n₂`, exactly
when `n = n₁ + n₂ - μ(ℝ u₁, ℝ u₂, ℝ u₃)`. -/
theorem isComposition_lineCylinder_iff (h₁ : u₁ ≠ 0) (h₂ : u₂ ≠ 0) (h₃ : u₃ ≠ 0)
    (n₁ n₂ n : ℤ) :
    (lineCylinder r h₁ h₂ n₁).IsComposition (lineCylinder r h₂ h₃ n₂) (lineCylinder r h₁ h₃ n) ↔
      n = n₁ + n₂ - (periodForm ℝ).maslovIndexB (Submodule.span ℝ {u₁})
        (Submodule.span ℝ {u₂}) (Submodule.span ℝ {u₃}) :=
  isGluing_lineCylinder_iff h₁ h₂ h₃ n₁ n₂ n

/-- Value, a composition with a non-zero Maslov index. For the lines `L₁`, `L₂`, `L₃` of the
first winding class of the torus, of the second and of their sum, the cylinder from `L₁` to
`L₃` of weight `n` is a composition of the cylinders from `L₁` to `L₂` of weight `n₁` and from
`L₂` to `L₃` of weight `n₂` exactly when `n = n₁ + n₂ + 1`: the weights do not simply add. -/
theorem isComposition_lineCylinder_winding_iff (n₁ n₂ n : ℤ) :
    (lineCylinder r (windingClassOne_ne_zero ℝ) (windingClassTwo_ne_zero ℝ) n₁).IsComposition
        (lineCylinder r (windingClassTwo_ne_zero ℝ) windingClassSum_ne_zero n₂)
        (lineCylinder r (windingClassOne_ne_zero ℝ) windingClassSum_ne_zero n) ↔
      n = n₁ + n₂ + 1 :=
  isGluing_lineCylinder_winding_iff n₁ n₂ n

/-- Non-example. The cylinder over the torus from a line to itself of weight `1` is not a
composition of the cylinders of weight `0` from that line to another line and back. -/
theorem not_isComposition_lineCylinder_self (h₁ : u₁ ≠ 0) (h₂ : u₂ ≠ 0) :
    ¬ (lineCylinder r h₁ h₂ 0).IsComposition (lineCylinder r h₂ h₁ 0)
      (lineCylinder r h₁ h₁ 1) := by
  rw [isComposition_iff_isGluing, isGluing_lineCylinder_self_iff]
  norm_num

end Torus

/-- Value, with any graph and any class. For a decorated surface `E` without points and a
decorated cobordism `M` from `E` to `S`: the cobordism `M` with the weight `k` is a composition
of the decorated cobordism without points of weight `n` and `M` exactly when
`k = n + M.weight`. -/
theorem isComposition_ofIsEmpty_left_iff {S : DecoratedSurface r} (E : DecoratedSurface r)
    [IsEmpty E.surface.carrier] (M : DecoratedCobordism E S) (n k : ℤ) :
    (ofIsEmpty E E n).IsComposition M { M with weight := k } ↔ k = n + M.weight :=
  isGluing_ofIsEmpty_left_iff E M n k

/-- Example with a strand. There is a family `M m` of decorated cobordisms from the empty
surface to the sphere `Ŝ_0`, of weight `m` and with a strand, such that `M k` is a composition
of the empty decorated cobordism of weight `n` and `M m` exactly when `k = n + m`. -/
theorem exists_isComposition_strand :
    ∃ M : ℤ → DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0),
      (∀ m, (M m).weight = m ∧ (M m).graph.figure.1.Nonempty) ∧
      ∀ n m k, (DecoratedCobordism.empty n).IsComposition (M m) (M k) ↔ k = n + m :=
  exists_isGluing_strand

end CGP.CobordismCompositionSanity
