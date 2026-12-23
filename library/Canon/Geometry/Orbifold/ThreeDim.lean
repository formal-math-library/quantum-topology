import Canon.Geometry.Orbifold.Geometric
import Canon.Manifold3.TwoSided
import Canon.TopManifold.Orientation
import Canon.Topology.ThreeManifold.Haken
import Canon.Topology.ThreeManifold.Incompressible
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.GroupTheory.Coxeter.Basic

open Set Metric Topology
open scoped Manifold
universe u

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

variable {X : Type u} [TopologicalSpace X]

namespace Orbifold

/-- `D` is a suborbifold `Dᵏ/Γ` of the orbifold `A` with an elliptic structure, where `Γ` is a
finite group of linear isometries of `ℝᵏ`, and `S` is its boundary `Sᵏ⁻¹/Γ`.  A neighbourhood of `D`
in `A` is given by one chart: on the ball of radius `2` in `ℝⁿ ⊇ ℝᵏ`, with `Γ` acting by linear
isometries of `ℝⁿ` that preserve `ℝᵏ`. -/
def IsEllipticBall {n : ℕ} (A : Orbifold n X) (k : ℕ) (D S : Set X) : Prop :=
  k ≤ n ∧ ∃ c : OrbifoldChart (continuousGroupoid 𝔼[n]) X, A.IsChart c ∧
    (c.source : Set 𝔼[n]) = ball 0 2 ∧
    (∀ g ∈ c.group, ∃ L : 𝔼[n] ≃ₗᵢ[ℝ] 𝔼[n], (∀ y : c.source, (g y : 𝔼[n]) = L y) ∧
      ∀ v : 𝔼[n], (∀ i : Fin n, k ≤ i.val → v i = 0) → ∀ i : Fin n, k ≤ i.val → L v i = 0) ∧
    (∀ g ∈ c.group, (∀ y : c.source, (∀ i : Fin n, k ≤ i.val → (y : 𝔼[n]) i = 0) → g y = y) →
      g = 1) ∧
    D = c.proj '' {y | ‖(y : 𝔼[n])‖ ≤ 1 ∧ ∀ i : Fin n, k ≤ i.val → (y : 𝔼[n]) i = 0} ∧
    S = c.proj '' {y | ‖(y : 𝔼[n])‖ = 1 ∧ ∀ i : Fin n, k ≤ i.val → (y : 𝔼[n]) i = 0}

/-- `S` is a two-sided two-suborbifold of the three-orbifold `A` with an elliptic structure: a
quotient `S²/Γ` of the unit sphere by a finite group of linear isometries of `ℝ³`, with a
neighbourhood in `A` that is the quotient by `Γ` of the shell between the spheres of radius `1/2`
and `2`, that is, a product of `S²/Γ` with an interval. -/
def IsEllipticShell (A : Orbifold 3 X) (S : Set X) : Prop :=
  ∃ c : OrbifoldChart (continuousGroupoid 𝔼[3]) X, A.IsChart c ∧
    (c.source : Set 𝔼[3]) = {y | 2⁻¹ < ‖y‖ ∧ ‖y‖ < 2} ∧
    (∀ g ∈ c.group, ∃ L : 𝔼[3] ≃ₗᵢ[ℝ] 𝔼[3], ∀ y : c.source, (g y : 𝔼[3]) = L y) ∧
    S = c.proj '' {y | ‖(y : 𝔼[3])‖ = 1}

/-- `S`, with the orbifold structure `B`, is a `d`-dimensional suborbifold of the orbifold `A`: near
each of its points a chart `Ũ/Γ` of `A` gives `S` as the quotient of the part of `Ũ` in
`ℝᵈ ⊆ ℝⁿ` by `Γ`, which acts effectively on that part, and this is a chart of `B`. -/
def IsInducedStructure {n : ℕ} (A : Orbifold n X) (d : ℕ) (S : Set X) (B : Orbifold d S) :
    Prop :=
  A.IsSuborbifold d S ∧ ∀ s : S, ∃ (c : OrbifoldChart (continuousGroupoid 𝔼[n]) X)
    (e : OrbifoldChart (continuousGroupoid 𝔼[d]) S), A.IsChart c ∧ B.IsChart e ∧
    s ∈ range e.proj ∧
    c.proj ⁻¹' S = {y : c.source | ∀ i : Fin n, d ≤ i.val → (y : 𝔼[n]) i = 0} ∧
    ∃ φ : e.source → c.source,
      (∀ z (i : Fin n), (φ z : 𝔼[n]) i = if h : i.val < d then (z : 𝔼[d]) ⟨i, h⟩ else 0) ∧
      (∀ z, (e.proj z : X) = c.proj (φ z)) ∧ (∀ y : c.source, c.proj y ∈ S → y ∈ range φ) ∧
      (∀ g ∈ c.group, (∀ z, g (φ z) = φ z) → g = 1) ∧
      (∀ g ∈ c.group, ∃ g' ∈ e.group, ∀ z, φ (g' z) = g (φ z)) ∧
      ∀ g' ∈ e.group, ∃ g ∈ c.group, ∀ z, φ (g' z) = g (φ z)

structure IsIncompressibleSuborbifold (A : Orbifold 3 X) (S : Set X) (B : Orbifold 2 S)
    [CWComplex (univ : Set S)] : Prop where
  isInducedStructure : A.IsInducedStructure 2 S B
  isCompact : IsCompact S
  isConnected : IsConnected S
  adapted : ∀ (m : ℕ) (i : RelCWComplex.cell (univ : Set S) m), ∀ x ∈ RelCWComplex.openCell m i,
    Nat.card (B.isotropyGroup x) = Nat.card (B.isotropyGroup (RelCWComplex.map m i 0))
  eulerChar_nonpos : B.eulerChar ≤ 0
  compress : ∀ D C : Set X, A.IsEllipticBall 2 D C → A.IsSuborbifold 1 C → C ⊆ S →
    Disjoint (D \ C) S → ∃ D', A.IsEllipticBall 2 D' C ∧ D' ⊆ S

/-- The three-orbifold `A` is *irreducible*: it has no bad two-suborbifold, and every two-sided
two-suborbifold `S²/Γ` that has an elliptic structure is the boundary of a three-suborbifold `D³/Γ'` that also has an
elliptic structure.

The source asks this of every two-suborbifold with an elliptic structure, and says that for a
three-manifold the definition then agrees with irreducible and `P²`-irreducible in the usual
terminology.  With that terminology in mind only two-sided two-suborbifolds are tested here: a
one-sided one, such as the projective plane in projective three-space, bounds nothing, although
projective three-space is irreducible.  The source speaks of closed three-orbifolds; here `A` need
not be compact.
See more: thurston-gt3m-notes p.342; entries p.9385
Convention: only two-sided elliptic two-suborbifolds have to bound; read literally with one-sided ones too, the definition would not match the usual terminology for manifolds, such as projective three-space. -/
structure IsIrreducible (A : Orbifold 3 X) : Prop where
  isGood : ∀ (S : Set X) (B : Orbifold 2 S), A.IsInducedStructure 2 S B → B.IsGood
  bounds : ∀ S, A.IsEllipticShell S → ∃ D, A.IsEllipticBall 3 D S

/-- The three-orbifold `A` is *Haken*: it is compact, its underlying space is orientable, it is
irreducible, and it contains an incompressible two-suborbifold that is two-sided.

Thurston defines incompressible suborbifolds when the underlying space is oriented, and does not say
that the suborbifold is two-sided.  Without that condition the lens space `L(4, 1)` would be Haken,
by its one-sided Klein bottle, while a Haken manifold is understood to contain a two-sided
incompressible surface (`IsHakenManifold`).  Two-sided means that the suborbifold has a product
neighbourhood in the underlying space; this fails where an element of a local group exchanges the
two sides.
See more: Thurston, The geometry and topology of three-manifolds, §13.5, unnumbered, p. 324. -/
structure IsHaken (A : Orbifold 3 X) : Prop where
  compactSpace : CompactSpace X
  isOrientable : Nonempty (TopManifold.Orientation 3 X)
  isIrreducible : A.IsIrreducible
  exists_incompressible : ∃ (S : Set X) (B : Orbifold 2 S) (_ : CWComplex (univ : Set S)),
    A.IsIncompressibleSuborbifold S B ∧ Manifold3.IsTwoSided S

structure SimplexType {n : ℕ} (A : Orbifold n X) where
  homeo : X ≃ₜ stdSimplex ℝ (Fin (n + 1))
  coxeterMatrix : CoxeterMatrix (Fin (n + 1))
  isotropyGroup_equiv : ∀ x : X, Nonempty (A.isotropyGroup x ≃*
    Subgroup.closure (coxeterMatrix.simple '' {i | (homeo x : Fin (n + 1) → ℝ) i = 0}))
  eq_zero_of_lt_two : n < 2 → ∀ i j, i ≠ j → coxeterMatrix i j = 0

def SimplexType.coxeterDiagram {n : ℕ} {A : Orbifold n X} (T : A.SimplexType)
    (i j : Fin (n + 1)) : ℕ∞ :=
  if i = j then 0 else if T.coxeterMatrix i j = 0 then ⊤ else ((T.coxeterMatrix i j - 2 : ℕ) : ℕ∞)

end Orbifold

def IsIncompressibleBoundary (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] : Prop :=
  ∀ x : (𝓡∂ 3).boundary M, Function.Injective
    (FundamentalGroup.map ⟨((↑) : (𝓡∂ 3).boundary M → M), continuous_subtype_val⟩ x)
