/-
Manifolds with polarised boundary and the residual fields of abelian BF theory on them.
-/
import Canon.FieldTheory.BVBFV.OddSymplectic
import Canon.Manifold.RelativeDeRham
import Canon.Manifold.Integral
import Canon.Manifold.OrientedBoundary
import Canon.Manifold.Dolbeault
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Polarised manifolds and residual fields of abelian BF theory

In abelian BF theory on a compact oriented manifold `M` of dimension `d = n + 1` with fields
`A ∈ Ω(M)[1]`, `B ∈ Ω(M)[d - 2]` the boundary is divided into two unions of components, `∂₁M`
where the boundary value of `A` is the variable and `∂₂M` where that of `B` is.  The residual
fields are `V_M = H(M, ∂₁M)[1] ⊕ H(M, ∂₂M)[d - 2]`: a class of degree `p` in the first summand
has a coordinate of degree `1 - p`, one of degree `q` in the second a coordinate of degree
`d - 2 - q`.

## Main definitions

* `BVBFV.PolarisedManifold n`: a compact oriented manifold of dimension `n + 1` with polarised
  boundary.
* `BVBFV.ResidualFields P g`: the residual fields of degree `g`, with the summands
  `BVBFV.residualA` and `BVBFV.residualB`.
* `BVBFV.IsResidualPairing P b`: the form `b` is the BV pairing of the residual fields.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- A **polarised manifold** of dimension `n + 1`: a compact oriented smooth manifold with
boundary `M`, a manifold `N` of dimension `n` identified by `incl` with its boundary, with the
boundary orientation, and a part of `N`, open and closed, on which the `A`-representation is
used; on the rest the `B`-representation is used.

See more: cmr-perturbative-quantum-gauge p.34
Convention: the boundary is a manifold of its own mapped onto Mathlib's boundary; it is oriented outward normal first; a union of components is an open and closed part; parts and boundary may be empty. -/
structure PolarisedManifold (n : ℕ) where
  /-- The manifold. -/
  M : Type
  [topM : TopologicalSpace M]
  [chartedM : ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [smoothM : IsManifold (𝓡∂ (n + 1)) ∞ M]
  [t2M : T2Space M]
  [compactM : CompactSpace M]
  /-- The orientation. -/
  orientation : Manifold.Orientation (𝓡∂ (n + 1)) M
  /-- The boundary. -/
  N : Type
  [topN : TopologicalSpace N]
  [chartedN : ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [smoothN : IsManifold (𝓡 n) ∞ N]
  [t2N : T2Space N]
  [compactN : CompactSpace N]
  /-- The orientation of the boundary. -/
  boundaryOrientation : Manifold.Orientation (𝓡 n) N
  /-- The inclusion of the boundary. -/
  incl : N → M
  /-- The inclusion is smooth. -/
  smooth_incl : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ incl
  /-- `N` is the oriented boundary of `M`. -/
  isBoundary : boundaryOrientation.IsBoundary incl orientation
  /-- The part in the `A`-representation, the boundary part `∂₁M`. -/
  aPart : Set N
  /-- It is a union of components. -/
  isClopen_aPart : IsClopen aPart

variable {n : ℕ} (P : PolarisedManifold n)

instance : TopologicalSpace P.M := P.topM
instance : ChartedSpace (EuclideanHalfSpace (n + 1)) P.M := P.chartedM
instance : IsManifold (𝓡∂ (n + 1)) ∞ P.M := P.smoothM
instance : T2Space P.M := P.t2M
instance : CompactSpace P.M := P.compactM
instance : TopologicalSpace P.N := P.topN
instance : ChartedSpace (EuclideanSpace ℝ (Fin n)) P.N := P.chartedN
instance : IsManifold (𝓡 n) ∞ P.N := P.smoothN
instance : T2Space P.N := P.t2N
instance : CompactSpace P.N := P.compactN

/-- The part `∂₂M` in the `B`-representation. -/
def PolarisedManifold.bPart : Set P.N :=
  P.aPartᶜ

/-- The cohomology of the manifold relative to an open part `s` of its boundary. -/
abbrev PolarisedManifold.dirichletCohomology (s : TopologicalSpace.Opens P.N) (q : ℕ) : Type :=
  Manifold.relativeDeRhamCohomology (𝓡∂ (n + 1)) P.M (𝓡 n) P.smooth_incl.toContMDiffMap s q

/-- The cohomology `H^q(M, ∂₁M)`, where the residual `a` lives. -/
abbrev PolarisedManifold.cohomologyA (q : ℕ) : Type :=
  P.dirichletCohomology ⟨P.aPart, P.isClopen_aPart.isOpen⟩ q

/-- The cohomology `H^q(M, ∂₂M)`, where the residual `b` lives. -/
abbrev PolarisedManifold.cohomologyB (q : ℕ) : Type :=
  P.dirichletCohomology ⟨P.bPart, P.isClopen_aPart.compl.isOpen⟩ q

/-- The closed smooth forms of degree `q` with vanishing pull-back to `∂₁M`. -/
abbrev PolarisedManifold.closedA (q : ℕ) :=
  LinearMap.ker (Manifold.relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q)

/-- The closed smooth forms of degree `q` with vanishing pull-back to `∂₂M`. -/
abbrev PolarisedManifold.closedB (q : ℕ) :=
  LinearMap.ker (Manifold.relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q)

/-- The class relative to the open part `s` of the boundary of a closed form whose pull-back
vanishes there. -/
abbrev PolarisedManifold.dirichletClass (s : TopologicalSpace.Opens P.N) (q : ℕ) :
    LinearMap.ker (Manifold.relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q) →ₗ[ℝ]
      P.dirichletCohomology s q :=
  Manifold.relativeClass (𝓡∂ (n + 1)) P.M (𝓡 n) P.smooth_incl.toContMDiffMap s q

/-- The class in `H^q(M, ∂₁M)` of a closed form. -/
abbrev PolarisedManifold.classA (q : ℕ) : P.closedA q →ₗ[ℝ] P.cohomologyA q :=
  P.dirichletClass ⟨P.aPart, P.isClopen_aPart.isOpen⟩ q

/-- The class in `H^q(M, ∂₂M)` of a closed form. -/
abbrev PolarisedManifold.classB (q : ℕ) : P.closedB q →ₗ[ℝ] P.cohomologyB q :=
  P.dirichletClass ⟨P.bPart, P.isClopen_aPart.compl.isOpen⟩ q

/-- The **residual fields** of abelian `BF` theory with `A` of degree one, in the degree `g` of their
coordinates: the classes of `H^p(M, ∂₁M)` with `p = 1 - g` and those of `H^q(M, ∂₂M)` with
`q = d - 2 - g`, where `d = n + 1`.

See more: cmr-perturbative-quantum-gauge p.35
Convention: the case `k = 1` of the source, abelian `BF` theory in the narrow sense (p. 33), so `H(M, ∂₁M)` shifted by `1` and `H(M, ∂₂M)` shifted by `d - 2`, by the degree of the coordinate; each of the two families has at most one member. -/
def ResidualFields (g : ℤ) : Type :=
  ((k : {k : ℕ // (k : ℤ) = 1 - g}) → P.cohomologyA k.1) ×
    ((k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - g}) → P.cohomologyB k.1)
deriving AddCommGroup, Module ℝ

/-- A class `x` of `H^p(M, ∂₁M)` as residual field of degree `1 - p`. -/
def residualA (p : ℕ) : P.cohomologyA p →ₗ[ℝ] ResidualFields P (1 - p) :=
  (LinearMap.inl ℝ ((k : {k : ℕ // (k : ℤ) = 1 - (1 - (p : ℤ))}) → P.cohomologyA k.1)
    ((k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - (1 - (p : ℤ))}) → P.cohomologyB k.1)) ∘ₗ
    LinearMap.single ℝ (fun k : {k : ℕ // (k : ℤ) = 1 - (1 - (p : ℤ))} => P.cohomologyA k.1)
      ⟨p, by ring⟩

/-- A class `x` of `H^q(M, ∂₂M)` as residual field of degree `d - 2 - q`. -/
def residualB (q : ℕ) : P.cohomologyB q →ₗ[ℝ] ResidualFields P ((n : ℤ) - 1 - q) :=
  (LinearMap.inr ℝ ((k : {k : ℕ // (k : ℤ) = 1 - ((n : ℤ) - 1 - q)}) → P.cohomologyA k.1)
    ((k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - ((n : ℤ) - 1 - q)}) → P.cohomologyB k.1)) ∘ₗ
    LinearMap.single ℝ
      (fun k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - ((n : ℤ) - 1 - q)} => P.cohomologyB k.1)
      ⟨q, by ring⟩

/-- The integral `∫_M η ∧ ζ` of the product of two forms on the manifold. -/
def PolarisedManifold.wedgeIntegral {p q : ℕ}
    (η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ)
    (ζ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) : ℝ :=
  Manifold.integral (𝓡∂ (n + 1)) P.orientation (Manifold.wedgeForms η ζ)

/-- The bilinear form `b` is the **BV pairing** of the residual fields of abelian `BF` theory with `A`
of degree one: it is zero between two classes of `H(M, ∂₁M)` and between two of `H(M, ∂₂M)`, and on
closed forms `β` of degree `q` and `α` of degree `p` it is
`(-1) ^ (1 + (d - 1) (1 + p)) ∫_M β ∧ α`, in both orders.

See more: cmr-perturbative-quantum-gauge p.35
Convention: the case `k = 1` of the source, as for the residual fields; the coefficient of its symplectic form, `(-1) ^ (k + (d - k) deg z)`, with `deg z = 1 - p`, on dual bases `∫ χⁱ χⱼ = δ`; symmetrical, as two degrees with sum `-1` have even product; the integral vanishes unless `p + q = d`. -/
def IsResidualPairing
    (b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ) : Prop :=
  (∀ g h v w, b g h v w = b h g w v) ∧ (∀ g h, g + h ≠ -1 → b g h = 0) ∧
    (∀ (p p' : ℕ) x y, b (1 - p) (1 - p') (residualA P p x) (residualA P p' y) = 0) ∧
    (∀ (q q' : ℕ) x y, b ((n : ℤ) - 1 - q) ((n : ℤ) - 1 - q') (residualB P q x) (residualB P q' y) = 0) ∧
    ∀ (p q : ℕ) (α : P.closedA p) (β : P.closedB q),
      b ((n : ℤ) - 1 - q) (1 - p) (residualB P q (P.classB q β)) (residualA P p (P.classA p α)) =
        (-1) ^ (1 + n * (1 + p)) * P.wedgeIntegral β.1.1 α.1.1

end BVBFV
