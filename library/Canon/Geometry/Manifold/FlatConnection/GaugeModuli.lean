/-
The moduli space of flat connections on smooth principal bundles, and their holonomy.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.Gauge.FlatConnectionSpace
import Canon.Manifold.SmoothFormTopology
import Canon.Manifold.SpinBoundary

/-!
# The moduli space of flat connections

A flat `G`-connection on a manifold `M` is a connection of curvature zero on a smooth principal
`G`-bundle over `M`.  Two of them are gauge equivalent when an isomorphism of their bundles over
`M` carries one to the other.  The classes form the moduli space.  Parallel transport round the
loops at a point, which depends only on their homotopy classes, is the holonomy of a flat
connection.

## Main definitions

* `FlatConnection.FlatBundle IM I G M`: the flat `G`-connections on `M`.
* `FlatConnection.FlatBundle.HasHolonomy`: a homomorphism is the holonomy of a flat connection.
* `FlatConnection.GaugeModuli IM I G M`: the moduli space of flat `G`-connections on `M`.
* `FlatConnection.boundaryGaugeModuli IM I ℓ C`: those with holonomy in given conjugacy classes
  round the boundary circles.
-/

open Module MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

universe w

namespace FlatConnection

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] (M : Type*) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- A **flat `G`-connection** on the manifold `M`: a smooth principal `G`-bundle over `M` with a
connection of curvature zero.

See more: amm-lie-group-valued p.19
Convention: the bundle is part of the data and need not be the product `M × G`, to which the source restricts itself over surfaces with boundary; `M` may be any manifold and `G` any Lie group; connections are smooth, not of a Sobolev class as on p. 20, on which the moduli do not depend. -/
structure FlatBundle where
  /-- The bundle. -/
  bundle : PrincipalBundle.{w} G M
  /-- The charts of the total space. -/
  [chartedSpace : ChartedSpace (ModelProd HM H) bundle.E]
  /-- The total space is a smooth manifold. -/
  [isManifold : IsManifold (IM.prod I) ∞ bundle.E]
  /-- The bundle is smooth. -/
  isSmooth : bundle.IsSmooth IM I (IM.prod I)
  /-- The connection form. -/
  form : ∀ p : bundle.E, TangentSpace (IM.prod I) p →L[ℝ] GroupLieAlgebra I G
  /-- The form is a flat connection. -/
  isFlat : form ∈ bundle.flatConnections I (IM.prod I) isSmooth

variable {IM I G M}

instance (X : FlatBundle.{w} IM I G M) : ChartedSpace (ModelProd HM H) X.bundle.E :=
  X.chartedSpace

instance (X : FlatBundle.{w} IM I G M) : IsManifold (IM.prod I) ∞ X.bundle.E :=
  X.isManifold

namespace FlatBundle

/-- Two flat connections are gauge equivalent: an isomorphism of the bundles over the identity of
`M` carries one to the other. -/
def IsGaugeEquivalent (X Y : FlatBundle.{w} IM I G M) : Prop :=
  ∃ Φ : X.bundle.E ≃ₘ⟮IM.prod I, IM.prod I⟯ Y.bundle.E,
    (∀ p, Y.bundle.proj (Φ p) = X.bundle.proj p) ∧
    (∀ (a : G) (p : X.bundle.E), Φ (op a • p) = op a • Φ p) ∧
    ∀ p v, Y.form (Φ p) (mfderiv (IM.prod I) (IM.prod I) Φ p v) = X.form p v

/-- The curve `c` in the bundle is a horizontal lift of the curve `γ : [0, 1] → M`. -/
def IsHorizontalLift (X : FlatBundle.{w} IM I G M) (γ : ℝ → M) (c : ℝ → X.bundle.E) : Prop :=
  ContMDiffOn 𝓘(ℝ) (IM.prod I) ∞ c (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
    X.bundle.proj (c t) = γ t ∧
      X.form (c t) (mfderivWithin 𝓘(ℝ) (IM.prod I) c (Icc 0 1) t (1 : ℝ)) = 0

/-- The homomorphism `φ` is the **holonomy** of the flat connection at the point `x`: for some `p`
in the fibre over `x`, the horizontal lift from `p` of every smooth loop `γ` at `x` ends at the
point `q` with `q · φ γ = p`. -/
def HasHolonomy (X : FlatBundle.{w} IM I G M) (x : M) (φ : FundamentalGroup.Concat M x →* G) :
    Prop :=
  ∃ p, X.bundle.proj p = x ∧
    ∀ γ : Path x x, ContMDiffOn 𝓘(ℝ) IM ∞ γ.extend (Icc 0 1) →
      ∃ c, X.IsHorizontalLift γ.extend c ∧ c 0 = p ∧
        op (φ (FundamentalGroup.Concat.mk γ)) • c 1 = p

end FlatBundle

variable (IM I G M) in
/-- The **moduli space of flat `G`-connections** on `M`: the set of their gauge equivalence
classes.

See more: freed-classical-chern-simons p.20
Convention: gauge equivalences are isomorphisms of principal bundles over the identity of `M`. -/
def GaugeModuli : Type _ :=
  Quot (α := FlatBundle.{w} IM I G M) FlatBundle.IsGaugeEquivalent

/-- The topology of the moduli space: a set of classes is open when on every smooth principal
bundle the flat connections in these classes form an open set of the smooth topology. -/
instance : TopologicalSpace (GaugeModuli.{w} IM I G M) :=
  ⨆ (P : PrincipalBundle.{w} G M) (_ : ChartedSpace (ModelProd HM H) P.E)
    (_ : IsManifold (IM.prod I) ∞ P.E) (hP : P.IsSmooth IM I (IM.prod I)),
    .coinduced (fun Θ : P.flatConnections I (IM.prod I) hP => Quot.mk _ ⟨P, hP, Θ.1, Θ.2⟩)
      (.induced (fun Θ p => .ofSubsingleton ℝ (TangentSpace (IM.prod I) p) E (0 : Fin 1) (Θ.1 p))
        (Manifold.smoothFormTopology (IM.prod I) P.E E 1))

/-- The homomorphism `φ` is the **holonomy** at `x` of the flat connections in a class: the
horizontal lift from some point `p` over `x` of every smooth loop `γ` ends at the point `q` with
`q · φ γ = p`.

See more: amm-lie-group-valued p.16
See more: standard textbooks
Convention: the lift ends at its start times the inverse of the holonomy, as in the source's equation `Hol⁻¹ dHol = A`; where the source takes connections on the circle, the flat connection may be on any manifold and all loops at `x` are taken at once, composed first loop first. In full: loops are composed first loop first, and the holonomy is that of the path ordered exponential. -/
def GaugeModuli.HasHolonomy (A : GaugeModuli.{w} IM I G M) (x : M)
    (φ : FundamentalGroup.Concat M x →* G) : Prop :=
  ∃ X : FlatBundle.{w} IM I G M, Quot.mk _ X = A ∧ X.HasHolonomy x φ

variable (IM) in
/-- The loops `ℓ` at `x` run round the boundary circles of the surface `M`: for an orientation `o` of
`M`, the boundary is the disjoint union of smooth circles `γⱼ` of period `1`, one for each loop, in
the direction of the boundary orientation (an outward vector followed by the velocity is a positive
basis), and `ℓⱼ` goes along a path to `γⱼ 0`, once round `γⱼ`, and back. -/
def RunsRoundBoundary {x : M} {ι : Type*} (ℓ : ι → FundamentalGroup.Concat M x) : Prop :=
  ∃ (h : finrank ℝ EM = 2) (o : Manifold.Orientation IM M) (γ : ι → ℝ → M),
    (∀ j, ContMDiff 𝓘(ℝ) IM ∞ (γ j) ∧ Function.Periodic (γ j) 1 ∧ InjOn (γ j) (Ico 0 1) ∧
      ∀ t, ∃ e : Basis (Fin (finrank ℝ EM)) ℝ (TangentSpace IM (γ j t)),
        Manifold.IsOutwardPointing IM (γ j t) (e (Fin.cast h.symm 0)) ∧
          e (Fin.cast h.symm 1) = mfderiv 𝓘(ℝ) IM (γ j) t (1 : ℝ) ∧
            e.orientation = o.toFun (γ j t)) ∧
    (Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
    (⋃ j, range (γ j)) = IM.boundary M ∧
    ∀ j, ∃ (p : Path x (γ j 0)) (l : Path (γ j 0) (γ j 0)),
      (∀ t : unitInterval, l t = γ j t) ∧
        ℓ j = FundamentalGroup.Concat.mk (p.trans (l.trans p.symm))

variable (IM I) in
/-- The **moduli space of flat connections with holonomies in the classes `C` round the boundary
circles** of the surface `M`: the gauge equivalence classes of the flat `G`-connections on `M` whose
holonomy along `ℓⱼ`, a loop that runs once round the `j`-th circle in the direction of the boundary
orientation, lies in `Cⱼ`.

See more: amm-lie-group-valued p.19
Convention: for some orientation of the surface the loops `ℓ` run round the boundary circles in the direction of the boundary orientation, outward normal first (for the opposite orientation they run against it, as on p. 20); for families of loops with no such orientation, the set is empty. -/
def boundaryGaugeModuli {x : M} {ι : Type*} (ℓ : ι → FundamentalGroup.Concat M x)
    (C : ι → ConjClasses G) : Set (GaugeModuli.{w} IM I G M) :=
  {A | RunsRoundBoundary IM ℓ ∧ ∃ φ, A.HasHolonomy x φ ∧ ∀ j, ConjClasses.mk (φ (ℓ j)) = C j}

end FlatConnection
