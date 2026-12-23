import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Canon.Geometry.Orbifold.ThreeDim
import Canon.Geometry.Orbifold.ThreeDim.Node
import Canon.Geometry.Hyperbolic.Kleinian.GeometricFinite


noncomputable section

open Set Topology Filter MeasureTheory Matrix Hyperboloid
open scoped MatrixGroups ENNReal

universe u

variable {X : Type u} [TopologicalSpace X]

local notation "𝕄" => Matrix (Fin (3 + 1)) (Fin (3 + 1)) ℝ
local notation "𝔾" => GL (Fin (3 + 1)) ℝ

def OrbifoldAtlas.IsIsotopicToId {H : Type*} [TopologicalSpace H] {P : StructureGroupoid H}
    (A : OrbifoldAtlas P X) (φ : X → X) : Prop :=
  ∃ F : C(unitInterval × X, X), (∀ x, F (0, x) = x) ∧ (∀ x, F (1, x) = φ x) ∧
    ∀ t, (∃ ψ : X ≃ₜ X, ∀ x, ψ x = F (t, x)) ∧
      ∀ x, Nonempty (A.isotropyGroup (F (t, x)) ≃* A.isotropyGroup x)

namespace UpperHalfPlane

variable {ι : Type*} (Γ : ι → Subgroup PGL(2, ℝ))

def quotientEDist (a b : Σ i, Quotient (MulAction.orbitRel (Γ i) ℍ)) : ℝ≥0∞ :=
  ⨅ (i : ι) (z : ℍ) (w : ℍ) (_ : (⟨i, Quotient.mk _ z⟩ : Σ i, Quotient (MulAction.orbitRel (Γ i) ℍ))
    = a ∧ ⟨i, Quotient.mk _ w⟩ = b), edist z w

def quotientThickPart (ε : ℝ) : Set (Σ i, Quotient (MulAction.orbitRel (Γ i) ℍ)) :=
  {a | ∀ (i : ι) (z : ℍ), (⟨i, Quotient.mk _ z⟩ : Σ i, Quotient (MulAction.orbitRel (Γ i) ℍ)) = a →
    Finite (Subgroup.closure {γ : Γ i | dist (γ • z) z < ε})}

end UpperHalfPlane

open UpperHalfPlane

namespace Orbifold

/-- A *hyperbolic structure with nodes* on the 2-orbifold `A`: a compact one-suborbifold, whose
components are the nodes, and a complete hyperbolic structure of finite area on its complement. Each
component of the complement is the quotient of the hyperbolic plane by a group of isometries that
acts properly discontinuously.

The area is the hyperbolic one, the integral of `1 / y²` over a fundamental domain.

See more: thurston-gt3m-notes p.364 -/
structure HyperbolicStructureWithNodes (A : Orbifold 2 X) where
  nodes : Set X
  isSuborbifold_nodes : A.IsSuborbifold 1 nodes
  isCompact_nodes : IsCompact nodes
  ι : Type
  finite_ι : Finite ι
  group : ι → Subgroup PGL(2, ℝ)
  properlyDiscontinuousSMul : ∀ i, ProperlyDiscontinuousSMul (group i) ℍ
  finite_area : ∀ i, ∃ F : Set ℍ, IsFundamentalDomain (group i) F ∧
    ∫⁻ z : ℂ in (↑) '' F, ENNReal.ofReal (1 / z.im ^ 2) ≠ ∞
  homeo : (Σ i, Quotient (MulAction.orbitRel (group i) ℍ)) ≃ₜ (nodesᶜ : Set X)
  isotropy : ∀ i z, Nonempty (MulAction.stabilizer (group i) z ≃*
    A.isotropyGroup (homeo ⟨i, Quotient.mk _ z⟩).1)

abbrev nodalHyperbolicSpace (A : Orbifold 2 X) : Type (max 1 u) :=
  Quot fun m₁ m₂ : A.HyperbolicStructureWithNodes => ∃ φ : X → X, A.IsIsotopicToId φ ∧
    ∃ (σ : m₁.ι ≃ m₂.ι) (g : m₁.ι → PGL(2, ℝ)), ∀ i z,
      φ (m₁.homeo ⟨i, Quotient.mk _ z⟩) = m₂.homeo ⟨σ i, Quotient.mk _ (g i • z)⟩

/-- The hyperbolic structures with nodes `m₁` and `m₂` on the 2-orbifold `A` have distance at most
`ε`: a homeomorphism `φ` of `A`, isotopic to the identity, carries the `ε'`-thick part of `m₁` onto
the `ε'`-thick part of `m₂` and is an `e^ε`-quasi-isometry between the two.

Each thick part is a space with a metric of its own, given by the lengths of the paths inside it,
and not by distances through the whole surface. So the comparison is local: each point of the thick
part has a neighbourhood such that between any two thick points in it `φ` changes the distance by a
factor of at most `e^ε` in either direction. Nothing is asked of points that lie in different pieces
of the thick part: when a curve that separates the surface is short, these pieces may belong to
different components of `m₂`.

See more: thurston-gt3m-notes p.365
Convention: orbifolds have no smooth structure here, so `φ` is a homeomorphism where the source has a diffeomorphism; `ε'`, one fixed small number in the source, is an argument; a thick part has the metric of the paths inside it, so distances are compared locally. -/
def HyperbolicStructureWithNodes.IsClose {A : Orbifold 2 X} (ε' ε : ℝ)
    (m₁ m₂ : A.HyperbolicStructureWithNodes) : Prop :=
  ∃ φ : X → X, A.IsIsotopicToId φ ∧
    (∀ a ∈ quotientThickPart m₁.group ε', ∃ b ∈ quotientThickPart m₂.group ε',
      (m₂.homeo b : X) = φ (m₁.homeo a)) ∧
    (∀ b ∈ quotientThickPart m₂.group ε', ∃ a ∈ quotientThickPart m₁.group ε',
      (m₂.homeo b : X) = φ (m₁.homeo a)) ∧
    ∀ a₀ ∈ quotientThickPart m₁.group ε', ∃ U ∈ 𝓝 a₀,
      ∀ a ∈ U ∩ quotientThickPart m₁.group ε', ∀ a' ∈ U ∩ quotientThickPart m₁.group ε', ∀ b b',
      (m₂.homeo b : X) = φ (m₁.homeo a) → (m₂.homeo b' : X) = φ (m₁.homeo a') →
      quotientEDist m₂.group b b' ≤ ENNReal.ofReal (Real.exp ε) * quotientEDist m₁.group a a' ∧
      quotientEDist m₁.group a a' ≤ ENNReal.ofReal (Real.exp ε) * quotientEDist m₂.group b b'

/-- The topology of the space `N(A)` of the hyperbolic structures with nodes on the 2-orbifold `A`
up to isotopy: a set is open when with each class it contains, for some `ε > 0`, all classes at
distance at most `ε` from it (`HyperbolicStructureWithNodes.IsClose`). A surface on which a curve
gets shorter and shorter may converge in it to one that has this curve as a node, whether or not the
curve separates the surface.

See more: thurston-gt3m-notes p.365
Convention: the thickness `ε'`, one fixed small number in the source, is an argument. -/
@[instance_reducible]
def nodalHyperbolicSpace.topology (A : Orbifold 2 X) (ε' : ℝ) :
    TopologicalSpace (nodalHyperbolicSpace A) :=
  TopologicalSpace.mkOfNhds fun a => ⨅ ε > (0 : ℝ), 𝓟 {b | ∃ m₁ m₂, Quot.mk _ m₁ = a ∧
    Quot.mk _ m₂ = b ∧ m₁.IsClose ε' ε m₂}

end Orbifold

def PolygonOrbifold.laminationComplex (k : ℕ) : PreAbstractSimplicialComplex (Fin k × Fin k) where
  faces := {s | s.Nonempty ∧
    (∀ p ∈ s, p.1.val + 1 < p.2.val ∧ ¬(p.1.val = 0 ∧ p.2.val + 1 = k)) ∧
    ∀ p ∈ s, ∀ q ∈ s, ¬((p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ p.1 < q.2 ∧ q.2 < p.2))}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, fun p hp => hs.2.1 p (hts hp), fun p hp q hq => hs.2.2 p (hts hp) q (hts hq)⟩⟩

namespace Hyperboloid

def rayStabilizer (Γ : Subgroup (𝔾)) (v : Fin (3 + 1) → ℝ) : Subgroup Γ where
  carrier := {γ | ∃ c : ℝ, c ≠ 0 ∧ ((γ : 𝔾) : 𝕄) *ᵥ v = c • v}
  one_mem' := ⟨1, one_ne_zero,
    by simp only [OneMemClass.coe_one, Units.val_one, one_mulVec, one_smul]⟩
  mul_mem' := by
    rintro a b ⟨c, hc, ha⟩ ⟨d, hd, hb⟩
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, hb, mulVec_smul, ha, smul_smul, mul_comm]
  inv_mem' := by
    rintro a ⟨c, hc, ha⟩
    refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
    have h : (((a : 𝔾)⁻¹ : 𝔾) : 𝕄) *ᵥ (((a : 𝔾) : 𝕄) *ᵥ v) = v := by
      rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
    rw [ha, mulVec_smul] at h
    rw [InvMemClass.coe_inv]
    conv_rhs => rw [← h]
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

abbrev kleinianQuotient (Γ : Subgroup (𝔾)) : Type :=
  Quot fun v w : kleinianCone (Γ.subgroupOf (isometryGroup 3)) => ∃ γ ∈ Γ, ∃ c : ℝ, c ≠ 0 ∧
    (γ : 𝕄) *ᵥ v.1 = c • w.1

end Hyperboloid

namespace OrbifoldWithBoundary

structure KleinianStructure (A : OrbifoldWithBoundary 3 X) where
  group : Subgroup (𝔾)
  isometry : ∀ g ∈ group, ∀ x, (g : 𝕄) *ᵥ x ∈ upperSheet 3 ↔ x ∈ upperSheet 3
  discreteTopology : DiscreteTopology group
  homeo : X ≃ₜ kleinianQuotient group
  isotropy : ∀ v, Nonempty (rayStabilizer group v.1 ≃* A.isotropyGroup (homeo.symm (Quot.mk _ v)))

/-- A *Kleinian structure with nodes* on the 3-orbifold `A`: a union of nodes (`IsNode`), and a
Kleinian structure on its complement, in which the neighbourhoods of the nodes are horoball
neighbourhoods of cusps. Each component of the complement is the quotient by a Kleinian group of its
own. At a point of the frontier of the nodes there are a parabolic element of one of the groups and
a null vector `u` that it fixes, and every neighbourhood of the node through this point contains the
image of a horoball `{v | -⟪v, u⟫ < h}`.

See more: thurston-gt3m-notes p.369
Convention: orbifolds have no smooth structure here, so a homeomorphism with the Kleinian quotients takes the place of the source's diffeomorphism. -/
structure KleinianStructureWithNodes (A : OrbifoldWithBoundary 3 X) where
  ι : Type
  nonempty_ι : Nonempty ι
  finite_ι : Finite ι
  nodes : Set X
  isNode : ∀ x ∈ nodes, ComplementaryLemmas.OrbifoldNode.IsNode A (connectedComponentIn nodes x)
  group : ι → Subgroup (𝔾)
  isometry : ∀ i, ∀ g ∈ group i, ∀ x, (g : 𝕄) *ᵥ x ∈ upperSheet 3 ↔ x ∈ upperSheet 3
  discreteTopology : ∀ i, DiscreteTopology (group i)
  homeo : (Σ i, kleinianQuotient (group i)) ≃ₜ (nodesᶜ : Set X)
  isotropy : ∀ i v, Nonempty (rayStabilizer (group i) v.1 ≃*
    A.isotropyGroup (homeo ⟨i, Quot.mk _ v⟩).1)
  horoball : ∀ x ∈ frontier nodes, ∃ i u, ∃ γ ∈ group i, γ ≠ 1 ∧
    IsNilpotent ((γ : 𝕄) - 1) ∧ (γ : 𝕄) *ᵥ u = u ∧ minkowskiForm u u = 0 ∧ 0 < u 0 ∧
    ∀ U ∈ 𝓝ˢ (connectedComponentIn nodes x), ∃ h > (0 : ℝ), ∀ v, v.1 ∈ upperSheet 3 →
      -minkowskiForm v.1 u < h → (homeo ⟨i, Quot.mk _ v⟩ : X) ∈ U

abbrev nodalKleinianSpace (A : OrbifoldWithBoundary 3 X) : Type (max 1 u) :=
  Quot fun K₁ K₂ : KleinianStructureWithNodes A => ∃ φ : X → X, A.IsIsotopicToId φ ∧
    ∃ (σ : K₁.ι ≃ K₂.ι) (g : K₁.ι → 𝔾), ∀ i,
      (∀ x, ((g i : 𝔾) : 𝕄) *ᵥ x ∈ upperSheet 3 ↔ x ∈ upperSheet 3) ∧ ∀ v, ∃ w,
        w.1 = ((g i : 𝔾) : 𝕄) *ᵥ v.1 ∧ φ (K₁.homeo ⟨i, Quot.mk _ v⟩) = K₂.homeo ⟨σ i, Quot.mk _ w⟩

/-- The Kleinian structures with nodes `K₁` and `K₂` on the 3-orbifold `A` have distance at most
`ε`: a homeomorphism `φ` of `A`, isotopic to the identity, is an `e^ε`-quasi-isometry on the part of
`K₁` that is `ε`-thick and lies in the convex hull of the limit set.

As for surfaces the comparison is local: each point of this part has a neighbourhood such that
between any two points of the part in it `φ` changes the hyperbolic distance by a factor of at most
`e^ε` in either direction. Nothing is asked of points in different pieces of the part, which may
belong to different components of `K₂`.

See more: thurston-gt3m-notes p.369
Convention: the thick part in the convex hull has the metric of the paths inside it, so distances are compared locally. -/
def KleinianStructureWithNodes.IsClose {A : OrbifoldWithBoundary 3 X} (ε : ℝ)
    (K₁ K₂ : KleinianStructureWithNodes A) : Prop :=
  let d : ∀ K : KleinianStructureWithNodes A, (Σ i, kleinianQuotient (K.group i)) →
      (Σ i, kleinianQuotient (K.group i)) → ℝ≥0∞ := fun K a b => ⨅ (i : K.ι)
    (v : kleinianCone ((K.group i).subgroupOf (isometryGroup 3)))
    (w : kleinianCone ((K.group i).subgroupOf (isometryGroup 3)))
    (_ : v.1 ∈ upperSheet 3 ∧ w.1 ∈ upperSheet 3 ∧ ⟨i, Quot.mk _ v⟩ = a ∧ ⟨i, Quot.mk _ w⟩ = b),
      ENNReal.ofReal (hyperbolicDist v.1 w.1)
  let T := {a | ∃ i v, ⟨i, Quot.mk _ v⟩ = a ∧ v.1 ∈ upperSheet 3 ∧ kleinProjection v.1 ∈
    convexHull ℝ (limitSet ((K₁.group i).subgroupOf (isometryGroup 3))) ∧ Finite
      (Subgroup.closure {γ : K₁.group i | hyperbolicDist (((γ : 𝔾) : 𝕄) *ᵥ v.1) v.1 < ε})}
  ∃ φ : X → X, A.IsIsotopicToId φ ∧ (∀ a ∈ T, ∃ b, (K₂.homeo b : X) = φ (K₁.homeo a)) ∧
    ∀ a₀ ∈ T, ∃ U ∈ 𝓝 a₀, ∀ a ∈ U ∩ T, ∀ a' ∈ U ∩ T, ∀ b b',
      (K₂.homeo b : X) = φ (K₁.homeo a) → (K₂.homeo b' : X) = φ (K₁.homeo a') →
      d K₂ b b' ≤ ENNReal.ofReal (Real.exp ε) * d K₁ a a' ∧
        d K₁ a a' ≤ ENNReal.ofReal (Real.exp ε) * d K₂ b b'

/-- The topology of the space `N(A)` of the Kleinian structures with nodes on the 3-orbifold `A` up
to isotopy: a set is open when with each class it contains, for some `ε > 0`, all classes at
distance at most `ε` from it (`KleinianStructureWithNodes.IsClose`). Structures in one piece may
converge in it to a structure whose nodes cut the orbifold into several pieces.

See more: thurston-gt3m-notes p.369 -/
@[instance_reducible]
def nodalKleinianSpace.topology (A : OrbifoldWithBoundary 3 X) :
    TopologicalSpace (nodalKleinianSpace A) :=
  TopologicalSpace.mkOfNhds fun a => ⨅ ε > (0 : ℝ), 𝓟 {b | ∃ K₁ K₂, Quot.mk _ K₁ = a ∧
    Quot.mk _ K₂ = b ∧ K₁.IsClose ε K₂}

end OrbifoldWithBoundary
