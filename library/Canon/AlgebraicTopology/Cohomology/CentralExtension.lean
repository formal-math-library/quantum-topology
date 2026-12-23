import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.SemidirectProduct


universe u

open CategoryTheory Simplicial
open scoped Manifold ContDiff

noncomputable section

namespace SSet

variable (X : SSet.{u}) (B : Type*) [AddCommGroup B] (G : Type*) [Group G]

def cochainCoboundary (n : ℕ) : (X _⦋n⦌ → B) →+ (X _⦋n + 1⦌ → B) :=
  AddMonoidHom.mk' (fun c y => ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • c (X.δ i y))
    (fun a b => funext fun y => by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib])

def cochainCoboundaries : (n : ℕ) → AddSubgroup (X _⦋n⦌ → B)
  | 0 => ⊥
  | n + 1 => (X.cochainCoboundary B n).range

abbrev simplicialCohomology (n : ℕ) : Type _ :=
  (X.cochainCoboundary B n).ker ⧸
    (X.cochainCoboundaries B n).addSubgroupOf (X.cochainCoboundary B n).ker

def nonabelianOneCocycles : Set (X _⦋1⦌ → G) :=
  {f | ∀ x : X _⦋2⦌, f (X.δ 1 x) = f (X.δ 2 x) * f (X.δ 0 x)}

def OneCocycleGauge (f f' : X.nonabelianOneCocycles G) : Prop :=
  ∃ h : X _⦋0⦌ → G, ∀ e : X _⦋1⦌, f'.1 e = (h (X.δ 1 e))⁻¹ * f.1 e * h (X.δ 0 e)

def NonabelianH1 : Type _ :=
  Quot (X.OneCocycleGauge G)

variable {X B G} {Y : SSet.{u}}

def cochainPullback (φ : X ⟶ Y) (n : ℕ) : (Y _⦋n⦌ → B) →+ (X _⦋n⦌ → B) where
  toFun c y := c (φ.app _ y)
  map_zero' := rfl
  map_add' _ _ := rfl

def simplicialCohomology.map (φ : X ⟶ Y) (n : ℕ) :
    Y.simplicialCohomology B n →+ X.simplicialCohomology B n :=
  have comm : ∀ (m : ℕ) (c : Y _⦋m⦌ → B), X.cochainCoboundary B m (cochainPullback φ m c) =
      cochainPullback φ (m + 1) (Y.cochainCoboundary B m c) := fun m c => funext fun y => by
    simp only [cochainCoboundary, cochainPullback, AddMonoidHom.mk'_apply, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, δ_naturality_apply]
  QuotientAddGroup.map _ _
    (((cochainPullback φ n).comp (Y.cochainCoboundary B n).ker.subtype).codRestrict _
      fun c => by
        rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, comm, AddSubgroup.coe_subtype,
          AddMonoidHom.mem_ker.mp c.2, map_zero])
    (by
      rintro ⟨c, hc⟩ h
      rw [AddSubgroup.mem_addSubgroupOf] at h
      rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
      cases n with
      | zero =>
        show cochainPullback φ 0 c ∈ (⊥ : AddSubgroup _)
        have h0 : c = 0 := AddSubgroup.mem_bot.mp h
        rw [h0, map_zero]
        exact AddSubgroup.zero_mem _
      | succ m =>
        obtain ⟨a, rfl⟩ := AddMonoidHom.mem_range.mp h
        exact AddMonoidHom.mem_range.mpr ⟨cochainPullback φ m a, comm m a⟩)

def NonabelianH1.map (φ : X ⟶ Y) : Y.NonabelianH1 G → X.NonabelianH1 G :=
  Quot.map (fun f => ⟨fun e => f.1 (φ.app _ e), fun x => by
      simp only [δ_naturality_apply]
      exact f.2 _⟩)
    (fun _ _ ⟨h, hh⟩ => ⟨fun v => h (φ.app _ v), fun e => by
      simp only [δ_naturality_apply]
      exact hh _⟩)

variable {E : Type*} [Group E]

def centralObstruction (S : GroupExtension (Multiplicative B) E G) (F : X _⦋1⦌ → E) :
    X _⦋2⦌ → B :=
  fun x => Multiplicative.toAdd
    (Function.invFun S.inl (F (X.δ 0 x) * (F (X.δ 1 x))⁻¹ * F (X.δ 2 x)))

open Classical in
def centralBockstein (S : GroupExtension (Multiplicative B) E G)
    (hS : S.inl.range ≤ Subgroup.center E) (c : X.NonabelianH1 G) :
    X.simplicialCohomology B 2 :=
  if h : centralObstruction S (S.surjInvRightHom ∘ (Quot.out c).1) ∈
      (X.cochainCoboundary B 2).ker then
    QuotientAddGroup.mk ⟨_, h⟩
  else 0

end SSet

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*}
  [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG) (G : Type*) [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]

abbrev LoopGroup : Type _ :=
  C^∞⟮𝓡 1, Circle; I, G⟯

namespace LoopGroup

/-- A connected topological group is simple, in the sense of Lie theory, if it is not commutative
and has no connected closed normal subgroup other than the trivial one and itself; a finite centre
is allowed. -/
def IsSimple : Prop :=
  (∃ x y : G, x * y ≠ y * x) ∧
    ∀ N : Subgroup G, N.Normal → IsClosed (N : Set G) → IsConnected (N : Set G) → N = ⊥ ∨ N = ⊤

variable {I G} {E : Type*} [Group E]

/-- In the extension `S`, a lift `e` of the loop `z ↦ φ z` and a lift `c` of the constant loop
`ψ w` satisfy `e c e⁻¹ c⁻¹ = wⁿ` in the central circle. For one-parameter subgroups `φ`, `ψ` with
commuting images, `n` is the pairing of the two cocharacters by the form of the extension. -/
def HasCommutatorExponent (S : GroupExtension Circle E (LoopGroup I G))
    (φ ψ : ContMDiffMonoidMorphism (𝓡 1) I ∞ Circle G) (n : ℤ) : Prop :=
  ∀ (w : Circle) (e c : E), S.rightHom e = ⟨φ.toFun, φ.contMDiff_toFun.of_le (by simp)⟩ →
    S.rightHom c = ContMDiffMap.const (ψ.toFun w) → e * c * e⁻¹ * c⁻¹ = S.inl (w ^ n)

variable (I G)

/-- The central extension `1 → S¹ → L̃G → LG → 1` at level `l` of the loop group of a compact,
connected, simple Lie group `G`, with the lift of the rotation of loops.

The groups `H⁴(BG; ℤ)` and that of Weyl-invariant integral quadratic forms `q` on the cocharacters
`φ : S¹ → G` agree, the generator being the primitive positive definite `q`. The class `l` has
commutator `w ^ (l * B(φ, ψ))` of the loop `φ` with the constant loop `ψ w`, and
`(-1) ^ (l * B(φ, ψ))` of the loops `φ` and `ψ`, for commuting `φ` and `ψ`, where
`B(φ, φ) = 2 q(φ)`. So the exponents on `φ = ψ` are `≥ 0` and generate the multiples of `2 * l`;
their sign is the one for which energy can be bounded below.

See more: lurie-elliptic-survey p.35
Convention: the extension classified by `l ∈ H⁴(BG; ℤ) ≅ ℤ` is given by its characterising properties (closed central circle, lifts of smooth families of loops, commutators on circle subgroups of `G`), as data; its existence is a theorem. -/
structure CentralExtension (l : ℕ) (E : Type*) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] where
  compactSpace : CompactSpace G
  connectedSpace : ConnectedSpace G
  isSimple : IsSimple G
  toGroupExtension : GroupExtension Circle E (LoopGroup I G)
  /-- The circle is embedded as a closed central subgroup. -/
  central : toGroupExtension.inl.range ≤ Subgroup.center E ∧
    Topology.IsClosedEmbedding toGroupExtension.inl
  continuous_eval : Continuous fun p : E × Circle => toGroupExtension.rightHom p.1 p.2
  /-- Every smooth family of loops lifts continuously near each parameter. -/
  exists_lift : ∀ (m : ℕ) (h : EuclideanSpace ℝ (Fin m) × Circle → G),
    ContMDiff ((𝓡 m).prod (𝓡 1)) I ∞ h → ∀ p, ∃ U ∈ nhds p, ∃ σ : EuclideanSpace ℝ (Fin m) → E,
      ContinuousOn σ U ∧ ∀ p' ∈ U, ∀ z, toGroupExtension.rightHom (σ p') z = h (p', z)
  rotation : Circle →* MulAut E
  continuous_rotation : Continuous fun p : Circle × E => rotation p.1 p.2
  rightHom_rotation : ∀ (w : Circle) (e : E) (z : Circle),
    toGroupExtension.rightHom (rotation w e) z = toGroupExtension.rightHom e (w⁻¹ * z)
  rotation_inl : ∀ w z : Circle, rotation w (toGroupExtension.inl z) = toGroupExtension.inl z
  exists_exponent : ∀ φ ψ : ContMDiffMonoidMorphism (𝓡 1) I ∞ Circle G,
    (∀ z w, Commute (φ.toFun z) (ψ.toFun w)) →
      ∃ n : ℤ, HasCommutatorExponent toGroupExtension φ ψ n ∧
        ∀ e f : E, toGroupExtension.rightHom e = ⟨φ.toFun, φ.contMDiff_toFun.of_le (by simp)⟩ →
          toGroupExtension.rightHom f = ⟨ψ.toFun, ψ.contMDiff_toFun.of_le (by simp)⟩ →
            e * f * e⁻¹ * f⁻¹ = toGroupExtension.inl (Circle.exp Real.pi ^ n)
  exponent_nonneg : ∀ φ n, HasCommutatorExponent toGroupExtension φ φ n → 0 ≤ n
  closure_exponent : AddSubgroup.closure {n | ∃ φ, HasCommutatorExponent toGroupExtension φ φ n} =
    AddSubgroup.zmultiples (2 * l : ℤ)

namespace CentralExtension

variable {I G} {l : ℕ} [TopologicalSpace E] [IsTopologicalGroup E]
  (L : LoopGroup.CentralExtension I G l E)

/-- The group `L̃G⁺ = L̃G ⋊ S¹`, the circle acting by the lifted rotation of loops. -/
abbrev EnergyExtension : Type _ :=
  E ⋊[L.rotation] Circle

/-- The central circle `S¹ ⊆ L̃G ⊆ L̃G⁺`.

See more: lurie-elliptic-survey p.35 -/
def centralCircle : Circle →* L.EnergyExtension :=
  SemidirectProduct.inl.comp L.toGroupExtension.inl

/-- The energy circle, the factor `S¹` of `L̃G⁺ = L̃G ⋊ S¹`.

See more: lurie-elliptic-survey p.35 -/
def energyCircle : Circle →* L.EnergyExtension :=
  SemidirectProduct.inr

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The vectors `V(n)` of energy `n`: each `w` of the energy circle multiplies them by `wⁿ`. -/
def energyEigenspace (ρ : L.EnergyExtension →* (V →L[ℂ] V)) (n : ℤ) : Submodule ℂ V :=
  ⨅ w : Circle, LinearMap.ker ((ρ (L.energyCircle w) -
    ((w : ℂ) ^ n) • ContinuousLinearMap.id ℂ V : V →L[ℂ] V) : V →ₗ[ℂ] V)

/-- A continuous linear representation of `L̃G⁺` on a Hilbert space is of positive energy at
level `l` if the central circle acts by scalars, the space is the Hilbert direct sum of the
finite-dimensional energy eigenspaces `V(n)`, and `V(n) = 0` for `n` sufficiently negative.

See more: lurie-elliptic-survey p.35
See more: lurie-elliptic-survey p.36 -/
structure IsPositiveEnergy (ρ : L.EnergyExtension →* (V →L[ℂ] V)) : Prop where
  /-- A continuous representation of `L̃G⁺` in which the central circle acts by scalars. -/
  representation : (∀ (z : Circle) (v : V), ρ (L.centralCircle z) v = (z : ℂ) • v) ∧
    Continuous fun p : (E × Circle) × V => ρ ⟨p.1.1, p.1.2⟩ p.2
  finiteDimensional : ∀ n : ℤ, FiniteDimensional ℂ (L.energyEigenspace ρ n)
  orthogonal : OrthogonalFamily ℂ (fun n => L.energyEigenspace ρ n)
    fun n => (L.energyEigenspace ρ n).subtypeₗᵢ
  dense : (⨆ n : ℤ, L.energyEigenspace ρ n).topologicalClosure = ⊤
  eventually_bot : ∃ N : ℤ, ∀ n < N, L.energyEigenspace ρ n = ⊥

end CentralExtension

end LoopGroup
