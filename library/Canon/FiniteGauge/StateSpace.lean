/-
The state space of a closed oriented manifold in the gauge theory with finite gauge group twisted
by a group cocycle, a hermitian vector space.
-/
import Canon.AlgebraicTopology.SingularChain
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Bordism.Basic
import Canon.FiniteGauge.HermitianSpace
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.Covering.GaugeGroup
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Covering.TransportPrismDegree
import Canon.Lemmas.FiniteGauge.GaugeStabilizerFinite
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Manifold.FundamentalCycle
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Complex.Circle
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The state space of a closed manifold in Dijkgraaf–Witten theory

Let `G` be a finite group, `d` a natural number and `α` a `(d + 1)`-cocycle of `G` with values
in the circle group.  The gauge theory with group `G` twisted by `α` (Dijkgraaf–Witten theory
for `d = 2`) gives every closed oriented manifold `S` of dimension `d` a finite-dimensional
Hilbert space: the space of the functions of the flat `G`-bundles on `S` which are invariant,
up to the phases that `α` induces, under the isomorphisms of bundles, with the inner product
that integrates over the bundles.  Freed and Quinn construct it as the space `L²` of the
invariant sections of a hermitian line bundle over the groupoid of the bundles; the line of a
bundle is made of the values of the integral of the pulled back cocycle on the cycles that
represent the fundamental class, and the measure gives a bundle the mass `1 / #Aut`.

This file gives that construction on smooth manifolds, in singular terms.  A flat bundle with a
point chosen in every fibre is a path transport (`PathTransport`): an element of `G` for every
path, multiplicative under concatenation and invariant under homotopy.  Another choice of the
points changes it by a gauge transformation.  In the simplicial model of the classifying space,
the nerve of `G`, the path transport is a classifying map, and the pull-back of `α` is the
singular cocycle whose value on a simplex of dimension `d + 1` is `α` of the transports along
its edges `01`, `12`, …, `d (d + 1)`.

## Main definitions

* `FiniteGauge.chainPhase φ z`: the value in the circle of a circle-valued singular cochain on
  an integral singular chain.
* `FiniteGauge.bundleIntegral B C F`: the sum of a function over the flat bundles in a set `C`,
  up to the gauge transformations that are trivial on `B`, each class with the inverse of the
  number of its automorphisms as mass.
* `FiniteGauge.StateSpace α hα S`: the state space of the closed oriented manifold `S`, a
  hermitian vector space.
* `FiniteGauge.StateSpace.IsInner B`: the form `B` is the hermitian form of the state space,
  computed on any fundamental cycle.

## Main results

* `FiniteGauge.finite_quotient_gaugeSetoid_univ`: a compact, locally path-connected,
  semilocally simply connected space has finitely many classes of flat bundles.
* `FiniteGauge.eq_zero_of_forall_out_apply_eq_zero`: a state is determined by its values on one
  path transport of every class and one fundamental cycle.
-/

open AlgebraicTopology
open scoped ComplexConjugate Manifold

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G]

section Integral

variable {X : Type} [TopologicalSpace X]

/-- The value in the circle group of a singular cochain `φ` with coefficients in the circle
group on an integral singular chain `z`: the product of the values of `φ` on the simplices of
`z`, each raised to the coefficient of the simplex. -/
def chainPhase {n : ℕ} (φ : singularCochain X (Additive Circle) n) (z : singularChain X n) :
    Circle :=
  Additive.toMul (Finsupp.linearCombination ℤ φ z)

/-- Gauge equivalence of the path transports in a set `C`, relative to a subset `B` of the
space: `ρ'` is the gauge transform of `ρ` by a function to the group that is `1` on `B`. -/
def gaugeSetoid (B : Set X) (C : Set (PathTransport X G)) : Setoid C where
  r ρ ρ' := ∃ k : X → G, (∀ x ∈ B, k x = 1) ∧ ρ'.1 = ρ.1.gauge k
  iseqv :=
    ⟨fun ρ => ⟨fun _ => 1, fun _ _ => rfl, ρ.1.gauge_one.symm⟩,
      fun {ρ _} ⟨k, hk, h⟩ => ⟨fun x => (k x)⁻¹, fun x hx => by simp only [hk x hx, inv_one], by
        rw [h, PathTransport.gauge_gauge]
        simp only [mul_inv_cancel]
        exact ρ.1.gauge_one.symm⟩,
      fun ⟨k, hk, h⟩ ⟨k', hk', h'⟩ => ⟨fun x => k x * k' x,
        fun x hx => by simp only [hk x hx, hk' x hx, one_mul], by
          rw [h', h, PathTransport.gauge_gauge]⟩⟩

/-- The integral of a function `F` over the flat `G`-bundles on `X` that lie in a set `C`, with
the gauge fixed on a subset `B`: the sum, over the classes of the path transports in `C` under
the gauge transformations that are `1` on `B`, of the value of `F` on a path transport of the
class divided by the number of the gauge transformations, `1` on `B`, that leave this path
transport unchanged.  This is the integral for the measure which gives a bundle the mass
`1 / #Aut`, over the bundles with a given restriction to `B`, automorphisms being trivial on
`B`.  A class with infinitely many automorphisms counts `0`, and the sum is `0` when infinitely
many classes count; the value on a class is taken on one of its members, and it is the same on
all of them when `F` takes the same value on gauge equivalent path transports of `C`. -/
def bundleIntegral (B : Set X) (C : Set (PathTransport X G)) (F : PathTransport X G → ℂ) : ℂ :=
  ∑ᶠ c : Quotient (gaugeSetoid B C),
    F c.out.1 / (Nat.card {k : X → G // (∀ x ∈ B, k x = 1) ∧ c.out.1.gauge k = c.out.1} : ℂ)

end Integral

open BordismB in
/-- The functions of a path transport and a singular `d`-chain on the closed oriented manifold
`S` of dimension `d` which are states of the gauge theory twisted by `α`: they vanish unless the
chain is a fundamental cycle, and on fundamental cycles they transform by the prism cochain
under gauge transformations and by the cochain of the path transport under a change of the
cycle by a boundary. -/
def stateSubmodule {d : ℕ} (α : (Fin (d + 1) → G) → Circle) (S : ClosedOrientedManifold d) :
    Submodule ℂ (PathTransport S.carrier G → singularChain S.carrier d → ℂ) where
  carrier := {f |
    (∀ τ y, ¬ Manifold.IsFundamentalCycle S.orientation y → f τ y = 0) ∧
    (∀ τ (h : S.carrier → G) y, Manifold.IsFundamentalCycle S.orientation y →
      f (τ.gauge h) y = (chainPhase (τ.prism α h) y : ℂ) * f τ y) ∧
    ∀ τ y (a : singularChain S.carrier (d + 1)), Manifold.IsFundamentalCycle S.orientation y →
      f τ (HAdd.hAdd (β := singularChain S.carrier d) y
          (singularChainBoundary S.carrier (d + 1) a)) =
        (chainPhase (τ.cochain α) a : ℂ) * f τ y}
  add_mem' := by
    rintro f g ⟨hf₀, hf₁, hf₂⟩ ⟨hg₀, hg₁, hg₂⟩
    refine ⟨fun τ y hy => ?_, fun τ h y hy => ?_, fun τ y a hy => ?_⟩
    · rw [Pi.add_apply, Pi.add_apply, hf₀ τ y hy, hg₀ τ y hy, add_zero]
    · simp only [Pi.add_apply]
      rw [hf₁ τ h y hy, hg₁ τ h y hy, mul_add]
    · simp only [Pi.add_apply]
      rw [hf₂ τ y a hy, hg₂ τ y a hy, mul_add]
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ => (mul_zero _).symm,
    fun _ _ _ _ => (mul_zero _).symm⟩
  smul_mem' := by
    rintro c f ⟨hf₀, hf₁, hf₂⟩
    refine ⟨fun τ y hy => ?_, fun τ h y hy => ?_, fun τ y a hy => ?_⟩
    · rw [Pi.smul_apply, Pi.smul_apply, hf₀ τ y hy, smul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [hf₁ τ h y hy, mul_left_comm]
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [hf₂ τ y a hy, mul_left_comm]

section Finiteness

variable {X : Type} [TopologicalSpace X]

/-- A compact, locally path-connected, semilocally simply connected space has finitely many
classes of flat bundles, for a finite group. -/
theorem finite_quotient_gaugeSetoid_univ [CompactSpace X] [R1Space X]
    [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X) [Finite G] :
    Finite (Quotient (gaugeSetoid (∅ : Set X) (Set.univ : Set (PathTransport X G)))) := by
  obtain ⟨s, hs, h⟩ := PathTransport.exists_finite_forall_exists_eq_gauge (G := G) hX
  have := hs.to_subtype
  refine Finite.of_surjective (fun σ : s =>
    (⟦⟨σ.1, Set.mem_univ σ.1⟩⟧ : Quotient (gaugeSetoid (∅ : Set X) Set.univ))) fun q => ?_
  induction q using Quotient.inductionOn with
  | _ ρ =>
    obtain ⟨σ, hσ, k, hk⟩ := h ρ.1
    exact ⟨⟨σ, hσ⟩, Quotient.sound ⟨k, fun _ hx => hx.elim, hk⟩⟩

/-- On a compact locally path-connected space a path transport with values in a finite group
has a positive finite number of automorphisms. -/
theorem natCard_gauge_stabilizer_pos [CompactSpace X] [LocallyPathConnectedSpace X] [Finite G]
    (B : Set X) (ρ : PathTransport X G) :
    0 < Nat.card {k : X → G // (∀ x ∈ B, k x = 1) ∧ ρ.gauge k = ρ} := by
  have := finite_gauge_stabilizer B ρ
  have : Nonempty {k : X → G // (∀ x ∈ B, k x = 1) ∧ ρ.gauge k = ρ} :=
    ⟨⟨fun _ => 1, fun _ _ => rfl, ρ.gauge_one⟩⟩
  exact Nat.card_pos

end Finiteness

section Hermitian

open BordismB

variable {d : ℕ} (α : (Fin (d + 1) → G) → Circle) (S : ClosedOrientedManifold d)

/-- A closed manifold has finitely many classes of flat bundles, for a finite group. -/
theorem finite_quotient_gaugeSetoid_closedOrientedManifold [Finite G] :
    Finite (Quotient
      (gaugeSetoid (∅ : Set S.carrier) (Set.univ : Set (PathTransport S.carrier G)))) :=
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 d) S.carrier
  finite_quotient_gaugeSetoid_univ
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 d) S.carrier)

/-- A fundamental cycle of the closed oriented manifold `S`, fixed once for all: every closed
oriented manifold has one.  The hermitian form of the state space is written on it, and has
the same value on every other fundamental cycle. -/
def stateCycle : singularChain S.carrier d :=
  (Manifold.exists_isFundamentalCycle_of_compactSpace S.orientation
    finrank_euclideanSpace_fin).choose

/-- The chain `stateCycle S` is a fundamental cycle of `S`. -/
theorem isFundamentalCycle_stateCycle :
    Manifold.IsFundamentalCycle S.orientation (stateCycle S) :=
  (Manifold.exists_isFundamentalCycle_of_compactSpace S.orientation
    finrank_euclideanSpace_fin).choose_spec

variable {α S}

/-- **A state is determined by its values on one path transport of every class and one
fundamental cycle.**  The gauge transformations carry these values to the other path transports
of the class, the boundaries to the other fundamental cycles, and a state vanishes on the other
chains. -/
theorem eq_zero_of_forall_out_apply_eq_zero {f : stateSubmodule α S}
    {y₀ : singularChain S.carrier d} (hy₀ : Manifold.IsFundamentalCycle S.orientation y₀)
    (h : ∀ c : Quotient
      (gaugeSetoid (∅ : Set S.carrier) (Set.univ : Set (PathTransport S.carrier G))),
        f.1 c.out.1 y₀ = 0) : f = 0 := by
  refine Subtype.ext (funext fun τ => funext fun y => ?_)
  change f.1 τ y = 0
  by_cases hy : Manifold.IsFundamentalCycle S.orientation y
  · let c : Quotient
        (gaugeSetoid (∅ : Set S.carrier) (Set.univ : Set (PathTransport S.carrier G))) :=
      ⟦⟨τ, Set.mem_univ τ⟩⟧
    obtain ⟨k, -, hk⟩ := Quotient.exact (Quotient.out_eq c)
    obtain ⟨a, ha⟩ := Manifold.IsFundamentalCycle.exists_boundary_eq_sub hy₀ hy
    have hk' : c.out.1.gauge k = τ := hk.symm
    have h₀ := h c
    have h₁ := f.2.2.1 c.out.1 k y₀ hy₀
    have h₂ := f.2.2.2 τ y₀ a hy₀
    rw [hk'] at h₁
    rw [ha, add_sub_cancel] at h₂
    simp_all
  · exact f.2.1 τ y hy

variable (α S)

/-- The hermitian form of the states of the closed oriented manifold `S`, for a finite group:
`(f, f') = ∑ conj (f τ y) * f' τ y / #Aut τ`, the sum over the classes of the path transports
`τ` on `S` under gauge transformations, where `y` is the fundamental cycle `stateCycle S`.  It is
conjugate linear in `f`, linear in `f'`, and positive definite. -/
@[instance_reducible]
def stateCore [Finite G] : InnerProductSpace.Core ℂ (stateSubmodule α S) where
  inner f f' :=
    bundleIntegral ∅ Set.univ fun τ => conj (f.1 τ (stateCycle S)) * f'.1 τ (stateCycle S)
  conj_inner_symm f f' := by
    have := finite_quotient_gaugeSetoid_closedOrientedManifold (G := G) S
    have := Fintype.ofFinite (Quotient
      (gaugeSetoid (∅ : Set S.carrier) (Set.univ : Set (PathTransport S.carrier G))))
    simp only [bundleIntegral, finsum_eq_sum_of_fintype, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [map_div₀, map_mul, Complex.conj_conj, map_natCast]
    ring
  re_inner_nonneg f := by
    have := finite_quotient_gaugeSetoid_closedOrientedManifold (G := G) S
    have := Fintype.ofFinite (Quotient
      (gaugeSetoid (∅ : Set S.carrier) (Set.univ : Set (PathTransport S.carrier G))))
    have e : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    simp only [bundleIntegral, finsum_eq_sum_of_fintype, map_sum]
    refine Finset.sum_nonneg fun c _ => ?_
    simp only [e, ← Complex.ofReal_natCast, ← Complex.ofReal_div, RCLike.re_to_complex,
      Complex.ofReal_re]
    positivity
  add_left f g f' := by
    have := finite_quotient_gaugeSetoid_closedOrientedManifold (G := G) S
    have := Fintype.ofFinite (Quotient
      (gaugeSetoid (∅ : Set S.carrier) (Set.univ : Set (PathTransport S.carrier G))))
    simp only [bundleIntegral, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Submodule.coe_add, Pi.add_apply, map_add]
    ring
  smul_left f f' r := by
    have := finite_quotient_gaugeSetoid_closedOrientedManifold (G := G) S
    have := Fintype.ofFinite (Quotient
      (gaugeSetoid (∅ : Set S.carrier) (Set.univ : Set (PathTransport S.carrier G))))
    simp only [bundleIntegral, finsum_eq_sum_of_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  definite f hf := by
    have := finite_quotient_gaugeSetoid_closedOrientedManifold (G := G) S
    have := Fintype.ofFinite (Quotient
      (gaugeSetoid (∅ : Set S.carrier) (Set.univ : Set (PathTransport S.carrier G))))
    have : LocallyPathConnectedSpace S.carrier :=
      ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 d) S.carrier
    have e : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    refine eq_zero_of_forall_out_apply_eq_zero (isFundamentalCycle_stateCycle S) fun c => ?_
    have hre := congrArg Complex.re hf
    simp only [bundleIntegral, finsum_eq_sum_of_fintype, Complex.re_sum, e,
      ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re, Complex.zero_re] at hre
    have hc := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => by positivity).1 hre c
      (Finset.mem_univ c)
    have hN := natCard_gauge_stabilizer_pos (∅ : Set S.carrier) c.out.1
    simp only [Set.mem_empty_iff_false, false_imp_iff, implies_true, true_and] at hN
    simp only [Set.mem_empty_iff_false, false_imp_iff, implies_true, true_and, div_eq_zero_iff,
      pow_eq_zero_iff, norm_eq_zero, Nat.cast_eq_zero, hN.ne', or_false, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true] at hc
    exact hc

end Hermitian

open BordismB in
/-- The **state space** `E(S)` of a closed oriented manifold `S` of dimension `d` in the gauge
theory with finite gauge group `G` twisted by a circle-valued `(d + 1)`-cocycle `α` of `G` (for
`d = 2`, Dijkgraaf–Witten theory), a hermitian vector space: the space `L²` of the invariant
sections of the hermitian line bundle which `α` gives over the flat `G`-bundles on `S`, that
is, the complex functions of the flat bundles that are invariant under the isomorphisms of
bundles up to the phases which `α` induces, with the inner product that integrates over the
bundles for the measure which gives a bundle the mass `1 / #Aut`.

A flat bundle with a point chosen in every fibre is given by its path transport `τ`, an element
of `G` for every path of `S`, multiplicative under concatenation and invariant under homotopy;
another choice of the points is a gauge transformation `h : S → G`, which changes the transport
`g` of a path from `x` to `x'` into `(h x)⁻¹ * g * h x'`.  A state is a function `f` of a path
transport `τ` and of a singular `d`-chain `y`, equal to `0` unless `y` is a fundamental cycle of
`S`, such that for every fundamental cycle `y`:

* `f (τ.gauge h) y = ⟨θ, y⟩ * f τ y` for every gauge transformation `h`, where `θ` is the
  `d`-cochain of the prism between `τ` and its gauge transform: on a singular `d`-simplex whose
  edges `01`, `12`, …, `(d - 1) d` have the transports `g₁`, …, `g_d` and at whose vertices `h`
  has the values `h₀`, …, `h_d`, its value is the product over `i = 0, …, d`, with the
  exponents `(-1) ^ i`, of
  `α (g₁, …, gᵢ, hᵢ, hᵢ⁻¹ gᵢ₊₁ hᵢ₊₁, …, h_(d-1)⁻¹ g_d h_d)`;
* `f τ (y + ∂a) = ⟨τ^*α, a⟩ * f τ y` for every singular `(d + 1)`-chain `a`, where `τ^*α` is the
  `(d + 1)`-cochain whose value on a singular simplex is `α` of the transports of `τ` along
  the edges `01`, `12`, …, `d (d + 1)`.

Here `⟨φ, z⟩` is the product of the values of the cochain `φ` on the simplices of the chain
`z`, with the coefficients as exponents.  For a fixed `τ` the functions of `y` with the second
property form the line of `τ`, and the first property says that `f` is invariant under the
changes of the points.  The classes of the path transports under gauge transformations are
the isomorphism classes of the flat bundles.

The inner product of two states is `(f, f') = ∑ conj (f τ y) * f' τ y / #Aut τ`, the sum over
the classes of the path transports `τ` under gauge transformations, where `#Aut τ` is the
number of the gauge transformations that leave `τ` unchanged and `y` is a fundamental cycle of
`S`; the norm is the square root of `(f, f)`.

See more: freed-quinn-finite-gauge-group p.11
See more: freed-quinn-finite-gauge-group p.6
See more: freed-quinn-finite-gauge-group p.40
Convention: bundles carry a point in every fibre and are given by their path transports, the classifying space being the nerve of `G`, whose cochains are the functions of tuples of group elements; the fundamental class enters through all singular cycles that represent it, a state being `0` on other chains; the inner product, conjugate linear in its first argument, is written on one fundamental cycle and one path transport of every class, and is the same on the others. -/
def StateSpace [Finite G] {d : ℕ} (α : (Fin (d + 1) → G) → Circle)
    (_hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (S : ClosedOrientedManifold d) : HermitianSpace :=
  @HermitianSpace.mk (stateSubmodule α S) (stateCore α S).toNormedAddCommGroup
    (InnerProductSpace.ofCore (stateCore α S).toCore)

namespace StateSpace

open BordismB

variable [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α} {S : ClosedOrientedManifold d}

/-- A state is a function of a path transport and a singular `d`-chain. -/
instance instCoeFun : CoeFun (StateSpace α hα S)
    fun _ => PathTransport S.carrier G → singularChain S.carrier d → ℂ :=
  ⟨fun f => Subtype.val (p := fun F => F ∈ stateSubmodule α S) f⟩

/-- The form `B` on the state space of the closed oriented manifold `S` is its **hermitian
form**: on every fundamental cycle `y` of `S`,
`B f f' = ∑ conj (f τ y) * f' τ y / #Aut τ`,
the sum over the classes of the path transports `τ` on `S` under gauge transformations, that
is, over the isomorphism classes of the flat `G`-bundles on `S`, where `#Aut τ` is the number of
the gauge transformations that leave `τ` unchanged, the number of the automorphisms of the
bundle.  The term of a class does not depend on the path transport taken in the class.

See more: freed-quinn-finite-gauge-group p.11
See more: freed-quinn-finite-gauge-group p.9
Convention: conjugate linear in the first argument; a relation, the states being evaluated on any fundamental cycle; in `bundleIntegral` a class with infinitely many automorphisms counts `0` and the sum is `0` if infinitely many classes count, which does not happen here, the group being finite and the manifold compact. -/
def IsInner (B : StateSpace α hα S → StateSpace α hα S → ℂ) : Prop :=
  ∀ y : singularChain S.carrier d, Manifold.IsFundamentalCycle S.orientation y →
    ∀ f f' : StateSpace α hα S,
      B f f' = bundleIntegral ∅ Set.univ fun τ => conj (f τ y) * f' τ y

end StateSpace

end FiniteGauge
