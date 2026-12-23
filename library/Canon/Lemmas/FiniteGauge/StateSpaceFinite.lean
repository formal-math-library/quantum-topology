/-
The state space of a closed surface is a finite-dimensional Hilbert space.
-/
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.FiniteGauge.GaugeStabilizerFinite
import Canon.Lemmas.FiniteGauge.RestrictionIntegral
import Canon.Lemmas.FiniteGauge.StateSpaceSections
import Canon.Lemmas.Manifold.ModelTopology
import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# The state space is a finite-dimensional Hilbert space

A closed surface has finitely many flat bundles with a finite group, up to isomorphism, each
with finitely many automorphisms, and it has a fundamental cycle, unique up to boundaries.  A
state is determined by its values at one fundamental cycle and one path transport in every
class, so the state space has finite dimension, and the sum over the classes of the products of
these values, weighted by the inverses of the numbers of automorphisms, is a positive definite
hermitian form: the hermitian form of the state space.

## Main results

* `FiniteGauge.StateSpace₃.finiteDimensional`: the state space of a closed oriented surface has
  finite dimension.
* `FiniteGauge.StateSpace₃.exists_core_isInner`: the hermitian form of the state space is an
  inner product.
-/

open AlgebraicTopology BordismB
open scoped ComplexConjugate Manifold

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G] {α : G → G → G → Circle} {hα : groupCohomology.IsMulCocycle₃B α}

/-- A closed oriented surface has finitely many flat bundles with a finite group, up to
isomorphism: the path transports fall into finitely many classes under gauge
transformations. -/
theorem finite_quotient_gaugeSetoid_empty_univ [Finite G] (S : ClosedOrientedManifold 2) :
    Finite (Quotient (gaugeSetoid (∅ : Set S.carrier)
      (Set.univ : Set (PathTransport S.carrier G)))) := by
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) S.carrier
  exact finite_quotient_gaugeSetoid_univ
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 2) S.carrier)

/-- A state that vanishes at one fundamental cycle on one path transport of every class under
gauge transformations is zero. -/
theorem StateSpace₃.eq_zero_of_forall_out {S : ClosedOrientedManifold 2}
    {y₀ : singularChain S.carrier 2} (hy₀ : Manifold.IsFundamentalCycle S.orientation y₀)
    (f : StateSpace₃ α hα S)
    (h : ∀ c : Quotient (gaugeSetoid (G := G) (∅ : Set S.carrier) Set.univ),
      f c.out.1 y₀ = 0) : f = 0 := by
  have h0 : ∀ τ : PathTransport S.carrier G, f τ y₀ = 0 := by
    intro τ
    obtain ⟨k, -, hk⟩ := Quotient.mk_out
      (s := gaugeSetoid (G := G) (∅ : Set S.carrier) Set.univ) ⟨τ, Set.mem_univ τ⟩
    have hk' : τ = (Quotient.mk (gaugeSetoid (G := G) (∅ : Set S.carrier) Set.univ)
        ⟨τ, Set.mem_univ τ⟩).out.1.gauge k := hk
    rw [hk', f.2.2.1 _ k y₀ hy₀, h, mul_zero]
  apply Subtype.ext
  funext τ y
  change f τ y = 0
  by_cases hy : Manifold.IsFundamentalCycle S.orientation y
  · obtain ⟨a, ha⟩ := S.exists_boundary_eq_sub hy₀ hy
    have hya : y = y₀ + singularChainBoundary S.carrier 3 a := by
      rw [ha]
      abel
    rw [hya, f.2.2.2 τ y₀ a hy₀, h0, mul_zero]
  · exact f.2.1 τ y hy

/-- **The state space of a closed oriented surface has finite dimension.** -/
theorem StateSpace₃.finiteDimensional [Finite G] (S : ClosedOrientedManifold 2) :
    FiniteDimensional ℂ (StateSpace₃ α hα S) := by
  obtain ⟨y₀, hy₀⟩ := S.exists_isFundamentalCycle
  have := finite_quotient_gaugeSetoid_empty_univ (G := G) S
  let L : StateSpace₃ α hα S →ₗ[ℂ]
      (Quotient (gaugeSetoid (G := G) (∅ : Set S.carrier) Set.univ) → ℂ) :=
    { toFun := fun f c => f c.out.1 y₀
      map_add' := fun f g => rfl
      map_smul' := fun r f => rfl }
  refine FiniteDimensional.of_injective L ((injective_iff_map_eq_zero L).2 fun f hf => ?_)
  exact StateSpace₃.eq_zero_of_forall_out hy₀ f fun c => congrFun hf c

/-- The number of automorphisms of a flat bundle on a compact surface with a finite group is
positive. -/
theorem card_stabilizer_pos [Finite G] (S : ClosedOrientedManifold 2)
    (ρ : PathTransport S.carrier G) :
    0 < Nat.card {k : S.carrier → G // (∀ x ∈ (∅ : Set S.carrier), k x = 1) ∧ ρ.gauge k = ρ} := by
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) S.carrier
  have : Finite {k : S.carrier → G // (∀ x ∈ (∅ : Set S.carrier), k x = 1) ∧ ρ.gauge k = ρ} :=
    finite_gauge_stabilizer ∅ ρ
  have : Nonempty {k : S.carrier → G // (∀ x ∈ (∅ : Set S.carrier), k x = 1) ∧ ρ.gauge k = ρ} :=
    ⟨⟨fun _ => 1, fun _ _ => rfl, ρ.gauge_one⟩⟩
  exact Nat.card_pos

/-- The product of the conjugate of a point of the circle with the point is `1`. -/
theorem conj_circle_mul (z : Circle) : conj (z : ℂ) * (z : ℂ) = 1 := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]

/-- The products of the values of two states at a path transport are the same on all
fundamental cycles. -/
theorem StateSpace₃.conj_mul_eq_of_isFundamentalCycle {S : ClosedOrientedManifold 2}
    {y₀ y : singularChain S.carrier 2} (hy₀ : Manifold.IsFundamentalCycle S.orientation y₀)
    (hy : Manifold.IsFundamentalCycle S.orientation y) (f f' : StateSpace₃ α hα S)
    (τ : PathTransport S.carrier G) : conj (f τ y) * f' τ y = conj (f τ y₀) * f' τ y₀ := by
  obtain ⟨a, ha⟩ := S.exists_boundary_eq_sub hy₀ hy
  have hya : y = y₀ + singularChainBoundary S.carrier 3 a := by
    rw [ha]
    abel
  rw [hya, f.2.2.2 τ y₀ a hy₀, f'.2.2.2 τ y₀ a hy₀, map_mul]
  calc conj (chainPhase (τ.cochain₃ α) a : ℂ) * conj (f τ y₀) *
        ((chainPhase (τ.cochain₃ α) a : ℂ) * f' τ y₀)
      = conj (chainPhase (τ.cochain₃ α) a : ℂ) * (chainPhase (τ.cochain₃ α) a : ℂ) *
          (conj (f τ y₀) * f' τ y₀) := by ring
    _ = conj (f τ y₀) * f' τ y₀ := by rw [conj_circle_mul, one_mul]

/-- **The hermitian form of the state space is an inner product.** -/
theorem StateSpace₃.exists_core_isInner [Finite G] (S : ClosedOrientedManifold 2) :
    ∃ c : InnerProductSpace.Core ℂ (StateSpace₃ α hα S), StateSpace₃.IsInner c.inner := by
  classical
  obtain ⟨y₀, hy₀⟩ := S.exists_isFundamentalCycle
  have := finite_quotient_gaugeSetoid_empty_univ (G := G) S
  have : Fintype (Quotient (gaugeSetoid (G := G) (∅ : Set S.carrier) Set.univ)) :=
    Fintype.ofFinite _
  have hB : ∀ f f' : StateSpace₃ α hα S,
      bundleIntegral ∅ Set.univ (fun τ => conj (f τ y₀) * f' τ y₀) =
        ∑ c : Quotient (gaugeSetoid (G := G) (∅ : Set S.carrier) Set.univ),
          conj (f c.out.1 y₀) * f' c.out.1 y₀ /
            (Nat.card {k : S.carrier → G //
              (∀ x ∈ (∅ : Set S.carrier), k x = 1) ∧ c.out.1.gauge k = c.out.1} : ℂ) :=
    fun f f' => finsum_eq_sum_of_fintype _
  have hpos : ∀ c : Quotient (gaugeSetoid (G := G) (∅ : Set S.carrier) Set.univ),
      (0 : ℝ) < (Nat.card {k : S.carrier → G //
        (∀ x ∈ (∅ : Set S.carrier), k x = 1) ∧ c.out.1.gauge k = c.out.1} : ℝ) :=
    fun c => Nat.cast_pos.2 (card_stabilizer_pos S c.out.1)
  have hterm : ∀ (f : StateSpace₃ α hα S)
      (c : Quotient (gaugeSetoid (G := G) (∅ : Set S.carrier) Set.univ)),
      conj (f c.out.1 y₀) * f c.out.1 y₀ /
          (Nat.card {k : S.carrier → G //
            (∀ x ∈ (∅ : Set S.carrier), k x = 1) ∧ c.out.1.gauge k = c.out.1} : ℂ) =
        ((‖f c.out.1 y₀‖ ^ 2 / (Nat.card {k : S.carrier → G //
          (∀ x ∈ (∅ : Set S.carrier), k x = 1) ∧ c.out.1.gauge k = c.out.1} : ℝ) : ℝ) : ℂ) := by
    intro f c
    rw [Complex.conj_mul']
    push_cast
    rfl
  refine ⟨{ toCore := { toInner := ⟨fun f f' =>
      bundleIntegral ∅ Set.univ fun τ => conj (f τ y₀) * f' τ y₀⟩
                        conj_inner_symm := ?_
                        re_inner_nonneg := ?_
                        add_left := ?_
                        smul_left := ?_ }
            definite := ?_ }, ?_⟩
  · intro x y
    change conj (bundleIntegral ∅ Set.univ fun τ => conj (y τ y₀) * x τ y₀) =
      bundleIntegral ∅ Set.univ fun τ => conj (x τ y₀) * y τ y₀
    rw [hB, hB, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_div₀, map_mul, Complex.conj_conj, Complex.conj_natCast, mul_comm]
  · intro x
    change 0 ≤ RCLike.re (bundleIntegral ∅ Set.univ fun τ => conj (x τ y₀) * x τ y₀)
    rw [hB, map_sum]
    refine Finset.sum_nonneg fun c _ => ?_
    rw [hterm x c]
    exact div_nonneg (sq_nonneg _) (hpos c).le
  · intro x y z
    change (bundleIntegral ∅ Set.univ fun τ => conj ((x + y) τ y₀) * z τ y₀) =
      (bundleIntegral ∅ Set.univ fun τ => conj (x τ y₀) * z τ y₀) +
        bundleIntegral ∅ Set.univ fun τ => conj (y τ y₀) * z τ y₀
    rw [hB, hB, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    change conj (x c.out.1 y₀ + y c.out.1 y₀) * z c.out.1 y₀ / _ = _
    rw [map_add]
    ring
  · intro x y r
    change (bundleIntegral ∅ Set.univ fun τ => conj ((r • x) τ y₀) * y τ y₀) =
      conj r * bundleIntegral ∅ Set.univ fun τ => conj (x τ y₀) * y τ y₀
    rw [hB, hB, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    change conj (r * x c.out.1 y₀) * y c.out.1 y₀ / _ = _
    rw [map_mul]
    ring
  · intro x hx
    change (bundleIntegral ∅ Set.univ fun τ => conj (x τ y₀) * x τ y₀) = 0 at hx
    rw [hB] at hx
    have hre := congrArg Complex.re hx
    rw [Complex.re_sum, Complex.zero_re] at hre
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => by
      rw [hterm x c, Complex.ofReal_re]
      exact div_nonneg (sq_nonneg _) (hpos c).le).1 hre
    refine eq_zero_of_forall_out hy₀ x fun c => ?_
    have h1 := hz c (Finset.mem_univ c)
    rw [hterm x c, Complex.ofReal_re, div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)
    · exact absurd h1 (hpos c).ne'
  · intro y hy f f'
    change (bundleIntegral ∅ Set.univ fun τ => conj (f τ y₀) * f' τ y₀) =
      bundleIntegral ∅ Set.univ fun τ => conj (f τ y) * f' τ y
    exact congrArg (bundleIntegral ∅ Set.univ)
      (funext fun τ => (StateSpace₃.conj_mul_eq_of_isFundamentalCycle hy₀ hy f f' τ).symm)

end FiniteGauge
