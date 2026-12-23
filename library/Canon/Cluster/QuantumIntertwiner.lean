/-
The Schrödinger operators and intertwiners of quantum cluster varieties.
-/
import Canon.Analysis.UnitaryGroup.FunctionalCalculus
import Canon.Analysis.UnitaryGroup.Schrodinger
import Canon.Cluster.SaturatedModularGroup
import Canon.Lemmas.Analysis.UnitaryGroup.Schrodinger
import Canon.Lemmas.Cluster.QuantumIntertwiner
import Canon.StateIntegral.FockGoncharovLine

/-!
# Intertwiners of quantum cluster varieties

A feed `(I, ε, d)` has the Hilbert space `L²(A⁺) = L²(ℝ^I)` in the logarithms `a_p` of the positive
coordinates of its `A`-torus. Fock and Goncharov let the logarithms of the generators of the
quantum double act by `x_p = πi ħ_p ∂/∂a_p - ∑ ε_pq a_q` and `b_p = 2 a_p`, with `ħ_p = ħ / d_p`.
A mutation gives an operator from the space of the mutated feed to that of the feed, and a feed
cluster transformation their composite in the reversed order.

## Main definitions

* `Cluster.RationalFeed.xGroup`, `Cluster.RationalFeed.oppositeXGroup`: the groups of the
  self-adjoint operators `x_p` and `x̃_p`.
* `Cluster.RationalFeed.logMutationPrime`: the monomial part of a mutation in logarithms.
* `Cluster.RationalFeed.mutationIntertwiner`, `Cluster.relabelling`: the elementary operators.
* `Cluster.quantumIntertwiner`: the operator of a feed cluster transformation.
-/

noncomputable section

open CategoryTheory MeasureTheory

namespace Cluster

universe u

section Reindex

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The operator of a relabelling `σ` of coordinates: it takes a function `h` on `ℝ^J` to the
function `a ↦ h (a ∘ σ⁻¹)` on `ℝ^I`.

See more: fock-goncharov-quantum-dilogarithm p.35 -/
def relabelling (σ : I ≃ J) : Schrodinger.L2 J →L[ℂ] Schrodinger.L2 I :=
  (Lp.compMeasurePreservingₗᵢ ℂ (MeasurableEquiv.arrowCongr' σ (.refl ℝ))
    (volume_preserving_arrowCongr' σ _ (.id volume))).toContinuousLinearMap

end Reindex

namespace RationalFeed

variable {I : Type*} [Fintype I]

/-- The linear form `a ↦ ∑ ε_pq a_q`, the logarithm of the monomial `p^* X_p`. -/
def logMonomial (f : RationalFeed I) (p : I) : (I → ℝ) →L[ℝ] ℝ :=
  ∑ q, (f.ε p q : ℝ) • ContinuousLinearMap.proj q

/-- The linear form `α⁻_p = ∑ [-ε_pq]₊ a_q`. -/
def logMonomialMinus (f : RationalFeed I) (p : I) : (I → ℝ) →L[ℝ] ℝ :=
  ∑ q, ((max (-f.ε p q) 0 : ℤ) : ℝ) • ContinuousLinearMap.proj q

variable [DecidableEq I]

/-- The unitary group `exp (i t x_p)` of the operator `x_p = πi ħ_p ∂/∂a_p - ∑ ε_pq a_q` of a
feed, where `ħ_p = ħ / d_p`: it takes `h` to `a ↦ exp (-i t ∑ ε_pq a_q) h (a - π ħ_p t e_p)`.

See more: fock-goncharov-quantum-dilogarithm p.34
Convention: the realisation (78) of the canonical representation, unitarily equivalent to (68); in it the monomial part of a mutation intertwines the generators by plain pull-back. -/
def xGroup (f : RationalFeed I) (ħ : ℝ) (p : I) (t : ℝ) :
    Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I :=
  Schrodinger.phase ⟨fun a => -t * f.logMonomial p a, by fun_prop⟩ *
    Schrodinger.translation (Pi.single p (-t * (Real.pi * (ħ / f.d p))))

/-- The unitary group `exp (i t x̃_p)` of the operator `x̃_p = x_p + ∑ ε_pq b_q` of a feed, with
`b_q = 2 a_q`: it takes `h` to `a ↦ exp (i t ∑ ε_pq a_q) h (a - π ħ_p t e_p)`. These operators
commute with the operators `x_q`.

See more: fock-goncharov-quantum-dilogarithm p.33
Convention: formula (69) in the realisation (78). -/
def oppositeXGroup (f : RationalFeed I) (ħ : ℝ) (p : I) (t : ℝ) :
    Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I :=
  Schrodinger.phase ⟨fun a => t * f.logMonomial p a, by fun_prop⟩ *
    Schrodinger.translation (Pi.single p (-t * (Real.pi * (ħ / f.d p))))

theorem logMonomial_single (f : RationalFeed I) (p : I) (x : ℝ) :
    f.logMonomial p (Pi.single p x) = 0 := by
  simp [logMonomial, Pi.single_apply, f.exchange_self]

/-- The operators `x_p` generate unitary groups. -/
theorem unitaryGroup_xGroup (f : RationalFeed I) (ħ : ℝ) (p : I) :
    UnitaryGroup (f.xGroup ħ p) := by
  have h := Schrodinger.unitaryGroup_phase_translation (-f.logMonomial p)
    (Pi.single p (-(Real.pi * (ħ / f.d p)))) 0
    (by rw [neg_apply, logMonomial_single, neg_zero, mul_zero])
  refine (funext fun t => ?_ : _ = f.xGroup ħ p) ▸ h
  rw [xGroup, ← Pi.single_smul, smul_eq_mul]
  congr 2
  · ext a
    simp
  · congr 1
    ring

/-- The operators `x̃_p` generate unitary groups. -/
theorem unitaryGroup_oppositeXGroup (f : RationalFeed I) (ħ : ℝ) (p : I) :
    UnitaryGroup (f.oppositeXGroup ħ p) := by
  have h := Schrodinger.unitaryGroup_phase_translation (f.logMonomial p)
    (Pi.single p (-(Real.pi * (ħ / f.d p)))) 0 (by rw [logMonomial_single, mul_zero])
  refine (funext fun t => ?_ : _ = f.oppositeXGroup ħ p) ▸ h
  rw [oppositeXGroup, ← Pi.single_smul, smul_eq_mul]
  congr 2
  · ext a
    simp
  · congr 1
    ring

/-- The monomial part `μ'_k` of the mutation of the `A`-torus in the direction `k`, in logarithmic
coordinates: the linear map `a ↦ a'` with `a'_i = a_i` for `i ≠ k` and `a'_k = α⁻_k - a_k`, where
`α⁻_k = ∑ [-ε_kj]₊ a_j`.

See more: fock-goncharov-quantum-dilogarithm p.34 -/
def logMutationPrime (f : RationalFeed I) (k : I) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun a := Function.update a k (f.logMonomialMinus k a - a k)
  map_add' a b := by
    ext j
    rcases eq_or_ne j k with rfl | hj
    · simp only [map_add, Function.update_self, Pi.add_apply]
      ring
    · simp [hj]
  map_smul' c a := by
    ext j
    rcases eq_or_ne j k with rfl | hj
    · simp only [map_smul, smul_eq_mul, Function.update_self, Pi.smul_apply, RingHom.id_apply]
      ring
    · simp [hj]

theorem logMutationPrime_involutive (f : RationalFeed I) (k : I) :
    Function.Involutive (f.logMutationPrime k) := by
  intro a
  have h : ∀ x, f.logMonomialMinus k (Function.update a k x) = f.logMonomialMinus k a := fun x => by
    simp only [logMonomialMinus, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rcases eq_or_ne q k with rfl | hq
    · simp [f.exchange_self]
    · simp [hq]
  change Function.update (Function.update a k (f.logMonomialMinus k a - a k)) k
    (f.logMonomialMinus k (Function.update a k (f.logMonomialMinus k a - a k)) -
      Function.update a k (f.logMonomialMinus k a - a k) k) = a
  simp [h]

variable {J : Type*} [Fintype J]

/-- The operator `K'` of a mutation in the direction `k` with bijection `μ` of the index sets:
the pull-back along the monomial part of the mutation. -/
def mutationPullback (f : RationalFeed I) (k : I) (μ : I ≃ J) :
    Schrodinger.L2 J →L[ℂ] Schrodinger.L2 I :=
  (Lp.compMeasurePreservingₗᵢ ℂ (f.logMutationPrime k)
    (LinearMap.measurePreserving_volume_of_involutive
      (f.logMutationPrime_involutive k))).toContinuousLinearMap ∘L relabelling μ

/-- The operator `K♯ = Φ^(ħ_k)(x_k) Φ^(ħ_k)(x̃_k)⁻¹` with `ħ_k = ħ / d_k`. -/
def dilogFactor (f : RationalFeed I) (ħ : ℝ) (k : I) :
    Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I :=
  UnitaryGroup.functionalCalculus (U := f.xGroup ħ k) (f.unitaryGroup_xGroup ħ k)
      (Complex.fockGoncharovPhiLine (ħ / f.d k)) *
    UnitaryGroup.functionalCalculus (U := f.oppositeXGroup ħ k) (f.unitaryGroup_oppositeXGroup ħ k)
      (star (Complex.fockGoncharovPhiLine (ħ / f.d k)))

/-- The intertwiner `K = K♯ ∘ K'` of the mutation of a feed in the direction `k`, with bijection
`μ` of the index sets, from the space of the mutated feed to that of the feed: `K'` is the
pull-back along `Cluster.RationalFeed.logMutationPrime` and `K♯` is the ratio
`Φ^(ħ_k)(x_k) Φ^(ħ_k)(x̃_k)⁻¹`, `ħ_k = ħ / d_k`.

See more: fock-goncharov-quantum-dilogarithm p.34
Convention: ħ > 0, else Φ is the constant 1. x_k and x̃_k are those of the realisation (78) of this page, where the pull-back K' along (73) carries each mutated generator to its monomial image. In (68) it does not, and K is this operator conjugated by the two feeds' quadratic phases. |Φ| = 1 on ℝ, so Φ⁻¹ = Φ̄. -/
def mutationIntertwiner (f : RationalFeed I) (ħ : ℝ) (k : I) (μ : I ≃ J) :
    Schrodinger.L2 J →L[ℂ] Schrodinger.L2 I :=
  f.dilogFactor ħ k ∘L f.mutationPullback k μ

end RationalFeed

attribute [local instance] FintypeCat.fintype

/-- The Hilbert space `L²(A⁺)` of a feed: `L²` of the space `ℝ^I` of the logarithms of the positive
coordinates of its `A`-torus, for the Lebesgue measure.

See more: fock-goncharov-quantum-dilogarithm p.32 -/
abbrev IndexedFeed.L2 (f : IndexedFeed.{u}) : Type u :=
  Schrodinger.L2 f.1

open Classical in
/-- The operator of a letter: `Cluster.relabelling` for a feed isomorphism and
`Cluster.RationalFeed.mutationIntertwiner` for a mutation. -/
def FeedStep.intertwiner (ħ : ℝ) {f g : IndexedFeed.{u}} :
    FeedStep f g → (Schrodinger.L2 g.1 →L[ℂ] Schrodinger.L2 f.1)
  | .inl σ => relabelling σ.1
  | .inr kμ => f.2.mutationIntertwiner ħ kμ.1.1 kμ.1.2

/-- The operator `K_c` of a feed cluster transformation `c` from `f` to `g`, from the space of `g`
to that of `f`: the composite of the operators of its mutations and feed isomorphisms in the
reversed order, so that `K` of `c₁` followed by `c₂` is `K_{c₁} K_{c₂}`.

See more: fock-goncharov-quantum-dilogarithm p.35
Convention: ħ > 0 as in the source; for ħ ≤ 0, outside the domain, each mutation gives only its pull-back, Φ being the constant 1 there. -/
def quantumIntertwiner (ħ : ℝ) {f : IndexedFeed.{u}} : {g : IndexedFeed.{u}} →
    Quiver.Path f g → (Schrodinger.L2 g.1 →L[ℂ] Schrodinger.L2 f.1)
  | _, .nil => ContinuousLinearMap.id ℂ _
  | _, .cons c e => quantumIntertwiner ħ c ∘L FeedStep.intertwiner ħ e

end Cluster
