/-
The state space of a disjoint union is the tensor product; the state space of the empty surface.
-/
import Canon.Bordism.DisjointUnion
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.Manifold.FundamentalCycleSum
import Canon.Lemmas.FiniteGauge.BundleIntegral
import Canon.Lemmas.FiniteGauge.BundleIntegralSum
import Canon.Lemmas.FiniteGauge.StateSpaceFinite
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The state space of a disjoint union

A flat bundle on a disjoint union of two surfaces is a pair of flat bundles, and a fundamental
cycle is a sum of fundamental cycles of the two surfaces.  The product of a state of the first
surface and a state of the second is a state of the disjoint union, and every state of the
disjoint union is a sum of such products: the state space of a disjoint union is the tensor
product of the state spaces.  The state space of the empty surface is the line of the
constants.

## Main definitions

* `FiniteGauge.StateSpace₃.tensorEquiv α hα S₁ S₂`: the tensor product of the state spaces of
  `S₁` and `S₂` is the state space of their disjoint union.
* `FiniteGauge.StateSpace₃.unitEquiv α hα`: the complex numbers are the state space of the empty
  surface.
-/

open AlgebraicTopology BordismB
open scoped TensorProduct

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The chain of a disjoint union made of a chain of the first summand and a chain of the
second. -/
def sumChainMap (n : ℕ) :
    singularChain X n × singularChain Y n →ₗ[ℤ] singularChain (X ⊕ Y) n :=
  (singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y))).coprod
    (singularChainPush n (ContinuousMap.sumInr : C(Y, X ⊕ Y)))

/-- The chain made of a chain of the first summand and a chain of the second is the sum of
their images. -/
theorem sumChainMap_apply (n : ℕ) (a : singularChain X n) (b : singularChain Y n) :
    sumChainMap n (a, b) = singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y)) a +
      singularChainPush n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) b :=
  rfl

/-- A chain of a disjoint union determines its parts in the two summands. -/
theorem sumChainMap_injective (n : ℕ) :
    Function.Injective (sumChainMap n : singularChain X n × singularChain Y n → _) := by
  refine (injective_iff_map_eq_zero (sumChainMap (X := X) (Y := Y) n)).2 ?_
  rintro ⟨a, b⟩ h
  rw [sumChainMap_apply] at h
  have h1 : singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y)) a ∈
      singularChainsIn (X ⊕ Y) (Set.range Sum.inl) n :=
    singularChainPush_mem_singularChainsIn_of_forall n ContinuousMap.sumInl
      (T := Set.range Sum.inl) (fun x => ⟨x, rfl⟩) a
  have h2 : singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y)) a ∈
      singularChainsIn (X ⊕ Y) (Set.range Sum.inr) n := by
    rw [eq_neg_of_add_eq_zero_left h]
    exact Submodule.neg_mem _ (singularChainPush_mem_singularChainsIn_of_forall n
      ContinuousMap.sumInr (T := Set.range Sum.inr) (fun y => ⟨y, rfl⟩) b)
  have h3 := eq_zero_of_mem_singularChainsIn_of_disjoint
    Set.isCompl_range_inl_range_inr.disjoint h1 h2
  have ha : a = 0 := by
    apply singularChainPush_injective n (f := (ContinuousMap.sumInl : C(X, X ⊕ Y)))
      Sum.inl_injective
    rw [h3, map_zero]
  rw [h3, zero_add] at h
  have hb : b = 0 := by
    apply singularChainPush_injective n (f := (ContinuousMap.sumInr : C(Y, X ⊕ Y)))
      Sum.inr_injective
    rw [h, map_zero]
  exact Prod.mk_eq_zero.2 ⟨ha, hb⟩

/-- Every chain of a disjoint union is made of a chain of the first summand and a chain of the
second. -/
theorem sumChainMap_surjective (n : ℕ) :
    Function.Surjective (sumChainMap n : singularChain X n × singularChain Y n → _) := by
  intro c
  have hc : c ∈ singularChainsIn (X ⊕ Y) (Set.range Sum.inl ∪ Set.range Sum.inr) n := by
    rw [Set.range_inl_union_range_inr]
    exact mem_singularChainsIn_univ c
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := exists_add_of_mem_singularChainsIn_union_of_disjoint
    isOpen_range_inl isOpen_range_inr Set.isCompl_range_inl_range_inr.disjoint hc
  obtain ⟨a, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding
    (f := (ContinuousMap.sumInl : C(X, X ⊕ Y))) Topology.IsEmbedding.inl hc₁
  obtain ⟨b, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding
    (f := (ContinuousMap.sumInr : C(Y, X ⊕ Y))) Topology.IsEmbedding.inr hc₂
  exact ⟨(a, b), rfl⟩

/-- The chains of a disjoint union are the pairs of a chain of the first summand and a chain of
the second. -/
def sumChainEquiv (n : ℕ) :
    (singularChain X n × singularChain Y n) ≃ₗ[ℤ] singularChain (X ⊕ Y) n :=
  LinearEquiv.ofBijective (sumChainMap n) ⟨sumChainMap_injective n, sumChainMap_surjective n⟩

/-- The parts of the sum of the images of two chains are the two chains. -/
theorem sumChainEquiv_symm_apply (n : ℕ) (a : singularChain X n) (b : singularChain Y n) :
    (sumChainEquiv n).symm (singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y)) a +
      singularChainPush n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) b) = (a, b) :=
  (sumChainEquiv n).symm_apply_apply (a, b)

/-- A chain of a disjoint union is the sum of the images of its two parts. -/
theorem singularChainPush_sumChainEquiv_symm (n : ℕ) (c : singularChain (X ⊕ Y) n) :
    singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y)) ((sumChainEquiv n).symm c).1 +
      singularChainPush n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) ((sumChainEquiv n).symm c).2 =
      c :=
  (sumChainEquiv n).apply_symm_apply c

end AlgebraicTopology

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M M' : Type} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H M']
  [IsManifold I 1 M] [IsManifold I 1 M']

/-- The sum of the images of two chains is a fundamental cycle of a disjoint union exactly when
the two chains are fundamental cycles of the summands. -/
theorem isFundamentalCycle_sum_iff {o : Orientation I M} {o' : Orientation I M'} {n : ℕ}
    {z₁ : singularChain M n} {z₂ : singularChain M' n} :
    IsFundamentalCycle (o.sum o')
        (singularChainPush n (ContinuousMap.sumInl : C(M, M ⊕ M')) z₁ +
          singularChainPush n (ContinuousMap.sumInr : C(M', M ⊕ M')) z₂) ↔
      IsFundamentalCycle o z₁ ∧ IsFundamentalCycle o' z₂ := by
  refine ⟨fun h => ?_, fun h => h.1.sum h.2⟩
  obtain ⟨w₁, w₂, h1, h2, h3⟩ := h.exists_sum
  have h4 : (z₁, z₂) = (w₁, w₂) := sumChainMap_injective n h3
  rw [Prod.mk.injEq] at h4
  rw [h4.1, h4.2]
  exact ⟨h1, h2⟩

end Manifold

namespace PathTransport

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {G : Type*} [Group G]

/-- The restriction to the first summand of the path transport of a disjoint union made of two
path transports is the first of them. -/
theorem sum_comap_sumInl (τ₁ : PathTransport X G) (τ₂ : PathTransport Y G) :
    (sum τ₁ τ₂).comap (ContinuousMap.sumInl : C(X, X ⊕ Y)) = τ₁ :=
  sum_comap_inl τ₁ τ₂

/-- The restriction to the second summand of the path transport of a disjoint union made of two
path transports is the second of them. -/
theorem sum_comap_sumInr (τ₁ : PathTransport X G) (τ₂ : PathTransport Y G) :
    (sum τ₁ τ₂).comap (ContinuousMap.sumInr : C(Y, X ⊕ Y)) = τ₂ :=
  sum_comap_inr τ₁ τ₂

end PathTransport

namespace FiniteGauge

variable {G : Type*} [Group G] {α : G → G → G → Circle} {hα : groupCohomology.IsMulCocycle₃B α}
  {S₁ S₂ : ClosedOrientedManifold 2}

section StateFun

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The value of the prism cochain of a gauge transformation of a disjoint union on a chain is
the product of the values of the prism cochains of the two summands on the parts of the
chain. -/
theorem chainPhase_prism₃_sum (τ : PathTransport (X ⊕ Y) G) (h : X ⊕ Y → G)
    (y₁ : singularChain X 2) (y₂ : singularChain Y 2) :
    chainPhase (τ.prism₃ α h)
        (singularChainPush 2 (ContinuousMap.sumInl : C(X, X ⊕ Y)) y₁ +
          singularChainPush 2 (ContinuousMap.sumInr : C(Y, X ⊕ Y)) y₂) =
      chainPhase ((τ.comap ContinuousMap.sumInl).prism₃ α
          (h ∘ (ContinuousMap.sumInl : C(X, X ⊕ Y)))) y₁ *
        chainPhase ((τ.comap ContinuousMap.sumInr).prism₃ α
          (h ∘ (ContinuousMap.sumInr : C(Y, X ⊕ Y)))) y₂ := by
  rw [chainPhase_add_right, chainPhase_singularChainPush, chainPhase_singularChainPush]
  rfl

/-- The value of the cochain of a path transport of a disjoint union on a chain is the product
of the values of the cochains of its restrictions on the parts of the chain. -/
theorem chainPhase_cochain₃_sum (τ : PathTransport (X ⊕ Y) G)
    (a₁ : singularChain X 3) (a₂ : singularChain Y 3) :
    chainPhase (τ.cochain₃ α)
        (singularChainPush 3 (ContinuousMap.sumInl : C(X, X ⊕ Y)) a₁ +
          singularChainPush 3 (ContinuousMap.sumInr : C(Y, X ⊕ Y)) a₂) =
      chainPhase ((τ.comap ContinuousMap.sumInl).cochain₃ α) a₁ *
        chainPhase ((τ.comap ContinuousMap.sumInr).cochain₃ α) a₂ := by
  rw [chainPhase_add_right, chainPhase_singularChainPush, chainPhase_singularChainPush]
  rfl

/-- The laws of a state, for a function of the path transports and `2`-chains of a space and a
set `P` of chains in the role of the fundamental cycles: the function vanishes outside `P`,
and on `P` it transforms by the prism cochain under gauge transformations and by the cochain
of the path transport under a change of the chain by a boundary. -/
def IsStateFun (α : G → G → G → Circle) (P : singularChain X 2 → Prop)
    (f : PathTransport X G → singularChain X 2 → ℂ) : Prop :=
  (∀ τ y, ¬ P y → f τ y = 0) ∧
    (∀ τ (h : X → G) y, P y → f (τ.gauge h) y = (chainPhase (τ.prism₃ α h) y : ℂ) * f τ y) ∧
    ∀ τ y (a : singularChain X 3), P y →
      f τ (y + singularChainBoundary X 3 a) = (chainPhase (τ.cochain₃ α) a : ℂ) * f τ y

/-- The states of a surface are the functions with the laws of a state for its fundamental
cycles. -/
theorem mem_stateSubmodule_iff {S : ClosedOrientedManifold 2}
    {f : PathTransport S.carrier G → singularChain S.carrier 2 → ℂ} :
    f ∈ stateSubmodule₃ α S ↔ IsStateFun α (Manifold.IsFundamentalCycle S.orientation) f :=
  Iff.rfl

/-- The zero function has the laws of a state. -/
theorem isStateFun_zero (P : singularChain X 2 → Prop) :
    IsStateFun α P (0 : PathTransport X G → singularChain X 2 → ℂ) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => (mul_zero _).symm, fun _ _ _ _ => (mul_zero _).symm⟩

/-- The product of a function of the path transports and chains of `X` and such a function of
`Y`, as a function on the disjoint union: its value at a path transport and a chain is the
product of the values at the restrictions and at the parts of the chain. -/
def prodFun (f₁ : PathTransport X G → singularChain X 2 → ℂ)
    (f₂ : PathTransport Y G → singularChain Y 2 → ℂ) :
    PathTransport (X ⊕ Y) G → singularChain (X ⊕ Y) 2 → ℂ :=
  fun τ y =>
    f₁ (τ.comap ContinuousMap.sumInl) ((sumChainEquiv 2).symm y).1 *
      f₂ (τ.comap ContinuousMap.sumInr) ((sumChainEquiv 2).symm y).2

/-- The value of the product of two functions at the sum of the images of two chains. -/
theorem prodFun_apply (f₁ : PathTransport X G → singularChain X 2 → ℂ)
    (f₂ : PathTransport Y G → singularChain Y 2 → ℂ) (τ : PathTransport (X ⊕ Y) G)
    (y₁ : singularChain X 2) (y₂ : singularChain Y 2) :
    prodFun f₁ f₂ τ
        (singularChainPush 2 (ContinuousMap.sumInl : C(X, X ⊕ Y)) y₁ +
          singularChainPush 2 (ContinuousMap.sumInr : C(Y, X ⊕ Y)) y₂) =
      f₁ (τ.comap ContinuousMap.sumInl) y₁ * f₂ (τ.comap ContinuousMap.sumInr) y₂ := by
  unfold prodFun
  rw [sumChainEquiv_symm_apply]

/-- Every chain of a disjoint union is the sum of the images of a chain of the first summand
and a chain of the second. -/
theorem exists_eq_singularChainPush_add (n : ℕ) (y : singularChain (X ⊕ Y) n) :
    ∃ (y₁ : singularChain X n) (y₂ : singularChain Y n),
      y = singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y)) y₁ +
        singularChainPush n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) y₂ :=
  ⟨_, _, (singularChainPush_sumChainEquiv_symm n y).symm⟩

/-- The sum of the images of two chains, changed by the boundary of the sum of the images of
two chains, is the sum of the images of the changed chains. -/
theorem singularChainPush_add_boundary (y₁ : singularChain X 2) (y₂ : singularChain Y 2)
    (a₁ : singularChain X 3) (a₂ : singularChain Y 3) :
    singularChainPush 2 (ContinuousMap.sumInl : C(X, X ⊕ Y)) y₁ +
        singularChainPush 2 (ContinuousMap.sumInr : C(Y, X ⊕ Y)) y₂ +
      singularChainBoundary (X ⊕ Y) 3
        (singularChainPush 3 (ContinuousMap.sumInl : C(X, X ⊕ Y)) a₁ +
          singularChainPush 3 (ContinuousMap.sumInr : C(Y, X ⊕ Y)) a₂) =
      singularChainPush 2 (ContinuousMap.sumInl : C(X, X ⊕ Y))
          (y₁ + singularChainBoundary X 3 a₁) +
        singularChainPush 2 (ContinuousMap.sumInr : C(Y, X ⊕ Y))
          (y₂ + singularChainBoundary Y 3 a₂) := by
  rw [map_add, singularChainBoundary_singularChainPush, singularChainBoundary_singularChainPush,
    map_add, map_add]
  abel

variable {P₁ : singularChain X 2 → Prop} {P₂ : singularChain Y 2 → Prop}
  {P : singularChain (X ⊕ Y) 2 → Prop}

/-- The product of two functions with the laws of a state has the laws of a state on the
disjoint union, if the fundamental cycles of the disjoint union are the sums of fundamental
cycles. -/
theorem IsStateFun.prodFun
    (hP : ∀ y₁ y₂, P (singularChainPush 2 (ContinuousMap.sumInl : C(X, X ⊕ Y)) y₁ +
      singularChainPush 2 (ContinuousMap.sumInr : C(Y, X ⊕ Y)) y₂) ↔ P₁ y₁ ∧ P₂ y₂)
    {f₁ : PathTransport X G → singularChain X 2 → ℂ}
    {f₂ : PathTransport Y G → singularChain Y 2 → ℂ} (h₁ : IsStateFun α P₁ f₁)
    (h₂ : IsStateFun α P₂ f₂) : IsStateFun α P (prodFun f₁ f₂) := by
  refine ⟨fun τ y hy => ?_, fun τ h y hy => ?_, fun τ y a hy => ?_⟩
  · obtain ⟨y₁, y₂, rfl⟩ := exists_eq_singularChainPush_add 2 y
    rw [prodFun_apply]
    by_cases h1 : P₁ y₁
    · rw [h₂.1 _ _ fun h2 => hy ((hP y₁ y₂).2 ⟨h1, h2⟩), mul_zero]
    · rw [h₁.1 _ _ h1, zero_mul]
  · obtain ⟨y₁, y₂, rfl⟩ := exists_eq_singularChainPush_add 2 y
    obtain ⟨h1, h2⟩ := (hP y₁ y₂).1 hy
    rw [prodFun_apply, prodFun_apply, PathTransport.comap_gauge, PathTransport.comap_gauge,
      h₁.2.1 _ _ _ h1, h₂.2.1 _ _ _ h2, chainPhase_prism₃_sum, Circle.coe_mul]
    ring
  · obtain ⟨y₁, y₂, rfl⟩ := exists_eq_singularChainPush_add 2 y
    obtain ⟨a₁, a₂, rfl⟩ := exists_eq_singularChainPush_add 3 a
    obtain ⟨h1, h2⟩ := (hP y₁ y₂).1 hy
    rw [singularChainPush_add_boundary, prodFun_apply, prodFun_apply, h₁.2.2 _ _ _ h1,
      h₂.2.2 _ _ _ h2, chainPhase_cochain₃_sum, Circle.coe_mul]
    ring

/-- The function of the first summand obtained from a function of a disjoint union by fixing
a path transport and a chain of the second summand. -/
def sliceFun (F : PathTransport (X ⊕ Y) G → singularChain (X ⊕ Y) 2 → ℂ)
    (τ₂ : PathTransport Y G) (y₂ : singularChain Y 2) :
    PathTransport X G → singularChain X 2 → ℂ :=
  fun τ₁ y₁ => F (PathTransport.sum τ₁ τ₂)
    (singularChainPush 2 (ContinuousMap.sumInl : C(X, X ⊕ Y)) y₁ +
      singularChainPush 2 (ContinuousMap.sumInr : C(Y, X ⊕ Y)) y₂)

/-- The slice of a function with the laws of a state at a chain of the second summand that is
not a fundamental cycle vanishes. -/
theorem sliceFun_eq_zero
    (hP : ∀ y₁ y₂, P (singularChainPush 2 (ContinuousMap.sumInl : C(X, X ⊕ Y)) y₁ +
      singularChainPush 2 (ContinuousMap.sumInr : C(Y, X ⊕ Y)) y₂) ↔ P₁ y₁ ∧ P₂ y₂)
    {F : PathTransport (X ⊕ Y) G → singularChain (X ⊕ Y) 2 → ℂ} (hF : IsStateFun α P F)
    (τ₂ : PathTransport Y G) {y₂ : singularChain Y 2} (h2 : ¬ P₂ y₂) :
    sliceFun F τ₂ y₂ = 0 :=
  funext fun _ => funext fun y₁ => hF.1 _ _ fun h => h2 ((hP y₁ y₂).1 h).2

/-- The slices of a function with the laws of a state on a disjoint union have the laws of a
state on the first summand. -/
theorem IsStateFun.sliceFun (hα : groupCohomology.IsMulCocycle₃B α)
    (hP : ∀ y₁ y₂, P (singularChainPush 2 (ContinuousMap.sumInl : C(X, X ⊕ Y)) y₁ +
      singularChainPush 2 (ContinuousMap.sumInr : C(Y, X ⊕ Y)) y₂) ↔ P₁ y₁ ∧ P₂ y₂)
    (hP₂ : ∀ y₂, P₂ y₂ → singularChainBoundary Y 2 y₂ = 0)
    {F : PathTransport (X ⊕ Y) G → singularChain (X ⊕ Y) 2 → ℂ} (hF : IsStateFun α P F)
    (τ₂ : PathTransport Y G) (y₂ : singularChain Y 2) :
    IsStateFun α P₁ (sliceFun F τ₂ y₂) := by
  by_cases h2 : P₂ y₂
  · refine ⟨fun τ₁ y₁ hy₁ => ?_, fun τ₁ h₁ y₁ hy₁ => ?_, fun τ₁ y₁ a₁ hy₁ => ?_⟩
    · exact hF.1 _ _ fun h => hy₁ ((hP y₁ y₂).1 h).1
    · have hy := (hP y₁ y₂).2 ⟨hy₁, h2⟩
      have e1 : PathTransport.sum (τ₁.gauge h₁) τ₂ =
          (PathTransport.sum τ₁ τ₂).gauge (Sum.elim h₁ fun _ => 1) := by
        rw [PathTransport.sum_gauge, Sum.elim_comp_inl, Sum.elim_comp_inr,
          PathTransport.gauge_one]
      have e2 : (Sum.elim h₁ fun _ => (1 : G)) ∘ (ContinuousMap.sumInl : C(X, X ⊕ Y)) = h₁ :=
        rfl
      have e3 : (Sum.elim h₁ fun _ => (1 : G)) ∘ (ContinuousMap.sumInr : C(Y, X ⊕ Y)) =
          fun _ => 1 := rfl
      unfold FiniteGauge.sliceFun
      rw [e1, hF.2.1 _ _ _ hy, chainPhase_prism₃_sum, PathTransport.sum_comap_sumInl,
        PathTransport.sum_comap_sumInr, e2, e3, chainPhase_prism₃_one hα τ₂ y₂ (hP₂ y₂ h2),
        mul_one]
    · have hy := (hP y₁ y₂).2 ⟨hy₁, h2⟩
      have e1 := singularChainPush_add_boundary (X := X) (Y := Y) y₁ y₂ a₁ 0
      simp only [map_zero, add_zero] at e1
      have e2 := chainPhase_cochain₃_sum (α := α) (PathTransport.sum τ₁ τ₂) a₁ 0
      simp only [map_zero, add_zero, chainPhase_zero_right, mul_one] at e2
      unfold FiniteGauge.sliceFun
      rw [← e1, hF.2.2 _ _ _ hy, e2, PathTransport.sum_comap_sumInl]
  · rw [sliceFun_eq_zero hP hF τ₂ h2]
    exact isStateFun_zero P₁

/-- A gauge transformation of the second summand multiplies the slice of a function with the
laws of a state by the value of the prism cochain. -/
theorem sliceFun_gauge (hα : groupCohomology.IsMulCocycle₃B α)
    (hP : ∀ y₁ y₂, P (singularChainPush 2 (ContinuousMap.sumInl : C(X, X ⊕ Y)) y₁ +
      singularChainPush 2 (ContinuousMap.sumInr : C(Y, X ⊕ Y)) y₂) ↔ P₁ y₁ ∧ P₂ y₂)
    (hP₁ : ∀ y₁, P₁ y₁ → singularChainBoundary X 2 y₁ = 0)
    {F : PathTransport (X ⊕ Y) G → singularChain (X ⊕ Y) 2 → ℂ} (hF : IsStateFun α P F)
    (τ₂ : PathTransport Y G) (h₂ : Y → G) {y₂ : singularChain Y 2} (h2 : P₂ y₂) :
    sliceFun F (τ₂.gauge h₂) y₂ = (chainPhase (τ₂.prism₃ α h₂) y₂ : ℂ) • sliceFun F τ₂ y₂ := by
  funext τ₁ y₁
  change F (PathTransport.sum τ₁ (τ₂.gauge h₂)) _ = _ * F (PathTransport.sum τ₁ τ₂) _
  by_cases h1 : P₁ y₁
  · have hy := (hP y₁ y₂).2 ⟨h1, h2⟩
    have e1 : PathTransport.sum τ₁ (τ₂.gauge h₂) =
        (PathTransport.sum τ₁ τ₂).gauge (Sum.elim (fun _ => 1) h₂) := by
      rw [PathTransport.sum_gauge, Sum.elim_comp_inl, Sum.elim_comp_inr,
        PathTransport.gauge_one]
    have e2 : (Sum.elim (fun _ => (1 : G)) h₂) ∘ (ContinuousMap.sumInl : C(X, X ⊕ Y)) =
        fun _ => 1 := rfl
    have e3 : (Sum.elim (fun _ => (1 : G)) h₂) ∘ (ContinuousMap.sumInr : C(Y, X ⊕ Y)) = h₂ :=
      rfl
    rw [e1, hF.2.1 _ _ _ hy, chainPhase_prism₃_sum, PathTransport.sum_comap_sumInl,
      PathTransport.sum_comap_sumInr, e2, e3, chainPhase_prism₃_one hα τ₁ y₁ (hP₁ y₁ h1),
      one_mul]
  · have hn : ¬ P (singularChainPush 2 (ContinuousMap.sumInl : C(X, X ⊕ Y)) y₁ +
        singularChainPush 2 (ContinuousMap.sumInr : C(Y, X ⊕ Y)) y₂) :=
      fun h => h1 ((hP y₁ y₂).1 h).1
    rw [hF.1 _ _ hn, hF.1 _ _ hn, mul_zero]

/-- A change of the chain of the second summand by a boundary multiplies the slice of a
function with the laws of a state by the value of the cochain of the path transport. -/
theorem sliceFun_add_boundary
    (hP : ∀ y₁ y₂, P (singularChainPush 2 (ContinuousMap.sumInl : C(X, X ⊕ Y)) y₁ +
      singularChainPush 2 (ContinuousMap.sumInr : C(Y, X ⊕ Y)) y₂) ↔ P₁ y₁ ∧ P₂ y₂)
    {F : PathTransport (X ⊕ Y) G → singularChain (X ⊕ Y) 2 → ℂ} (hF : IsStateFun α P F)
    (τ₂ : PathTransport Y G) {y₂ : singularChain Y 2} (a₂ : singularChain Y 3) (h2 : P₂ y₂) :
    sliceFun F τ₂ (y₂ + singularChainBoundary Y 3 a₂) =
      (chainPhase (τ₂.cochain₃ α) a₂ : ℂ) • sliceFun F τ₂ y₂ := by
  funext τ₁ y₁
  change F (PathTransport.sum τ₁ τ₂) _ = _ * F (PathTransport.sum τ₁ τ₂) _
  by_cases h1 : P₁ y₁
  · have hy := (hP y₁ y₂).2 ⟨h1, h2⟩
    have e1 := singularChainPush_add_boundary (X := X) (Y := Y) y₁ y₂ 0 a₂
    simp only [map_zero, add_zero, zero_add] at e1
    have e2 := chainPhase_cochain₃_sum (α := α) (PathTransport.sum τ₁ τ₂) 0 a₂
    simp only [map_zero, zero_add, chainPhase_zero_right, one_mul] at e2
    rw [← e1, hF.2.2 _ _ _ hy, e2, PathTransport.sum_comap_sumInr]
  · rw [hF.1 _ _ fun h => h1 ((hP _ _).1 h).1, hF.1 _ _ fun h => h1 ((hP _ _).1 h).1, mul_zero]

end StateFun

namespace StateSpace₃

/-- The value of a state at a path transport and a chain, as a linear form on the state
space. -/
def evalₗ {S : ClosedOrientedManifold 2} (τ : PathTransport S.carrier G)
    (y : singularChain S.carrier 2) : StateSpace₃ α hα S →ₗ[ℂ] ℂ where
  toFun f := f.1 τ y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The product of a state of `S₁` and a state of `S₂`, a state of the disjoint union: its
value at a path transport and a chain is the product of the values of the two states at the
restrictions of the path transport and at the parts of the chain. -/
def prod (f₁ : StateSpace₃ α hα S₁) (f₂ : StateSpace₃ α hα S₂) : StateSpace₃ α hα (S₁.sum S₂) :=
  ⟨prodFun f₁.1 f₂.1, mem_stateSubmodule_iff.2 (IsStateFun.prodFun
    (fun _ _ => Manifold.isFundamentalCycle_sum_iff) (mem_stateSubmodule_iff.1 f₁.2)
    (mem_stateSubmodule_iff.1 f₂.2))⟩

/-- The product of states as a bilinear map. -/
def prodₗ (α : G → G → G → Circle) (hα : groupCohomology.IsMulCocycle₃B α)
    (S₁ S₂ : ClosedOrientedManifold 2) :
    StateSpace₃ α hα S₁ →ₗ[ℂ] StateSpace₃ α hα S₂ →ₗ[ℂ] StateSpace₃ α hα (S₁.sum S₂) :=
  LinearMap.mk₂ ℂ prod
    (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => add_mul _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => mul_add _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => mul_left_comm _ _ _))

/-- The value of the product of two states at a path transport made of two path transports and
at the sum of the images of two chains. -/
theorem evalₗ_prodₗ (f₁ : StateSpace₃ α hα S₁) (f₂ : StateSpace₃ α hα S₂)
    (τ₁ : PathTransport S₁.carrier G) (τ₂ : PathTransport S₂.carrier G)
    (y₁ : singularChain S₁.carrier 2) (y₂ : singularChain S₂.carrier 2) :
    evalₗ (S := S₁.sum S₂) (PathTransport.sum τ₁ τ₂)
        (singularChainPush 2 (ContinuousMap.sumInl : C(S₁.carrier, S₁.carrier ⊕ S₂.carrier)) y₁ +
          singularChainPush 2 (ContinuousMap.sumInr : C(S₂.carrier, S₁.carrier ⊕ S₂.carrier)) y₂)
        (prodₗ α hα S₁ S₂ f₁ f₂) = f₁.1 τ₁ y₁ * f₂.1 τ₂ y₂ := by
  change prodFun f₁.1 f₂.1 (PathTransport.sum τ₁ τ₂) _ = _
  rw [prodFun_apply, PathTransport.sum_comap_sumInl, PathTransport.sum_comap_sumInr]

/-- The slice of a state of a disjoint union at a path transport and a chain of the second
surface, a state of the first surface. -/
def slice (F : StateSpace₃ α hα (S₁.sum S₂)) (τ₂ : PathTransport S₂.carrier G)
    (y₂ : singularChain S₂.carrier 2) : StateSpace₃ α hα S₁ :=
  ⟨sliceFun F.1 τ₂ y₂, mem_stateSubmodule_iff.2 (IsStateFun.sliceFun hα
    (fun _ _ => Manifold.isFundamentalCycle_sum_iff) (fun _ h => h.boundary_eq_zero)
    (mem_stateSubmodule_iff.1 F.2) τ₂ y₂)⟩

/-- The linear map from the tensor product of the state spaces of two surfaces to the state
space of their disjoint union is injective. -/
theorem lift_prodₗ_injective [Finite G] (S₁ S₂ : ClosedOrientedManifold 2) :
    Function.Injective (TensorProduct.lift (prodₗ α hα S₁ S₂)) := by
  have := StateSpace₃.finiteDimensional (α := α) (hα := hα) S₁
  let b := Module.finBasis ℂ (StateSpace₃ α hα S₁)
  have key : ∀ c : Fin (Module.finrank ℂ (StateSpace₃ α hα S₁)) → StateSpace₃ α hα S₂,
      TensorProduct.lift (prodₗ α hα S₁ S₂) (∑ i, b i ⊗ₜ[ℂ] c i) = 0 → ∀ i, c i = 0 := by
    intro c hc i
    refine Subtype.ext (funext fun τ₂ => funext fun y₂ => ?_)
    have hg : ∑ j, (c j).1 τ₂ y₂ • b j = 0 := by
      refine Subtype.ext (funext fun τ₁ => funext fun y₁ => ?_)
      have h := congrArg (evalₗ (S := S₁.sum S₂) (PathTransport.sum τ₁ τ₂)
        (singularChainPush 2 (ContinuousMap.sumInl : C(S₁.carrier, S₁.carrier ⊕ S₂.carrier)) y₁ +
          singularChainPush 2 (ContinuousMap.sumInr : C(S₂.carrier, S₁.carrier ⊕ S₂.carrier))
            y₂)) hc
      simp only [map_sum, TensorProduct.lift.tmul, evalₗ_prodₗ, map_zero] at h
      change evalₗ τ₁ y₁ (∑ j, (c j).1 τ₂ y₂ • b j) = 0
      rw [map_sum, ← h]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    exact Fintype.linearIndependent_iff.1 b.linearIndependent _ hg i
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  have ht' : t = ∑ i, b i ⊗ₜ[ℂ] (TensorProduct.equivFinsuppOfBasisLeft b t) i := by
    conv_lhs => rw [← (TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply t,
      TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
    exact Finsupp.sum_fintype _ _ fun i => TensorProduct.tmul_zero _ _
  rw [ht'] at ht ⊢
  exact Finset.sum_eq_zero fun i _ => by rw [key _ ht i, TensorProduct.tmul_zero]

/-- The linear map from the tensor product of the state spaces of two surfaces to the state
space of their disjoint union is surjective. -/
theorem lift_prodₗ_surjective [Finite G] (S₁ S₂ : ClosedOrientedManifold 2) :
    Function.Surjective (TensorProduct.lift (prodₗ α hα S₁ S₂)) := by
  have := StateSpace₃.finiteDimensional (α := α) (hα := hα) S₁
  let b := Module.finBasis ℂ (StateSpace₃ α hα S₁)
  intro F
  have hP : ∀ (y₁ : singularChain S₁.carrier 2) (y₂ : singularChain S₂.carrier 2),
      Manifold.IsFundamentalCycle (S₁.orientation.sum S₂.orientation)
        (singularChainPush 2 (ContinuousMap.sumInl : C(S₁.carrier, S₁.carrier ⊕ S₂.carrier)) y₁ +
          singularChainPush 2 (ContinuousMap.sumInr : C(S₂.carrier, S₁.carrier ⊕ S₂.carrier))
            y₂) ↔
        Manifold.IsFundamentalCycle S₁.orientation y₁ ∧
          Manifold.IsFundamentalCycle S₂.orientation y₂ :=
    fun _ _ => Manifold.isFundamentalCycle_sum_iff
  have hc : ∀ i, (fun τ₂ y₂ => b.repr (slice F τ₂ y₂) i) ∈ stateSubmodule₃ α S₂ := by
    intro i
    refine ⟨fun τ₂ y₂ hy₂ => ?_, fun τ₂ h₂ y₂ hy₂ => ?_, fun τ₂ y₂ a₂ hy₂ => ?_⟩
    · have h : slice F τ₂ y₂ = 0 := Subtype.ext (sliceFun_eq_zero hP F.2 τ₂ hy₂)
      change b.repr (slice F τ₂ y₂) i = 0
      rw [h, map_zero, Finsupp.zero_apply]
    · have h : slice F (τ₂.gauge h₂) y₂ =
          (chainPhase (τ₂.prism₃ α h₂) y₂ : ℂ) • slice F τ₂ y₂ :=
        Subtype.ext (sliceFun_gauge hα hP (fun _ h => h.boundary_eq_zero) F.2 τ₂ h₂ hy₂)
      change b.repr (slice F (τ₂.gauge h₂) y₂) i = _ * b.repr (slice F τ₂ y₂) i
      rw [h, map_smul, Finsupp.smul_apply, smul_eq_mul]
    · have h : slice F τ₂ (y₂ + singularChainBoundary S₂.carrier 3 a₂) =
          (chainPhase (τ₂.cochain₃ α) a₂ : ℂ) • slice F τ₂ y₂ :=
        Subtype.ext (sliceFun_add_boundary hP F.2 τ₂ a₂ hy₂)
      change b.repr (slice F τ₂ (y₂ + singularChainBoundary S₂.carrier 3 a₂)) i =
        _ * b.repr (slice F τ₂ y₂) i
      rw [h, map_smul, Finsupp.smul_apply, smul_eq_mul]
  obtain ⟨c, hc'⟩ : ∃ c : Fin (Module.finrank ℂ (StateSpace₃ α hα S₁)) → StateSpace₃ α hα S₂,
      ∀ i τ₂ y₂, (c i).1 τ₂ y₂ = b.repr (slice F τ₂ y₂) i :=
    ⟨fun i => ⟨_, hc i⟩, fun _ _ _ => rfl⟩
  refine ⟨∑ i, b i ⊗ₜ[ℂ] c i, ?_⟩
  refine Subtype.ext (funext fun τ => funext fun y => ?_)
  obtain ⟨y₁, y₂, rfl⟩ := exists_eq_singularChainPush_add 2 y
  obtain ⟨τ₁, τ₂, rfl⟩ : ∃ τ₁ τ₂, τ = PathTransport.sum τ₁ τ₂ :=
    ⟨_, _, PathTransport.eq_sum_comap τ⟩
  have h := congrArg (evalₗ τ₁ y₁) (b.sum_repr (slice F τ₂ y₂))
  rw [map_sum] at h
  change evalₗ (S := S₁.sum S₂) (PathTransport.sum τ₁ τ₂) _ _ = sliceFun F.1 τ₂ y₂ τ₁ y₁
  rw [map_sum, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [TensorProduct.lift.tmul, evalₗ_prodₗ, hc', map_smul, smul_eq_mul, mul_comm]
  rfl

end StateSpace₃

/-- **The state space of a disjoint union is the tensor product of the state spaces.**  There
is a linear isomorphism from the tensor product of the state spaces of `S₁` and `S₂` to the
state space of their disjoint union which sends `f₁ ⊗ f₂` to the state whose value at a path
transport `τ` and the sum of a chain `y₁` of `S₁` and a chain `y₂` of `S₂` is the product of the
values of `f₁` and `f₂` at the restrictions of `τ` and at `y₁`, `y₂`. -/
theorem StateSpace₃.exists_tensorEquiv [Finite G] (S₁ S₂ : ClosedOrientedManifold 2) :
    ∃ e : StateSpace₃ α hα S₁ ⊗[ℂ] StateSpace₃ α hα S₂ ≃ₗ[ℂ] StateSpace₃ α hα (S₁.sum S₂),
      ∀ (f₁ : StateSpace₃ α hα S₁) (f₂ : StateSpace₃ α hα S₂)
        (τ : PathTransport (S₁.sum S₂).carrier G) (y₁ : singularChain S₁.carrier 2)
        (y₂ : singularChain S₂.carrier 2),
        e (f₁ ⊗ₜ[ℂ] f₂) τ
            (singularChainPush 2 (ContinuousMap.sumInl : C(S₁.carrier, (S₁.sum S₂).carrier)) y₁ +
              singularChainPush 2 (ContinuousMap.sumInr : C(S₂.carrier, (S₁.sum S₂).carrier))
                y₂) =
          f₁ (τ.comap (ContinuousMap.sumInl : C(S₁.carrier, (S₁.sum S₂).carrier))) y₁ *
            f₂ (τ.comap (ContinuousMap.sumInr : C(S₂.carrier, (S₁.sum S₂).carrier))) y₂ := by
  refine ⟨LinearEquiv.ofBijective (TensorProduct.lift (StateSpace₃.prodₗ α hα S₁ S₂))
    ⟨StateSpace₃.lift_prodₗ_injective S₁ S₂, StateSpace₃.lift_prodₗ_surjective S₁ S₂⟩,
    fun f₁ f₂ τ y₁ y₂ => ?_⟩
  have h : TensorProduct.lift (StateSpace₃.prodₗ α hα S₁ S₂) (f₁ ⊗ₜ[ℂ] f₂) =
      StateSpace₃.prod f₁ f₂ := TensorProduct.lift.tmul _ _
  exact (congrFun (congrFun (congrArg Subtype.val h) τ) _).trans
    (prodFun_apply f₁.1 f₂.1 τ y₁ y₂)

/-- The linear isomorphism from the tensor product of the state spaces of two closed oriented
surfaces to the state space of their disjoint union: `f₁ ⊗ f₂` goes to the state
`(τ, y₁ + y₂) ↦ f₁ (τ restricted to S₁) y₁ * f₂ (τ restricted to S₂) y₂`. -/
def StateSpace₃.tensorEquiv (α : G → G → G → Circle) (hα : groupCohomology.IsMulCocycle₃B α)
    [Finite G] (S₁ S₂ : ClosedOrientedManifold 2) :
    StateSpace₃ α hα S₁ ⊗[ℂ] StateSpace₃ α hα S₂ ≃ₗ[ℂ] StateSpace₃ α hα (S₁.sum S₂) :=
  (StateSpace₃.exists_tensorEquiv S₁ S₂).choose

/-- The value of the product of two states on a disjoint union. -/
theorem StateSpace₃.tensorEquiv_tmul_apply [Finite G] (f₁ : StateSpace₃ α hα S₁)
    (f₂ : StateSpace₃ α hα S₂) (τ : PathTransport (S₁.sum S₂).carrier G)
    (y₁ : singularChain S₁.carrier 2) (y₂ : singularChain S₂.carrier 2) :
    StateSpace₃.tensorEquiv α hα S₁ S₂ (f₁ ⊗ₜ[ℂ] f₂) τ
        (singularChainPush 2 (ContinuousMap.sumInl : C(S₁.carrier, (S₁.sum S₂).carrier)) y₁ +
          singularChainPush 2 (ContinuousMap.sumInr : C(S₂.carrier, (S₁.sum S₂).carrier)) y₂) =
      f₁ (τ.comap (ContinuousMap.sumInl : C(S₁.carrier, (S₁.sum S₂).carrier))) y₁ *
        f₂ (τ.comap (ContinuousMap.sumInr : C(S₂.carrier, (S₁.sum S₂).carrier))) y₂ :=
  (StateSpace₃.exists_tensorEquiv S₁ S₂).choose_spec f₁ f₂ τ y₁ y₂

/-- The constant functions are states of the empty surface. -/
theorem const_mem_stateSubmodule_empty (α : G → G → G → Circle) (c : ℂ) :
    (fun _ _ => c : PathTransport (ClosedOrientedManifold.empty 2).carrier G →
        singularChain (ClosedOrientedManifold.empty 2).carrier 2 → ℂ) ∈
      stateSubmodule₃ α (ClosedOrientedManifold.empty 2) := by
  refine ⟨fun τ y hy => (hy ⟨finrank_euclideanSpace_fin, ?_, fun x => isEmptyElim x⟩).elim,
    fun τ h y _ => ?_, fun τ y a _ => ?_⟩
  · rw [singularChain_eq_zero_of_isEmpty y, map_zero]
    exact Submodule.zero_mem _
  · rw [singularChain_eq_zero_of_isEmpty y, chainPhase_zero_right, Circle.coe_one, one_mul]
  · rw [singularChain_eq_zero_of_isEmpty a, chainPhase_zero_right, Circle.coe_one, one_mul]

/-- **The state space of the empty surface is the line of the constants.** -/
theorem StateSpace₃.exists_unitEquiv :
    ∃ e : ℂ ≃ₗ[ℂ] StateSpace₃ α hα (ClosedOrientedManifold.empty 2),
      ∀ (c : ℂ) (τ : PathTransport (ClosedOrientedManifold.empty 2).carrier G)
        (y : singularChain (ClosedOrientedManifold.empty 2).carrier 2), e c τ y = c := by
  refine ⟨{ toFun := fun c => ⟨fun _ _ => c, const_mem_stateSubmodule_empty α c⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun f => f.1 (PathTransport.trivial _ G) 0
            left_inv := fun _ => rfl
            right_inv := fun f => Subtype.ext (funext fun τ => funext fun y => ?_) },
    fun _ _ _ => rfl⟩
  change f.1 (PathTransport.trivial _ G) 0 = f.1 τ y
  rw [PathTransport.eq_of_isEmpty τ (PathTransport.trivial _ G),
    singularChain_eq_zero_of_isEmpty y]

/-- The linear isomorphism from the complex numbers to the state space of the empty surface: a
number goes to the constant state. -/
def StateSpace₃.unitEquiv (α : G → G → G → Circle) (hα : groupCohomology.IsMulCocycle₃B α) :
    ℂ ≃ₗ[ℂ] StateSpace₃ α hα (ClosedOrientedManifold.empty 2) :=
  StateSpace₃.exists_unitEquiv.choose

/-- The state of the empty surface attached to a number is constant. -/
theorem StateSpace₃.unitEquiv_apply (c : ℂ)
    (τ : PathTransport (ClosedOrientedManifold.empty 2).carrier G)
    (y : singularChain (ClosedOrientedManifold.empty 2).carrier 2) :
    StateSpace₃.unitEquiv α hα c τ y = c :=
  StateSpace₃.exists_unitEquiv.choose_spec c τ y

end FiniteGauge
