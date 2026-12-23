/-
The difference of the propagators of two gauge fixings.
-/
import Canon.FieldTheory.BVBFV.FeynmanData
import Canon.Lemmas.FieldTheoryResults.BV.BlownGlue
import Canon.Lemmas.FieldTheoryResults.BV.ProductClasses
import Canon.Lemmas.FieldTheoryResults.BV.PropagatorFacts
import Canon.Lemmas.FieldTheoryResults.BV.RegularDifference

/-!
# The difference of two propagators

Two gauge fixings are read in the dual bases of the first.  Their representatives differ by
derivatives, and their propagators by the products of the primitives with representatives and by
the derivative of a form smooth on the blown-up pairs with the conditions.

## Main definitions

* `FieldTheoryResults.BV.GaugeChange`: the primitives.

## Main results

* `FieldTheoryResults.BV.nonempty_gaugeChange`: their existence.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BV

open BVBFV

section Linear

variable {n : ℕ} {P : PolarisedManifold n} {r : Fin (n + 2) → ℕ}

/-- The kernel is additive in the first family. -/
theorem crossForm_add_left (α α' : ∀ p : Fin (n + 2), Fin (r p) → P.closedA p)
    (β : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p)) :
    crossForm (α + α') β = crossForm α β + crossForm α' β := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp [crossForm, externalWedge_add_left, castForm_apply, Finset.sum_add_distrib, mul_add]

/-- The kernel is additive in the second family. -/
theorem crossForm_add_right (α : ∀ p : Fin (n + 2), Fin (r p) → P.closedA p)
    (β β' : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p)) :
    crossForm α (β + β') = crossForm α β + crossForm α β' := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp [crossForm, externalWedge_add_right, castForm_apply, Finset.sum_add_distrib, mul_add]

/-- The kernel of two sums at a pair. -/
theorem crossForm_add_add (α α' : ∀ p : Fin (n + 2), Fin (r p) → P.closedA p)
    (β β' : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p)) (z : P.M × P.M) :
    crossForm (α + α') (β + β') z =
      crossForm α β z + crossForm α β' z + (crossForm α' β z + crossForm α' β' z) := by
  rw [crossForm_add_left, crossForm_add_right, crossForm_add_right]
  rfl

/-- The first sum is additive in the primitives. -/
theorem firstPrimitive_add_left (a a' : ∀ p : Fin (n + 1), Fin (r p.succ) → formsA P p)
    (β : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p)) :
    firstPrimitive (a + a') β = firstPrimitive a β + firstPrimitive a' β := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp [firstPrimitive, externalWedge_add_left, castForm_apply, Finset.sum_add_distrib, mul_add]

/-- The second sum of the zero family. -/
theorem secondPrimitive_zero (b : ∀ p : Fin (n + 1), Fin (r p.castSucc) → formsB P (n - p)) :
    secondPrimitive (fun _ _ => 0) b = 0 := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp [secondPrimitive, externalWedge_zero_left, castForm_apply]

end Linear

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {gf : GaugeFixing P}

/-- The change of the representatives of the first bases. -/
def changeA (c : ResidualBases gf) (gf' : GaugeFixing P) :
    ∀ p : Fin (m + 1 + 2), Fin (c.rank p) → P.closedA p :=
  fun p i => gf'.repA _ (c.basisA p i) - gf.repA _ (c.basisA p i)

/-- The change of the representatives of the dual bases. -/
def changeB (c : ResidualBases gf) (gf' : GaugeFixing P) :
    ∀ p : Fin (m + 1 + 2), Fin (c.rank p) → P.closedB (m + 1 + 1 - p) :=
  fun p i => gf'.repB _ (c.basisB p i) - gf.repB _ (c.basisB p i)

/-- Primitives of the change from one gauge fixing to another. -/
structure GaugeChange (c : ResidualBases gf) (gf' : GaugeFixing P) where
  /-- Primitives for the first part. -/
  a : ∀ p : Fin (m + 1 + 1), Fin (c.rank p.succ) → formsA P p
  /-- Primitives for the second part. -/
  b : ∀ p : Fin (m + 1 + 1), Fin (c.rank p.castSucc) → formsB P (m + 1 - p)
  /-- The primitive on pairs. -/
  lam : P.PairForm m
  /-- It is smooth on the blown-up pairs with the conditions. -/
  admissible : IsAdmissible P univ lam
  /-- The representatives of degree zero are unchanged. -/
  changeA_zero : ∀ i, changeA c gf' 0 i = 0
  /-- The same for the second part. -/
  changeB_last : ∀ i, changeB c gf' (Fin.last (m + 1 + 1)) i = 0
  /-- The derivatives of the first primitives. -/
  extDeriv_a : ∀ p i,
    Manifold.extDeriv (𝓡∂ (m + 1 + 1)) (a p i).1 = (changeA c gf' p.succ i).1.1
  /-- The derivatives of the second primitives. -/
  extDeriv_b : ∀ (p : Fin (m + 1 + 1)) i,
    castForm (show m + 1 - (p : ℕ) + 1 = m + 1 + 1 - (p.castSucc : ℕ) by simp; omega)
      (Manifold.extDeriv (𝓡∂ (m + 1 + 1)) (b p i).1) = (changeB c gf' p.castSucc i).1.1
  /-- The difference of the propagators. -/
  propagator_sub : ∀ z : P.M × P.M, z.1 ≠ z.2 → gf'.propagator z - gf.propagator z =
    (firstPrimitive a (fun p i => gf.repB _ (c.basisB p i)) +
      secondPrimitive (fun p i => gf.repA _ (c.basisA p i)) b +
      firstPrimitive a (changeB c gf')) z +
      Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam z

/-- The changes of the representatives have primitives. -/
theorem exists_changePrimitives (c : ResidualBases gf) (gf' : GaugeFixing P) :
    (∀ i, changeA c gf' 0 i = 0) ∧ (∀ i, changeB c gf' (Fin.last (m + 1 + 1)) i = 0) ∧
    (∃ a : ∀ p : Fin (m + 1 + 1), Fin (c.rank p.succ) → formsA P p, ∀ p i,
      Manifold.extDeriv (𝓡∂ (m + 1 + 1)) (a p i).1 = (changeA c gf' p.succ i).1.1) ∧
    ∃ b : ∀ p : Fin (m + 1 + 1), Fin (c.rank p.castSucc) → formsB P (m + 1 - p),
      ∀ (p : Fin (m + 1 + 1)) i,
        castForm (show m + 1 - (p : ℕ) + 1 = m + 1 + 1 - (p.castSucc : ℕ) by simp; omega)
          (Manifold.extDeriv (𝓡∂ (m + 1 + 1)) (b p i).1) = (changeB c gf' p.castSucc i).1.1 := by
  have hA : ∀ p i, P.classA (p : Fin (m + 1 + 2)) (changeA c gf' p i) = 0 := fun p i =>
    (map_sub _ _ _).trans (sub_eq_zero.2 ((gf'.classA_repA _ _).trans (gf.classA_repA _ _).symm))
  have hB : ∀ p i, P.classB (m + 1 + 1 - (p : Fin (m + 1 + 2))) (changeB c gf' p i) = 0 :=
    fun p i =>
      (map_sub _ _ _).trans (sub_eq_zero.2 ((gf'.classB_repB _ _).trans (gf.classB_repB _ _).symm))
  choose a ha using fun (p : Fin (m + 1 + 1)) (i : Fin (c.rank p.succ)) =>
    exists_primitiveA (q := (p : ℕ)) (changeA c gf' p.succ i) (hA p.succ i)
  choose b hb using fun (p : Fin (m + 1 + 1)) (i : Fin (c.rank p.castSucc)) =>
    exists_primitiveB (q' := m + 1 - (p : ℕ))
      (show m + 1 - (p : ℕ) + 1 = m + 1 + 1 - (p.castSucc : ℕ) by simp; omega)
      (changeB c gf' p.castSucc i) (hB _ i)
  exact ⟨fun i => closedA_eq_zero _ (hA 0 i), fun i => closedB_eq_zero (by simp) _ (hB _ i),
    ⟨a, ha⟩, b, hb⟩

/-- The kernel of a propagator in given dual bases. -/
theorem extDeriv_propagator (c : ResidualBases gf) (gf' : GaugeFixing P) {z : P.M × P.M}
    (hne : z.1 ≠ z.2) :
    Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) gf'.propagator z =
      crossForm (fun p i => gf'.repA _ (c.basisA p i)) (fun p i => gf'.repB _ (c.basisB p i)) z := by
  have hdual : ∀ p i j, P.wedgeIntegral (gf'.repB _ (c.basisB p i)).1.1
      (gf'.repA _ (c.basisA p j)).1.1 = if i = j then 1 else 0 := fun p i j => by
    obtain ⟨D, hD⟩ := P.exists_cohomologyPairing (p : ℕ) (m + 1 + 1 - p)
    rw [← hD, gf'.classB_repB, gf'.classA_repA, ← c.duality p i j, ← hD, gf.classB_repB,
      gf.classA_repA]
  obtain ⟨r, eA, eB, hd, hdη⟩ := gf'.isPropagator.exists_bases
  rw [hdη z hne,
    crossForm_eq_of_dual gf'.classA_repA gf'.classB_repB eA eB hd c.basisA c.basisB hdual]

/-- The derivative of the sum of the products is the change of the kernel. -/
theorem extDeriv_changeSum {r : Fin (m + 1 + 2) → ℕ}
    {A α : ∀ p : Fin (m + 1 + 2), Fin (r p) → P.closedA p}
    {B β : ∀ p : Fin (m + 1 + 2), Fin (r p) → P.closedB (m + 1 + 1 - p)}
    {a : ∀ p : Fin (m + 1 + 1), Fin (r p.succ) → formsA P p}
    {b : ∀ p : Fin (m + 1 + 1), Fin (r p.castSucc) → formsB P (m + 1 - p)}
    (h₀ : ∀ i, α 0 i = 0)
    (ha : ∀ p i, Manifold.extDeriv (𝓡∂ (m + 1 + 1)) (a p i).1 = (α p.succ i).1.1)
    (h₁ : ∀ i, β (Fin.last (m + 1 + 1)) i = 0)
    (hb : ∀ (p : Fin (m + 1 + 1)) i,
      castForm (show m + 1 - (p : ℕ) + 1 = m + 1 + 1 - (p.castSucc : ℕ) by simp; omega)
        (Manifold.extDeriv (𝓡∂ (m + 1 + 1)) (b p i).1) = (β p.castSucc i).1.1)
    {A' : ∀ p : Fin (m + 1 + 2), Fin (r p) → P.closedA p}
    {B' : ∀ p : Fin (m + 1 + 2), Fin (r p) → P.closedB (m + 1 + 1 - p)}
    (hA : A + α = A') (hB : B + β = B') {S : P.PairForm (m + 1)}
    (hS : S = firstPrimitive a B + secondPrimitive A b + firstPrimitive a β) (z : P.M × P.M) :
    Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) S z =
      crossForm A' B' z - crossForm A B z := by
  subst hA hB hS
  have h := fun {x : P.PairForm (m + 1)} (hx : x ∈ pairForms P (m + 1)) =>
    (isSmoothForm_of_mem_pairForms hx).isSmoothFormOn univ
  refine ((((h (firstPrimitive_mem a B)).add (h (secondPrimitive_mem A b))).extDeriv_add
    (h (firstPrimitive_mem a β)) (mem_univ z)).trans (congrArg₂ (· + ·)
      (((h (firstPrimitive_mem a B)).extDeriv_add (h (secondPrimitive_mem A b)) (mem_univ z)).trans
        (congrArg₂ (· + ·) (congrFun (extDeriv_firstPrimitive B h₀ ha) z)
          (congrFun (extDeriv_secondPrimitive A h₁ hb) z)))
      (congrFun (extDeriv_firstPrimitive β h₀ ha) z))).trans ?_
  rw [crossForm_add_add A α B β z]
  abel

/-- The difference less the products is closed. -/
theorem extDeriv_difference_eq_zero (c : ResidualBases gf) (gf' : GaugeFixing P)
    {a : ∀ p : Fin (m + 1 + 1), Fin (c.rank p.succ) → formsA P p}
    {b : ∀ p : Fin (m + 1 + 1), Fin (c.rank p.castSucc) → formsB P (m + 1 - p)}
    (h₀ : ∀ i, changeA c gf' 0 i = 0)
    (ha : ∀ p i,
      Manifold.extDeriv (𝓡∂ (m + 1 + 1)) (a p i).1 = (changeA c gf' p.succ i).1.1)
    (h₁ : ∀ i, changeB c gf' (Fin.last (m + 1 + 1)) i = 0)
    (hb : ∀ (p : Fin (m + 1 + 1)) i,
      castForm (show m + 1 - (p : ℕ) + 1 = m + 1 + 1 - (p.castSucc : ℕ) by simp; omega)
        (Manifold.extDeriv (𝓡∂ (m + 1 + 1)) (b p i).1) = (changeB c gf' p.castSucc i).1.1)
    {S : P.PairForm (m + 1)}
    (hS : S = firstPrimitive a (fun p i => gf.repB _ (c.basisB p i)) +
      secondPrimitive (fun p i => gf.repA _ (c.basisA p i)) b +
      firstPrimitive a (changeB c gf'))
    (hSr : IsRegular P univ S) (z : P.M × P.M) (hne : z.1 ≠ z.2) :
    Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
      (gf'.propagator - gf.propagator - S) z = 0 := by
  have hη := isAdmissible_of_isPropagator gf.isPropagator
  have hη' := isAdmissible_of_isPropagator gf'.isPropagator
  have hz : z ∈ (univ : Set (P.M × P.M)) ∩ {z | z.1 ≠ z.2} := ⟨mem_univ z, hne⟩
  refine ((hη'.sub hη).smooth.1.extDeriv_sub (hSr.smooth.mono inter_subset_left) hz).trans ?_
  have hA : (fun p i => gf.repA _ (c.basisA p i)) + changeA c gf' =
      fun p i => gf'.repA _ (c.basisA p i) := funext fun p => funext fun i => add_sub_cancel _ _
  have hB : (fun p i => gf.repB _ (c.basisB p i)) + changeB c gf' =
      fun p i => gf'.repB _ (c.basisB p i) := funext fun p => funext fun i => add_sub_cancel _ _
  have e := extDeriv_changeSum (A := fun p i => gf.repA _ (c.basisA p i))
    (B := fun p i => gf.repB _ (c.basisB p i)) h₀ ha h₁ hb hA hB hS z
  refine (congrArg₂ (· - ·) ((hη'.smooth.1.extDeriv_sub hη.smooth.1 hz).trans
    (congrArg₂ (· - ·) (extDeriv_propagator c gf' hne) (extDeriv_propagator c gf hne))) e).trans ?_
  exact sub_self _

/-- A closed form in the first sum moves into the primitives. -/
theorem difference_eq {r : Fin (m + 1 + 2) → ℕ}
    {a : ∀ p : Fin (m + 1 + 1), Fin (r p.succ) → formsA P p}
    (γ : ∀ p : Fin (m + 1 + 1), Fin (r p.succ) → formsA P p)
    {b : ∀ p : Fin (m + 1 + 1), Fin (r p.castSucc) → formsB P (m + 1 - p)}
    {A : ∀ p : Fin (m + 1 + 2), Fin (r p) → P.closedA p}
    {B β : ∀ p : Fin (m + 1 + 2), Fin (r p) → P.closedB (m + 1 + 1 - p)}
    {η η' σ dν dU dlam : P.PairForm (m + 1)} {z : P.M × P.M}
    (he : (η' - η - (firstPrimitive a B + secondPrimitive A b + firstPrimitive a β)) z =
      σ z + dlam z)
    (hσ : σ = firstPrimitive γ B + dν) (hmid : 0 - firstPrimitive γ β = dU) :
    η' z - η z = (firstPrimitive (a + γ) B + secondPrimitive A b + firstPrimitive (a + γ) β) z +
      (dlam z + (dν z + dU z)) := by
  subst hσ hmid
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, firstPrimitive_add_left] at he ⊢
  rw [sub_eq_iff_eq_add.1 he]
  abel

/-- **Primitives of a change of gauge fixing exist.** -/
theorem nonempty_gaugeChange (c : ResidualBases gf) (gf' : GaugeFixing P) :
    Nonempty (GaugeChange c gf') := by
  obtain ⟨h₀, h₁, ⟨a₀, ha₀⟩, b, hb⟩ := exists_changePrimitives c gf'
  let A : ∀ p : Fin (m + 1 + 2), Fin (c.rank p) → P.closedA p :=
    fun p i => gf.repA _ (c.basisA p i)
  let B : ∀ p : Fin (m + 1 + 2), Fin (c.rank p) → P.closedB (m + 1 + 1 - p) :=
    fun p i => gf.repB _ (c.basisB p i)
  have hη := isAdmissible_of_isPropagator gf.isPropagator
  have hη' := isAdmissible_of_isPropagator gf'.isPropagator
  have hSr : IsRegular P univ
      (firstPrimitive a₀ B + secondPrimitive A b + firstPrimitive a₀ (changeB c gf')) :=
    isRegular_of_mem_pairForms (Submodule.add_mem _ (Submodule.add_mem _
      (firstPrimitive_mem _ _) (secondPrimitive_mem _ _)) (firstPrimitive_mem _ _))
  obtain ⟨σ, hσ, hσd, β, hβ, he⟩ := exists_eq_regular_add_extDeriv
    ((hη'.sub hη).sub hSr.isAdmissible)
    (extDeriv_difference_eq_zero c gf' h₀ ha₀ h₁ hb rfl hSr)
    fun y hy => by
      have h := tendsto_integral_spherePair_diff gf.isPropagator.1 gf'.isPropagator.1 hy
        (gf.isPropagator.2.2.2.2 y hy) (gf'.isPropagator.2.2.2.2 y hy)
      rw [sub_self] at h
      exact tendsto_integral_spherePair_sub_smooth isOpen_univ hy (mem_univ _)
        (hη'.sub hη).smooth.1 hSr.smooth h
  obtain ⟨γ, ν, hν, hσν⟩ := exists_firstPrimitive_add_extDeriv gf.classA_repA gf.classB_repB
    c.basisA c.basisB c.duality hσ hσd
  let γ' : ∀ p : Fin (m + 1 + 1), Fin (c.rank p.succ) → formsA P p := fun p i => (γ p i).1
  have hmid := secondPrimitive_sub_firstPrimitive (a := γ') (b := b) (α := fun _ _ => 0)
    (fun _ => rfl) (fun p i => LinearMap.mem_ker.1 (γ p i).2) h₁ hb
  rw [secondPrimitive_zero] at hmid
  have hU := isRegular_of_mem_pairForms (middlePrimitive_mem γ' b)
  have hνr := isRegular_of_mem_pairForms hν
  refine ⟨⟨a₀ + γ', b, β + (ν + middlePrimitive γ' b), hβ.add (hνr.add hU).isAdmissible, h₀, h₁,
    fun p i => ?_, hb, fun z hne => ?_⟩⟩
  · show Manifold.extDeriv (𝓡∂ (m + 1 + 1)) ((a₀ p i).1 + (γ p i).1.1) = _
    funext x
    rw [((a₀ p i).2.1.isSmoothFormOn univ).extDeriv_add ((γ p i).1.2.1.isSmoothFormOn univ)
      (mem_univ x), ha₀, show Manifold.extDeriv (𝓡∂ (m + 1 + 1)) (γ p i).1.1 = 0 from
        LinearMap.mem_ker.1 (γ p i).2]
    exact add_zero _
  · have hz : z ∈ (univ : Set (P.M × P.M)) ∩ {z | z.1 ≠ z.2} := ⟨mem_univ z, hne⟩
    have h1 := he z hne
    refine (difference_eq γ' h1 hσν hmid).trans (congrArg₂ (· + ·) rfl (Eq.symm ?_))
    exact (hβ.smooth.1.extDeriv_add ((hνr.add hU).smooth.mono inter_subset_left) hz).trans
      (congrArg₂ (· + ·) rfl (hνr.smooth.extDeriv_add hU.smooth (mem_univ z)))

end FieldTheoryResults.BV
