/-
The residual classes that complete a boundary field to a point with periods.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.MirrorPeriods
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.PeriodVector
import Canon.Lemmas.FieldTheory.BVBFV.Identification
import Canon.Lemmas.FieldTheory.BVBFV.State.Contraction

/-!
# Periods with a prescribed residual class

The period formula of the propagator, with the residual class described by its pairings: when a
class `x` of `H(M, ∂₁M)` pairs with every class as the integral of the representative against a
closed form `Φ`, the action of a field on `∂₂M` against the restriction of `Φ` and `x` is the
period of `Φ`.  The mirror statement has `H(M, ∂₂M)` and a closed form restricting to a field on
`∂₂M`.

## Main results

* `BVBFV.GaugeFixing.exists_classA_of_pairing`, `BVBFV.GaugeFixing.exists_classB_of_pairing`: the
  classes that pair as given forms.
* `BVBFV.GaugeFixing.effectiveAction_bField_add_of_pairing`: periods relative to `∂₁M`.
* `BVBFV.GaugeFixing.effectiveAction_aField_add_of_pairing`: periods relative to `∂₂M`.
* `BVBFV.GaugeFixing.effectiveAction_residual_bField_eq_zero`: restrictions of closed forms do not
  meet the residual fields.
-/

open scoped Manifold ContDiff
open Manifold Module Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.GaugeFixing

variable {n : ℕ} {P : PolarisedManifold n} (G : GaugeFixing P) {p q : ℕ}

/-- A class of `H(M, ∂₁M)` given by its pairings, in a basis dual to another. -/
theorem sum_smul_eq_of_pairing_left {j k r : ℕ} (hjk : k + j = n + 1)
    (eA : Basis (Fin r) ℝ (P.cohomologyA j)) (eB : Basis (Fin r) ℝ (P.cohomologyB k))
    (hdual : ∀ i l, P.wedgeIntegral (G.repB k (eB i)).1.1 (G.repA j (eA l)).1.1 =
      if i = l then 1 else 0)
    (x : P.cohomologyA j) (c : Fin r → ℝ) (hx : ∀ i, classPairing P j k (eB i) x = c i) :
    ∑ i, c i • eA i = x := by
  refine sub_eq_zero.1 (eq_zero_of_classPairing_left P hjk _ fun y => ?_)
  refine LinearMap.congr_fun (f := (classPairing P j k).flip ((∑ i, c i • eA i) - x)) (g := 0)
    (eB.ext fun i => ?_) y
  rw [LinearMap.flip_apply, map_sub, hx, map_sum, Finset.sum_eq_single i]
  · rw [map_smul, ← G.classA_repA j (eA i), ← G.classB_repB k (eB i), classPairing_apply, hdual,
      if_pos rfl, smul_eq_mul, mul_one, sub_self]
    rfl
  · intro l _ hl
    rw [map_smul, ← G.classA_repA j (eA l), ← G.classB_repB k (eB i), classPairing_apply, hdual,
      if_neg hl.symm, smul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- A class of `H(M, ∂₂M)` given by its pairings, in a basis dual to another. -/
theorem sum_smul_eq_of_pairing_right {j k r : ℕ} (hjk : k + j = n + 1)
    (eA : Basis (Fin r) ℝ (P.cohomologyA j)) (eB : Basis (Fin r) ℝ (P.cohomologyB k))
    (hdual : ∀ i l, P.wedgeIntegral (G.repB k (eB i)).1.1 (G.repA j (eA l)).1.1 =
      if i = l then 1 else 0)
    (y : P.cohomologyB k) (c : Fin r → ℝ) (hy : ∀ i, classPairing P j k y (eA i) = c i) :
    ∑ i, c i • eB i = y := by
  refine sub_eq_zero.1 (eq_zero_of_classPairing_right P hjk _ fun x => ?_)
  refine LinearMap.congr_fun (f := classPairing P j k ((∑ i, c i • eB i) - y)) (g := 0)
    (eA.ext fun i => ?_) x
  rw [map_sub, LinearMap.sub_apply, hy, map_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
  · rw [map_smul, LinearMap.smul_apply, ← G.classA_repA j (eA i), ← G.classB_repB k (eB i),
      classPairing_apply, hdual, if_pos rfl, smul_eq_mul, mul_one, sub_self]
    rfl
  · intro l _ hl
    rw [map_smul, LinearMap.smul_apply, ← G.classA_repA j (eA i), ← G.classB_repB k (eB l),
      classPairing_apply, hdual, if_neg hl, smul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- A linear family of forms gives linearly the classes of `H(M, ∂₁M)` which pair as they do
against the representatives. -/
theorem exists_classA_of_pairing {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Θ : V →ₗ[ℝ] smoothForms (𝓡∂ (n + 1)) P.M p) :
    ∃ τ : V →ₗ[ℝ] P.cohomologyA p, ∀ k v (y : P.cohomologyB k),
      classPairing P p k y (τ v) = P.wedgeIntegral (G.repB k y).1.1 (Θ v).1 := by
  have hne : ∀ k, p + k ≠ n + 1 → ∀ (τ : V →ₗ[ℝ] P.cohomologyA p) v (y : P.cohomologyB k),
      classPairing P p k y (τ v) = P.wedgeIntegral (G.repB k y).1.1 (Θ v).1 := fun k hk τ v y => by
    rw [classPairing_eq_zero P hk, P.wedgeIntegral_eq_zero_of_ne hk]
    rfl
  by_cases hp : p ≤ n + 1
  swap
  · exact ⟨0, fun k => hne k (by omega) 0⟩
  let F : V →ₗ[ℝ] P.cohomologyB (n + 1 - p) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun v y => P.wedgeIntegral (G.repB _ y).1.1 (Θ v).1)
    (fun v v' y => by
      rw [map_add]
      exact P.wedgeIntegral_add_right (G.repB _ y).1.2.1 (Θ v).2 (Θ v').2)
    (fun c v y => by
      rw [map_smul]
      exact integral_wedgeForms_smul_right _ _ _ _)
    (fun v y y' => by
      rw [map_add]
      exact P.wedgeIntegral_add_left (G.repB _ y).1.2.1 (G.repB _ y').1.2.1 (Θ v).2)
    (fun c v y => by
      rw [map_smul]
      exact integral_wedgeForms_smul_left _ _ _ _)
  obtain ⟨s, hs⟩ := (classPairing P p (n + 1 - p)).flip.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (surjective_classPairing_flip P (by omega)))
  refine ⟨s.comp F, fun k v y => ?_⟩
  by_cases hk : p + k = n + 1
  · obtain rfl : k = n + 1 - p := by omega
    exact LinearMap.congr_fun (LinearMap.congr_fun hs (F v)) y
  · exact hne k hk _ v y

/-- A linear family of forms gives linearly the classes of `H(M, ∂₂M)` which pair as they do
against the representatives. -/
theorem exists_classB_of_pairing {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Θ : V →ₗ[ℝ] smoothForms (𝓡∂ (n + 1)) P.M q) :
    ∃ σ : V →ₗ[ℝ] P.cohomologyB q, ∀ k v (x : P.cohomologyA k),
      classPairing P k q (σ v) x = P.wedgeIntegral (Θ v).1 (G.repA k x).1.1 := by
  have hne : ∀ k, k + q ≠ n + 1 → ∀ (σ : V →ₗ[ℝ] P.cohomologyB q) v (x : P.cohomologyA k),
      classPairing P k q (σ v) x = P.wedgeIntegral (Θ v).1 (G.repA k x).1.1 := fun k hk σ v x => by
    rw [classPairing_eq_zero P hk, P.wedgeIntegral_eq_zero_of_ne hk]
    rfl
  by_cases hq : q ≤ n + 1
  swap
  · exact ⟨0, fun k => hne k (by omega) 0⟩
  let F : V →ₗ[ℝ] P.cohomologyA (n + 1 - q) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun v x => P.wedgeIntegral (Θ v).1 (G.repA _ x).1.1)
    (fun v v' x => by
      rw [map_add]
      exact P.wedgeIntegral_add_left (Θ v).2 (Θ v').2 (G.repA _ x).1.2.1)
    (fun c v x => by
      rw [map_smul]
      exact integral_wedgeForms_smul_left _ _ _ _)
    (fun v x x' => by
      rw [map_add]
      exact P.wedgeIntegral_add_right (Θ v).2 (G.repA _ x).1.2.1 (G.repA _ x').1.2.1)
    (fun c v x => by
      rw [map_smul]
      exact integral_wedgeForms_smul_right _ _ _ _)
  obtain ⟨s, hs⟩ := (classPairing P (n + 1 - q) q).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (surjective_classPairing P (by omega)))
  refine ⟨s.comp F, fun k v x => ?_⟩
  by_cases hk : k + q = n + 1
  · obtain rfl : k = n + 1 - q := by omega
    exact LinearMap.congr_fun (LinearMap.congr_fun hs (F v)) x
  · exact hne k hk _ v x

/-- A class which pairs as a closed relative form is its class. -/
theorem classA_eq_of_pairing (α : P.closedA p) (x : P.cohomologyA p)
    (hx : ∀ k (y : P.cohomologyB k),
      classPairing P p k y x = P.wedgeIntegral (G.repB k y).1.1 α.1.1) :
    x = P.classA p α := by
  by_cases hp : p ≤ n + 1
  · refine sub_eq_zero.1 (eq_zero_of_classPairing_left P (q := n + 1 - p) (by omega) _ fun y => ?_)
    rw [map_sub, hx, ← classPairing_apply, G.classB_repB, sub_self]
  · exact (P.cohomologyA_eq_zero (by omega) _).trans (P.cohomologyA_eq_zero (by omega) _).symm

/-- A class of `H(M, ∂₂M)` which pairs as a closed relative form is its class. -/
theorem classB_eq_of_pairing (β : P.closedB q) (y : P.cohomologyB q)
    (hy : ∀ k (x : P.cohomologyA k),
      classPairing P k q y x = P.wedgeIntegral β.1.1 (G.repA k x).1.1) :
    y = P.classB q β := by
  by_cases hq : q ≤ n + 1
  · refine sub_eq_zero.1 (eq_zero_of_classPairing_right P (p := n + 1 - q) (by omega) _ fun x => ?_)
    rw [map_sub, LinearMap.sub_apply, hy, ← classPairing_apply, G.classA_repA, sub_self]
  · exact (P.cohomologyB_eq_zero (by omega) _).trans (P.cohomologyB_eq_zero (by omega) _).symm

/-- **The periods of a closed form** are the action of the fields on `∂₂M` against its restriction
to `∂₁M` and the class which pairs as the form. -/
theorem effectiveAction_bField_add_of_pairing (hpq : p + q = n) (ψ : formsOn P P.bPart p)
    (hψd : Manifold.extDeriv (𝓡 n) ψ.1 = 0) (φ : formsOn P P.aPart q)
    {Φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hΦ : IsSmoothForm (𝓡∂ (n + 1)) Φ) (hΦd : Manifold.extDeriv (𝓡∂ (n + 1)) Φ = 0)
    (hφ : ∀ y ∈ P.aPart, φ.1 y = pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ y) (x : P.cohomologyA q)
    (hx : ∀ k (y : P.cohomologyB k),
      classPairing P q k y x = P.wedgeIntegral (G.repB k y).1.1 Φ) :
    effectiveAction G [⟨Sum.inr (Sum.inr p), ψ⟩, ⟨Sum.inr (Sum.inl q), φ⟩] +
        effectiveAction G [⟨Sum.inr (Sum.inr p), ψ⟩, leftPoint _ (residualA P q x)] =
      (-1) ^ (n + p * (1 + q)) *
        boundaryWedgeIntegral ψ.1 (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ) := by
  obtain ⟨r, eA, eB, hdual, hdη⟩ := G.isPropagator.2.2.2.1
  obtain ⟨k₀, rfl⟩ : ∃ k₀ : Fin (n + 2), (k₀ : ℕ) = q := ⟨⟨q, by omega⟩, rfl⟩
  let α : ∀ k : Fin (n + 2), Fin (r k) → P.closedA k := fun k i => G.repA _ (eA k i)
  let β : ∀ k : Fin (n + 2), Fin (r k) → P.closedB (n + 1 - k) := fun k i => G.repB _ (eB k i)
  have hKI := G.isPropagator.boundaryKernelIntegral_eq (α := α) (β := β) (fun z hz => by
      ext w
      exact (hdη z hz w).trans (crossForm_apply α β z w).symm) hpq ψ.2.1 hψd
    (formsOn_bPart_apply ψ) hΦ hΦd hφ φ.2.2
  let f : P.cohomologyA k₀ →ₗ[ℝ] ℝ :=
    { toFun := fun a => boundaryWedgeIntegral ψ.1
        (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k₀ a).1.1)
      map_add' := fun a a' => boundaryWedgeIntegral_repA_add G a a' ψ.2.1
      map_smul' := fun c a => boundaryWedgeIntegral_repA_smul G c a ψ.1 }
  have hsum : ∑ k : Fin (n + 2), ∑ i,
      boundaryWedgeIntegral ψ.1 (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (α k i).1.1) *
        P.wedgeIntegral (β k i).1.1 Φ = f x := by
    rw [Finset.sum_eq_single k₀ (fun k _ hk => Finset.sum_eq_zero fun i _ =>
      mul_eq_zero_of_right _ (P.wedgeIntegral_eq_zero_of_ne ?_ _ _)) (by simp),
      ← G.sum_smul_eq_of_pairing_left (by omega) (eA k₀) (eB k₀) (hdual k₀) x _
        (fun i => hx _ (eB k₀ i)), map_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    · have := k.2
      have := fun h : (k : ℕ) = k₀ => hk (Fin.ext h)
      omega
  have hsgn : (-1 : ℝ) ^ (n + 1) * (-1) ^ ((p + n) * (1 + (k₀ : ℕ))) * (-1) ^ (n * p) =
      -((-1) ^ (n + p * (1 + (k₀ : ℕ)))) := by
    rw [← pow_add, ← pow_add, ← mul_neg_one (a := (-1 : ℝ) ^ _), ← pow_succ]
    refine neg_one_pow_congr ?_
    by_cases hp' : Even p <;> by_cases hq' : Even (k₀ : ℕ) <;>
      simp [← hpq, Nat.even_add, Nat.even_mul, hp', hq']
  rw [effectiveAction_inr_inl, effectiveAction_inr_residualA, hKI, hsum,
    show boundaryWedgeIntegral ψ.1
      (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k₀ x).1.1) = f x from rfl, ← pow_add (-1 : ℝ) n]
  linear_combination (f x - boundaryWedgeIntegral ψ.1 (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ)) *
    hsgn

/-- **The periods of a closed form, mirrored**: the action of its restriction to `∂₂M` and of the
class which pairs as the form against a closed field on `∂₁M`. -/
theorem effectiveAction_aField_add_of_pairing (hpq : p + q = n) (φ : formsOn P P.aPart q)
    (hφd : Manifold.extDeriv (𝓡 n) φ.1 = 0) (ψ : formsOn P P.bPart p)
    {Ψ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hΨ : IsSmoothForm (𝓡∂ (n + 1)) Ψ) (hΨd : Manifold.extDeriv (𝓡∂ (n + 1)) Ψ = 0)
    (hψ : ∀ y ∈ P.bPart, ψ.1 y = pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Ψ y) (y : P.cohomologyB p)
    (hy : ∀ k (x : P.cohomologyA k),
      classPairing P k p y x = P.wedgeIntegral Ψ (G.repA k x).1.1) :
    effectiveAction G [leftPoint _ (residualB P p y), ⟨Sum.inr (Sum.inl q), φ⟩] +
        effectiveAction G [⟨Sum.inr (Sum.inr p), ψ⟩, ⟨Sum.inr (Sum.inl q), φ⟩] =
      (-1) ^ (n + 1 + p * (1 + q)) *
        boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Ψ) φ.1 := by
  obtain ⟨r, eA, eB, hdual, hdη⟩ := G.isPropagator.2.2.2.1
  obtain ⟨k₀, rfl⟩ : ∃ k₀ : Fin (n + 2), n + 1 - (k₀ : ℕ) = p :=
    ⟨⟨n + 1 - p, by omega⟩, by simp; omega⟩
  let α : ∀ k : Fin (n + 2), Fin (r k) → P.closedA k := fun k i => G.repA _ (eA k i)
  let β : ∀ k : Fin (n + 2), Fin (r k) → P.closedB (n + 1 - k) := fun k i => G.repB _ (eB k i)
  have hKI := G.isPropagator.boundaryKernelIntegral_eq_of_mirror (α := α) (β := β) (fun z hz => by
      ext w
      exact (hdη z hz w).trans (crossForm_apply α β z w).symm) hpq hΨ hΨd hψ ψ.2.1 ψ.2.2 φ.2.1 hφd
    fun z hz => φ.2.2 z hz
  let f : P.cohomologyB (n + 1 - k₀) →ₗ[ℝ] ℝ :=
    { toFun := fun b => boundaryWedgeIntegral
        (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB _ b).1.1) φ.1
      map_add' := fun b b' => boundaryWedgeIntegral_repB_add G b b' φ.2.1
      map_smul' := fun c b => boundaryWedgeIntegral_repB_smul G c b φ.1 }
  have hsum : ∑ k : Fin (n + 2), ∑ i,
      boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β k i).1.1) φ.1 *
        P.wedgeIntegral Ψ (α k i).1.1 = f y := by
    rw [Finset.sum_eq_single k₀ (fun k _ hk => Finset.sum_eq_zero fun i _ =>
      mul_eq_zero_of_right _ (P.wedgeIntegral_eq_zero_of_ne ?_ _ _)) (by simp),
      ← G.sum_smul_eq_of_pairing_right (by omega) (eA k₀) (eB k₀) (hdual k₀) y _
        (fun i => hy _ (eA k₀ i)), map_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    · have := k.2
      have := fun h : (k : ℕ) = k₀ => hk (Fin.ext h)
      omega
  obtain ⟨k, hk⟩ : ∃ k, k = n + 1 - (k₀ : ℕ) := ⟨_, rfl⟩
  have hsgn : (-1 : ℝ) ^ (n + 1) * (-1) ^ ((k + n) * (1 + q)) * (-1) ^ (n * k) =
      (-1) ^ (n + 1 + k * (1 + q)) := by
    rw [← hk] at hpq
    rw [← pow_add, ← pow_add]
    refine neg_one_pow_congr ?_
    by_cases hp' : Even k <;> by_cases hq' : Even q <;>
      simp [← hpq, Nat.even_add, Nat.even_mul, hp', hq']
  rw [hk] at hsgn
  rw [effectiveAction_residualB_inl, effectiveAction_inr_inl, hKI, hsum,
    show boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl
      (G.repB _ y).1.1) φ.1 = f y from rfl, ← pow_add]
  linear_combination (boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Ψ) φ.1 - f y) *
    hsgn

/-- A representative relative to `∂₁M` integrates to zero over `∂₂M` against a closed form. -/
theorem boundaryWedgeIntegral_repA_eq_zero {k : ℕ} (x : P.cohomologyA k)
    (ψ : formsOn P P.bPart p) {Ψ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hΨ : IsSmoothForm (𝓡∂ (n + 1)) Ψ) (hΨd : Manifold.extDeriv (𝓡∂ (n + 1)) Ψ = 0)
    (hψ : ∀ y ∈ P.bPart, ψ.1 y = pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Ψ y) :
    boundaryWedgeIntegral ψ.1 (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k x).1.1) = 0 := by
  by_cases hpk : p + k = n
  swap
  · exact boundaryWedgeIntegral_eq_zero_of_degree _ _ hpk
  have e : wedgeForms ψ.1 (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k x).1.1) =
      wedgeForms (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Ψ)
        (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k x).1.1) :=
    funext fun y => by
      by_cases hy : y ∈ P.bPart
      · exact LocalCohomology.wedgeForms_apply_congr (hψ y hy) rfl
      · exact (BoundaryKernel.wedgeForms_eq_zero_right
          ((G.repA k x).1.2.2 y (not_not.1 hy))).trans
          (BoundaryKernel.wedgeForms_eq_zero_right ((G.repA k x).1.2.2 y (not_not.1 hy))).symm
  have h1 := P.wedgeIntegral_eq_zero_left (b := (G.repA k x).1.1) hΨd
  have h2 := P.wedgeIntegral_eq_zero_right Ψ (P.extDeriv_eq_zero (G.repA k x))
  rw [boundaryWedgeIntegral, e,
    P.isBoundary.integral_wedge_pullback P.smooth_incl hpk hΨ (G.repA k x).1.2.1]
  show P.wedgeIntegral _ _ + _ * P.wedgeIntegral _ _ = 0
  rw [h1, h2, mul_zero, add_zero]

/-- **A field on `∂₂M` which restricts a closed form does not meet the residual fields.** -/
theorem effectiveAction_residual_bField_eq_zero {g : ℤ} (v : ResidualFields P g)
    (ψ : formsOn P P.bPart p) {Ψ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hΨ : IsSmoothForm (𝓡∂ (n + 1)) Ψ) (hΨd : Manifold.extDeriv (𝓡∂ (n + 1)) Ψ = 0)
    (hψ : ∀ y ∈ P.bPart, ψ.1 y = pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Ψ y) :
    effectiveAction G [leftPoint (boundaryFields P) v, ⟨Sum.inr (Sum.inr p), ψ⟩] = 0 := by
  have h1 : orderedAction G (leftPoint _ v) ⟨Sum.inr (Sum.inr p), ψ⟩ = 0 := rfl
  have h2 : orderedAction G ⟨Sum.inr (Sum.inr p), ψ⟩ (leftPoint _ v) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun k =>
      mul_eq_zero_of_right _ (G.boundaryWedgeIntegral_repA_eq_zero (v.1 k) ψ hΨ hΨd hψ)
  simp only [effectiveAction, h1, h2, mul_zero, add_zero]

end BVBFV.GaugeFixing
