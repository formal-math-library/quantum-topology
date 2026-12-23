/-
The evaluation pairing on symmetric polynomials at roots of unity.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Weight
import Canon.Lemmas.DAHA.TypeA.Stable.Extremal
import Canon.Lemmas.DAHA.TypeA.Stable.Symmetrizer
import Canon.Lemmas.DAHA.TypeA.Stable.SymmetricWords
import Canon.Lemmas.DAHA.TypeA.Stable.Representation
import Canon.Lemmas.DAHA.TypeA.Stable.StableValues

/-!
# The evaluation pairing at roots of unity

The pairing is `{f, g} = {f(Y) g(X)}_ev`.  Given a symmetric eigenvector at every admissible
point, with non-zero value at `t^(-ρ)`, its radical on symmetric polynomials consists of those
that vanish at the admissible points, and the functional `weightSum` is represented by the delta
function at `t^(-ρ)`.

## Main definitions

* `DAHA.TypeA.IsPointEigenvector q v p P`: a symmetric eigenvector of the point of `p`.
* `DAHA.TypeA.deltaFunction q v β P`: the combination that represents `weightSum`.

## Main results

* `DAHA.TypeA.mem_vanishingSubmodule_iff_pairing`: the radical.
* `DAHA.TypeA.mul_deltaFunction`, `DAHA.TypeA.evalPoint_deltaFunction_rho_ne_zero`: the delta
  function.
-/

noncomputable section

open Finset

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n M β : ℕ} [NeZero M] {q v : Kˣ}

omit [NeZero M] in
/-- Below the order of `q` the parameter `t = v²` is not `1`. -/
theorem sq_ne_one_of_isPrimitiveRoot (hβ : 0 < β) (hM : β * (n + 1) < M)
    (hq : IsPrimitiveRoot q M) (ht : v ^ 2 = q ^ β) : (v : K) ^ 2 ≠ 1 := fun h => by
  have h1 : q ^ β = 1 := ht ▸ Units.ext (by simpa using h)
  have := Nat.le_of_dvd hβ (hq.dvd_of_pow_eq_one β h1)
  have : β * 1 ≤ β * (n + 1) := Nat.mul_le_mul_left β (by omega)
  omega

omit [NeZero M] in
/-- An admissible permutation of the point of `t^(-ρ)` is that point. -/
theorem eq_rhoPoint_of_perm (hβ : 0 < β) (hM : β * (n + 1) < M) (σ : Equiv.Perm (Fin (n + 1)))
    {p : Fin (n + 1) → ZMod M} (hσ : p = rhoPoint n M β ∘ σ) (hp : IsAdmissiblePoint β p) :
    p = rhoPoint n M β := by
  have hmono : StrictMono σ.symm := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    by_contra hcon
    have hlt : σ.symm i.succ < σ.symm i.castSucc :=
      lt_of_le_of_ne (not_lt.1 hcon) fun h => Fin.castSucc_lt_succ.ne' (σ.symm.injective h)
    have h := (hp _ _ hlt).2
    rw [hσ, Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at h
    have hd : rhoPoint n M β i.castSucc - rhoPoint n M β i.succ =
        ((M - β : ℕ) : ZMod M) := by
      rw [Nat.cast_sub (by nlinarith), ZMod.natCast_self]
      simp only [rhoPoint, Fin.val_castSucc, Fin.val_succ, Nat.mul_add, Nat.mul_one, Nat.cast_add]
      ring
    rw [hd, ZMod.val_natCast_of_lt (by omega)] at h
    omega
  rw [hσ]
  funext j
  have hid : σ.symm (σ j) = σ j := le_antisymm (hmono.le_id _) (hmono.id_le _)
  rw [Function.comp_apply, ← hid, Equiv.symm_apply_apply]

/-- The product over `j` of `X_j - c` is symmetric. -/
theorem simpleSwap_prod_sub (c : K) (i : Fin n) :
    simpleSwap i (∏ j : Fin (n + 1), ((mon (eps j) : Laurent K n) - algebraMap K _ c)) =
      ∏ j : Fin (n + 1), ((mon (eps j) : Laurent K n) - algebraMap K _ c) := by
  rw [map_prod]
  simp only [map_sub, AlgEquiv.commutes, simpleSwap_mon, swapExponent_eps]
  exact Equiv.prod_comp (Equiv.swap i.castSucc i.succ)
    fun j => (mon (eps j) : Laurent K n) - algebraMap K _ c

/-- A symmetric polynomial that is non-zero at `t^(-ρ)` and vanishes at every other admissible
point. -/
theorem exists_symmetric_indicator (hM : β * (n + 1) < M) (hβ : 0 < β)
    (hq : IsPrimitiveRoot q M) :
    ∃ g : Laurent K n, (∀ i, simpleSwap i g = g) ∧
      evalPoint (pointCoord q v (rhoPoint n M β)) g ≠ 0 ∧
      ∀ p, IsAdmissiblePoint β p → p ≠ rhoPoint n M β →
        evalPoint (pointCoord q v p) g = 0 := by
  classical
  set T : Finset (ZMod M) := univ \ univ.image (rhoPoint n M β)
  set c : ZMod M → K := fun a => ((v ^ (-(n : ℤ)) * q ^ a.val : Kˣ) : K)
  refine ⟨∏ a ∈ T, ∏ j : Fin (n + 1), ((mon (eps j) : Laurent K n) - algebraMap K _ (c a)),
    fun i => ?_, ?_, fun p hp hne => ?_⟩
  · rw [map_prod]
    exact prod_congr rfl fun a _ => simpleSwap_prod_sub (c a) i
  · simp only [map_prod, map_sub, evalPoint_mon_eps, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, prod_ne_zero_iff]
    intro a ha j _ h
    refine (mem_sdiff.1 ha).2 (mem_image.2 ⟨j, mem_univ _, ?_⟩)
    exact pointCoord_injective (p' := fun _ => a) (j := j) hq (Units.ext (sub_eq_zero.1 h))
  · simp only [map_prod, map_sub, evalPoint_mon_eps, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply]
    by_contra hprod
    rw [← ne_eq, prod_ne_zero_iff] at hprod
    have hsub : ∀ j, p j ∈ univ.image (rhoPoint n M β) := fun j => by
      by_contra hj
      exact (prod_ne_zero_iff.1 (hprod (p j) (mem_sdiff.2 ⟨mem_univ _, hj⟩))) j (mem_univ _)
        (sub_self _)
    simp only [mem_image, mem_univ, true_and] at hsub
    choose σ hσ using hsub
    have hinj : Function.Injective σ := fun a b hab => by
      have hpab : p a = p b := by rw [← hσ a, ← hσ b, hab]
      rcases lt_trichotomy a b with hlt | heq | hlt
      · exact absurd hpab (hp.coord_ne hβ hlt)
      · exact heq
      · exact absurd hpab.symm (hp.coord_ne hβ hlt)
    exact hne (eq_rhoPoint_of_perm hβ hM (Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj))
      (funext fun j => (hσ j).symm) hp)

omit [NeZero M] in
/-- The weight of the point of `t^(-ρ)` is not zero. -/
theorem pointWeight_rhoPoint_ne_zero (hM : β * (n + 1) < M) (hq : IsPrimitiveRoot q M) :
    pointWeight q β (rhoPoint n M β) ≠ 0 := by
  refine prod_ne_zero_iff.2 fun x hx => mul_ne_zero (Units.ne_zero _) ?_
  simp only [indexPairs, mem_filter, mem_univ, true_and] at hx
  have hd := isAdmissiblePoint_rhoPoint hM _ _ hx
  refine prod_ne_zero_iff.2 fun j hj h => ?_
  rw [mem_range] at hj
  set d := (rhoPoint n M β x.2 - rhoPoint n M β x.1).val
  have he : ((d + 1 + j - β : ℕ) : ℤ) = (d : ℤ) - β + 1 + j := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [sub_eq_zero, eq_comm, Units.val_eq_one, ← he, zpow_natCast] at h
  have := Nat.le_of_dvd (by omega) (hq.dvd_of_pow_eq_one _ h)
  omega

/-- A symmetric eigenvector of the symmetric functions of the `Y` at the point of `p`, with
non-zero value at `t^(-ρ)`. -/
def IsPointEigenvector (q v : Kˣ) (p : Fin (n + 1) → ZMod M) (P : Laurent K n) : Prop :=
  (∀ i, simpleSwap i P = P) ∧ evalRho v P ≠ 0 ∧
    ∀ b : Laurent K n, (∀ i, simpleSwap i b = b) →
      scaledRep n q 1 v (yLaurent b) P = evalPoint (pointCoord q v p) b • P

omit [NeZero M] in
/-- The pairing with an eigenvector is the value at its point. -/
theorem IsPointEigenvector.pairing {p : Fin (n + 1) → ZMod M} {P g : Laurent K n}
    (hP : IsPointEigenvector q v p P) (hg : ∀ i, simpleSwap i g = g) :
    scaledEvaluation n q 1 v (yLaurent g * scaledOfLaurent P) =
      evalPoint (pointCoord q v p) g * evalRho v P := by
  rw [evaluation_mul_ofLaurent, hP.2.2 g hg, map_smul, smul_eq_mul]

/-- The pairing with a polynomial that vanishes at the admissible points is zero. -/
theorem pairing_eq_zero_of_mem (hβ : 0 < β) (hM : β * (n + 1) < M) (hq : IsPrimitiveRoot q M)
    (ht : v ^ 2 = q ^ β) (H : ScaledAlgebra n q 1 v) {g : Laurent K n}
    (hg : g ∈ vanishingSubmodule q v β M) : scaledEvaluation n q 1 v (H * scaledOfLaurent g) = 0 := by
  rw [evaluation_mul_ofLaurent, ← evalPoint_rhoPoint hq.pow_eq_one ht]
  exact polynomialRep_mem_vanishingSubmodule hβ hq ht H g hg _ (isAdmissiblePoint_rhoPoint hM)

variable {P : (Fin (n + 1) → ZMod M) → Laurent K n}

/-- On symmetric polynomials the radical of the pairing consists of the polynomials that vanish
at the admissible points. -/
theorem mem_vanishingSubmodule_iff_pairing (hβ : 0 < β) (hM : β * (n + 1) < M)
    (hq : IsPrimitiveRoot q M) (ht : v ^ 2 = q ^ β)
    (hP : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector q v p (P p))
    {g : Laurent K n} (hg : ∀ i, simpleSwap i g = g) :
    g ∈ vanishingSubmodule q v β M ↔ ∀ f : Laurent K n, (∀ i, simpleSwap i f = f) →
      scaledEvaluation n q 1 v (yLaurent f * scaledOfLaurent g) = 0 := by
  refine ⟨fun h f _ => pairing_eq_zero_of_mem hβ hM hq ht _ h, fun h p hp => ?_⟩
  have h' := h (P p) (hP p hp).1
  rw [evaluation_yLaurent_mul_ofLaurent_comm (sq_ne_one_of_isPrimitiveRoot hβ hM hq ht)
    (hP p hp).1 hg, (hP p hp).pairing hg, mul_eq_zero] at h'
  exact h'.resolve_right (hP p hp).2.1

open Classical in
/-- The combination of eigenvectors that represents `weightSum` for the pairing. -/
def deltaFunction (q v : Kˣ) (β : ℕ) (P : (Fin (n + 1) → ZMod M) → Laurent K n) : Laurent K n :=
  ∑ p ∈ (univ : Finset (Fin (n + 1) → ZMod M)).filter (IsAdmissiblePoint β),
    (pointWeight q β p / evalRho v (P p)) • P p

/-- The delta function is symmetric. -/
theorem simpleSwap_deltaFunction (hP : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector q v p (P p))
    (i : Fin n) : simpleSwap i (deltaFunction q v β P) = deltaFunction q v β P := by
  classical
  simp only [deltaFunction, map_sum, map_smul]
  exact sum_congr rfl fun p hp => by rw [(hP p (mem_filter.1 hp).2).1]

/-- The pairing with the delta function is the weighted sum. -/
theorem pairing_deltaFunction (hP : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector q v p (P p))
    {g : Laurent K n} (hg : ∀ i, simpleSwap i g = g) :
    scaledEvaluation n q 1 v (yLaurent g * scaledOfLaurent (deltaFunction q v β P)) =
      weightSum (M := M) q v β g := by
  classical
  rw [deltaFunction, map_sum, mul_sum, map_sum, weightSum_apply]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨-, hp⟩ := mem_filter.1 hp
  rw [map_smul, mul_smul_comm, map_smul, smul_eq_mul, (hP p hp).pairing hg,
    mul_comm (evalPoint _ g), ← mul_assoc, div_mul_cancel₀ _ (hP p hp).2.1]

/-- Multiplication by a symmetric polynomial only sees its value at `t^(-ρ)` on the delta
function. -/
theorem mul_deltaFunction (hβ : 0 < β) (hM : β * (n + 1) < M) (hq : IsPrimitiveRoot q M)
    (ht : v ^ 2 = q ^ β) (hP : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector q v p (P p))
    {h : Laurent K n} (hh : ∀ i, simpleSwap i h = h) :
    h * deltaFunction q v β P - evalRho v h • deltaFunction q v β P ∈
      vanishingSubmodule q v β M := by
  have hv := sq_ne_one_of_isPrimitiveRoot (K := K) hβ hM hq ht
  set D := deltaFunction q v β P
  have hD := simpleSwap_deltaFunction (β := β) hP
  have hs : ∀ i, simpleSwap i (h * D - evalRho v h • D) = h * D - evalRho v h • D := fun i => by
    rw [map_sub, map_mul, map_smul, hh, hD]
  rw [mem_vanishingSubmodule_iff_pairing hβ hM hq ht hP hs]
  intro g hg
  obtain ⟨c, hc1, hc⟩ := weightSum_yLaurent (M := M) hβ hq ht h
  have hyg : ∀ i : Fin n,
      simpleSwap i (scaledRep n q 1 v (yLaurent h) g) =
        scaledRep n q 1 v (yLaurent h) g := fun i => by
    refine simpleSwap_eq_of_heckeUnit (v := v) ?_
    rw [← polynomialRep_yLaurent_heckeUnit hh i.2, heckeUnit_apply v i.2]
    rw [show (demazureLusztig v i g : Laurent K n) = (v : K) • g by
      rw [← mul_one g, demazureLusztig_mul v i (hg i), demazureLusztig_apply_one, mul_smul_comm],
      map_smul]
  have hcv : c = evalRho v h := by
    have h1 := evaluation_yLaurent_mul_ofLaurent_comm (q := q) (e := 1) hv hh
      (B := 1) (fun i => map_one _)
    rw [evaluation_mul_ofLaurent, evaluation_mul_ofLaurent, hc1, map_one yLaurent, map_one
      (scaledRep n q 1 v), Module.End.one_apply, map_smul, map_one, smul_eq_mul,
      mul_one] at h1
    exact h1
  rw [map_sub, map_mul scaledOfLaurent, map_smul, mul_sub, map_sub, mul_smul_comm, map_smul,
    smul_eq_mul, pairing_deltaFunction hP hg, ← evaluation_dualHom hv, map_mul dualHom,
    map_mul dualHom, MulOpposite.unop_mul,
    MulOpposite.unop_mul, dualHom_yLaurent hg, dualHom_ofLaurent hh, dualHom_ofLaurent hD,
    evaluation_mul_ofLaurent, map_mul (scaledRep n q 1 v), Module.End.mul_apply,
    ← evaluation_mul_ofLaurent, evaluation_yLaurent_mul_ofLaurent_comm hv hD hyg,
    pairing_deltaFunction hP hyg, hc, hcv, sub_self]

/-- The delta function vanishes at the other admissible points. -/
theorem evalPoint_deltaFunction_eq_zero (hβ : 0 < β) (hM : β * (n + 1) < M)
    (hq : IsPrimitiveRoot q M) (ht : v ^ 2 = q ^ β)
    (hP : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector q v p (P p))
    {p : Fin (n + 1) → ZMod M} (hp : IsAdmissiblePoint β p) (hne : p ≠ rhoPoint n M β) :
    evalPoint (pointCoord q v p) (deltaFunction q v β P) = 0 := by
  obtain ⟨g, hg, hρ, hz⟩ := exists_symmetric_indicator (K := K) (v := v) hM hβ hq
  have h := mul_deltaFunction hβ hM hq ht hP hg p hp
  rw [map_sub, map_mul, map_smul, hz p hp hne, zero_mul, zero_sub, neg_eq_zero, smul_eq_mul,
    mul_eq_zero] at h
  exact h.resolve_left (by rwa [← evalPoint_rhoPoint hq.pow_eq_one ht])

/-- The delta function is not zero at `t^(-ρ)`. -/
theorem evalPoint_deltaFunction_rho_ne_zero (hβ : 0 < β) (hM : β * (n + 1) < M)
    (hq : IsPrimitiveRoot q M) (ht : v ^ 2 = q ^ β)
    (hP : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector q v p (P p)) :
    evalPoint (pointCoord q v (rhoPoint n M β)) (deltaFunction q v β P) ≠ 0 := by
  classical
  intro h0
  have hmem : deltaFunction q v β P ∈ vanishingSubmodule q v β M := fun p hp => by
    by_cases h : p = rhoPoint n M β
    · rw [h, h0]
    · exact evalPoint_deltaFunction_eq_zero hβ hM hq ht hP hp h
  obtain ⟨g, hg, hρ, hz⟩ := exists_symmetric_indicator (K := K) (v := v) hM hβ hq
  have h := pairing_eq_zero_of_mem hβ hM hq ht (yLaurent g) hmem
  rw [pairing_deltaFunction hP hg, weightSum_apply, sum_eq_single (rhoPoint n M β)
    (fun p hp hne => by rw [hz p (mem_filter.1 hp).2 hne, mul_zero])
    (fun hn => absurd (mem_filter.2 ⟨mem_univ _, isAdmissiblePoint_rhoPoint hM⟩) hn)] at h
  exact mul_ne_zero (pointWeight_rhoPoint_ne_zero hM hq) hρ h

end DAHA.TypeA

end
