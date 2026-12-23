/-
Uniqueness, integrability and root strings of the highest weight modules of affine `sl(N)`.
-/
import Canon.Lemmas.ConformalBlock.Integrable.HighestVectors
import Canon.Lemmas.ConformalBlock.Integrable.SlModule

/-!
# Root strings of the integrable highest weight modules

A module `H_λ` of affine `sl(N)` at level `K` is determined up to one isomorphism by its weight, and
determines its weight and the line of its highest weight vector.  Every root vector acts on it
locally nilpotently.  The lowering operators of the simple affine roots kill the highest weight
vector in the powers `λ i + 1` and `K - (λ, θ) + 1` and in no smaller ones.

## Main results

* `CFT.IsIntegrableHighestWeight.existsUnique_linearEquiv`: uniqueness of the module.
* `CFT.IsIntegrableHighestWeight.eq_and_mem_span`: uniqueness of the weight and of the vector.
* `CFT.IsIntegrableHighestWeight.exists_pow_rootLoop_apply_eq_zero`: integrability.
* `CFT.IsIntegrableHighestWeight.isLeast_pow_simpleRoot`,
  `CFT.IsIntegrableHighestWeight.isLeast_pow_highestRoot`: the root strings.
-/

noncomputable section

open scoped TensorProduct
open LieAlgebra LieAlgebra.SpecialLinear QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

/-- The string of a highest weight vector of weight `m` under a locally nilpotent lowering operator
has length `m + 1`. -/
theorem isLeast_pow_apply_eq_zero {k L V : Type*} [Field k] [CharZero k] [LieRing L]
    [LieAlgebra k L] [AddCommGroup V] [Module k V] (ρ : L →ₗ⁅k⁆ Module.End k V) {e f : L}
    (hh : ⁅⁅e, f⁆, f⁆ = -((2 : k) • f)) {v : V} (hv0 : v ≠ 0) {m : ℕ} (he : ρ e v = 0)
    (hv : ρ ⁅e, f⁆ v = (m : k) • v) (hnil : ∃ j, (ρ f ^ j) v = 0) :
    IsLeast {j | (ρ f ^ j) v = 0} (m + 1) := by
  classical
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find hnil) fun h => hv0 <| by
    simpa [h] using Nat.find_spec hnil
  have h := lower_apply_pow_succ ρ hh he hv j
  rw [show (ρ f ^ (j + 1)) v = 0 by simpa [hj] using Nat.find_spec hnil, map_zero, eq_comm,
    smul_eq_zero, mul_eq_zero, sub_eq_zero] at h
  obtain rfl : m = j := by
    exact_mod_cast (h.resolve_right (Nat.find_min hnil (by omega))).resolve_left
      (Nat.cast_add_one_ne_zero j)
  exact ⟨by simpa [hj] using Nat.find_spec hnil,
    fun i hi => hj.symm.trans_le (Nat.find_min' hnil hi)⟩

/-- Nilpotence on a vector is carried back along an isomorphism. -/
theorem pow_apply_eq_zero_of_equiv {k V W : Type*} [Semiring k] [AddCommMonoid V] [Module k V]
    [AddCommMonoid W] [Module k W] (e : V ≃ₗ[k] W) {f : Module.End k V} {g : Module.End k W}
    (he : ∀ u, e (f u) = g (e u)) {u : V} {n : ℕ} (h : (g ^ n) (e u) = 0) : (f ^ n) u = 0 := by
  have hpow := Module.End.commute_pow_left_of_commute (f := e.toLinearMap)
    (LinearMap.ext fun u => (he u).symm) n
  exact e.map_eq_zero_iff.1 ((LinearMap.congr_fun hpow u).symm.trans h)

end LieAlgebra

namespace CFT.IsIntegrableHighestWeight

variable {N K : ℕ} {w : Fin (N - 1) → ℤ} {M : Type*} [AddCommGroup M] [Module ℂ M]
  {ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) (K : ℂ) M}
  {v : M}

/-- Two such modules of one weight and level are isomorphic by exactly one map that takes one
highest weight vector to the other. -/
theorem existsUnique_linearEquiv (hN : 2 ≤ N) (h : IsIntegrableHighestWeight N K w ρ v)
    {M' : Type*} [AddCommGroup M'] [Module ℂ M'] {ρ' : AffineLaurent.LevelModule
      (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) (K : ℂ) M'} {v' : M'}
    (h' : IsIntegrableHighestWeight N K w ρ' v') :
    ∃! e : M ≃ₗ[ℂ] M', (∀ z u, e (ρ.toLieHom z u) = ρ'.toLieHom z (e u)) ∧ e v = v' := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨-, hv, hp, hu, hH, hS⟩ := h
  obtain ⟨-, hv', hp', hu', hH', hS'⟩ := h'
  obtain ⟨e, he, hev⟩ := AffineLaurent.exists_linearEquiv_highestWeight_sl ρ ρ' (fun _ _ => rfl)
    (by exact_mod_cast Nat.succ_ne_zero (K + (n + 1))) (fun i => (w i : ℂ)) hv hv'
    (fun f x hf => hp f hf x) (fun f x hf => hp' f hf x) (fun i j _ h => hu i j h)
    (fun i j _ h => hu' i j h) hH hH' hS hS'
  refine ⟨e, ⟨he, hev⟩, fun e' ⟨he', hev'⟩ => LinearEquiv.toLinearMap_injective ?_⟩
  refine LinearMap.eqLocus_eq_top.1 ((hS (LinearMap.eqLocus (e' : M →ₗ[ℂ] M') e)
    fun z u hu => ?_).resolve_left fun h0 => hv ?_)
  · rw [LinearMap.mem_eqLocus] at hu ⊢
    exact (he' z u).trans ((congrArg _ hu).trans (he z u).symm)
  · rw [← Submodule.mem_bot ℂ, ← h0, LinearMap.mem_eqLocus]
    exact hev'.trans hev.symm

/-- The weight and, up to a factor, the highest weight vector are determined by the module. -/
theorem eq_and_mem_span (hN : 2 ≤ N) (h : IsIntegrableHighestWeight N K w ρ v)
    {w' : Fin (N - 1) → ℤ} {v' : M} (h' : IsIntegrableHighestWeight N K w' ρ v') :
    w' = w ∧ v' ∈ Submodule.span ℂ {v} := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have hv' : v' ∈ Submodule.span ℂ {v} :=
    AffineLaurent.mem_span_singleton_of_highest (fun _ _ => rfl) h.2.2.2.2.2 h.2.1
      (fun f x hf => h.2.2.1 f hf x) (fun i j _ => h.2.2.2.1 i j) (fun i => ⟨_, h.2.2.2.2.1 i⟩)
      (fun f x hf => h'.2.2.1 f hf x) (fun i j _ => h'.2.2.2.1 i j) fun i => ⟨_, h'.2.2.2.2.1 i⟩
  refine ⟨funext fun i => ?_, hv'⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv'
  have := (h'.2.2.2.2.1 i).symm.trans ((map_smul _ _ _).trans (congrArg _ (h.2.2.2.2.1 i)))
  rw [smul_comm c] at this
  exact_mod_cast smul_left_injective ℂ h'.2.1 this

/-- Every root vector acts locally nilpotently. -/
theorem exists_pow_rootLoop_apply_eq_zero (hN : 2 ≤ N) (h : IsIntegrableHighestWeight N K w ρ v)
    (i j : Fin N) (hij : i ≠ j) (m : ℤ) (u : M) :
    ∃ k, (ρ.toLieHom (AffineLaurent.rootLoop (slTraceForm_lieInvariant N) (slTraceForm_isSymm N)
      i j hij m) ^ k) u = 0 := by
  obtain ⟨e, ⟨he, -⟩, -⟩ :=
    h.existsUnique_linearEquiv hN (isIntegrableHighestWeight_slRep hN ⟨w, h.1⟩)
  obtain ⟨k, hk⟩ := slRep_rootLoop_pow_apply_eq_zero hN ⟨w, h.1⟩ i j hij m (e u)
  exact ⟨k, pow_apply_eq_zero_of_equiv e (he _) hk⟩

/-- The lowering operator `E (i + 1) i` kills the highest weight vector first in the power
`λ i + 1`. -/
theorem isLeast_pow_simpleRoot (hN : 2 ≤ N) (h : IsIntegrableHighestWeight N K w ρ v)
    (i : Fin (N - 1)) :
    IsLeast {k | (ρ.toLieHom (AffineLaurent.loop _ _ ((1 : LaurentSeries ℂ) ⊗ₜ
      single (⟨i + 1, by omega⟩ : Fin N) ⟨i, by omega⟩ (by simp) 1)) ^ k) v = 0}
      ((w i).toNat + 1) := by
  have hne : (⟨i, by omega⟩ : Fin N) ≠ ⟨i + 1, by omega⟩ := by simp
  have hw : 0 ≤ w i := ((CartanDatum.mem_levelWeights_typeA_iff (by omega)).mp h.1).1 i
  rw [← AffineLaurent.rootLoop_zero]
  refine isLeast_pow_apply_eq_zero ρ.toLieHom
    (AffineLaurent.rootLoop_lie_rootLoop_symm_lie (fun _ _ => rfl) hne (add_zero 0)) h.2.1
    ?_ ?_ (h.exists_pow_rootLoop_apply_eq_zero hN _ _ hne.symm 0 v)
  · rw [AffineLaurent.rootLoop_zero]
    exact h.2.2.2.1 _ _ (Fin.lt_def.2 (Nat.lt_succ_self _))
  · rw [AffineLaurent.rootLoop_lie_rootLoop_symm (fun _ _ => rfl) hne, add_zero, if_pos rfl,
      Int.cast_zero, zero_smul, add_zero, AffineLaurent.corootLoop, HahnSeries.single_zero_one,
      h.2.2.2.2.1 i, ← Int.cast_natCast, Int.toNat_of_nonneg hw]

/-- The coroot of the highest root acts on the highest weight vector by the sum of the `λ i`. -/
theorem highestCoroot_apply (hN : 2 ≤ N) (h : IsIntegrableHighestWeight N K w ρ v) :
    ρ.toLieHom (AffineLaurent.loop _ _ ((1 : LaurentSeries ℂ) ⊗ₜ
      singleSubSingle (⟨0, by omega⟩ : Fin N) ⟨N - 1, by omega⟩ 1)) v =
        ((∑ i, w i : ℤ) : ℂ) • v := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have hsum : singleSubSingle (⟨0, by omega⟩ : Fin (n + 2)) ⟨n + 1, by omega⟩ (1 : ℂ) =
      ∑ i : Fin (n + 1), singleSubSingle i.castSucc i.succ (1 : ℂ) := by
    ext1
    have h1 := Fin.sum_univ_succ fun i : Fin (n + 2) => Matrix.single i i (1 : ℂ)
    rw [Fin.sum_univ_castSucc] at h1
    simp only [AddSubmonoidClass.coe_finsetSum, val_singleSubSingle, Finset.sum_sub_distrib]
    exact sub_eq_sub_iff_add_eq_add.2 h1.symm
  show ρ.toLieHom (AffineLaurent.loop _ _ ((1 : LaurentSeries ℂ) ⊗ₜ
    singleSubSingle (⟨0, by omega⟩ : Fin (n + 2)) ⟨n + 1, by omega⟩ 1)) v = _
  rw [hsum, TensorProduct.tmul_sum, map_sum, map_sum, LinearMap.sum_apply, Int.cast_sum,
    Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => h.2.2.2.2.1 i

/-- The lowering operator `t⁻¹ E 1 N` kills the highest weight vector first in the power
`K - (λ, θ) + 1`. -/
theorem isLeast_pow_highestRoot (hN : 2 ≤ N) (h : IsIntegrableHighestWeight N K w ρ v) :
    IsLeast {k | (ρ.toLieHom (AffineLaurent.loop _ _ (HahnSeries.single (-1 : ℤ) (1 : ℂ) ⊗ₜ
      single (⟨0, by omega⟩ : Fin N) ⟨N - 1, by omega⟩ (by simp; omega) 1)) ^ k) v = 0}
      ((K - ∑ i, w i).toNat + 1) := by
  have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by simp; omega
  have hw : ∑ i, w i ≤ K := ((CartanDatum.mem_levelWeights_typeA_iff (by omega)).mp h.1).2
  refine isLeast_pow_apply_eq_zero ρ.toLieHom
    (AffineLaurent.rootLoop_lie_rootLoop_symm_lie (fun _ _ => rfl) hne.symm (add_neg_cancel 1))
    h.2.1 (h.2.2.1 _ (fun k hk => HahnSeries.coeff_single_of_ne (by omega)) _) ?_
    (h.exists_pow_rootLoop_apply_eq_zero hN _ _ hne (-1) v)
  have hneg : singleSubSingle (⟨N - 1, by omega⟩ : Fin N) ⟨0, by omega⟩ (1 : ℂ) =
      (-1 : ℂ) • singleSubSingle (⟨0, by omega⟩ : Fin N) ⟨N - 1, by omega⟩ (1 : ℂ) := by
    ext1; simp
  rw [AffineLaurent.rootLoop_lie_rootLoop_symm (fun _ _ => rfl) hne.symm, add_neg_cancel,
    if_pos rfl, AffineLaurent.add_smul_center_apply, AffineLaurent.corootLoop,
    HahnSeries.single_zero_one, hneg, TensorProduct.tmul_smul, map_smul, map_smul,
    LinearMap.smul_apply, h.highestCoroot_apply hN, smul_smul, ← add_smul]
  congr 1
  have hK := congrArg (Int.cast : ℤ → ℂ) (Int.toNat_of_nonneg (sub_nonneg.2 hw))
  push_cast at hK ⊢
  rw [hK]
  ring

end CFT.IsIntegrableHighestWeight

end
