/-
Eigenvectors of the powers of a Frobenius-semilinear bijection.
-/
import Canon.Lemmas.ComplementaryLemmas.DieudonneManin.Ramify
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Eigenvectors of the powers of a semilinear map

Let `K` be the field of fractions of a ring that is complete for the powers of `π`, with
algebraically closed residue field and a lift of Frobenius that fixes `π`. Every injective
semilinear endomorphism `φ` of a non-zero finite-dimensional space over `K` has a non-zero vector
`v` with `φ ^ N v = π ^ r • v` for coprime integers `N ≥ 1` and `r`.

The number `r / N` is the least slope of the twisted polynomial that a cyclic vector satisfies, and
`v` is a component of an eigenvector over `K(π ^ (1 / N))`.

## Main definitions

* `ComplementaryLemmas.FractionLift`: the field of fractions with the extended lift of Frobenius.

## Main results

* `ComplementaryLemmas.FractionLift.exists_eigenvector`
-/

open Finset Polynomial Module

namespace ComplementaryLemmas

variable {p : ℕ} {O k : Type*} [CommRing O] [Field k]

/-- The field of fractions `K` of a complete ring with the extension `σ` of its lift of Frobenius:
every non-zero element of `K` is a unit of the ring times a power of `π`. -/
structure FractionLift (F : FrobeniusLift p O k) (K : Type*) [Field K] [Algebra O K] where
  /-- The extension of the lift of Frobenius. -/
  σ : K →+* K
  σ_algebraMap (a : O) : σ (algebraMap O K a) = algebraMap O K (F.τ a)
  injective : Function.Injective (algebraMap O K)
  π_ne_zero : F.π ≠ 0
  exists_eq (c : K) (hc : c ≠ 0) :
    ∃ (m : ℤ) (u : O), F.res u ≠ 0 ∧ c = algebraMap O K u * algebraMap O K F.π ^ m

/-- The product of additive endomorphisms is their composition. -/
theorem end_mul_apply {D : Type*} [AddCommGroup D] (f g : AddMonoid.End D) (x : D) :
    (f * g) x = f (g x) := rfl

/-- The powers of a semilinear map are semilinear. -/
theorem semilinear_pow {K D : Type*} [Field K] [AddCommGroup D] [Module K D] {σ : K →+* K}
    {φ : AddMonoid.End D} (hφ : ∀ (c : K) (x : D), φ (c • x) = σ c • φ x) (n : ℕ) (c : K) (x : D) :
    (φ ^ n) (c • x) = (σ ^ n) c • (φ ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', end_mul_apply, ih, hφ, end_mul_apply, pow_succ',
      RingHom.mul_def, RingHom.comp_apply]

/-- A solution of the equation of a cyclic vector gives an eigenvector with coordinates in a
larger ring, whose components are eigenvectors of a power. -/
theorem exists_components {K L D : Type*} [Field K] [CommRing L] [Algebra K L] [AddCommGroup D]
    [Module K D] {σ : K →+* K} {s : L →+* L} (hs : ∀ c, s (algebraMap K L c) = algebraMap K L (σ c))
    {φ : AddMonoid.End D} (hφ : ∀ (c : K) (x : D), φ (c • x) = σ c • φ x) {μ : Lˣ} (hμ : s μ = μ)
    {n : ℕ} {e : D} {a : ℕ → K}
    (he : (φ ^ (n + 1)) e = ∑ i ∈ range (n + 1), a i • (φ ^ i) e) {y : L}
    (hy : ∑ i ∈ range (n + 1), ((μ⁻¹ : Lˣ) : L) ^ (n + 1 - i) *
      algebraMap K L ((σ ^ (n - i)) (a i)) * (s ^ (n + 1 - i)) y = y) {N : ℕ} {c : K}
    (hN : (μ : L) ^ N = algebraMap K L c) :
    ∃ x : ℕ → L, x n = y ∧ ∀ f : L →ₗ[K] K, (∀ z, f (s z) = σ (f z)) →
      (φ ^ N) (∑ m ∈ range (n + 1), f (x m) • (φ ^ m) e) =
        c • ∑ m ∈ range (n + 1), f (x m) • (φ ^ m) e := by
  have hμ' : s ((μ⁻¹ : Lˣ) : L) = ((μ⁻¹ : Lˣ) : L) := by
    rw [← Units.mul_right_inj μ, Units.mul_inv, ← hμ, ← map_mul, Units.mul_inv, map_one]
  set x : ℕ → L := fun m => ∑ i ∈ range (m + 1), ((μ⁻¹ : Lˣ) : L) ^ (m + 1 - i) *
    algebraMap K L ((σ ^ (m - i)) (a i)) * (s ^ (m + 1 - i)) y with hx
  have hx0 : μ * x 0 = a 0 • s y := by
    simp [hx, Algebra.smul_def, ← mul_assoc]
  have hxs : ∀ m, μ * x (m + 1) = s (x m) + a (m + 1) • s y := fun m => by
    simp only [hx]
    rw [Finset.sum_range_succ, mul_add, map_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hi)
      rw [show m + 1 + 1 - i = (m + 1 - i) + 1 by omega, show m + 1 - i = (m - i) + 1 by omega,
        map_mul, map_mul, map_pow, hμ', hs, pow_succ' _ (m - i + 1), mul_assoc, mul_assoc,
        Units.mul_inv_cancel_left, ← mul_assoc, pow_succ' σ, pow_succ' s (m - i + 1)]
      rfl
    · simp [Algebra.smul_def, ← mul_assoc]
  refine ⟨x, hy, fun f hf => ?_⟩
  have hsm : ∀ (c : K) (z : L), c * f z = f (c • z) := fun c z => (f.map_smul c z).symm
  have hstep : ∀ t : ℕ, φ (∑ m ∈ range (n + 1), f (μ ^ t * x m) • (φ ^ m) e) =
      ∑ m ∈ range (n + 1), f (μ ^ (t + 1) * x m) • (φ ^ m) e := fun t => by
    have h1 : ∀ m, φ (f (μ ^ t * x m) • (φ ^ m) e) = f (μ ^ t * s (x m)) • (φ ^ (m + 1)) e :=
      fun m => by
        rw [hφ, ← hf, map_mul, map_pow, hμ, pow_succ', end_mul_apply]
    rw [map_sum, Finset.sum_congr rfl fun m _ => h1 m, Finset.sum_range_succ, he, hx, ← hx,
      show x n = y from hy, Finset.smul_sum, Finset.sum_range_succ' _ n,
      Finset.sum_range_succ' _ n, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [smul_smul, ← add_smul, mul_comm (f _), hsm, ← f.map_add, pow_succ (μ : L), mul_assoc, hxs,
        mul_add, mul_smul_comm]
    · rw [smul_smul, mul_comm (f _), hsm, pow_succ (μ : L), mul_assoc, hx0, mul_smul_comm]
  have hiter : ∀ t : ℕ, (φ ^ t) (∑ m ∈ range (n + 1), f (x m) • (φ ^ m) e) =
      ∑ m ∈ range (n + 1), f (μ ^ t * x m) • (φ ^ m) e := fun t => by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', end_mul_apply, ih, hstep]
  rw [hiter, hN, Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ => by
    rw [← Algebra.smul_def, f.map_smul, smul_eq_mul, smul_smul]

/-- In a finite-dimensional space a sequence with non-zero first term has a first term that is a
combination of the earlier ones. -/
theorem exists_linearIndependent_and_mem_span {K D : Type*} [Field K] [AddCommGroup D] [Module K D]
    [FiniteDimensional K D] {v : ℕ → D} (h0 : v 0 ≠ 0) :
    ∃ n, LinearIndependent K (fun i : Fin (n + 1) => v i) ∧
      v (n + 1) ∈ Submodule.span K (Set.range fun i : Fin (n + 1) => v i) := by
  by_contra! hcon
  have hall : ∀ n, LinearIndependent K (fun i : Fin (n + 1) => v i) := fun n => by
    induction n with
    | zero => exact (linearIndependent_unique_iff (v := fun i : Fin 1 => v i)).2 h0
    | succ n ih => exact linearIndependent_finSucc'.2 ⟨ih, hcon n ih⟩
  have := (hall (finrank K D)).fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

namespace FractionLift

variable {F : FrobeniusLift p O k} {K : Type*} [Field K] [Algebra O K] (E : FractionLift F K)

include E in
/-- The uniformiser is non-zero in the field of fractions. -/
theorem algebraMap_π_ne_zero : algebraMap O K F.π ≠ 0 :=
  (map_ne_zero_iff _ E.injective).2 E.π_ne_zero

/-- The extension of the lift of Frobenius fixes `π`. -/
theorem σ_π : E.σ (algebraMap O K F.π) = algebraMap O K F.π := by rw [E.σ_algebraMap, F.τ_π]

/-- The powers of the extension `σ` extend the powers of the lift of Frobenius. -/
theorem σ_pow_algebraMap (n : ℕ) (a : O) :
    (E.σ ^ n) (algebraMap O K a) = algebraMap O K ((F.τ ^ n) a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, E.σ_algebraMap, pow_succ',
      RingHom.mul_def, RingHom.comp_apply]

/-- The powers of `σ` fix the powers of `π`. -/
theorem σ_pow_π_zpow (n : ℕ) (m : ℤ) :
    (E.σ ^ n) (algebraMap O K F.π ^ m) = algebraMap O K F.π ^ m := by
  rw [map_zpow₀, σ_pow_algebraMap, F.τ_iterate_π]

variable [IsAlgClosed k]

/-- **Eigenvectors of the powers of a semilinear map.** An injective semilinear endomorphism `φ` of
a non-zero finite-dimensional space has a non-zero vector `v` with `φ ^ N v = π ^ r • v`, where
`r / N` is a fraction in lowest terms. -/
theorem exists_eigenvector (hp : 1 < p) {D : Type*} [AddCommGroup D] [Module K D]
    [FiniteDimensional K D] [Nontrivial D] {φ : AddMonoid.End D}
    (hφ : ∀ (c : K) (x : D), φ (c • x) = E.σ c • φ x) (hinj : Function.Injective φ) :
    ∃ v : D, v ≠ 0 ∧ ∃ α : ℚ, (φ ^ α.den) v = algebraMap O K F.π ^ α.num • v := by
  classical
  have hϖ := E.algebraMap_π_ne_zero
  set ϖ := algebraMap O K F.π
  obtain ⟨e, he⟩ := exists_ne (0 : D)
  -- the relation of the cyclic vector `e`
  obtain ⟨n, hli, hmem⟩ := exists_linearIndependent_and_mem_span (K := K)
    (v := fun i => (φ ^ i) e) he
  obtain ⟨a', ha'⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
  obtain ⟨a, ha⟩ : ∃ a : ℕ → K, (φ ^ (n + 1)) e = ∑ i ∈ range (n + 1), a i • (φ ^ i) e :=
    ⟨fun i => if h : i < n + 1 then a' ⟨i, h⟩ else 0, by
      rw [← ha', ← Fin.sum_univ_eq_sum_range (fun i => (if h : i < n + 1 then a' ⟨i, h⟩ else 0) •
        (φ ^ i) e)]
      exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.2]⟩
  choose! m u hmu using fun i => E.exists_eq (a i)
  -- the least slope
  obtain ⟨i₀, hi₀, hmin⟩ := ((range (n + 1)).filter fun i => a i ≠ 0).exists_min_image
    (fun i => (m i : ℚ) / (n + 1 - i : ℕ)) (by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hem
      rw [Finset.sum_eq_zero fun i hi => by rw [not_not.1 (hem hi), zero_smul]] at ha
      have hpow : Function.Injective (φ ^ (n + 1)) := by
        have : ((φ ^ (n + 1) : AddMonoid.End D) : D → D) = φ^[n + 1] := rfl
        rw [this]
        exact hinj.iterate _
      exact he (hpow (ha.trans (map_zero _).symm)))
  rw [Finset.mem_filter, Finset.mem_range] at hi₀
  set α : ℚ := m i₀ / (n + 1 - i₀ : ℕ) with hα
  have hN := α.den_ne_zero
  have hαd : (α.num : ℚ) / α.den = α := α.num_div_den
  have hle : ∀ i ≤ n, a i ≠ 0 → α.num * (n + 1 - i : ℕ) ≤ m i * α.den := fun i hi hai => by
    have h := hmin i (Finset.mem_filter.2 ⟨mem_range.2 (by omega), hai⟩)
    rw [← hαd, div_le_div_iff₀ (by exact_mod_cast α.den_pos)
      (by exact_mod_cast (by omega : 0 < n + 1 - i))] at h
    exact_mod_cast h
  have heq : α.den * m i₀ = α.num * (n + 1 - i₀ : ℕ) := by
    have h := hαd.trans hα
    rw [div_eq_div_iff (by exact_mod_cast hN) (by exact_mod_cast (by omega : n + 1 - i₀ ≠ 0))] at h
    rw [mul_comm (α.den : ℤ)]
    exact_mod_cast h.symm
  set N := α.den
  set r := α.num
  -- the equation over the ramified extension
  set B : ℕ → F.Ramified N := fun j => if j = 0 then -1 else if a (n + 1 - j) = 0 then 0 else
    algebraMap O _ ((F.τ ^ (j - 1)) (u (n + 1 - j))) *
      (F.ramify hN).π ^ (N * m (n + 1 - j) - r * j).toNat with hB
  obtain ⟨y', hy', hsum⟩ := (F.ramify hN).exists_sum_eq_zero hp (n := n + 1) (b := B)
    (by simp [hB]) ⟨n + 1 - i₀, by omega, by omega, by
      have h1 : n + 1 - (n + 1 - i₀) = i₀ := by omega
      have h2 : n + 1 - i₀ ≠ 0 := by omega
      simp only [hB, if_neg h2, h1, if_neg hi₀.2]
      rw [heq, sub_self, Int.toNat_zero, pow_zero, mul_one, F.ramify_res_algebraMap,
        F.res_τ_iterate]
      exact pow_ne_zero _ (hmu i₀ hi₀.2).1⟩
  -- the extension of `K`
  set L := AdjoinRoot (X ^ N - C ϖ : K[X]) with hL
  have hdvd : (X ^ N - C ϖ : K[X]) ∣ (X ^ N - C F.π : O[X]).map (algebraMap O K) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  set ι : F.Ramified N →+* L := AdjoinRoot.map (algebraMap O K) _ _ hdvd
  set s : L →+* L := AdjoinRoot.map E.σ _ _ (dvd_map_X_pow_sub_C E.σ_π N)
  have hs : ∀ c, s (algebraMap K L c) = algebraMap K L (E.σ c) := fun c =>
    AdjoinRoot.map_of _ _ _ (dvd_map_X_pow_sub_C E.σ_π N) c
  have hsroot : s (AdjoinRoot.root _) = AdjoinRoot.root _ :=
    AdjoinRoot.map_root _ _ _ (dvd_map_X_pow_sub_C E.σ_π N)
  have hιof : ∀ c, ι (algebraMap O _ c) = algebraMap K L (algebraMap O K c) := fun c =>
    AdjoinRoot.map_of _ _ _ hdvd c
  have hιroot : ι (F.ramify hN).π = AdjoinRoot.root _ := AdjoinRoot.map_root _ _ _ hdvd
  have hιs : ∀ x, ι ((F.ramify hN).τ x) = s (ι x) := fun x => by
    refine RingHom.congr_fun (f := ι.comp (F.ramify hN).τ) (g := s.comp ι)
      (AdjoinRoot.ringHom_ext (RingHom.ext fun c => ?_) ?_) x
    · change ι ((F.ramify hN).τ (algebraMap O _ c)) = s (ι (algebraMap O _ c))
      rw [F.ramify_τ_algebraMap, hιof, hιof, hs, E.σ_algebraMap]
    · change ι ((F.ramify hN).τ (F.ramify hN).π) = s (ι (F.ramify hN).π)
      rw [(F.ramify hN).τ_π, hιroot, hsroot]
  have hιspow : ∀ (j : ℕ) (x), ι (((F.ramify hN).τ ^ j) x) = (s ^ j) (ι x) := fun j => by
    induction j with
    | zero => exact fun x => rfl
    | succ j ih =>
      exact fun x => by
        rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, hιs, ih, pow_succ', RingHom.mul_def,
          RingHom.comp_apply]
  have _ : Nontrivial L := AdjoinRoot.nontrivial _ (by
    rw [degree_X_pow_sub_C (Nat.pos_of_ne_zero hN)]
    exact_mod_cast hN)
  -- the powers of the root of `π`
  obtain ⟨P, hP⟩ : IsUnit (AdjoinRoot.root (X ^ N - C ϖ : K[X])) := by
    rw [← isUnit_pow_iff hN, root_X_pow_sub_C_pow]
    exact (IsUnit.mk0 ϖ hϖ).map _
  have hPN : P ^ N = Units.map (algebraMap K L).toMonoidHom (Units.mk0 ϖ hϖ) := Units.ext (by
    rw [Units.val_pow_eq_pow_val, hP, root_X_pow_sub_C_pow]
    rfl)
  have hPz : ∀ t : ℤ, algebraMap K L (ϖ ^ t) = ((P ^ (N * t) : Lˣ) : L) := fun t => by
    rw [zpow_mul, zpow_natCast, hPN, ← map_zpow (Units.map (algebraMap K L).toMonoidHom)]
    change _ = algebraMap K L ((Units.mk0 ϖ hϖ ^ t : Kˣ) : K)
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
  have hsP : ∀ t : ℤ, s ((P ^ t : Lˣ) : L) = ((P ^ t : Lˣ) : L) := fun t => by
    have h1 : Units.map s.toMonoidHom P = P := Units.ext (by
      change s P = P
      rw [hP, hsroot])
    have h2 := map_zpow (Units.map s.toMonoidHom) P t
    rw [h1] at h2
    exact congrArg Units.val h2
  have hyne : ι y' ≠ 0 := (((F.ramify hN).isUnit_of_res_ne_zero hp hy').map ι).ne_zero
  have hBs : ∀ j ≤ n, ι (B (j + 1)) =
      (((P ^ r)⁻¹ : Lˣ) : L) ^ (j + 1) * algebraMap K L ((E.σ ^ j) (a (n - j))) := fun j hj => by
    simp only [hB, if_neg (Nat.succ_ne_zero j), show n + 1 - (j + 1) = n - j by omega,
      Nat.add_sub_cancel]
    by_cases h0 : a (n - j) = 0
    · rw [if_pos h0, h0, map_zero, map_zero, map_zero, mul_zero]
    · have hexp : 0 ≤ N * m (n - j) - r * ((j + 1 : ℕ) : ℤ) := by
        have := hle (n - j) (by omega) h0
        rw [show n + 1 - (n - j) = j + 1 by omega] at this
        linarith
      rw [if_neg h0, map_mul, map_pow, hιof, hιroot, ← hP]
      conv_rhs => rw [(hmu _ h0).2, map_mul, E.σ_pow_algebraMap, E.σ_pow_π_zpow, map_mul, hPz]
      rw [mul_left_comm, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
        ← zpow_natCast P, Int.toNat_of_nonneg hexp, ← zpow_neg, ← zpow_natCast (P ^ (-r)),
        ← zpow_mul, ← zpow_add]
      congr 4
      ring
  obtain ⟨x, hxn, hx⟩ := exists_components hs hφ (hsP r) ha (y := ι y') (by
    have h := congrArg ι hsum
    rw [map_sum, map_zero, Finset.sum_range_succ', map_mul, show B 0 = -1 from if_pos rfl, map_neg,
      map_one, pow_zero, RingHom.one_def, RingHom.id_apply, neg_one_mul, ← sub_eq_add_neg,
      sub_eq_zero] at h
    refine ((Finset.sum_range_reflect _ (n + 1)).symm.trans ?_).trans h
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [map_mul, hιspow, hBs j hj', show n + 1 - (n + 1 - 1 - j) = j + 1 by omega,
      show n - (n + 1 - 1 - j) = j by omega, show n + 1 - 1 - j = n - j by omega])
    (N := N) (c := ϖ ^ r)
    (by rw [hPz, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm])
  obtain ⟨κ, _, b, hb⟩ := exists_coordinates E.σ_π hN
  obtain ⟨i, hi⟩ : ∃ i, b.repr (ι y') i ≠ 0 := by
    by_contra! hcon
    exact hyne (b.ext_elem fun i => by rw [hcon, map_zero, Finsupp.zero_apply])
  refine ⟨_, fun hv => hi ?_, α, hx (b.coord i) fun z => hb i z⟩
  rw [← Fin.sum_univ_eq_sum_range (fun m => b.coord i (x m) • (φ ^ m) e)] at hv
  have := Fintype.linearIndependent_iff.1 hli (fun m => b.coord i (x m)) hv (Fin.last n)
  rwa [Fin.val_last, hxn] at this

end FractionLift

end ComplementaryLemmas
