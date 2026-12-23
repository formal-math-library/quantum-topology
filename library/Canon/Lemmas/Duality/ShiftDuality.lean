/-
The linear algebra of Milnor's duality theorem for infinite cyclic coverings.
-/
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The linear algebra of duality on an infinite cyclic covering

Let `E` be an infinite cyclic covering of an open `n`-manifold, the complement of a compact set
`Z`, with deck transformation `t`.  Three cohomology theories of `E` enter Milnor's duality
theorem: the cohomology `V k = H^k(E)`, the cohomology with compact supports `W k = H_c^k(E)`
and the cohomology `U k = H_b^k(E)` with supports proper over the base.  They are related by

* Poincaré duality, a perfect pairing `P` of `V j` and `W q` for `j + q = n`, invariant under
  `t`;
* the comparison maps `ι : U k → V k`, whose kernels and cokernels are killed by powers of
  `t - 1` (near `Z` the covering has a circle action);
* Milnor's shift `U q ≃ W (q + 1)`, which exists as soon as the modules involved are torsion
  over the polynomials in `t`.

This file draws the consequences, as pure linear algebra over a field: if every `V k` is finite
dimensional and `t - 1` is bijective on `V k` for `k ≥ 1`, then `V q` and `V q'` are in perfect
duality for `q, q' ≥ 1` with `q + q' + 1 = n`, by a pairing invariant under `t`
(`ShiftDuality.exists_pairing`), and `V (n - 1) = 0` (`ShiftDuality.subsingleton`).
-/

open Polynomial

namespace ShiftDuality

section Lemmas

variable {𝕜 : Type*} [Field 𝕜] {V W : Type*} [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W]
  [Module 𝕜 W]

/-- A linear map that intertwines two endomorphisms intertwines every polynomial in them. -/
theorem apply_aeval (f : W →ₗ[𝕜] V) (S : Module.End 𝕜 W) (T : Module.End 𝕜 V)
    (h : ∀ x, f (S x) = T (f x)) (a : 𝕜[X]) (x : W) : f (aeval S a x) = aeval T a (f x) := by
  induction a using Polynomial.induction_on generalizing x with
  | C r => simp only [aeval_C, Module.algebraMap_end_apply, map_smul]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n r ih =>
    have hS : aeval S (C r * X ^ (n + 1)) x = aeval S (C r * X ^ n) (S x) := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Module.End.mul_apply]
    have hT : aeval T (C r * X ^ (n + 1)) (f x) = aeval T (C r * X ^ n) (T (f x)) := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Module.End.mul_apply]
    rw [hS, hT, ih, h]

/-- A vector space is finite dimensional if a finite dimensional space maps onto its dual. -/
theorem finite_of_surjective_dual [Module.Finite 𝕜 V] (P : V →ₗ[𝕜] W →ₗ[𝕜] 𝕜)
    (hP : Function.Surjective P) : Module.Finite 𝕜 W :=
  (Module.finite_dual_iff 𝕜).1 (Module.Finite.of_surjective P hP)

/-- If every linear functional is given by a pairing `P`, an element that pairs to zero with
everything is zero. -/
theorem eq_zero_of_forall_pairing_eq_zero (P : V →ₗ[𝕜] W →ₗ[𝕜] 𝕜) (hP : Function.Surjective P)
    {y : W} (h : ∀ x, P x y = 0) : y = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff 𝕜 y).1 fun φ => ?_
  obtain ⟨x, rfl⟩ := hP φ
  exact h x

/-- Let `P` be a pairing of `V` and `W` by which every functional on the finite dimensional
space `W` is given, invariant under endomorphisms `T` of `V` and `S` of `W`.  If `T - 1` is
surjective, then `S - 1` is bijective. -/
theorem bijective_sub_one_of_pairing [Module.Finite 𝕜 W] (P : V →ₗ[𝕜] W →ₗ[𝕜] 𝕜)
    (hP : Function.Surjective P) (T : Module.End 𝕜 V) (S : Module.End 𝕜 W)
    (hPT : ∀ x y, P (T x) (S y) = P x y) (hT : Function.Surjective (T - 1 : Module.End 𝕜 V)) :
    Function.Bijective (S - 1 : Module.End 𝕜 W) := by
  have hinj : Function.Injective (S - 1 : Module.End 𝕜 W) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hSy : S y = y := by
      rwa [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hy
    refine eq_zero_of_forall_pairing_eq_zero P hP fun x => ?_
    obtain ⟨x', rfl⟩ := hT x
    have h1 := hPT x' y
    rw [hSy] at h1
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearMap.sub_apply, h1, sub_self]
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- Let `ι : W → V` intertwine endomorphisms `S` and `T`, with `V` finite dimensional and
`T - 1` injective.  If a power of `T - 1` sends every element of `V` into the range of `ι`, then
`ι` is surjective. -/
theorem surjective_of_pow_mem_range [Module.Finite 𝕜 V] (ι : W →ₗ[𝕜] V) (S : Module.End 𝕜 W)
    (T : Module.End 𝕜 V) (hι : ∀ x, ι (S x) = T (ι x))
    (hT : Function.Injective (T - 1 : Module.End 𝕜 V))
    (h : ∀ y, ∃ m : ℕ, ((T - 1) ^ m) y ∈ LinearMap.range ι) : Function.Surjective ι := by
  -- `T - 1` maps the range of `ι` onto itself
  have hmap : (LinearMap.range ι).map (T - 1) = LinearMap.range ι := by
    refine Submodule.eq_of_le_of_finrank_eq ?_
      (Submodule.equivMapOfInjective (T - 1) hT _).finrank_eq.symm
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨S x - x, by rw [map_sub, hι, LinearMap.sub_apply, Module.End.one_apply]⟩
  have hstep : ∀ y, (T - 1) y ∈ LinearMap.range ι → y ∈ LinearMap.range ι := by
    intro y hy
    rw [← hmap] at hy
    obtain ⟨r, hr, hry⟩ := hy
    rwa [← hT hry]
  have hpow : ∀ (m : ℕ) y, ((T - 1) ^ m) y ∈ LinearMap.range ι → y ∈ LinearMap.range ι := by
    intro m
    induction m with
    | zero => intro y hy; simpa using hy
    | succ m ih =>
      intro y hy
      rw [pow_succ', Module.End.mul_apply] at hy
      exact ih y (hstep _ hy)
  intro y
  obtain ⟨m, hm⟩ := h y
  exact hpow m y hm

end Lemmas

section Main

variable {𝕜 : Type*} [Field 𝕜] {V W U : ℕ → Type*} [∀ k, AddCommGroup (V k)]
  [∀ k, Module 𝕜 (V k)] [∀ k, AddCommGroup (W k)] [∀ k, Module 𝕜 (W k)]
  [∀ k, AddCommGroup (U k)] [∀ k, Module 𝕜 (U k)]
  {T : ∀ k, Module.End 𝕜 (V k)} {S : ∀ k, Module.End 𝕜 (W k)} {R : ∀ k, Module.End 𝕜 (U k)}
  {n : ℕ} {P : ∀ j q, j + q = n → V j →ₗ[𝕜] W q →ₗ[𝕜] 𝕜} {ι : ∀ k, U k →ₗ[𝕜] V k}
  (hfin : ∀ k, Module.Finite 𝕜 (V k))
  (hT : ∀ k, 1 ≤ k → Function.Bijective (T k - 1 : Module.End 𝕜 (V k)))
  (hPs : ∀ j q (h : j + q = n), Function.Surjective (P j q h))
  (hPT : ∀ j q (h : j + q = n) x y, P j q h (T j x) (S q y) = P j q h x y)
  (hι : ∀ k x, ι k (R k x) = T k (ι k x))
  (hker : ∀ k x, ι k x = 0 → ∃ m : ℕ, ((R k - 1) ^ m) x = 0)
  (hcoker : ∀ k y, ∃ m : ℕ, ((T k - 1) ^ m) y ∈ LinearMap.range (ι k))
  (hshift : ∀ q, q + 1 ≤ n →
    (∀ k, k = q ∨ k = q + 1 → ∀ x : U k, ∃ a : 𝕜[X], a ≠ 0 ∧ aeval (R k) a x = 0) →
    (∀ k, k = q ∨ k = q + 1 → ∀ y : W k, ∃ a : 𝕜[X], a ≠ 0 ∧ aeval (S k) a y = 0) →
    ∃ e : U q ≃ₗ[𝕜] W (q + 1), ∀ x, e (R q x) = S (q + 1) (e x))

include hfin hPs in
/-- The spaces `W k` with `k ≤ n` are finite dimensional, being dual to the spaces `V j`. -/
theorem finite_of_le {k : ℕ} (hk : k ≤ n) : Module.Finite 𝕜 (W k) :=
  have := hfin (n - k)
  finite_of_surjective_dual (P (n - k) k (by omega)) (hPs (n - k) k (by omega))

include hfin hPs in
/-- Every element of `W k`, `k ≤ n`, is killed by a non-zero polynomial in the shift. -/
theorem exists_aeval_eq_zero_of_le {k : ℕ} (hk : k ≤ n) (y : W k) :
    ∃ a : 𝕜[X], a ≠ 0 ∧ aeval (S k) a y = 0 := by
  have := finite_of_le hfin hPs hk
  refine ⟨(S k).charpoly, (LinearMap.charpoly_monic (S k)).ne_zero, ?_⟩
  rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply]

include hfin hι hker in
/-- Every element of `U k` is killed by a non-zero polynomial in the shift. -/
theorem exists_aeval_eq_zero (k : ℕ) (x : U k) :
    ∃ a : 𝕜[X], a ≠ 0 ∧ aeval (R k) a x = 0 := by
  have := hfin k
  have h0 : ι k (aeval (R k) (T k).charpoly x) = 0 := by
    rw [apply_aeval (ι k) (R k) (T k) (hι k), LinearMap.aeval_self_charpoly,
      LinearMap.zero_apply]
  obtain ⟨m, hm⟩ := hker k _ h0
  refine ⟨(X - 1) ^ m * (T k).charpoly,
    mul_ne_zero (pow_ne_zero m (X_sub_C_ne_zero (1 : 𝕜))) (LinearMap.charpoly_monic (T k)).ne_zero,
    ?_⟩
  rw [map_mul, map_pow, map_sub, aeval_X, map_one, Module.End.mul_apply]
  exact hm

include hfin hT hι hcoker in
/-- The comparison map `ι k` is surjective for `k ≥ 1`. -/
theorem surjective_comparison {k : ℕ} (hk : 1 ≤ k) : Function.Surjective (ι k) :=
  have := hfin k
  surjective_of_pow_mem_range (ι k) (R k) (T k) (hι k) (hT k hk).1 (hcoker k)

include hfin hT hPs hPT hι hker hcoker hshift in
/-- For `q ≥ 1` with `q + 2 ≤ n` the spaces `V q` and `W (q + 1)` are isomorphic, compatibly with
the shifts: the inverse of the comparison map followed by Milnor's shift. -/
theorem exists_equiv {q : ℕ} (hq : 1 ≤ q) (hqn : q + 2 ≤ n) :
    ∃ φ : V q ≃ₗ[𝕜] W (q + 1), ∀ x, φ (T q x) = S (q + 1) (φ x) := by
  obtain ⟨e, he⟩ := hshift q (by omega) (fun k _ => exists_aeval_eq_zero hfin hι hker k)
    (fun k hk => exists_aeval_eq_zero_of_le hfin hPs (by omega))
  -- `S - 1` is bijective on `W (q + 1)`, hence `R - 1` is injective on `U q`
  have := finite_of_le hfin hPs (show q + 1 ≤ n by omega)
  have hS : Function.Bijective (S (q + 1) - 1 : Module.End 𝕜 (W (q + 1))) :=
    bijective_sub_one_of_pairing (P (n - (q + 1)) (q + 1) (by omega)) (hPs _ _ _) (T _) (S _)
      (hPT _ _ _) (hT _ (by omega)).2
  have hR : Function.Injective (R q - 1 : Module.End 𝕜 (U q)) := by
    intro x x' hxx'
    apply e.injective
    apply hS.1
    have h1 : ∀ z, (S (q + 1) - 1) (e z) = e ((R q - 1) z) := fun z => by
      rw [LinearMap.sub_apply, LinearMap.sub_apply, Module.End.one_apply, Module.End.one_apply,
        map_sub, he]
    rw [h1, h1, hxx']
  have hιinj : Function.Injective (ι q) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨m, hm⟩ := hker q x hx
    have hpow : Function.Injective ((R q - 1) ^ m : Module.End 𝕜 (U q)) := by
      rw [Module.End.coe_pow]
      exact hR.iterate m
    exact hpow (by rw [hm, map_zero])
  have hιsurj : Function.Surjective (ι q) := surjective_comparison hfin hT hι hcoker hq
  let ιe : U q ≃ₗ[𝕜] V q := LinearEquiv.ofBijective (ι q) ⟨hιinj, hιsurj⟩
  refine ⟨ιe.symm.trans e, fun x => ?_⟩
  obtain ⟨u, rfl⟩ := ιe.surjective x
  have h2 : T q (ιe u) = ιe (R q u) := (hι q u).symm
  rw [h2, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, he]

include hfin hT hPs hPT hι hker hcoker hshift in
/-- **Duality for an infinite cyclic covering, the pairing.**  For `q, q' ≥ 1` with
`q + q' + 1 = n` there is a bilinear pairing of `V q` and `V q'`, non-degenerate on both sides
and invariant under the shift. -/
theorem exists_pairing (hPi : ∀ j q (h : j + q = n), Function.Injective (P j q h)) {q q' : ℕ}
    (hq : 1 ≤ q) (hq' : 1 ≤ q') (hn : q + q' + 1 = n) :
    ∃ β : V q →ₗ[𝕜] V q' →ₗ[𝕜] 𝕜, Function.Injective β ∧ Function.Injective β.flip ∧
      ∀ x y, β (T q x) (T q' y) = β x y := by
  obtain ⟨φ, hφ⟩ := exists_equiv hfin hT hPs hPT hι hker hcoker hshift hq (show q + 2 ≤ n by omega)
  have hjq : q' + (q + 1) = n := by omega
  refine ⟨(P q' (q + 1) hjq).flip ∘ₗ φ.toLinearMap, ?_, ?_, fun x y => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : φ x = 0 := eq_zero_of_forall_pairing_eq_zero (P q' (q + 1) hjq) (hPs _ _ hjq)
      fun y => congrArg (fun f => f y) hx
    exact φ.map_eq_zero_iff.1 h1
  · rw [injective_iff_map_eq_zero]
    intro y hy
    refine (injective_iff_map_eq_zero _).1 (hPi _ _ hjq) y (LinearMap.ext fun w => ?_)
    obtain ⟨x, rfl⟩ := φ.surjective w
    exact congrArg (fun f => f x) hy
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply]
    rw [hφ, hPT _ _ hjq]

include hfin hT hPs hPT hι hker hcoker hshift in
/-- **Duality for an infinite cyclic covering, the top degree.**  If the shift acts trivially on
`V 0`, then `V (n - 1)` vanishes, for `n ≥ 2`. -/
theorem subsingleton (hT0 : T 0 = 1) {q : ℕ} (hq : 1 ≤ q) (hn : q + 1 = n) :
    Subsingleton (V q) := by
  obtain ⟨e, he⟩ := hshift q (by omega) (fun k _ => exists_aeval_eq_zero hfin hι hker k)
    (fun k hk => exists_aeval_eq_zero_of_le hfin hPs (by omega))
  have h0 : 0 + (q + 1) = n := by omega
  -- the shift is trivial on `W n`, on `U (n - 1)` and on `V (n - 1)`
  have hS : ∀ y, S (q + 1) y = y := by
    intro y
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_pairing_eq_zero (P 0 (q + 1) h0) (hPs _ _ h0) fun x => ?_
    have h1 := hPT 0 (q + 1) h0 x y
    rw [hT0, Module.End.one_apply] at h1
    rw [map_sub, h1, sub_self]
  have hR : ∀ x, R q x = x := fun x => e.injective (by rw [he, hS])
  have hTq : ∀ v, T q v = v := by
    intro v
    obtain ⟨u, rfl⟩ := surjective_comparison hfin hT hι hcoker hq v
    rw [← hι, hR]
  refine ⟨fun v v' => (hT q hq).1 ?_⟩
  rw [LinearMap.sub_apply, LinearMap.sub_apply, hTq, hTq, Module.End.one_apply,
    Module.End.one_apply, sub_self, sub_self]

end Main

end ShiftDuality
