/-
Adjoining a root of the uniformiser to a complete ring with a lift of Frobenius.
-/
import Canon.Lemmas.ComplementaryLemmas.DieudonneManin.SemilinearEquation
import Mathlib.RingTheory.AdjoinRoot

/-!
# Adjoining a root of the uniformiser

Let `O` be complete for the powers of `π`, with residue field `k` and a lift `τ` of Frobenius that
fixes `π`. The ring `O[Π]` with `Π ^ N = π` is complete for the powers of `Π`, has the same residue
field, and `τ` extends to it with `τ Π = Π`. In the basis of the powers of `Π` the extension acts on
the coordinates.

## Main definitions

* `ComplementaryLemmas.FrobeniusLift.ramify`: the ring `O[Π]` with its lift of Frobenius.

## Main results

* `ComplementaryLemmas.exists_coordinates`: coordinates that commute with the extension of `τ`.
-/

open Finset Polynomial Module

namespace ComplementaryLemmas

/-- A ring that is finite free over a complete ring and contains a root of its uniformiser is
complete for the powers of that root. -/
theorem isAdicComplete_of_basis {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [Finite ι]
    (b : Basis ι R S) {ϖ : R} [IsAdicComplete (Ideal.span {ϖ}) R] {x : S} {N : ℕ} (hN : N ≠ 0)
    (hx : x ^ N = algebraMap R S ϖ) : IsAdicComplete (Ideal.span {x}) S where
  haus' y hy := by
    have _ := Fintype.ofFinite ι
    refine b.ext_elem fun i => ?_
    rw [map_zero, Finsupp.zero_apply]
    refine IsHausdorff.haus (I := Ideal.span {ϖ}) inferInstance _ fun m => ?_
    have hm := hy (N * m)
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hm ⊢
    obtain ⟨z, hz⟩ := hm
    refine ⟨b.repr z i, ?_⟩
    rw [hz, pow_mul, hx, ← map_pow, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
  prec' f hf := by
    have _ := Fintype.ofFinite ι
    have key : ∀ i, ∃ L : R, ∀ m, b.repr (f (N * m)) i ≡ L
        [SMOD (Ideal.span {ϖ} ^ m • ⊤ : Submodule R R)] := fun i => by
      refine IsPrecomplete.prec (I := Ideal.span {ϖ}) (M := R) inferInstance
        (f := fun m => b.repr (f (N * m)) i) fun {m l} hml => ?_
      have h := hf (Nat.mul_le_mul_left N hml)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton] at h ⊢
      obtain ⟨z, hz⟩ := h
      refine ⟨b.repr z i, ?_⟩
      rw [← Finsupp.sub_apply, ← map_sub, hz, pow_mul, hx, ← map_pow, ← Algebra.smul_def, map_smul,
        Finsupp.smul_apply, smul_eq_mul]
    choose L hL using key
    refine ⟨∑ i, L i • b i, fun n => ?_⟩
    have h1 := hf (Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hN))
    refine h1.trans ?_
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    conv_rhs => rw [← b.sum_repr (f (N * n))]
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    have h2 := hL i n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at h2
    obtain ⟨z, hz⟩ := h2
    rw [← sub_smul, hz, Algebra.smul_def, map_mul, map_pow, ← hx, ← pow_mul, mul_assoc]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hN))) _

/-- The adjoined root is an `N`-th root. -/
theorem root_X_pow_sub_C_pow {R : Type*} [CommRing R] (ϖ : R) (N : ℕ) :
    AdjoinRoot.root (X ^ N - C ϖ : R[X]) ^ N = algebraMap R _ ϖ := by
  have h := AdjoinRoot.eval₂_root (X ^ N - C ϖ : R[X])
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
  exact h

/-- An endomorphism that fixes `ϖ` fixes the polynomial `X ^ N - ϖ`. -/
theorem dvd_map_X_pow_sub_C {R : Type*} [CommRing R] {τ : R →+* R} {ϖ : R} (h : τ ϖ = ϖ) (N : ℕ) :
    (X ^ N - C ϖ : R[X]) ∣ (X ^ N - C ϖ : R[X]).map τ := by
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, h]

/-- If `τ` fixes `ϖ`, then `R[Π]` with `Π ^ N = ϖ` has a basis over `R` whose coordinates commute
with `τ` and its extension that fixes `Π`. -/
theorem exists_coordinates {R : Type*} [CommRing R] {τ : R →+* R} {ϖ : R} (h : τ ϖ = ϖ) {N : ℕ}
    (hN : N ≠ 0) : ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι R (AdjoinRoot (X ^ N - C ϖ : R[X]))),
      ∀ i x, b.repr (AdjoinRoot.map τ _ _ (dvd_map_X_pow_sub_C h N) x) i = τ (b.repr x i) := by
  obtain ⟨ι, hι, b, hb⟩ : ∃ (ι : Type) (_ : Fintype ι)
      (b : Basis ι R (AdjoinRoot (X ^ N - C ϖ : R[X]))),
      ∀ j, AdjoinRoot.map τ _ _ (dvd_map_X_pow_sub_C h N) (b j) = b j :=
    ⟨_, inferInstance, (AdjoinRoot.powerBasis' (monic_X_pow_sub_C ϖ hN)).basis, fun j => by
      rw [PowerBasis.basis_eq_pow, map_pow]
      exact congrArg (· ^ (j : ℕ)) (AdjoinRoot.map_root _ _ _ (dvd_map_X_pow_sub_C h N))⟩
  refine ⟨ι, hι, b, fun i x => ?_⟩
  have hx : AdjoinRoot.map τ _ _ (dvd_map_X_pow_sub_C h N) x = ∑ j, τ (b.repr x j) • b j := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Algebra.smul_def, map_mul, hb, AdjoinRoot.algebraMap_eq, AdjoinRoot.map_of,
        ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def]
  rw [hx, b.repr_sum_self]

namespace FrobeniusLift

variable {p : ℕ} {O k : Type*} [CommRing O] [Field k] (F : FrobeniusLift p O k)

/-- The ring `O[Π]` with `Π ^ N = π`. -/
abbrev Ramified (N : ℕ) : Type _ := AdjoinRoot (X ^ N - C F.π : O[X])

/-- The residue of a polynomial in an element of residue `0` is that of its constant term. -/
theorem eval₂_res_zero (f : O[X]) : f.eval₂ F.res 0 = F.res (f.coeff 0) := by
  conv_lhs => rw [← divX_mul_X_add f]
  rw [eval₂_add, eval₂_mul, eval₂_X, mul_zero, zero_add, eval₂_C]

/-- The extended lift of Frobenius acts on the coefficients of polynomials in `Π`. -/
theorem map_τ_mk (N : ℕ) (f : O[X]) :
    AdjoinRoot.map F.τ _ _ (dvd_map_X_pow_sub_C F.τ_π N) (AdjoinRoot.mk _ f) =
      AdjoinRoot.mk _ (f.map F.τ) := by
  rw [AdjoinRoot.map, AdjoinRoot.lift_mk, ← eval₂_map, ← AdjoinRoot.algebraMap_eq, ← aeval_def,
    AdjoinRoot.aeval_eq]

/-- The equation of `Π` holds for the residue `0`. -/
theorem eval₂_res_X_pow_sub_C {N : ℕ} (hN : N ≠ 0) :
    (X ^ N - C F.π : O[X]).eval₂ F.res 0 = 0 := by
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, zero_pow hN, (F.res_eq_zero_iff _).2 dvd_rfl,
    sub_zero]

/-- The ring `O[Π]` with `Π ^ N = π`, its residue map and the lift of Frobenius that fixes `Π`. -/
noncomputable def ramify {N : ℕ} (hN : N ≠ 0) : FrobeniusLift p (F.Ramified N) k where
  π := AdjoinRoot.root _
  res := AdjoinRoot.lift F.res 0 (F.eval₂_res_X_pow_sub_C hN)
  τ := AdjoinRoot.map F.τ _ _ (dvd_map_X_pow_sub_C F.τ_π N)
  res_surjective x := by
    obtain ⟨y, rfl⟩ := F.res_surjective x
    exact ⟨AdjoinRoot.of _ y, AdjoinRoot.lift_of _⟩
  res_eq_zero_iff x := by
    constructor
    · obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
      rw [AdjoinRoot.lift_mk, eval₂_res_zero, F.res_eq_zero_iff]
      rintro ⟨a, ha⟩
      rw [← divX_mul_X_add f, ha, map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_mul]
      refine dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ?_ _)
      rw [← AdjoinRoot.algebraMap_eq, ← root_X_pow_sub_C_pow]
      exact dvd_pow_self _ hN
    · rintro ⟨y, rfl⟩
      rw [map_mul, AdjoinRoot.lift_root, zero_mul]
  τ_π := AdjoinRoot.map_root _ _ _ _
  res_τ x := by
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [map_τ_mk, AdjoinRoot.lift_mk, AdjoinRoot.lift_mk, eval₂_res_zero, eval₂_res_zero,
      coeff_map, F.res_τ]
  complete := by
    have _ := F.complete
    exact isAdicComplete_of_basis (AdjoinRoot.powerBasis' (monic_X_pow_sub_C F.π hN)).basis hN
      (root_X_pow_sub_C_pow F.π N)

/-- The residue map of `O[Π]` extends that of `O`. -/
theorem ramify_res_algebraMap {N : ℕ} (hN : N ≠ 0) (a : O) :
    (F.ramify hN).res (algebraMap O _ a) = F.res a :=
  AdjoinRoot.lift_of (F.eval₂_res_X_pow_sub_C hN)

/-- The lift of Frobenius of `O[Π]` extends that of `O`. -/
theorem ramify_τ_algebraMap {N : ℕ} (hN : N ≠ 0) (a : O) :
    (F.ramify hN).τ (algebraMap O _ a) = algebraMap O _ (F.τ a) :=
  AdjoinRoot.map_of _ _ _ (dvd_map_X_pow_sub_C F.τ_π N) a

end FrobeniusLift

end ComplementaryLemmas
