/-
Conjugation of shifts by the generators of SL(2, ℤ).
-/
import Mathlib.Algebra.Field.GeomSum
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Shifts of a charge

Two modules with operators `S` and `T` are joined by a periodic family of maps, one for each charge
in `ℤ`.  `T` multiplies the map of the charge `s` by `z^(s²) D^(-s)` and `S` is a Fourier transform
in the charge.  Operators that shift the charge by `b` with the momentum `a` are then permuted by
conjugation with `S` and `T`, up to powers of `D`, as the vectors `(a, b)` by `SL(2, ℤ)`.

## Main results

* `DAHA.TypeA.Charge.Shifts`: an operator that shifts the charge.
* `DAHA.TypeA.Charge.Shifts.conj_S`, `DAHA.TypeA.Charge.Shifts.conj_T`: conjugation by `S` and `T`.
-/

noncomputable section

open Finset

namespace DAHA.TypeA.Charge

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- A sum over a period does not change under a shift. -/
theorem sum_range_shift {L : ℕ} {f : ℤ → V} (hf : ∀ s, f (s + L) = f s) (b : ℤ) :
    ∑ s ∈ range L, f (s + b) = ∑ s ∈ range L, f s := by
  have step : ∀ b : ℤ, ∑ s ∈ range L, f (s + (b + 1)) = ∑ s ∈ range L, f (s + b) := fun b => by
    have h1 := sum_range_succ (fun s : ℕ => f (s + b)) L
    rw [sum_range_succ', add_comm (L : ℤ) b, hf, Nat.cast_zero, zero_add] at h1
    rw [← add_right_cancel h1]
    refine sum_congr rfl fun s _ => congrArg f ?_
    push_cast
    ring
  induction b with
  | zero => simp
  | succ b ih => rw [step, ih]
  | pred b ih => rw [← ih, ← step, sub_add_cancel]

/-- The powers of a primitive root separate the residues. -/
theorem eq_of_sum_zpow_smul_eq {L : ℕ} {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ L) (hK : (L : K) ≠ 0)
    {A B : ℤ → V}
    (h : ∀ t : ℤ, ∑ s ∈ range L, ((ζ ^ (s * t) : Kˣ) : K) • A s =
      ∑ s ∈ range L, ((ζ ^ (s * t) : Kˣ) : K) • B s) {s : ℕ} (hs : s < L) : A s = B s := by
  have key : ∀ A : ℤ → V, ∑ t ∈ range L, ((ζ ^ (-(s * t : ℤ)) : Kˣ) : K) •
      ∑ i ∈ range L, ((ζ ^ (i * t : ℤ) : Kˣ) : K) • A i = (L : K) • A s := fun A => by
    simp only [smul_sum, smul_smul, ← Units.val_mul, ← zpow_add]
    rw [sum_comm, sum_eq_single_of_mem s (mem_range.2 hs) fun i hi hne => ?_]
    · simp [Nat.cast_smul_eq_nsmul]
    · have hne' : ((ζ ^ ((i : ℤ) - s) : Kˣ) : K) ≠ 1 := fun h1 => by
        rw [Units.val_eq_one, hζ.zpow_eq_one_iff_dvd] at h1
        have := mem_range.1 hi
        have := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
        omega
      have hg := geom_sum_mul ((ζ ^ ((i : ℤ) - s) : Kˣ) : K) L
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm _ (L : ℤ), zpow_mul ζ,
        zpow_natCast ζ, hζ.pow_eq_one, one_zpow, Units.val_one, sub_self, mul_eq_zero,
        sub_eq_zero, or_iff_left hne'] at hg
      rw [← sum_smul, ← zero_smul K (A i), ← hg]
      congr 1
      refine sum_congr rfl fun t _ => ?_
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
      congr 2
      ring
  exact smul_right_injective V hK
    ((key A).symm.trans ((sum_congr rfl fun t _ => by rw [h t]).trans (key B)))

/-- The map `X` shifts the charge by `b` with the momentum `a`, and is `X'` up to that. -/
def Shifts (z : Kˣ) (U : ℤ → W →ₗ[K] V) (a b : ℤ) (X : Module.End K V) (X' : Module.End K W) :
    Prop :=
  ∀ s w, X (U s w) = ((z ^ (2 * a * s + a * b) : Kˣ) : K) • U (s + b) (X' w)

variable {z : Kˣ} {U : ℤ → W →ₗ[K] V} {a b : ℤ} {X : Module.End K V} {X' : Module.End K W}
  {S T : (Module.End K V)ˣ} {S' T' : (Module.End K W)ˣ}

variable {D : Kˣ}
  (hT : ∀ s w, T.val (U s w) = ((z ^ s ^ 2 * D ^ (-s) : Kˣ) : K) • U s (T'.val w))

include hT in
/-- Conjugation by `T`. -/
theorem Shifts.conj_T (hX : Shifts z U a b X X') :
    Shifts z U (a + b) b (((D ^ b : Kˣ) : K) • (T.val * X * T⁻¹.val))
      (T'.val * X' * T'⁻¹.val) := fun s w => by
  obtain ⟨w, rfl⟩ : ∃ w', w = T'.val w' := ⟨T'⁻¹.val w, by
    rw [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply]⟩
  have h1 : U s (T'.val w) = ((z ^ (-s ^ 2) * D ^ s : Kˣ) : K) • T.val (U s w) := by
    rw [hT, smul_smul, ← Units.val_mul, mul_mul_mul_comm, ← zpow_add, ← zpow_add, neg_add_cancel,
      add_neg_cancel, zpow_zero, zpow_zero, one_mul, Units.val_one, one_smul]
  simp only [LinearMap.smul_apply, Module.End.mul_apply]
  rw [← Module.End.mul_apply T'⁻¹.val, Units.inv_mul, Module.End.one_apply, h1, map_smul, map_smul,
    map_smul, ← Module.End.mul_apply T⁻¹.val, Units.inv_mul, Module.End.one_apply, hX, map_smul,
    hT]
  simp only [smul_smul, ← Units.val_mul]
  congr 2
  rw [show D ^ b * (z ^ (-s ^ 2) * D ^ s * (z ^ (2 * a * s + a * b) *
      (z ^ (s + b) ^ 2 * D ^ (-(s + b))))) = z ^ (-s ^ 2) * z ^ (2 * a * s + a * b) *
        z ^ (s + b) ^ 2 * (D ^ b * D ^ s * D ^ (-(s + b))) by
      simp only [mul_assoc, mul_comm, mul_left_comm], ← zpow_add, ← zpow_add, ← zpow_add,
    ← zpow_add, show b + s + -(s + b) = 0 by ring, zpow_zero, mul_one]
  congr 1
  ring

include hT in
/-- Conjugation by the inverse of `T`. -/
theorem Shifts.conj_T_inv (hX : Shifts z U a b X X') :
    Shifts z U (a - b) b (((D ^ (-b) : Kˣ) : K) • (T⁻¹.val * X * T.val))
      (T'⁻¹.val * X' * T'.val) := fun s w => by
  have h1 : ∀ s w, T⁻¹.val (U s w) =
      ((z ^ (-s ^ 2) * D ^ s : Kˣ) : K) • U s (T'⁻¹.val w) := fun s w => by
    have h := congrArg T⁻¹.val (hT s (T'⁻¹.val w))
    rw [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply, map_smul,
      ← Module.End.mul_apply T'.val, Units.mul_inv, Module.End.one_apply] at h
    rw [h, smul_smul, ← Units.val_mul, mul_mul_mul_comm, ← zpow_add, ← zpow_add, neg_add_cancel,
      add_neg_cancel, zpow_zero, zpow_zero, one_mul, Units.val_one, one_smul]
  simp only [LinearMap.smul_apply, Module.End.mul_apply]
  rw [hT, map_smul, map_smul, hX, map_smul, h1]
  simp only [smul_smul, ← Units.val_mul]
  congr 2
  rw [show D ^ (-b) * (z ^ s ^ 2 * D ^ (-s) * (z ^ (2 * a * s + a * b) *
      (z ^ (-(s + b) ^ 2) * D ^ (s + b)))) = z ^ s ^ 2 * z ^ (2 * a * s + a * b) *
        z ^ (-(s + b) ^ 2) * (D ^ (-b) * D ^ (-s) * D ^ (s + b)) by
      simp only [mul_assoc, mul_comm, mul_left_comm], ← zpow_add, ← zpow_add, ← zpow_add,
    ← zpow_add, show -b + -s + (s + b) = 0 by ring, zpow_zero, mul_one]
  congr 1
  ring

variable {L : ℕ} {c : K} (hc : c ≠ 0) (hz : IsPrimitiveRoot (z ^ 2) L) (hL : (L : K) ≠ 0)
  (hU : ∀ s, U (s + L) = U s)
  (hS : ∀ s w, c • S.val (U s w) =
    ∑ i ∈ range L, ((z ^ (2 * i * s) : Kˣ) : K) • U i (S'.val w))

include hz in
/-- A power of the root with an exponent divisible by twice the period. -/
theorem zpow_two_mul_eq_one (x : ℤ) : z ^ (2 * (L * x)) = 1 := by
  rw [zpow_mul z 2, zpow_mul _ (L : ℤ), show (z ^ (2 : ℤ)) = z ^ 2 from mod_cast rfl, zpow_natCast,
    hz.pow_eq_one, one_zpow]

include hz in
/-- The characters are periodic. -/
theorem zpow_two_mul_add (x y : ℤ) : z ^ (2 * (y + L) * x) = z ^ (2 * y * x) := by
  rw [show 2 * (y + L) * x = 2 * y * x + 2 * (L * x) by ring, zpow_add, zpow_two_mul_eq_one hz,
    mul_one]

include hc hz hU hS in
/-- Conjugation by the inverse of `S`. -/
theorem Shifts.conj_S_inv (hX : Shifts z U a b X X') :
    Shifts z U (-b) a (S⁻¹.val * X * S.val) (S'⁻¹.val * X' * S'.val) := fun s w => by
  set w' := S'⁻¹.val (X' (S'.val w)) with hw'
  have hw : X' (S'.val w) = S'.val w' := by
    rw [hw', ← Module.End.mul_apply S'.val, Units.mul_inv, Module.End.one_apply]
  have key : c • X (S.val (U s w)) =
      ((z ^ (2 * -b * s + -b * a) : Kˣ) : K) • c • S.val (U (s + a) w') := by
    rw [← map_smul, hS, hS, map_sum, smul_sum,
      ← sum_range_shift (f := fun i => ((z ^ (2 * -b * s + -b * a) : Kˣ) : K) •
        ((z ^ (2 * i * (s + a)) : Kˣ) : K) • U i (S'.val w')) (fun i => by
          rw [zpow_two_mul_add hz, hU]) b]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, hX, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← zpow_add,
      ← zpow_add, hw]
    congr 3
    ring
  rw [smul_comm, ← map_smul S.val] at key
  have := congrArg S⁻¹.val (smul_right_injective V hc key)
  rwa [← Module.End.mul_apply S⁻¹.val S.val, Units.inv_mul, Module.End.one_apply] at this

include hz hL hU hS in
/-- Conjugation by `S`. -/
theorem Shifts.conj_S (hX : Shifts z U a b X X') :
    Shifts z U b (-a) (S.val * X * S⁻¹.val) (S'.val * X' * S'⁻¹.val) := by
  have key : ∀ (w) (i : ℕ), i < L → (S.val * X * S⁻¹.val) (U i (S'.val w)) =
      ((z ^ (2 * b * i + b * -a) : Kˣ) : K) • U (i + -a) (S'.val (X' w)) := fun w i hi => by
    refine eq_of_sum_zpow_smul_eq (A := fun i => (S.val * X * S⁻¹.val) (U i (S'.val w)))
      (B := fun i => ((z ^ (2 * b * i + b * -a) : Kˣ) : K) • U (i + -a) (S'.val (X' w)))
      hz hL (fun s => ?_) hi
    have h1 : ∀ i s : ℤ, (z ^ 2) ^ (i * s) = z ^ (2 * i * s) := fun i s => by
      rw [mul_assoc, zpow_mul z 2]
      norm_cast
    have h2 : ∑ i ∈ range L, (((z ^ 2) ^ (i * s : ℤ) : Kˣ) : K) •
        (S.val * X * S⁻¹.val) (U i (S'.val w)) = S.val (X (c • U s w)) := by
      have h3 := congrArg (S.val * X * S⁻¹.val) (hS s w)
      rw [map_sum, ← map_smul S.val, Module.End.mul_apply, ← Module.End.mul_apply S⁻¹.val,
        Units.inv_mul, Module.End.one_apply, Module.End.mul_apply] at h3
      rw [h3]
      exact sum_congr rfl fun i _ => by rw [h1, map_smul]
    rw [h2, map_smul, map_smul, hX, map_smul, smul_comm, hS, smul_sum,
      ← sum_range_shift (f := fun i => ((z ^ (2 * a * s + a * b) : Kˣ) : K) •
        ((z ^ (2 * i * (s + b)) : Kˣ) : K) • U i (S'.val (X' w))) (fun i => by
          rw [zpow_two_mul_add hz, hU]) (-a)]
    refine sum_congr rfl fun i _ => ?_
    rw [h1, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
    congr 3
    ring
  intro s w
  have hper : ∀ x j : ℤ, U (x + j * L) = U x := fun x j => by
    induction j with
    | zero => simp
    | succ j ih => rw [add_mul, one_mul, ← add_assoc, hU, ih]
    | pred j ih => rw [← ih, ← hU, sub_mul, one_mul, add_assoc, sub_add_cancel]
  have hL0 : (L : ℤ) ≠ 0 := fun h => hL (by rw [Int.natCast_eq_zero.1 h, Nat.cast_zero])
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg s hL0)
  have hs : s = i + s / L * L := by rw [← hi, Int.emod_add_ediv_mul]
  have hlt : i < L := by
    have := Int.emod_lt_of_pos s (show (0 : ℤ) < L by omega)
    omega
  have hw : S'.val (S'⁻¹.val w) = w := by
    rw [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply]
  have h := key (S'⁻¹.val w) i hlt
  have hz' : z ^ (2 * b * s + b * -a) = z ^ (2 * b * i + b * -a) := by
    rw [hs, show 2 * b * (i + s / L * L) + b * -a = 2 * b * i + b * -a + 2 * (L * (b * (s / L))) by
      ring, zpow_add z _ (2 * _), zpow_two_mul_eq_one hz, mul_one]
  rw [hw] at h
  rw [hz', hs, hper, add_right_comm, hper, h]
  rfl

end DAHA.TypeA.Charge
