/-
Nilpotent elements and a non-degenerate trace form.
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Half of the Jacobson–Morozov theorem

In a ring without additive torsion, if `A` is nilpotent and `[A, [A, Z]] = 0` then `A * Z` is
nilpotent.  So for a representation with non-degenerate trace form an element `e` that acts
nilpotently is orthogonal to the kernel of `(ad e)²`, hence in its range: some `f` has
`⁅⁅e, f⁆, e⁆ = 2 • e`.

## Main results

* `isNilpotent_mul_of_commute_commutator`: the ring lemma.
* `LieModule.exists_lie_lie_eq_two_smul`: the element `f`.
-/

/-- In a torsion-free ring, if `A` is nilpotent and commutes with `A * Z - Z * A`, then `A * Z` is
nilpotent. -/
theorem isNilpotent_mul_of_commute_commutator {R : Type*} [Ring R] [IsAddTorsionFree R] {A Z : R}
    (hA : IsNilpotent A) (h : Commute A (A * Z - Z * A)) : IsNilpotent (A * Z) := by
  set C := A * Z - Z * A with hC
  have hAZ : A * Z = Z * A + C := (add_sub_cancel _ _).symm
  let D : R →+ R := AddMonoidHom.mulLeft A - AddMonoidHom.mulRight A
  have hD : ∀ x y, D (x * y) = D x * y + x * D y := fun x y => by
    simp only [D, AddMonoidHom.sub_apply, AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulRight]
    noncomm_ring
  have hDC : D C = 0 := sub_eq_zero.2 h.eq
  -- the commutator is nilpotent
  have hpow : ∀ m x, D^[m + 1] (Z * x) = Z * D^[m + 1] x + (m + 1) • (C * D^[m] x) := by
    intro m
    induction m with
    | zero =>
      intro x
      simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, one_smul, hD]
      exact add_comm _ _
    | succ m ih =>
      intro x
      simp only [Function.iterate_succ_apply' D (m + 1), ih, map_add, map_nsmul, hD, hDC, zero_mul,
        zero_add, ← Function.iterate_succ_apply' D m,
        show D Z = C from rfl]
      rw [add_smul (m + 1) 1, one_smul]
      abel
  have key : ∀ n, D^[n + 1] (Z ^ n) = 0 ∧ D^[n] (Z ^ n) = n.factorial • C ^ n := by
    intro n
    induction n with
    | zero => simp [D]
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · rw [pow_succ', hpow, Function.iterate_succ_apply', ih.1, map_zero, mul_zero, mul_zero,
          smul_zero, add_zero]
      · rw [pow_succ', hpow, ih.1, ih.2, mul_zero, zero_add, mul_smul_comm , ← pow_succ',
          ← mul_smul, Nat.factorial_succ]
  obtain ⟨N, hN⟩ : IsNilpotent C := by
    let _ : LieRing R := LieRing.ofAssociativeRing
    obtain ⟨d, hd⟩ := LieAlgebra.ad_nilpotent_of_nilpotent (R := ℤ) hA
    have hDd : ∀ m x, D^[m] x = ((LieAlgebra.ad ℤ R A) ^ m) x := fun m x => by
      rw [Module.End.pow_apply]
      rfl
    refine ⟨d, IsAddTorsionFree.nsmul_right_injective (Nat.factorial_ne_zero d) ?_⟩
    change d.factorial • C ^ d = d.factorial • (0 : R)
    rw [← (key d).2, hDd, hd, smul_zero]
    rfl
  -- filter by the powers of `A`
  have hshift : ∀ i, A ^ i * (A * Z) = Z * A ^ (i + 1) + (i + 1) • (C * A ^ i) := by
    intro i
    induction i with
    | zero => simpa using hAZ
    | succ i ih =>
      rw [pow_succ' A i, mul_assoc, ih, mul_add, mul_smul_comm, ← mul_assoc A C, h.eq,
        ← mul_assoc A Z, hAZ, add_mul, mul_assoc, mul_assoc, ← pow_succ', ← pow_succ',
        add_assoc, add_comm (C * A ^ (i + 1)), ← succ_nsmul]
  have hmain : ∀ i, ∀ v : R, A ^ i * v = 0 → (A * Z) ^ (i * N) * v = 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro v hv
      have hm : ∀ m, A ^ (i + 1) * ((A * Z) ^ m * v) = 0 ∧
          A ^ i * ((A * Z) ^ m * v) = (i + 1) ^ m • (C ^ m * (A ^ i * v)) := by
        intro m
        induction m with
        | zero => simp [hv]
        | succ m ihm =>
          refine ⟨?_, ?_⟩
          · rw [pow_succ' (A * Z), mul_assoc, ← mul_assoc (A ^ (i + 1)), hshift, add_mul, mul_assoc,
              smul_mul_assoc, mul_assoc, ihm.1, pow_succ' A (i + 1), mul_assoc A, ihm.1]
            simp
          · rw [pow_succ' (A * Z), mul_assoc, ← mul_assoc (A ^ i), hshift, add_mul, mul_assoc,
              smul_mul_assoc, mul_assoc, ihm.1, ihm.2, mul_zero, zero_add, mul_smul_comm,
              ← mul_assoc C, ← pow_succ', ← mul_smul, ← pow_succ']
      rw [Nat.succ_mul, pow_add, mul_assoc]
      exact ih _ (by rw [(hm N).2, hN, zero_mul, smul_zero])
  obtain ⟨a, ha⟩ := hA
  exact ⟨a * N, by simpa using hmain a 1 (by rw [ha, zero_mul])⟩

namespace LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

open LinearMap (BilinForm)

variable (K : Type*) {L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [AddCommGroup M] [Module K M] [FiniteDimensional K M] [LieRingModule L M]
  [LieModule K L M]

omit [FiniteDimensional K M] in
/-- For a representation with non-degenerate trace form, an element that acts nilpotently is twice
an eigenvector of a bracket with it. -/
theorem exists_lie_lie_eq_two_smul (hB : (traceForm K L M).Nondegenerate) {e : L}
    (he : _root_.IsNilpotent (toEnd K L M e)) : ∃ f : L, ⁅⁅e, f⁆, e⁆ = (2 : K) • e := by
  set B := traceForm K L M
  set T := LieAlgebra.ad K L e * LieAlgebra.ad K L e
  have hrefl : B.IsRefl := (traceForm_isSymm K L M).isRefl
  have hT : ∀ x z, B (T x) z = B x (T z) := fun x z => by
    change B ⁅e, ⁅e, x⁆⁆ z = B x ⁅e, ⁅e, z⁆⁆
    rw [traceForm_apply_lie_apply' K L M e, traceForm_apply_lie_apply' K L M e, neg_neg]
  have hle : e ∈ B.orthogonal (B.orthogonal T.range) := by
    intro z hz
    have hTz : T z = 0 := by
      refine hB.2 _ fun x => ?_
      rw [← hT]
      exact hz _ ⟨x, rfl⟩
    change B z e = 0
    rw [traceForm_comm K L M, traceForm_apply_apply]
    have : IsAddTorsionFree (Module.End K M) := IsAddTorsionFree.of_isTorsionFree K _
    refine (LinearMap.isNilpotent_trace_of_isNilpotent
      (isNilpotent_mul_of_commute_commutator he (sub_eq_zero.1 ?_))).eq_zero
    have hTz' : ⁅e, ⁅e, z⁆⁆ = 0 := hTz
    have := congrArg (toEnd K L M) hTz'
    rwa [LieHom.map_lie, LieHom.map_lie, map_zero, Ring.lie_def, Ring.lie_def] at this
  rw [BilinForm.orthogonal_orthogonal hB hrefl] at hle
  obtain ⟨z, hz⟩ := hle
  refine ⟨-(2 : K) • z, ?_⟩
  have hz' : ⁅e, ⁅e, z⁆⁆ = e := hz
  rw [lie_smul, smul_lie, ← lie_skew, hz', smul_neg, neg_smul, neg_neg]

end LieModule
