import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Lattice
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Integral matrices of the same rank over all fields

If an integral matrix `A` has the same rank over all fields, then its range is a summand, so
`A * H * A = A` for some integral matrix `H`.  Between two such matrices `A`, `B` with `B * A = 0`
the complex splits.

## Main results

* `Matrix.exists_mul_mul_self`
* `Matrix.exists_splitting`
-/

open Module

namespace Matrix

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

/-- The range of a matrix that has over the rational numbers at most the rank that it has modulo the
prime `p` contains with `p • z` also `z`. -/
theorem mem_range_of_prime_smul_mem {A : Matrix Y X ℤ} {p : ℕ} (hp : p.Prime)
    (h : (A.map (Int.castRingHom ℚ)).rank ≤ (A.map (Int.castRingHom (ZMod p))).rank) {z : Y → ℤ}
    (hz : (p : ℤ) • z ∈ LinearMap.range A.mulVecLin) : z ∈ LinearMap.range A.mulVecLin := by
  have := Fact.mk hp
  set B := LinearMap.range A.mulVecLin
  let b := Module.finBasis ℤ B
  let c (K : Type) [Field K] (i : Fin (finrank ℤ B)) (x : Y) : K := ((b i : Y → ℤ) x : K)
  have hsum : ∀ (K : Type) [Field K] (w : B), (fun x => (w.1 x : K)) =
      ∑ i, ((b.repr w i : ℤ) : K) • c K i := fun K _ w => by
    funext x
    have h1 := congrFun (congrArg Subtype.val (b.sum_repr w)) x
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c]
    exact_mod_cast congrArg (Int.cast : ℤ → K) h1.symm
  -- the basis of the range spans the range over every field
  have hspan : ∀ (K : Type) [Field K],
      (A.map (Int.castRingHom K)).rank ≤ finrank K (Submodule.span K (Set.range (c K))) := by
    refine fun K _ => Submodule.finrank_mono ?_
    rw [range_mulVecLin, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [show (A.map (Int.castRingHom K)).col j = _ from hsum K ⟨A.col j, Pi.single j 1, by simp⟩]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- over the rational numbers it is a basis, so it also is one modulo `p`
  have hind : LinearIndependent ℚ (c ℚ) := by
    rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
    refine b.linearIndependent.map' (((Int.castAddHom ℚ).toIntLinearMap.compLeft Y).comp B.subtype)
      (LinearMap.ker_eq_bot.2 fun v w h => Subtype.ext (funext fun x => ?_))
    simpa using congrFun h x
  have hle : finrank ℤ B ≤ (A.map (Int.castRingHom ℚ)).rank := by
    rw [← Fintype.card_fin (finrank ℤ B), ← finrank_span_eq_card hind]
    refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    obtain ⟨v, hv⟩ := (b i).2
    refine ⟨fun y => (v y : ℚ), funext fun x => ?_⟩
    simp only [c, ← hv]
    simp [mulVec, dotProduct]
  have hl : LinearIndependent (ZMod p) (c (ZMod p)) := linearIndependent_iff_card_le_finrank_span.2
    ((Fintype.card_fin _).le.trans (hle.trans (h.trans (hspan _))))
  have h1 := hsum (ZMod p) ⟨_, hz⟩
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero,
    zero_mul] at h1
  choose q hq using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
    (Fintype.linearIndependent_iff.1 hl _ h1.symm i)
  have h2 : (p : ℤ) • z = (p : ℤ) • (∑ i, q i • b i : B).1 := by
    rw [← Submodule.coe_smul, Finset.smul_sum]
    simp_rw [smul_smul, ← hq, b.sum_repr]
  rw [smul_right_injective _ (Int.natCast_ne_zero.2 hp.ne_zero) h2]
  exact Subtype.prop _

/-- **A generalised inverse**: the range is a summand if the rank is the same over all fields. -/
theorem exists_mul_mul_self [DecidableEq Y] (A : Matrix Y X ℤ) (h : ∀ p : ℕ, p.Prime →
    (A.map (Int.castRingHom ℚ)).rank ≤ (A.map (Int.castRingHom (ZMod p))).rank) :
    ∃ H : Matrix X Y ℤ, A * H * A = A := by
  set B := LinearMap.range A.mulVecLin
  have hn : ∀ n : ℕ, n ≠ 0 → ∀ z : Y → ℤ, (n : ℤ) • z ∈ B → z ∈ B := fun n => by
    induction n using Nat.recOnMul with
    | zero => exact fun h => absurd rfl h
    | one => simp
    | prime p hp => exact fun _ _ => mem_range_of_prime_smul_mem hp (h p hp)
    | mul a b ha hb =>
      intro h0 z hz
      rw [Nat.cast_mul, mul_smul] at hz
      exact hb (right_ne_zero_of_mul h0) z (ha (left_ne_zero_of_mul h0) _ hz)
  have hfree : Module.IsTorsionFree ℤ ((Y → ℤ) ⧸ B) := .of_smul_eq_zero fun k z hz => by
    obtain ⟨z, rfl⟩ := B.mkQ_surjective z
    refine or_iff_not_imp_left.2 fun hk => (Submodule.Quotient.mk_eq_zero B).2
      (hn k.natAbs (Int.natAbs_ne_zero.2 hk) z ?_)
    have h1 : k • z ∈ B := (Submodule.Quotient.mk_eq_zero B).1 hz
    rcases Int.natAbs_eq k with h2 | h2
    · rwa [← h2]
    · rw [h2, neg_smul] at h1
      exact neg_mem_iff.1 h1
  obtain ⟨s, hs⟩ := projective_lifting_property B.mkQ (.id : ((Y → ℤ) ⧸ B) →ₗ[ℤ] _)
    B.mkQ_surjective
  obtain ⟨t, ht⟩ := projective_lifting_property A.mulVecLin.rangeRestrict (.id : B →ₗ[ℤ] _)
    A.mulVecLin.surjective_rangeRestrict
  let r : (Y → ℤ) →ₗ[ℤ] B := (LinearMap.id - s ∘ₗ B.mkQ).codRestrict B fun z => by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, LinearMap.sub_apply, map_sub]
    exact sub_eq_zero.2 (LinearMap.congr_fun hs (B.mkQ z)).symm
  refine ⟨LinearMap.toMatrix' (t ∘ₗ r), toLin'.injective (LinearMap.ext fun v => ?_)⟩
  have h1 : r (A.mulVecLin v) = A.mulVecLin.rangeRestrict v := Subtype.ext (by
    change A.mulVecLin v - s (B.mkQ (A.mulVecLin v)) = A.mulVecLin v
    rw [show B.mkQ (A.mulVecLin v) = 0 from
      (Submodule.Quotient.mk_eq_zero B).2 (LinearMap.mem_range_self _ v), map_zero, sub_zero])
  rw [toLin'_mul, toLin'_mul, toLin'_toMatrix']
  exact (congrArg (fun x => A.mulVecLin (t x)) h1).trans
    (congrArg Subtype.val (LinearMap.congr_fun ht (A.mulVecLin.rangeRestrict v)))

/-- An idempotent integral matrix is the projection onto a free summand. -/
theorem exists_mul_eq_of_idempotent {q : Matrix X X ℤ} (hq : q * q = q) :
    ∃ (m : ℕ) (U : Matrix X (Fin m) ℤ) (V : Matrix (Fin m) X ℤ), U * V = q ∧ V * U = 1 := by
  let b := Module.finBasis ℤ (LinearMap.range q.toLin')
  let u : (Fin (finrank ℤ (LinearMap.range q.toLin')) → ℤ) →ₗ[ℤ] (X → ℤ) :=
    (LinearMap.range q.toLin').subtype ∘ₗ b.equivFun.symm.toLinearMap
  let v : (X → ℤ) →ₗ[ℤ] (Fin (finrank ℤ (LinearMap.range q.toLin')) → ℤ) :=
    b.equivFun.toLinearMap ∘ₗ q.toLin'.rangeRestrict
  refine ⟨_, LinearMap.toMatrix' u, LinearMap.toMatrix' v, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    refine (congrArg LinearMap.toMatrix' (LinearMap.ext fun x => ?_)).trans
      (LinearMap.toMatrix'_toLin' q)
    simp [u, v]
  · rw [← LinearMap.toMatrix'_comp]
    refine (congrArg LinearMap.toMatrix' (LinearMap.ext fun x => ?_)).trans LinearMap.toMatrix'_id
    obtain ⟨y, hy⟩ := (b.equivFun.symm x).2
    have h1 : q.toLin'.rangeRestrict (b.equivFun.symm x).1 = b.equivFun.symm x := Subtype.ext (by
      rw [LinearMap.codRestrict_apply, ← hy, ← LinearMap.comp_apply, ← toLin'_mul, hq])
    change b.equivFun (q.toLin'.rangeRestrict (b.equivFun.symm x).1) = x
    rw [h1, LinearEquiv.apply_symm_apply]

/-- **A complex with generalised inverses splits**: `U` and `V` identify the cohomology between `A`
and `B`, two matrices from and to the summand onto which `P` projects, with a free module. -/
theorem exists_splitting {P A B H W : Matrix X X ℤ} (hP : P * P = P) (hA : P * A = A)
    (hB : B * P = B) (hBA : B * A = 0) (hH : A * H * A = A) (hW : B * W * B = B) :
    ∃ (m : ℕ) (U : Matrix X (Fin m) ℤ) (V : Matrix (Fin m) X ℤ) (H' W' : Matrix X X ℤ),
      V * U = 1 ∧ P * U = U ∧ B * U = 0 ∧ V * A = 0 ∧ P = U * V + A * H' + W' * B := by
  have hPA : ∀ Z : Matrix X X ℤ, P * (A * Z) = A * Z := fun Z => by rw [← mul_assoc, hA]
  have hBP : ∀ Z : Matrix X X ℤ, B * (P * Z) = B * Z := fun Z => by rw [← mul_assoc, hB]
  have hBA' : ∀ Z : Matrix X X ℤ, B * (A * Z) = 0 := fun Z => by rw [← mul_assoc, hBA, zero_mul]
  have hPP : ∀ Z : Matrix X X ℤ, P * (P * Z) = P * Z := fun Z => by rw [← mul_assoc, hP]
  have hH' : ∀ Z : Matrix X X ℤ, A * (H * (A * Z)) = A * Z := fun Z => by
    rw [← mul_assoc, ← mul_assoc, hH]
  rw [mul_assoc] at hH hW
  set q := (P - A * (H * P)) * (P - P * (W * B)) with hq
  have hqq : q * q = q := by
    simp only [hq, mul_sub, sub_mul, mul_assoc, hP, hPA, hBP, hBA', hPP, hH', hB, hW, mul_zero]
    abel
  have hPq : P * q = q := by
    simp only [hq, mul_sub, sub_mul, mul_assoc, hP, hPA, hPP]
  have hBq : B * q = 0 := by
    simp only [hq, mul_sub, sub_mul, mul_assoc, hBP, hBA', hB, hW]
    abel
  have hqA : q * A = 0 := by
    simp only [hq, mul_sub, sub_mul, mul_assoc, hA, hBA, hH, mul_zero]
    abel
  obtain ⟨m, U, V, hUV, hVU⟩ := exists_mul_eq_of_idempotent hqq
  have hU : U = q * U := by rw [← hUV, Matrix.mul_assoc, hVU, Matrix.mul_one]
  have hV : V = V * q := by rw [← hUV, ← Matrix.mul_assoc, hVU, Matrix.one_mul]
  refine ⟨m, U, V, H * P, P * W - A * (H * (P * W)), hVU, ?_, ?_, ?_, ?_⟩
  · rw [hU, ← Matrix.mul_assoc, hPq]
  · rw [hU, ← Matrix.mul_assoc, hBq, Matrix.zero_mul]
  · rw [hV, Matrix.mul_assoc, hqA, Matrix.mul_zero]
  · rw [hUV]
    simp only [hq, mul_sub, sub_mul, mul_assoc, hP, hPP]
    abel

end Matrix
