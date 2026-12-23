import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.WittVector.Complete

/-!
# Witt vectors with coefficients in a truncated ring

Let `k` be a perfect ring of characteristic `p` and `R` an algebra over the Witt vectors of `k`.
For a `k`-algebra `A` the Greenberg transform takes the tensor product of `R` and the Witt vectors
of `A`, and divides it by the ideal spanned by the `r ⊗ V^m y` with `p^m r = 0`.  The ideal is the
difference between a fpqc sheaf and the presheaf of tensor products, so it has to vanish where
Frobenius is bijective, and the quotient has to be the usual ring in the known cases.

## Main results

* `span_tmul_verschiebung_eq_bot`: for a perfect `A` the ideal is zero.
* `exists_quotient_ringEquiv_of_ker_eq`: for `R` the Witt vectors of length `n` of `k`, the quotient
  is the ring of Witt vectors of length `n` of `A`, for every `A`.
* `exists_quotient_ringEquiv_tensorProduct`: for `R` killed by `p`, it is the tensor product of `R`
  and `A` over `k`.
-/

open scoped TensorProduct

namespace ComplementaryLemmas.Greenberg

open WittVector

variable {p : ℕ} [hp : Fact p.Prime] {k A R : Type*} [CommRing k] [CommRing A] [CommRing R]

/-- In a ring where `p = 0`, either `p` is the characteristic or the ring is zero. -/
theorem subsingleton_or_charP (hA : (p : A) = 0) : Subsingleton A ∨ CharP A p := by
  rcases subsingleton_or_nontrivial A with h | h
  · exact .inl h
  · exact .inr ((CharP.charP_iff_prime_eq_zero Fact.out).2 hA)

variable [Algebra (WittVector p k) R] [Algebra (WittVector p k) (WittVector p A)]

/-- **For a perfect algebra the ideal is zero**: `V^m y = p^m y'` there. -/
theorem span_tmul_verschiebung_eq_bot (hA : (p : A) = 0) [PerfectRing A p] :
    Ideal.span {x : R ⊗[WittVector p k] WittVector p A | ∃ (m : ℕ) (r : R) (y : WittVector p A),
      (p : R) ^ m * r = 0 ∧ x = r ⊗ₜ[WittVector p k] (verschiebung^[m] y)} = ⊥ := by
  rw [Ideal.span_eq_bot]
  rintro _ ⟨m, r, y, hr, rfl⟩
  rcases subsingleton_or_charP hA with h | h
  · rw [show verschiebung^[m] y = 0 from WittVector.ext fun _ => Subsingleton.elim _ _,
      TensorProduct.tmul_zero]
  · obtain ⟨z, rfl⟩ := (frobenius_bijective p A).surjective.iterate m y
    have h1 : z * (p : WittVector p A) ^ m = (p : WittVector p k) ^ m • z := by
      rw [Algebra.smul_def, map_pow, map_natCast, mul_comm]
    have h2 : (p : WittVector p k) ^ m • r = 0 := by
      rw [Algebra.smul_def, map_pow, map_natCast, hr]
    rw [iterate_verschiebung_iterate_frobenius, h1, ← TensorProduct.smul_tmul, h2,
      TensorProduct.zero_tmul]

omit [Algebra (WittVector p k) (WittVector p A)] in
/-- If `p^m x` vanishes up to length `n`, so does the product of `x` with any `V^m y`. -/
theorem truncate_mul_verschiebung_eq_zero [CharP k p] [PerfectRing k p] [Algebra k A] {n m : ℕ}
    {x : WittVector p k} (hx : truncate n ((p : WittVector p k) ^ m * x) = 0)
    (y : WittVector p A) :
    truncate n (WittVector.map (algebraMap k A) x * verschiebung^[m] y) = 0 := by
  have hA : (p : A) = 0 := by rw [← map_natCast (algebraMap k A), CharP.cast_eq_zero, map_zero]
  rcases subsingleton_or_charP hA with h | h
  · exact TruncatedWittVector.ext fun _ => Subsingleton.elim _ _
  have hx' : ∀ i < n - m, (WittVector.map (algebraMap k A) x).coeff i = 0 := fun i hi => by
    have h1 := (mem_ker_truncate n _).1 (RingHom.mem_ker.2 hx) (i + m) (by omega)
    rw [mul_comm, mul_pow_charP_coeff_succ, ← iterateFrobenius_def] at h1
    rw [map_coeff, (bijective_iterateFrobenius k p m).injective (h1.trans (map_zero _).symm),
      map_zero]
  rw [← RingHom.mem_ker, mem_ker_truncate, eq_iterate_verschiebung hx', iterate_verschiebung_mul]
  exact fun i hi => iterate_verschiebung_coeff_eq_zero _ (by omega)

/-- **Witt vectors of finite length**: if `R` is a quotient of the Witt vectors of `k` by those
that vanish up to length `n`, the quotient is the ring of Witt vectors of length `n` of `A`. -/
theorem exists_quotient_ringEquiv_of_ker_eq [CharP k p] [PerfectRing k p] [Algebra k A]
    (hA : ∀ x, algebraMap (WittVector p k) (WittVector p A) x = WittVector.map (algebraMap k A) x)
    (hR : Function.Surjective (algebraMap (WittVector p k) R)) {n : ℕ}
    (hn : RingHom.ker (algebraMap (WittVector p k) R) = RingHom.ker (truncate n)) :
    ∃ e : ((R ⊗[WittVector p k] WittVector p A) ⧸
        Ideal.span {x | ∃ (m : ℕ) (r : R) (y : WittVector p A), (p : R) ^ m * r = 0 ∧
          x = r ⊗ₜ[WittVector p k] (verschiebung^[m] y)}) ≃+* TruncatedWittVector p n A,
      ∀ y, e (Ideal.Quotient.mk _ (1 ⊗ₜ[WittVector p k] y)) = truncate n y := by
  let : Algebra (WittVector p k) (TruncatedWittVector p n A) :=
    ((truncate n).comp (WittVector.map (algebraMap k A))).toAlgebra
  let β : WittVector p A →ₐ[WittVector p k] TruncatedWittVector p n A :=
    { truncate n with commutes' := fun x => congrArg (truncate n) (hA x) }
  let α₀ : R →+* TruncatedWittVector p n A := (algebraMap (WittVector p k) R).liftOfSurjective hR
    ⟨(truncate n).comp (WittVector.map (algebraMap k A)), fun x hx => by
      rw [hn, mem_ker_truncate] at hx
      rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, mem_ker_truncate]
      exact fun i hi => by rw [map_coeff, hx i hi, map_zero]⟩
  let α : R →ₐ[WittVector p k] TruncatedWittVector p n A :=
    { α₀ with commutes' := fun x => RingHom.liftOfRightInverse_comp_apply _ _ _ _ x }
  let f := Algebra.TensorProduct.lift α β fun _ _ => .all _ _
  have hf : ∀ y, f (1 ⊗ₜ y) = truncate n y := fun y =>
    (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, one_mul]; rfl)
  have hone : ∀ x y, algebraMap (WittVector p k) R x ⊗ₜ[WittVector p k] y =
      1 ⊗ₜ[WittVector p k] (WittVector.map (algebraMap k A) x * y) := fun x y => by
    rw [← hA, ← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  have hJ : ∀ t ∈ Ideal.span {x | ∃ (m : ℕ) (r : R) (y : WittVector p A), (p : R) ^ m * r = 0 ∧
      x = r ⊗ₜ[WittVector p k] (verschiebung^[m] y)}, f.toRingHom t = 0 := fun t ht => by
    refine RingHom.mem_ker.1 ((Ideal.span_le (I := RingHom.ker f.toRingHom)).2 ?_ ht)
    rintro _ ⟨m, r, y, hr, rfl⟩
    obtain ⟨x, rfl⟩ := hR r
    refine RingHom.mem_ker.2 ((congrArg f (hone _ _)).trans
      ((hf _).trans (truncate_mul_verschiebung_eq_zero ?_ y)))
    rw [← RingHom.mem_ker, ← hn, RingHom.mem_ker, map_mul, map_pow, map_natCast, hr]
  have hall : ∀ t : R ⊗[WittVector p k] WittVector p A, ∃ y : WittVector p A, t = 1 ⊗ₜ y :=
    fun t => by
    induction t with
    | zero => exact ⟨0, (TensorProduct.tmul_zero _ _).symm⟩
    | tmul r y =>
      obtain ⟨x, rfl⟩ := hR r
      exact ⟨_, hone x y⟩
    | add a b ha hb =>
      obtain ⟨y, rfl⟩ := ha
      obtain ⟨z, rfl⟩ := hb
      exact ⟨y + z, (TensorProduct.tmul_add _ _ _).symm⟩
  refine ⟨RingEquiv.ofBijective (Ideal.Quotient.lift _ f.toRingHom hJ) ⟨?_, ?_⟩, hf⟩
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨y, rfl⟩ := hall t
    have hy := (mem_ker_truncate n y).1 (RingHom.mem_ker.2 ((hf y).symm.trans hq))
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.subset_span ⟨n, 1, y.shift n, ?_, ?_⟩
    · rw [mul_one, ← map_natCast (algebraMap (WittVector p k) R), ← map_pow, ← RingHom.mem_ker, hn,
        mem_ker_truncate]
      intro i hi
      rw [← one_mul ((p : WittVector p k) ^ n), mul_pow_charP_coeff_zero _ hi]
    · rw [← eq_iterate_verschiebung hy]
  · refine fun z => ?_
    obtain ⟨y, rfl⟩ := truncate_surjective p n A z
    exact ⟨Ideal.Quotient.mk _ (1 ⊗ₜ y), hf y⟩

/-- **Equal characteristic**: if `R` is a `k`-algebra, the quotient is the tensor product of `R` and
`A` over `k`. -/
theorem exists_quotient_ringEquiv_tensorProduct [CharP k p] [Algebra k A] [Algebra k R]
    (hA : ∀ x, algebraMap (WittVector p k) (WittVector p A) x = WittVector.map (algebraMap k A) x)
    (hR : ∀ x : WittVector p k, algebraMap (WittVector p k) R x = algebraMap k R (x.coeff 0)) :
    ∃ e : ((R ⊗[WittVector p k] WittVector p A) ⧸
        Ideal.span {x | ∃ (m : ℕ) (r : R) (y : WittVector p A), (p : R) ^ m * r = 0 ∧
          x = r ⊗ₜ[WittVector p k] (verschiebung^[m] y)}) ≃+* R ⊗[k] A,
      ∀ r y, e (Ideal.Quotient.mk _ (r ⊗ₜ[WittVector p k] y)) = r ⊗ₜ[k] y.coeff 0 := by
  have hp0 : (p : R) = 0 := by rw [← map_natCast (algebraMap k R), CharP.cast_eq_zero, map_zero]
  have hA0 : ∀ x, (algebraMap (WittVector p k) (WittVector p A) x).coeff 0 =
      algebraMap k A (x.coeff 0) := fun x => by rw [hA, map_coeff]
  set J := Ideal.span {x | ∃ (m : ℕ) (r : R) (y : WittVector p A), (p : R) ^ m * r = 0 ∧
    x = r ⊗ₜ[WittVector p k] (verschiebung^[m] y)}
  let α : R →ₐ[WittVector p k] R ⊗[k] A := Algebra.TensorProduct.includeLeft
  let β : WittVector p A →ₐ[WittVector p k] R ⊗[k] A :=
    { (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A).toRingHom.comp constantCoeff with
      commutes' := fun x => by
        refine (congrArg (fun a => (1 : R) ⊗ₜ[k] a) (hA0 x)).trans ?_
        rw [Algebra.TensorProduct.algebraMap_apply, hR, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul] }
  let f := Algebra.TensorProduct.lift α β fun _ _ => .all _ _
  have hf : ∀ r y, f (r ⊗ₜ y) = r ⊗ₜ[k] y.coeff 0 := fun r y =>
    (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans
      ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one, one_mul]; rfl))
  have hfJ : ∀ t ∈ J, f.toRingHom t = 0 := fun t ht => by
    refine RingHom.mem_ker.1 ((Ideal.span_le (I := RingHom.ker f.toRingHom)).2 ?_ ht)
    rintro _ ⟨m, r, y, hr, rfl⟩
    refine RingHom.mem_ker.2 ((hf _ _).trans ?_)
    cases m with
    | zero => rw [← one_mul r, ← pow_zero (p : R), hr, TensorProduct.zero_tmul]
    | succ m =>
      rw [iterate_verschiebung_coeff_eq_zero _ m.succ_pos, TensorProduct.tmul_zero]
  let h : A →+* (R ⊗[WittVector p k] WittVector p A) ⧸ J :=
    (constantCoeff (p := p)).liftOfSurjective (constantCoeff_surjective p)
      ⟨(Ideal.Quotient.mk J).comp Algebra.TensorProduct.includeRight.toRingHom, fun y hy => by
        refine RingHom.mem_ker.2 (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span
          ⟨1, 1, y.shift 1, by rw [hp0, pow_one, zero_mul], ?_⟩))
        rw [← eq_iterate_verschiebung fun i hi => ?_]
        · rfl
        · rwa [Nat.lt_one_iff.1 hi]⟩
  have hh : ∀ y : WittVector p A, h (y.coeff 0) = Ideal.Quotient.mk J (1 ⊗ₜ y) := fun y =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ y
  have hc : ∀ (c : k) (r : R) (a : A), Ideal.Quotient.mk J ((c • r) ⊗ₜ 1) * h a =
      Ideal.Quotient.mk J (r ⊗ₜ 1) * h (c • a) := fun c r a => by
    obtain ⟨x, rfl⟩ := constantCoeff_surjective p c
    rw [Algebra.smul_def (constantCoeff x) a, map_mul, ← mul_assoc, constantCoeff_apply, ← hA0, hh,
      ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.smul_def, ← hR,
      ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  let g : R ⊗[k] A →+ (R ⊗[WittVector p k] WittVector p A) ⧸ J :=
    TensorProduct.liftAddHom ((AddMonoidHom.mul.compl₂ h.toAddMonoidHom).comp
      ((Ideal.Quotient.mk J).comp Algebra.TensorProduct.includeLeftRingHom).toAddMonoidHom) hc
  have hg : ∀ t, g (f t) = Ideal.Quotient.mk J t := fun t => by
    induction t with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul r y =>
      rw [hf]
      refine (congrArg (Ideal.Quotient.mk J (r ⊗ₜ 1) * ·) (hh y)).trans ?_
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  refine ⟨RingEquiv.ofBijective (Ideal.Quotient.lift J f.toRingHom hfJ) ⟨?_, fun z => ?_⟩, hf⟩
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact (hg t).symm.trans ((congrArg g hq).trans (map_zero g))
  · induction z with
    | zero => exact ⟨0, map_zero _⟩
    | tmul r a =>
      obtain ⟨y, rfl⟩ := constantCoeff_surjective p a
      exact ⟨Ideal.Quotient.mk J (r ⊗ₜ y), hf r y⟩
    | add a b ha hb =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact ⟨x + y, map_add _ _ _⟩

end ComplementaryLemmas.Greenberg
