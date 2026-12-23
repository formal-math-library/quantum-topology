import Canon.AlgebraicGeometry.IndScheme.LoopSpace.HorizontalLoopsIn

noncomputable section

namespace LoopsInSanity

open AlgebraicGeometry

/-- Constant loops at `k`-points of `Spec A` are horizontal. -/
theorem constLoop_mem_horizontalLoops {k : Type*} [CommRing k] {A : Type*} [CommRing A]
    [Algebra k A] {R : Type*} [CommRing R] [Algebra k R] (y : A →ₐ[k] k) :
    (Algebra.ofId k (LaurentSeries R)).comp y ∈ horizontalLoops k A R := by
  intro a
  simp only [AlgHom.comp_apply, Algebra.ofId_apply]
  generalize y a = c
  ext n
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, HahnSeries.coeff_zero,
    HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply, HahnSeries.coeff_single, Ring.choose_one_right, Nat.cast_one]
  split_ifs with h <;> simp [h]

/-- The constant loop at the origin of `A² = Spec ℚ[X₀, X₁]` is no horizontal loop into
`A² ∖ 0 = D(X₀, X₁)`: the ideal `(X₀, X₁)` goes to `0`, not to the unit ideal of `ℚ((t))` (it is a
horizontal loop into `A²`: `constLoop_mem_horizontalLoops`).
Catalogue: rt-con-ind-scheme-l-horizontal-loops-parabolic-base-affine-space. -/
theorem originLoop_not_mem :
    (Algebra.ofId ℚ (LaurentSeries ℚ)).comp (MvPolynomial.aeval (0 : Fin 2 → ℚ)) ∉
      horizontalLoopsIn ℚ (MvPolynomial (Fin 2) ℚ)
        (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}) ℚ := by
  rintro ⟨-, h⟩
  rw [Ideal.map_span, Set.image_pair] at h
  simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Pi.zero_apply, map_zero,
    Set.pair_eq_singleton, Ideal.span_singleton_eq_top] at h
  exact not_isUnit_zero h

/-- The constant loop at `(1, 0)` is a horizontal loop into `A² ∖ 0 = D(X₀, X₁)`.
Catalogue: rt-con-ind-scheme-l-horizontal-loops-parabolic-base-affine-space. -/
theorem pointLoop_mem :
    (Algebra.ofId ℚ (LaurentSeries ℚ)).comp (MvPolynomial.aeval ![(1 : ℚ), 0]) ∈
      horizontalLoopsIn ℚ (MvPolynomial (Fin 2) ℚ)
        (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}) ℚ := by
  refine ⟨constLoop_mem_horizontalLoops _, ?_⟩
  rw [Ideal.eq_top_iff_one]
  have h0 : MvPolynomial.X 0 ∈ Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ),
      MvPolynomial.X 1} := Ideal.subset_span (Set.mem_insert _ _)
  have := Ideal.mem_map_of_mem
    ((Algebra.ofId ℚ (LaurentSeries ℚ)).comp (MvPolynomial.aeval ![(1 : ℚ), 0])) h0
  simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X, Matrix.cons_val_zero, map_one] using this

/-- `D(⊤) = Spec A`: the horizontal loops into `D(A)` are all horizontal loops into `Spec A`.
Catalogue: rt-con-ind-scheme-l-horizontal-loops-parabolic-base-affine-space. -/
theorem horizontalLoopsIn_top (k : Type*) [CommRing k] (A : Type*) [CommRing A] [Algebra k A]
    (R : Type*) [CommRing R] [Algebra k R] :
    horizontalLoopsIn k A ⊤ R = horizontalLoops k A R := by
  ext φ
  simp only [horizontalLoopsIn, Ideal.map_top, and_true, Set.mem_ofPred_eq]

/-- `D(I) ⊆ D(J)` for `I ≤ J`: a horizontal loop into `D(I)` is one into `D(J)`.
Catalogue: rt-con-ind-scheme-l-horizontal-loops-parabolic-base-affine-space. -/
theorem horizontalLoopsIn_mono (k : Type*) [CommRing k] (A : Type*) [CommRing A] [Algebra k A]
    (R : Type*) [CommRing R] [Algebra k R] {I J : Ideal A} (h : I ≤ J) :
    horizontalLoopsIn k A I R ⊆ horizontalLoopsIn k A J R := by
  rintro φ ⟨hφ, hI⟩
  exact ⟨hφ, top_le_iff.1 (hI ▸ Ideal.map_mono h)⟩

/-- Off the source's regime: over `𝔽_2` the loop `T ↦ t²` into `A¹ ∖ 0 = D(T)` is horizontal and
carries `(T)` to the unit ideal, though it is not constant.
Catalogue: rt-con-ind-scheme-l-horizontal-loops-parabolic-base-affine-space. -/
theorem frobeniusLoop_mem :
    Polynomial.aeval (HahnSeries.single 2 1 : LaurentSeries (ZMod 2)) ∈
      horizontalLoopsIn (ZMod 2) (Polynomial (ZMod 2)) (Ideal.span {Polynomial.X})
        (ZMod 2) := by
  refine ⟨fun p => ?_, ?_⟩
  · induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | monomial n a =>
      have hC : algebraMap (ZMod 2) (LaurentSeries (ZMod 2)) a = HahnSeries.single 0 a := by
        simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
          HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, Algebra.algebraMap_self,
          RingHom.id_apply]
      rw [Polynomial.aeval_monomial, HahnSeries.single_pow, one_pow, hC,
        HahnSeries.single_mul_single, zero_add, mul_one, LaurentSeries.derivative_apply,
        LaurentSeries.hasseDeriv_single, Ring.choose_one_right]
      have h2 : ((n • (2 : ℤ)) • a) = 0 := by
        rw [zsmul_eq_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ⟨n, by
          rw [nsmul_eq_mul, mul_comm, Nat.cast_ofNat]⟩, zero_mul]
      rw [h2, HahnSeries.single_eq_zero]
  · rw [Ideal.map_span, Set.image_singleton, Polynomial.aeval_X, Ideal.span_singleton_eq_top]
    refine IsUnit.of_mul_eq_one (HahnSeries.single (-2) 1) ?_
    rw [HahnSeries.single_mul_single, one_mul, add_neg_cancel]
    rfl

end LoopsInSanity
