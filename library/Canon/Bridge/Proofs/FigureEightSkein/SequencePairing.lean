/-
The pairing of the skein module of a figure-eight complement with sequences.
-/
import Canon.Bridge.Proofs.FigureEightSkein.ColouredValue
import Canon.Bridge.Proofs.FigureEightSkein.Span
import Canon.Lemmas.DAHA.NonsymmetricLift.CrossedModule
import Canon.Lemmas.DAHA.NonsymmetricLift.FigureEightLattice

/-!
# The skein module of the figure-eight complement as a lattice of sequences

Pairing a skein with `S_{n-1}` of the longitude and closing up in the sphere gives a map to
sequences in the field of fractions of `ℂ[T^{±1}]` which intertwines the boundary torus with the
operators `X`, `Y` and `s` on sequences. It is injective and its range is a lattice.

## Main results

* `Skein.exists_pairing_figureEight`: this map.
-/

open Polynomial Metric
open scoped Manifold LaurentPolynomial

noncomputable section

namespace Skein

open DAHA.RankOne QuantumTorus

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Negating the index of a sign `(-1) ^ n`. -/
theorem neg_one_zpow_neg_sub_one {F : Type*} [Field F] (n : ℤ) :
    (-1 : F) ^ (-n - 1) = (-1 : F) ^ (n - 1) := by
  rw [show -n - 1 = n - 1 + 2 * -n by ring, zpow_add₀ (by norm_num : (-1 : F) ≠ 0), zpow_mul,
    zpow_ofNat, neg_one_sq, one_zpow, mul_one]

section Field

variable {R : Type} [CommRing R] [Invertible (2 : R)] {F : Type*} [Field F]
  [Algebra R F] [IsFractionRing R F] {A : Rˣ}

/-- **The pairing with sequences.** An equivariant map to sequences with values in the ground ring
which sends the empty skein to Habiro's sequence. -/
theorem exists_integral_pairing_sequences (hK : K.IsotopicB Knot.figureEight.toSphere)
    {ρ : symmetricSubalgebra A detForm →ₐ[R] Module.End R (KnotSkeinModule K R A)}
    (hρ : IsKnotPeripheralAction K A ρ) (hA : (A : R) ^ 4 - 1 ≠ 0) :
    ∃ Ψ : KnotSkeinModule K R A →ₗ[R] (ℤ → F),
      (∀ v n, Ψ v n ∈ (algebraMap R F).range) ∧
      (∀ v, (seqRep F A).s (Ψ v) = Ψ v) ∧
      (∀ w v, Ψ (ρ w v) =
        (seqRep F A).crossedHom (ofTorus A (w : QuantumTorus R A detForm)) (Ψ v)) ∧
      Ψ (KnotSkeinModule.empty K R A) =
        QHolonomic.figureEightSeq (Units.map (algebraMap R F : R →* F) A) := by
  obtain ⟨T, hz, h, rfl⟩ := hρ
  obtain ⟨φ, -, -, hφ, -⟩ :=
    SkeinModule.exists_linearEquiv_sphere (Manifold.sphereOrientation 3) A
  let pair : ℤ → (KnotSkeinModule K R A →ₗ[R] R) := fun k =>
    φ.toLinearMap.comp ((inclusionToSphere K R A).comp
      (peripheralAction h R A (aeval (threaded A detForm (0, 1)) (Chebyshev.S R k))))
  let Ψ : KnotSkeinModule K R A →ₗ[R] (ℤ → F) := LinearMap.pi fun n =>
    ((-1 : F) ^ (n - 1)) • ((Algebra.linearMap R F).comp (pair (n - 1)))
  have hΨ : ∀ v n, Ψ v n = (-1 : F) ^ (n - 1) * algebraMap R F (pair (n - 1) v) := fun _ _ => rfl
  have hodd : ∀ k v, pair (-k - 2) v = -pair k v := fun k v => by
    let Φ : R[X] →ₗ[R] R := φ.toLinearMap.comp ((inclusionToSphere K R A).comp
      (((peripheralAction h R A).toLinearMap.flip v).comp
        (aeval (threaded A detForm (0, 1))).toLinearMap))
    have h1 := Φ.map_neg (Chebyshev.S R k)
    rw [← Chebyshev.S_neg_sub_two] at h1
    exact h1
  have hs : ∀ v, (seqRep F A).s (Ψ v) = Ψ v := fun v => funext fun n => by
    rw [seqRep_s_apply, hΨ, hΨ, show -n - 1 = -(n - 1) - 2 by ring, hodd, map_neg,
      show -(n - 1) - 2 = -n - 1 by ring, neg_one_zpow_neg_sub_one, mul_neg, neg_neg]
  have hX : ∀ v, Ψ (peripheralAction h R A (threaded A detForm (1, 0)) v) =
      (seqRep F A).symm 1 0 (Ψ v) := fun v => funext fun n => by
    have e : pair (n - 1) (peripheralAction h R A (threaded A detForm (1, 0)) v) =
        (-(((A ^ (2 * (n - 1) + 2) : Rˣ) : R) + ((A ^ (-(2 * (n - 1) + 2)) : Rˣ) : R))) *
          pair (n - 1) v := by
      have h1 := congrArg φ (inclusion_peripheralAction_meridian h R A (n - 1) v)
      rw [map_smul] at h1
      exact h1
    rw [hΨ, e, seqRep_symm_apply, sub_zero, add_zero, hΨ, show 2 * (n - 1) + 2 = 2 * n by ring,
      zpow_one, zpow_neg_one, ← seqPoint_neg, map_mul, map_neg, map_add]
    simp only [seqPoint, ← map_zpow, Units.val_neg, Units.coe_map, MonoidHom.coe_coe, mul_neg,
      neg_mul, zpow_zero, Units.val_one, Int.cast_one, one_mul]
    ring_nf
  have hY : ∀ v, Ψ (peripheralAction h R A (threaded A detForm (0, 1)) v) =
      (seqRep F A).symm 0 1 (Ψ v) := fun v => funext fun n => by
    have e : pair (n - 1) (peripheralAction h R A (threaded A detForm (0, 1)) v) =
        pair n v + pair (n - 1 - 1) v := by
      have h1 := congrArg φ (inclusion_peripheralAction_longitude h R A (n - 1) v)
      rw [map_add, sub_add_cancel] at h1
      exact h1
    rw [hΨ, e, seqRep_symm_apply, hΨ, hΨ, add_sub_cancel_right, map_add]
    have h2 : (-1 : F) ^ n = -(-1 : F) ^ (n - 1) := by
      rw [zpow_sub_one₀ (by norm_num : (-1 : F) ≠ 0), inv_neg, inv_one, mul_neg, mul_one, neg_neg]
    have h3 : (-1 : F) ^ (n - 1 - 1) = -(-1 : F) ^ (n - 1) := by
      rw [zpow_sub_one₀ (by norm_num : (-1 : F) ≠ 0), inv_neg, inv_one, mul_neg, mul_one]
    rw [h2, h3]
    simp only [zpow_zero, neg_zero, Units.val_one, one_mul, zpow_one, Units.val_neg,
      Int.cast_neg, Int.cast_one]
    ring
  refine ⟨Ψ, fun v n => ?_, hs, fun w v => ?_, funext fun n => ?_⟩
  · rw [hΨ]
    refine mul_mem ?_ ⟨_, rfl⟩
    rcases Int.even_or_odd (n - 1) with h | h <;> rw [h.neg_one_zpow]
    exacts [one_mem _, neg_mem (one_mem _)]
  · refine (seqRep F A).intertwines_symmetric _ Ψ (fun f hf => ?_) hX hY w v
    have hne : algebraMap R F ((A : R) ^ 4 - 1) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R F)).2 hA
    exact (seqRep_bijective_smul F A hne).1 (hf.trans (smul_zero _).symm)
  have hval : ∀ m : ℕ, Ψ (KnotSkeinModule.empty K R A) ((m : ℤ) + 1) =
      QHolonomic.figureEightSeq (Units.map (algebraMap R F : R →* F) A) ((m : ℤ) + 1) := fun m => by
    have e : pair m (KnotSkeinModule.empty K R A) =
        (-1) ^ m * QHolonomic.figureEightSeq A ((m : ℤ) + 1) := by
      rw [← inclusion_collarAction_chebyshevS_figureEight h A hz hK φ.toLinearMap hφ m,
        ← peripheralAction_aeval_longitude]
      rfl
    rw [hΨ, add_sub_cancel_right, e, map_mul, map_pow, map_neg, map_one, zpow_natCast,
      ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
      QHolonomic.map_figureEightSeq (algebraMap R F) A (Units.map (algebraMap R F : R →* F) A) rfl]
  rcases n with m | m
  · obtain _ | m := m
    · have h2 : (2 : F) ≠ 0 := by
        rw [← map_ofNat (algebraMap R F) 2]
        exact ((isUnit_of_invertible (2 : R)).map (algebraMap R F)).ne_zero
      have h0 := congrFun (hs (KnotSkeinModule.empty K R A)) 0
      rw [seqRep_s_apply, neg_zero, neg_eq_iff_add_eq_zero, ← two_mul] at h0
      show Ψ _ 0 = _
      rw [(mul_eq_zero.1 h0).resolve_left h2]
      exact (QHolonomic.figureEightSeq_zero _).symm
    · exact_mod_cast hval m
  · have h1 := congrFun (hs (KnotSkeinModule.empty K R A)) (Int.negSucc m)
    rw [seqRep_s_apply, Int.neg_negSucc] at h1
    rw [← h1, Nat.cast_add_one, hval m, Int.negSucc_eq, QHolonomic.figureEightSeq_neg]

/-- **The pairing with sequences**, without the values being in the ground ring. -/
theorem exists_pairing_sequences (hK : K.IsotopicB Knot.figureEight.toSphere)
    {ρ : symmetricSubalgebra A detForm →ₐ[R] Module.End R (KnotSkeinModule K R A)}
    (hρ : IsKnotPeripheralAction K A ρ) (hA : (A : R) ^ 4 - 1 ≠ 0) :
    ∃ Ψ : KnotSkeinModule K R A →ₗ[R] (ℤ → F),
      (∀ v, (seqRep F A).s (Ψ v) = Ψ v) ∧
      (∀ w v, Ψ (ρ w v) =
        (seqRep F A).crossedHom (ofTorus A (w : QuantumTorus R A detForm)) (Ψ v)) ∧
      Ψ (KnotSkeinModule.empty K R A) =
        QHolonomic.figureEightSeq (Units.map (algebraMap R F : R →* F) A) :=
  let ⟨Ψ, _, h⟩ := exists_integral_pairing_sequences hK hρ hA
  ⟨Ψ, h⟩

end Field

end Skein

namespace DAHA.RankOne.FigureEight

/-- A polynomial in `X + X⁻¹` vanishes only if it is zero. -/
theorem eq_zero_of_inX (F : Type*) [Field F] [Algebra ℂ[T;T⁻¹] F] [IsFractionRing ℂ[T;T⁻¹] F]
    (t : (ℂ[T;T⁻¹])ˣ) (ht : (t : ℂ[T;T⁻¹]) = LaurentPolynomial.T 1)
    {c : Polynomial ℂ[T;T⁻¹]} (hc : inX c = 0) : c = 0 := by
  have hQ := param_zpow_ne_one (F := F) t ht
  refine Polynomial.map_injective (algebraMap ℂ[T;T⁻¹] F) (IsFractionRing.injective _ F) ?_
  rw [Polynomial.map_zero]
  refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => (seqPoint F t n : F) + ((seqPoint F t n)⁻¹ : Fˣ)) (fun m n h => ?_) fun n => ?_)
  · have h1 : ((seqPoint F t m : F) - seqPoint F t n) *
        ((seqPoint F t m : F) * seqPoint F t n - 1) = 0 := by
      simp only [Units.val_inv_eq_inv_val] at h
      field_simp at h
      linear_combination h
    rcases mul_eq_zero.1 h1 with h2 | h2
    · have h3 := neg_injective (Units.val_inj.1 (sub_eq_zero.1 h2))
      have h4 : param F t ^ (2 * (m : ℤ) - 2 * n) = 1 := by
        rw [zpow_sub, h3, mul_inv_cancel]
      by_contra hne
      exact hQ _ (by omega) h4
    · have h3 : seqPoint F t m * seqPoint F t n = 1 := Units.ext (sub_eq_zero.1 h2)
      rw [seqPoint, seqPoint, neg_mul_neg, ← zpow_add] at h3
      by_contra hne
      exact hQ _ (by omega) h3
  · have h := congrArg (fun f => seqEval F t f (n : ℤ)) hc
    simp only [inX, seqEval_apply, map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂,
      map_add, LaurentPolynomial.eval₂_T, zpow_one, zpow_neg_one] at h
    rw [show (LaurentPolynomial.eval₂ (algebraMap ℂ[T;T⁻¹] F) (seqPoint F t n)).comp
        (algebraMap ℂ[T;T⁻¹] ℂ[T;T⁻¹][T;T⁻¹]) = algebraMap ℂ[T;T⁻¹] F from RingHom.ext fun a => by
      rw [RingHom.comp_apply, ← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.eval₂_C],
      ← Polynomial.eval_map] at h
    exact h

/-- A map which intertwines an operator with `X + X⁻¹` intertwines the polynomials in it. -/
theorem apply_aeval (F : Type*) [Field F] [Algebra ℂ[T;T⁻¹] F] (t : (ℂ[T;T⁻¹])ˣ) {N : Type*}
    [AddCommGroup N] [Module ℂ[T;T⁻¹] N] (μ : Module.End ℂ[T;T⁻¹] N)
    (Ψ : N →ₗ[ℂ[T;T⁻¹]] (ℤ → F)) (hμ : ∀ v, Ψ (μ v) = (seqRep F t).symm 1 0 (Ψ v))
    (c : Polynomial ℂ[T;T⁻¹]) (v : N) :
    Ψ (Polynomial.aeval μ c v) = seqEval F t (inX c) * Ψ v := by
  induction c using Polynomial.induction_on generalizing v with
  | C a =>
    rw [inX, Polynomial.aeval_C, Polynomial.aeval_C, Module.algebraMap_end_apply, map_smul,
      ← LaurentPolynomial.C_eq_algebraMap, seqEval_C_mul]
  | add P P' hP hP' => simp only [inX, map_add, LinearMap.add_apply, hP, hP', add_mul]
  | monomial n a hn =>
    have e : seqEval F t (inX (Polynomial.C a * Polynomial.X ^ (n + 1))) =
        seqEval F t (inX (Polynomial.C a * Polynomial.X ^ n)) *
          seqEval F t (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) := by
      rw [pow_succ, ← mul_assoc, inX, inX, map_mul (Polynomial.aeval _) _ Polynomial.X,
        Polynomial.aeval_X, map_mul]
    have e' : seqEval F t (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) * Ψ v =
        (seqRep F t).symm 1 0 (Ψ v) := by
      rw [map_add, add_mul, seqEval_T_mul, seqEval_T_mul]; rfl
    rw [e, mul_assoc, e', ← hμ, ← hn, pow_succ, ← mul_assoc, map_mul (Polynomial.aeval μ),
      Polynomial.aeval_X, Module.End.mul_apply]

end DAHA.RankOne.FigureEight

namespace Skein

open DAHA.RankOne QuantumTorus

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {F : Type*} [Field F] [Algebra ℂ[T;T⁻¹] F] [IsFractionRing ℂ[T;T⁻¹] F]
  {A : (ℂ[T;T⁻¹])ˣ}

/-- **The pairing for the figure-eight knot.** It is injective, its range is a lattice and its values
are Laurent polynomials. -/
theorem exists_integral_pairing_figureEight (hK : K.IsotopicB Knot.figureEight.toSphere)
    (hA : (A : ℂ[T;T⁻¹]) = LaurentPolynomial.T 1)
    {ρ : symmetricSubalgebra A detForm →ₐ[ℂ[T;T⁻¹]]
      Module.End ℂ[T;T⁻¹] (KnotSkeinModule K ℂ[T;T⁻¹] A)}
    (hρ : IsKnotPeripheralAction K A ρ) :
    ∃ (Ψ : KnotSkeinModule K ℂ[T;T⁻¹] A →ₗ[ℂ[T;T⁻¹]] (ℤ → F)) (l : Fin 3 → ℤ → F),
      (∀ v n, Ψ v n ∈ (algebraMap ℂ[T;T⁻¹] F).range) ∧
      Function.Injective Ψ ∧ (∀ v, (seqRep F A).s (Ψ v) = Ψ v) ∧
      (∀ w v, Ψ (ρ w v) =
        (seqRep F A).crossedHom (ofTorus A (w : QuantumTorus ℂ[T;T⁻¹] A detForm)) (Ψ v)) ∧
      FigureEight.IsLattice A (LinearMap.range Ψ) l := by
  let _ : Invertible (2 : ℂ[T;T⁻¹]) :=
    ((Invertible.map (LaurentPolynomial.C : ℂ →+* ℂ[T;T⁻¹]) (2 : ℂ))).copy _ (map_ofNat _ 2).symm
  have hq : (A : ℂ[T;T⁻¹]) ^ 4 - 1 ≠ 0 := fun h => by
    have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 (2 : ℂ) two_ne_zero)) h
    simp [hA] at h1
    norm_num at h1
  obtain ⟨S, hS⟩ := exists_span_three_peripheralAction hK A hρ
  obtain ⟨Ψ, hint, hs, hw, h0⟩ := exists_integral_pairing_sequences (F := F) hK hρ hq
  set μ := ρ (threaded A detForm (1, 0))
  have hμ : ∀ v, Ψ (μ v) = (seqRep F A).symm 1 0 (Ψ v) := fun v => by
    rw [hw, TorusRep.crossedHom_threaded]
    simp
  have hpoly := FigureEight.apply_aeval F A μ Ψ hμ
  have hspan : ∀ v, ∃ c : Fin 3 → Polynomial ℂ[T;T⁻¹], v = ∑ j, aeval μ (c j) (S j) := fun v => by
    have hv : Module.AEval'.of μ v ∈ Submodule.span (Polynomial ℂ[T;T⁻¹])
        (Set.range fun j => Module.AEval'.of μ (S j)) := by rw [hS]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hv
    refine ⟨c, (Module.AEval'.of μ).injective ?_⟩
    rw [← hc, map_sum]
    exact Finset.sum_congr rfl fun j _ => (Module.AEval.of_aeval_smul _ (c j) (S j)).symm
  have hL : FigureEight.IsLattice A (LinearMap.range Ψ) fun j => Ψ (S j) :=
    { fixed := by rintro _ ⟨v, rfl⟩; exact hs v
      symm_mem := by
        rintro i k _ ⟨v, rfl⟩
        refine ⟨((A ^ (i * k) : _ˣ) : ℂ[T;T⁻¹]) • ρ (threaded A detForm (i, k)) v, ?_⟩
        rw [map_smul, hw, TorusRep.crossedHom_threaded, LinearMap.smul_apply, smul_smul,
          ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul]
      empty_mem := ⟨_, h0⟩
      gen_mem := fun j => ⟨S j, rfl⟩
      span := by
        rintro _ ⟨v, rfl⟩
        obtain ⟨c, rfl⟩ := hspan v
        exact ⟨c, by simp only [map_sum, hpoly]⟩ }
  refine ⟨Ψ, _, hint, (injective_iff_map_eq_zero Ψ).2 fun v hv => ?_, hs, hw, hL⟩
  obtain ⟨c, rfl⟩ := hspan v
  rw [map_sum] at hv
  simp only [hpoly] at hv
  have hc := (hL.exists_det hA).2 _ hv
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : FigureEight.inX (c j) = 0 := congrFun hc j
  rw [FigureEight.eq_zero_of_inX F A hA hj, map_zero, LinearMap.zero_apply]

/-- The pairing for the figure-eight knot, without the values being Laurent polynomials. -/
theorem exists_pairing_figureEight (hK : K.IsotopicB Knot.figureEight.toSphere)
    (hA : (A : ℂ[T;T⁻¹]) = LaurentPolynomial.T 1)
    {ρ : symmetricSubalgebra A detForm →ₐ[ℂ[T;T⁻¹]]
      Module.End ℂ[T;T⁻¹] (KnotSkeinModule K ℂ[T;T⁻¹] A)}
    (hρ : IsKnotPeripheralAction K A ρ) :
    ∃ (Ψ : KnotSkeinModule K ℂ[T;T⁻¹] A →ₗ[ℂ[T;T⁻¹]] (ℤ → F)) (l : Fin 3 → ℤ → F),
      Function.Injective Ψ ∧ (∀ v, (seqRep F A).s (Ψ v) = Ψ v) ∧
      (∀ w v, Ψ (ρ w v) =
        (seqRep F A).crossedHom (ofTorus A (w : QuantumTorus ℂ[T;T⁻¹] A detForm)) (Ψ v)) ∧
      FigureEight.IsLattice A (LinearMap.range Ψ) l :=
  let ⟨Ψ, l, _, h⟩ := exists_integral_pairing_figureEight hK hA hρ
  ⟨Ψ, l, h⟩

end Skein

end
