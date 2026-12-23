import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Power series as a completion

Let `A` be an algebra over `k` with an element `t` such that every element is a constant plus a
multiple of `t`, and let `φ` be a homomorphism from `A` to `R⟦X⟧` with `φ t = X`.  Then the
completion of `A ⊗ R` along `t` is `R⟦X⟧`.

## Main results

* `exists_equiv_adicCompletion`: a homomorphism to `R⟦X⟧` that detects divisibility by the powers of
  an element and is surjective modulo the powers of `X` extends to an isomorphism of the completion.
* `exists_equiv_adicCompletion_tensor`: the completion of `A ⊗ R` is `R⟦X⟧`.
-/

universe u

open scoped PowerSeries TensorProduct

namespace AlgebraicGeometry.FormalDiscAtPointTests

/-- A homomorphism from `A` to power series that detects divisibility by the powers of `s` and is
surjective modulo those of the variable extends to an isomorphism of the completion along `s`. -/
theorem exists_equiv_adicCompletion {A R : Type u} [CommRing A] [CommRing R] (φ : A →+* R⟦X⟧)
    {s : A} {I : Ideal A} (hI : Ideal.span {s} = I)
    (h₁ : ∀ n a, PowerSeries.X ^ n ∣ φ a ↔ s ^ n ∣ a)
    (h₂ : ∀ n f, ∃ a, PowerSeries.X ^ n ∣ f - φ a) :
    ∃ e : AdicCompletion I A ≃+* R⟦X⟧, ∀ a, e (algebraMap A _ a) = φ a := by
  let J : Ideal R⟦X⟧ := Ideal.span {PowerSeries.X}
  have hs (n : ℕ) (a : A) : a ∈ I ^ n ↔ s ^ n ∣ a := by
    rw [← hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hJ (n : ℕ) (f : R⟦X⟧) : f ∈ J ^ n ↔ PowerSeries.X ^ n ∣ f := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  let E (n : ℕ) : A ⧸ I ^ n ≃+* R⟦X⟧ ⧸ J ^ n := RingEquiv.ofBijective
    (Ideal.quotientMap _ φ fun a ha => (hJ n _).2 ((h₁ n a).2 ((hs n a).1 ha))) (by
      refine ⟨Ideal.quotientMap_injective' fun a ha => (hs n a).2 ((h₁ n a).1 ((hJ n _).1 ha)),
        fun f => ?_⟩
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
      obtain ⟨a, ha⟩ := h₂ n f
      exact ⟨Ideal.Quotient.mk _ a, (Ideal.Quotient.eq.2 ((hJ n _).2 ha)).symm⟩)
  have c₁ {m n : ℕ} (h : m ≤ n) : (Ideal.Quotient.factorPow J h).comp
      ((E n).toRingHom.comp (AdicCompletion.evalₐ I n).toRingHom) =
        (E m).toRingHom.comp (AdicCompletion.evalₐ I m).toRingHom := by
    ext x
    obtain ⟨f, rfl⟩ := AdicCompletion.mk_surjective I A x
    have hf : f.val n - f.val m ∈ I ^ m := by
      simpa using (Submodule.Quotient.eq _).1 (f.mk_eq_mk h)
    change Ideal.Quotient.factorPow J h
      (E n (AdicCompletion.evalₐ I n (AdicCompletion.mk I A f))) =
        E m (AdicCompletion.evalₐ I m (AdicCompletion.mk I A f))
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
    refine Ideal.Quotient.eq.2 ((hJ m _).2 ?_)
    rw [← map_sub]
    exact (h₁ m _).2 ((hs m _).1 hf)
  have c₂ {m n : ℕ} (h : m ≤ n) : (Ideal.Quotient.factorPow I h).comp
      ((E n).symm.toRingHom.comp (Ideal.Quotient.mk (J ^ n))) =
        (E m).symm.toRingHom.comp (Ideal.Quotient.mk (J ^ m)) := by
    ext f
    obtain ⟨a, ha⟩ := h₂ n f
    have key (l : ℕ) (hl : l ≤ n) : (E l).symm (Ideal.Quotient.mk (J ^ l) f) =
        Ideal.Quotient.mk (I ^ l) a :=
      (E l).symm_apply_eq.2 (Ideal.Quotient.eq.2 ((hJ l _).2 ((pow_dvd_pow _ hl).trans ha)))
    exact (congrArg _ (key n le_rfl)).trans (key m h).symm
  let Ψ : AdicCompletion I A →+* R⟦X⟧ := IsAdicComplete.liftRingHom J _ c₁
  let Θ : R⟦X⟧ →+* AdicCompletion I A := AdicCompletion.liftRingHom I _ c₂
  have hΨ (n : ℕ) (x) : Ideal.Quotient.mk (J ^ n) (Ψ x) = E n (AdicCompletion.evalₐ I n x) :=
    IsAdicComplete.mk_liftRingHom J _ c₁ n x
  have hΘ (n : ℕ) (f) :
      AdicCompletion.evalₐ I n (Θ f) = (E n).symm (Ideal.Quotient.mk (J ^ n) f) :=
    AdicCompletion.evalₐ_liftRingHom I _ c₂ n f
  have ext {f g : R⟦X⟧} (h : ∀ n, Ideal.Quotient.mk (J ^ n) f = Ideal.Quotient.mk (J ^ n) g) :
      f = g := PowerSeries.ext fun n => by
    have := PowerSeries.X_pow_dvd_iff.1 ((hJ (n + 1) _).1 (Ideal.Quotient.eq.1 (h (n + 1)))) n
      n.lt_succ_self
    rwa [map_sub, sub_eq_zero] at this
  refine ⟨RingEquiv.ofRingHom Ψ Θ (RingHom.ext fun f => ext fun n => ?_)
    (RingHom.ext fun x => AdicCompletion.ext_evalₐ fun n => ?_), fun a => ext fun n => ?_⟩
  · exact (hΨ n _).trans ((congrArg (E n) (hΘ n f)).trans ((E n).apply_symm_apply _))
  · exact (hΘ n _).trans ((congrArg (E n).symm (hΨ n x)).trans ((E n).symm_apply_apply _))
  · exact (hΨ n _).trans (congrArg (E n) (AdicCompletion.evalₐ_of I n a))

variable {k A R : Type u} [CommRing k] [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] {t : A}

/-- If every element of `A` is a constant plus a multiple of `t`, every element of `A ⊗ R` is one of
`R` plus a multiple of `t`. -/
theorem exists_eq_tmul_add (ht : ∀ a : A, ∃ c b, a = algebraMap k A c + b * t) (z : A ⊗[k] R) :
    ∃ (r : R) (w : A ⊗[k] R), z = 1 ⊗ₜ r + w * t ⊗ₜ 1 := by
  induction z with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul a r =>
    obtain ⟨c, b, rfl⟩ := ht a
    refine ⟨c • r, b ⊗ₜ r, ?_⟩
    rw [TensorProduct.add_tmul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    simp
  | add z z' hz hz' =>
    obtain ⟨r, w, rfl⟩ := hz
    obtain ⟨r', w', rfl⟩ := hz'
    exact ⟨r + r', w + w', by rw [TensorProduct.tmul_add, add_mul]; abel⟩

/-- The completion of `A ⊗ R` along `t` is `R⟦X⟧`. -/
theorem exists_equiv_adicCompletion_tensor
    (ht : ∀ a : A, ∃ c b, a = algebraMap k A c + b * t) (φ : A →ₐ[k] R⟦X⟧)
    (hφ : φ t = PowerSeries.X) :
    ∃ e : AdicCompletion (Ideal.span {(t ⊗ₜ 1 : A ⊗[k] R)}) (A ⊗[k] R) ≃+* R⟦X⟧,
      (∀ a, e (algebraMap (A ⊗[k] R) _ (a ⊗ₜ 1)) = φ a) ∧
        ∀ r, e (algebraMap (A ⊗[k] R) _ (1 ⊗ₜ r)) = PowerSeries.C r := by
  let ψ : A ⊗[k] R →ₐ[k] R⟦X⟧ :=
    Algebra.TensorProduct.lift φ (IsScalarTower.toAlgHom k R R⟦X⟧) fun _ _ => Commute.all _ _
  have h₀ (a : A) (r : R) : ψ (a ⊗ₜ r) = φ a * PowerSeries.C r :=
    Algebra.TensorProduct.lift_tmul _ _ _ _ _
  have hs : ψ (t ⊗ₜ 1) = PowerSeries.X := by rw [h₀, hφ, map_one, mul_one]
  have h₁ (n : ℕ) (z) : PowerSeries.X ^ n ∣ ψ z ↔ (t ⊗ₜ 1 : A ⊗[k] R) ^ n ∣ z := by
    refine ⟨fun h => ?_, fun ⟨w, h⟩ => ⟨ψ w, by rw [h, map_mul, map_pow, hs]⟩⟩
    induction n generalizing z with
    | zero => simp
    | succ n ih =>
      obtain ⟨r, w, rfl⟩ := exists_eq_tmul_add (R := R) ht z
      rw [map_add, map_mul, hs, h₀, map_one, one_mul] at h
      have h := PowerSeries.X_pow_dvd_iff.1 h
      obtain rfl : r = 0 := by simpa using h 0 n.succ_pos
      rw [TensorProduct.tmul_zero, zero_add, pow_succ]
      refine mul_dvd_mul_right (ih w (PowerSeries.X_pow_dvd_iff.2 fun m hm => ?_)) _
      simpa [PowerSeries.coeff_succ_mul_X] using h (m + 1) (Nat.succ_lt_succ hm)
  have h₂ (n : ℕ) (f : R⟦X⟧) : ∃ z, PowerSeries.X ^ n ∣ f - ψ z := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨z, g, hg⟩ := ih
      refine ⟨z + (t ⊗ₜ 1) ^ n * 1 ⊗ₜ PowerSeries.constantCoeff g, ?_⟩
      rw [map_add, map_mul, map_pow, hs, h₀, map_one, one_mul, ← sub_sub, hg, ← mul_sub, pow_succ]
      exact mul_dvd_mul_left _ (PowerSeries.X_dvd_iff.2 (by simp))
  obtain ⟨e, he⟩ := exists_equiv_adicCompletion (ψ : A ⊗[k] R →+* R⟦X⟧) rfl h₁ h₂
  exact ⟨e, fun a => (he _).trans ((h₀ a 1).trans (by simp)),
    fun r => (he _).trans ((h₀ 1 r).trans (by simp))⟩

end AlgebraicGeometry.FormalDiscAtPointTests
