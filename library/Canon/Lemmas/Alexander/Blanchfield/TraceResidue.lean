/-
The trace form of the ring of Laurent polynomials modulo `f(T) f(T⁻¹)`.
-/
import Canon.Lemmas.Alexander.Blanchfield.ShiftInverse
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Trotter's trace on Laurent polynomials modulo a symmetric one

Let `f` be an integer polynomial with `f(1) = 1` and `f(0) ≠ 0`, put `Δ = f(T) f(T⁻¹)` and let
`P = symmPoly f` be the monic polynomial of the inverse `w` of `1 - T` modulo `Δ`.  The Laurent
polynomials modulo `Δ` embed into `ℚ[X] / (P)` by `w ↦ X`; inversion of `T` becomes
`X ↦ 1 - X`.  The coefficient of `X ^ (d - 1)` of the remainder modulo `P` is a functional
`residueTrace` which is odd under this reflection, nondegenerate, integral on `ℤ[X]` and
identifies the integer functionals with `ℤ[X] / (P)`.
-/

open LaurentPolynomial

namespace Alexander.Blanchfield

variable {f : Polynomial ℤ}

/-- The ring `ℚ[X] / (symmPoly f)`. -/
abbrev Residue (f : Polynomial ℤ) : Type :=
  AdjoinRoot ((symmPoly f).map (Int.castRingHom ℚ))

/-- Integer polynomials in the root. -/
noncomputable def intPart (f : Polynomial ℤ) : Polynomial ℤ →+* Residue f :=
  (AdjoinRoot.mk _).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

/-- An integer polynomial vanishes at the root exactly when `symmPoly f` divides it. -/
theorem intPart_eq_zero_iff (h : f.eval 1 = 1) {p : Polynomial ℤ} :
    intPart f p = 0 ↔ symmPoly f ∣ p :=
  AdjoinRoot.mk_eq_zero.trans <|
    Polynomial.map_dvd_map _ Int.cast_injective (symmPoly_monic h).1

/-- A ring homomorphism out of the integer polynomials is the value at the image of `X`. -/
theorem ringHom_apply_eq_aeval {S : Type*} [CommRing S] [Algebra ℤ S]
    (ψ : Polynomial ℤ →+* S) (p : Polynomial ℤ) : ψ p = Polynomial.aeval (ψ Polynomial.X) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X]
    congr 1
    rw [eq_intCast, map_intCast, eq_intCast]

/-- The root is a unit when `f(0) ≠ 0`. -/
theorem isUnit_root (h : f.eval 1 = 1) (h0 : f.coeff 0 ≠ 0) :
    IsUnit (intPart f Polynomial.X) := by
  obtain ⟨q, hq⟩ : Polynomial.X ∣ symmPoly f - Polynomial.C ((symmPoly f).coeff 0) :=
    Polynomial.X_dvd_iff.2 (by simp)
  have e := congrArg (intPart f) hq
  rw [map_sub, (intPart_eq_zero_iff h).2 dvd_rfl, zero_sub, map_mul] at e
  have hc : IsUnit (intPart f (Polynomial.C ((symmPoly f).coeff 0))) := by
    have : intPart f (Polynomial.C ((symmPoly f).coeff 0)) =
        algebraMap ℚ (Residue f) ((symmPoly f).coeff 0) := by
      show AdjoinRoot.mk _ ((Polynomial.C ((symmPoly f).coeff 0)).map (Int.castRingHom ℚ)) = _
      rw [Polynomial.map_C, AdjoinRoot.mk_C]
      simp
    rw [this]
    exact (IsUnit.mk0 _ (Int.cast_ne_zero.2 (symmPoly_coeff_zero h h0))).map _
  exact isUnit_of_mul_isUnit_left (e ▸ hc.neg)

/-- The reflection `X ↦ 1 - X` of the residue ring. -/
noncomputable def reflect (h : f.eval 1 = 1) : Residue f →ₐ[ℚ] Residue f :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ _) (1 - AdjoinRoot.root _) <| by
    have e : ((symmPoly f).map (Int.castRingHom ℚ)).comp (1 - Polynomial.X) =
        (symmPoly f).map (Int.castRingHom ℚ) := by
      conv_rhs => rw [← (symmPoly_monic h).2.2]
      rw [Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X]
    calc _ = Polynomial.aeval (1 - AdjoinRoot.root ((symmPoly f).map (Int.castRingHom ℚ)))
          ((symmPoly f).map (Int.castRingHom ℚ)) := rfl
      _ = Polynomial.aeval (AdjoinRoot.root ((symmPoly f).map (Int.castRingHom ℚ)))
          (((symmPoly f).map (Int.castRingHom ℚ)).comp (1 - Polynomial.X)) := by
        rw [Polynomial.aeval_comp, map_sub, map_one, Polynomial.aeval_X]
      _ = 0 := by rw [e, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

/-- The reflection of the root. -/
theorem reflect_root (h : f.eval 1 = 1) :
    reflect h (AdjoinRoot.root _) = 1 - AdjoinRoot.root _ :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The reflection on integer polynomials. -/
theorem reflect_intPart (h : f.eval 1 = 1) (p : Polynomial ℤ) :
    reflect h (intPart f p) = intPart f (p.comp (1 - Polynomial.X)) := by
  show reflect h (AdjoinRoot.mk _ (p.map (Int.castRingHom ℚ))) =
    AdjoinRoot.mk _ ((p.comp (1 - Polynomial.X)).map (Int.castRingHom ℚ))
  rw [Polynomial.map_comp, ← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq,
    Polynomial.aeval_comp, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, map_sub,
    map_one, Polynomial.aeval_X, ← Polynomial.aeval_algHom_apply, reflect_root]

/-- Laurent polynomials at `T = (X - 1) X⁻¹`. -/
noncomputable def residueHom (h : f.eval 1 = 1) (h0 : f.coeff 0 ≠ 0) :
    ℤ[T;T⁻¹] →+* Residue f :=
  eval₂ (Int.castRingHom _)
    (((isUnit_root h h0).map (reflect h)).neg.unit * (isUnit_root h h0).unit⁻¹)

/-- At the image of `T` the product with the root is the root less one. -/
theorem residueHom_T (h : f.eval 1 = 1) (h0 : f.coeff 0 ≠ 0) :
    residueHom h h0 (T 1) * intPart f Polynomial.X = intPart f Polynomial.X - 1 := by
  show eval₂ _ _ (T 1) * _ = _
  rw [eval₂_T, zpow_one, Units.val_mul, IsUnit.unit_spec, mul_assoc, IsUnit.val_inv_mul,
    mul_one, reflect_intPart, Polynomial.X_comp, map_sub, map_one]
  ring

/-- The images of `T` and `T⁻¹` are inverse. -/
theorem residueHom_T_mul (h : f.eval 1 = 1) (h0 : f.coeff 0 ≠ 0) :
    residueHom h h0 (T 1) * residueHom h h0 (T (-1)) = 1 := by
  rw [← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]

/-- The symmetric polynomial goes to zero. -/
theorem residueHom_symmLaurent (h : f.eval 1 = 1) (h0 : f.coeff 0 ≠ 0) :
    residueHom h h0 (symmLaurent f) = 0 := by
  let σ := residueHom h h0
  have h1 : (1 - σ (T 1)) * intPart f Polynomial.X = 1 := by
    rw [sub_mul, residueHom_T, one_mul, sub_sub_cancel]
  have key := aeval_symmPoly f (residueHom_T_mul h h0) h1
  rw [← ringHom_apply_eq_aeval, (intPart_eq_zero_iff h).2 dvd_rfl] at key
  have hu : IsUnit ((-(intPart f Polynomial.X * (1 - intPart f Polynomial.X))) ^
      f.natDegree) := by
    refine (((isUnit_root h h0).mul ?_).neg).pow _
    have := (isUnit_root h h0).map (reflect h)
    rwa [reflect_intPart, Polynomial.X_comp, map_sub, map_one] at this
  have e : ∀ (n : ℤ), Polynomial.aeval (σ (T n)) f = σ (Polynomial.aeval (T n) f) := fun n => by
    simpa using (ringHom_apply_eq_aeval (σ.comp (Polynomial.aeval (T n)).toRingHom) f).symm
  rw [e, e, ← map_mul, aeval_T_one, aeval_T_neg_one] at key
  exact hu.mul_right_eq_zero.1 key.symm

variable {w : ℤ[T;T⁻¹]}

/-- The inverse of `1 - T` goes to the root. -/
theorem residueHom_shiftInverse (h : f.eval 1 = 1) (h0 : f.coeff 0 ≠ 0)
    (hw : (1 - T 1) * w = 1 - symmLaurent f) :
    residueHom h h0 w = intPart f Polynomial.X := by
  let σ := residueHom h h0
  have h1 : (1 - σ (T 1)) * intPart f Polynomial.X = 1 := by
    rw [sub_mul, residueHom_T, one_mul, sub_sub_cancel]
  have h2 : (1 - σ (T 1)) * σ w = 1 := by
    rw [← map_one σ, ← map_sub, ← map_mul, hw, map_sub, residueHom_symmLaurent, sub_zero]
  calc σ w = σ w * ((1 - σ (T 1)) * intPart f Polynomial.X) := by rw [h1, mul_one]
    _ = intPart f Polynomial.X := by rw [← mul_assoc, mul_comm (σ w), h2, one_mul]

/-- Integer polynomials in the inverse of `1 - T` go to the same polynomials in the root. -/
theorem residueHom_aeval (h : f.eval 1 = 1) (h0 : f.coeff 0 ≠ 0)
    (hw : (1 - T 1) * w = 1 - symmLaurent f) (p : Polynomial ℤ) :
    residueHom h h0 (Polynomial.aeval w p) = intPart f p := by
  have e := ringHom_apply_eq_aeval ((residueHom h h0).comp (Polynomial.aeval w).toRingHom) p
  rw [RingHom.comp_apply, RingHom.comp_apply] at e
  rw [ringHom_apply_eq_aeval (intPart f) p, ← residueHom_shiftInverse h h0 hw]
  simpa using e

/-- Every Laurent polynomial times a power of `w (1 - w)` is a polynomial in `w` modulo the
symmetric polynomial. -/
theorem exists_pow_mul_sub_aeval_dvd (hw : (1 - T 1) * w = 1 - symmLaurent f) (g : ℤ[T;T⁻¹]) :
    ∃ (N : ℕ) (p : Polynomial ℤ),
      symmLaurent f ∣ (w * (1 - w)) ^ N * g - Polynomial.aeval w p := by
  let ν : ℤ[T;T⁻¹] := w * (1 - w)
  let Q : Polynomial ℤ := Polynomial.X * (1 - Polynomial.X)
  have hQ : Polynomial.aeval w Q = ν := by simp [Q, ν]
  have hT : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add, neg_add_cancel, T_zero]
  have hadd : ∀ {a b : ℤ[T;T⁻¹]},
      (∃ (N : ℕ) (p : Polynomial ℤ), symmLaurent f ∣ ν ^ N * a - Polynomial.aeval w p) →
      (∃ (N : ℕ) (p : Polynomial ℤ), symmLaurent f ∣ ν ^ N * b - Polynomial.aeval w p) →
      ∃ (N : ℕ) (p : Polynomial ℤ), symmLaurent f ∣ ν ^ N * (a + b) - Polynomial.aeval w p := by
    rintro a b ⟨N, p, hp⟩ ⟨M, q, hq⟩
    refine ⟨N + M, Q ^ M * p + Q ^ N * q, ?_⟩
    have e : ν ^ (N + M) * (a + b) - Polynomial.aeval w (Q ^ M * p + Q ^ N * q) =
        ν ^ M * (ν ^ N * a - Polynomial.aeval w p) +
          ν ^ N * (ν ^ M * b - Polynomial.aeval w q) := by
      rw [map_add, map_mul, map_mul, map_pow, map_pow, hQ, pow_add]
      ring
    rw [e]
    exact dvd_add (hp.mul_left _) (hq.mul_left _)
  have hstep : ∀ (c : ℤ[T;T⁻¹]) (r : Polynomial ℤ),
      symmLaurent f ∣ ν * c - Polynomial.aeval w r → ∀ {a : ℤ[T;T⁻¹]},
      (∃ (N : ℕ) (p : Polynomial ℤ), symmLaurent f ∣ ν ^ N * a - Polynomial.aeval w p) →
      ∃ (N : ℕ) (p : Polynomial ℤ), symmLaurent f ∣ ν ^ N * (c * a) - Polynomial.aeval w p := by
    rintro c r hc a ⟨N, p, hp⟩
    refine ⟨N + 1, r * p, ?_⟩
    have e : ν ^ (N + 1) * (c * a) - Polynomial.aeval w (r * p) =
        ν * c * (ν ^ N * a - Polynomial.aeval w p) +
          (ν * c - Polynomial.aeval w r) * Polynomial.aeval w p := by
      rw [map_mul, pow_succ]
      ring
    rw [e]
    exact dvd_add (hp.mul_left _) (hc.mul_right _)
  have h1 : symmLaurent f ∣ ν * T 1 -
      Polynomial.aeval w (Q - (1 - Polynomial.X)) := ⟨1 - w, by
    rw [map_sub, map_sub, map_one, Polynomial.aeval_X, hQ]
    simp only [ν]
    linear_combination (-(1 - w)) * hw⟩
  have h2 : symmLaurent f ∣ ν * T (-1) -
      Polynomial.aeval w (-(Polynomial.X * Polynomial.X : Polynomial ℤ)) := ⟨w * T (-1), by
    rw [map_neg, map_mul, Polynomial.aeval_X]
    simp only [ν]
    linear_combination (-(w * T (-1))) * hw - w * w * hT⟩
  induction g using LaurentPolynomial.induction_on' with
  | add a b ha hb => exact hadd ha hb
  | C_mul_T n c =>
    induction n with
    | zero => exact ⟨0, Polynomial.C c, by simp⟩
    | succ n ih =>
      rw [T_add, mul_comm (T (n : ℤ)) (T 1), mul_left_comm]
      exact hstep _ _ h1 ih
    | pred n ih =>
      rw [show (T (-(n : ℤ) - 1) : ℤ[T;T⁻¹]) = T (-1) * T (-(n : ℤ)) by
        rw [← T_add, add_comm, sub_eq_add_neg], mul_left_comm]
      exact hstep _ _ h2 ih

/-- A Laurent polynomial goes to zero exactly when the symmetric polynomial divides it. -/
theorem residueHom_eq_zero_iff (h : f.eval 1 = 1) (h0 : f.coeff 0 ≠ 0) {g : ℤ[T;T⁻¹]} :
    residueHom h h0 g = 0 ↔ symmLaurent f ∣ g := by
  refine ⟨fun hg => ?_, fun ⟨c, hc⟩ => by rw [hc, map_mul, residueHom_symmLaurent, zero_mul]⟩
  obtain ⟨w, hw⟩ := exists_shiftInverse h
  obtain ⟨N, p, hp⟩ := exists_pow_mul_sub_aeval_dvd hw g
  obtain ⟨c, hc⟩ := hp
  have hp0 : intPart f p = 0 := by
    have := congrArg (residueHom h h0) hc
    rw [map_sub, map_mul, map_mul, hg, mul_zero, residueHom_symmLaurent, zero_mul, zero_sub,
      residueHom_aeval h h0 hw, neg_eq_zero] at this
    exact this
  obtain ⟨q, rfl⟩ := (intPart_eq_zero_iff h).1 hp0
  have hd : symmLaurent f ∣ (w * (1 - w)) ^ N * g := by
    have : symmLaurent f ∣ Polynomial.aeval w (symmPoly f * q) := by
      rw [map_mul]
      exact (symmLaurent_dvd_aeval hw).mul_right _
    simpa using dvd_add ⟨c, hc⟩ this
  have hT : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add, neg_add_cancel, T_zero]
  have hco : IsCoprime (symmLaurent f) (w * (1 - w)) := by
    refine IsCoprime.mul_right ⟨1, 1 - T 1, ?_⟩ ⟨1 + (1 - T 1) * T (-1),
      -((1 - T 1) * T (-1)), ?_⟩
    · linear_combination hw
    · linear_combination (1 + T (-1) * (1 - T 1)) * hw + (1 - T 1) * w * hT
  exact hco.pow_right.dvd_of_dvd_mul_left hd

/-- Inverting `T` is the reflection. -/
theorem residueHom_invert (h : f.eval 1 = 1) (h0 : f.coeff 0 ≠ 0) (g : ℤ[T;T⁻¹]) :
    residueHom h h0 (invert g) = reflect h (residueHom h h0 g) := by
  let σ := residueHom h h0
  have hX : reflect h (intPart f Polynomial.X) = 1 - intPart f Polynomial.X := by
    rw [reflect_intPart, Polynomial.X_comp, map_sub, map_one]
  have hu : IsUnit (1 - intPart f Polynomial.X) := hX ▸ (isUnit_root h h0).map (reflect h)
  have hT1 : σ (T (-1)) = reflect h (σ (T 1)) := by
    have e1 := congrArg (reflect h) (residueHom_T h h0)
    rw [map_mul, map_sub, map_one, hX] at e1
    apply hu.mul_right_cancel
    rw [show σ (T 1) = residueHom h h0 (T 1) from rfl, e1]
    linear_combination σ (T (-1)) * residueHom_T h h0 -
      intPart f Polynomial.X * residueHom_T_mul h h0
  have hT2 : reflect h (σ (T (-1))) = σ (T 1) := by
    have e : reflect h (σ (T (-1))) * σ (T (-1)) = 1 := by
      nth_rw 2 [hT1]
      rw [← map_mul, mul_comm, residueHom_T_mul, map_one]
    calc _ = reflect h (σ (T (-1))) * (σ (T (-1)) * σ (T 1)) := by
          rw [mul_comm (σ (T (-1))), residueHom_T_mul, mul_one]
      _ = σ (T 1) := by rw [← mul_assoc, e, one_mul]
  induction g using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | C_mul_T n c =>
    rw [map_mul, map_mul, map_mul, map_mul, invert_C, invert_T, eq_intCast C, map_intCast,
      map_intCast]
    congr 1
    induction n with
    | zero => simp
    | succ n ih =>
      rw [T_add, neg_add, T_add, map_mul, map_mul, map_mul, ih]
      exact congrArg _ hT1
    | pred n ih =>
      rw [neg_neg] at ih
      rw [show -(-(n : ℤ) - 1) = (n : ℤ) + 1 by ring, sub_eq_add_neg, T_add, T_add, map_mul,
        map_mul, map_mul, ih]
      exact congrArg _ hT2.symm

/-- The coefficient of `X ^ (d - 1)` of the remainder modulo `symmPoly f`. -/
noncomputable def residueTrace (h : f.eval 1 = 1) : Residue f →ₗ[ℚ] ℚ :=
  (Polynomial.lcoeff ℚ ((symmPoly f).natDegree - 1)).comp
    (AdjoinRoot.modByMonicHom ((symmPoly_monic h).1.map _))

/-- The trace of a class is read off its remainder. -/
theorem residueTrace_mk (h : f.eval 1 = 1) (q : Polynomial ℚ) :
    residueTrace h (AdjoinRoot.mk _ q) =
      (q %ₘ (symmPoly f).map (Int.castRingHom ℚ)).coeff ((symmPoly f).natDegree - 1) := rfl

/-- The trace is integral on integer polynomials. -/
theorem residueTrace_intPart (h : f.eval 1 = 1) (p : Polynomial ℤ) :
    residueTrace h (intPart f p) = ((p %ₘ symmPoly f).coeff ((symmPoly f).natDegree - 1) : ℤ) := by
  show residueTrace h (AdjoinRoot.mk _ (p.map _)) = _
  rw [residueTrace_mk, ← Polynomial.map_modByMonic _ (symmPoly_monic h).1, Polynomial.coeff_map]
  rfl

/-- The trace changes sign under the reflection. -/
theorem residueTrace_reflect (h : f.eval 1 = 1) (r : Residue f) :
    residueTrace h (reflect h r) = -residueTrace h r := by
  obtain ⟨hm, hd, -⟩ := symmPoly_monic h
  have hm' : ((symmPoly f).map (Int.castRingHom ℚ)).Monic := hm.map _
  have hd' : ((symmPoly f).map (Int.castRingHom ℚ)).natDegree = 2 * f.natDegree := by
    rw [hm.natDegree_map, hd]
  rcases Nat.eq_zero_or_pos f.natDegree with hm0 | hm0
  · have h1 : (symmPoly f).map (Int.castRingHom ℚ) = 1 :=
      hm'.natDegree_eq_zero.1 (by omega)
    have hz : ∀ r : Residue f, r = 0 := fun r => by
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective r
      rw [AdjoinRoot.mk_eq_zero, h1]
      exact one_dvd _
    rw [hz r, map_zero, map_zero, neg_zero]
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
  rw [← AdjoinRoot.mk_leftInverse hm' (AdjoinRoot.mk _ p)]
  generalize hq : AdjoinRoot.modByMonicHom hm' (AdjoinRoot.mk _ p) = q
  have hdeg : q.natDegree < 2 * f.natDegree := by
    rw [← hq, AdjoinRoot.modByMonicHom_mk, ← hd']
    refine Polynomial.natDegree_modByMonic_lt _ hm' fun h1 => ?_
    rw [h1, Polynomial.natDegree_one] at hd'
    omega
  have hX : (1 - Polynomial.X : Polynomial ℚ).natDegree = 1 := by
    rw [← Polynomial.natDegree_neg, neg_sub, ← Polynomial.C_1, Polynomial.natDegree_X_sub_C]
  have hlc : (1 - Polynomial.X : Polynomial ℚ).leadingCoeff = -1 := by
    rw [← neg_sub, Polynomial.leadingCoeff_neg, ← Polynomial.C_1,
      Polynomial.leadingCoeff_X_sub_C]
  have he : reflect h (AdjoinRoot.mk _ q) = AdjoinRoot.mk _ (q.comp (1 - Polynomial.X)) := by
    rw [← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq, Polynomial.aeval_comp, map_sub, map_one,
      Polynomial.aeval_X, ← Polynomial.aeval_algHom_apply, reflect_root]
  have hdeg' : (q.comp (1 - Polynomial.X)).natDegree < 2 * f.natDegree := by
    rw [Polynomial.natDegree_comp, hX, mul_one]
    exact hdeg
  rw [he, residueTrace_mk, residueTrace_mk, Polynomial.modByMonic_eq_self_iff hm' |>.2
      (Polynomial.degree_lt_degree (hd' ▸ hdeg')), Polynomial.modByMonic_eq_self_iff hm' |>.2
      (Polynomial.degree_lt_degree (hd' ▸ hdeg)), hd]
  rcases (show q.natDegree ≤ 2 * f.natDegree - 1 by omega).eq_or_lt with hq' | hq'
  · have e := Polynomial.coeff_comp_degree_mul_degree (p := q) (q := 1 - Polynomial.X)
      (by rw [hX]; exact one_ne_zero)
    rw [hX, mul_one, hlc, hq'] at e
    rw [e, Polynomial.leadingCoeff, hq', Odd.neg_one_pow ⟨f.natDegree - 1, by omega⟩,
      mul_neg_one]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hq', Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [Polynomial.natDegree_comp, hX, mul_one]; exact hq'), neg_zero]

/-- The trace form is nondegenerate, even against integer powers of the root. -/
theorem eq_zero_of_residueTrace (h : f.eval 1 = 1) {r : Residue f}
    (hr : ∀ i : ℕ, residueTrace h (intPart f (Polynomial.X ^ i) * r) = 0) : r = 0 := by
  obtain ⟨hm, hd, -⟩ := symmPoly_monic h
  have hm' : ((symmPoly f).map (Int.castRingHom ℚ)).Monic := hm.map _
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
  rw [← AdjoinRoot.mk_leftInverse hm' (AdjoinRoot.mk _ p)] at hr ⊢
  generalize hq : AdjoinRoot.modByMonicHom hm' (AdjoinRoot.mk _ p) = q at hr
  by_contra hne
  have hq0 : q ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
  have hdq : q.degree < ((symmPoly f).map (Int.castRingHom ℚ)).degree := by
    rw [← hq, AdjoinRoot.modByMonicHom_mk]
    exact Polynomial.degree_modByMonic_lt _ hm'
  have hlt : q.natDegree < (symmPoly f).natDegree := by
    rw [← hm.natDegree_map (Int.castRingHom ℚ)]
    exact Polynomial.natDegree_lt_natDegree hq0 hdq
  have := hr ((symmPoly f).natDegree - 1 - q.natDegree)
  rw [show intPart f (Polynomial.X ^ ((symmPoly f).natDegree - 1 - q.natDegree)) *
      AdjoinRoot.mk _ q = AdjoinRoot.mk _
        (q * Polynomial.X ^ ((symmPoly f).natDegree - 1 - q.natDegree)) by
      show AdjoinRoot.mk _ ((Polynomial.X ^ _ : Polynomial ℤ).map _) * _ = _
      rw [← map_mul, Polynomial.map_pow, Polynomial.map_X, mul_comm],
    residueTrace_mk, (Polynomial.modByMonic_eq_self_iff hm').2 (Polynomial.degree_lt_degree (by
      rw [Polynomial.natDegree_mul_X_pow _ hq0, hm.natDegree_map]; omega))] at this
  have e := Polynomial.coeff_mul_X_pow q ((symmPoly f).natDegree - 1 - q.natDegree) q.natDegree
  rw [show q.natDegree + ((symmPoly f).natDegree - 1 - q.natDegree) =
    (symmPoly f).natDegree - 1 by omega] at e
  rw [e] at this
  exact Polynomial.leadingCoeff_ne_zero.2 hq0 this

/-- The polynomial `∑_{j < k} aⱼ X ^ (k - 1 - j)`. -/
noncomputable def descSum (a : ℕ → ℤ) (k : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range k, Polynomial.C (a j) * Polynomial.X ^ (k - 1 - j)

/-- The dual of the integer sequence `a` for the trace form of `symmPoly f`. -/
noncomputable def traceDual (f : Polynomial ℤ) (a : ℕ → ℤ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range ((symmPoly f).natDegree + 1),
    Polynomial.C ((symmPoly f).coeff k) * descSum a k

/-- Shifting the sequence of `descSum`. -/
theorem X_mul_descSum (a : ℕ → ℤ) (k : ℕ) :
    Polynomial.X * descSum a k + Polynomial.C (a k) =
      Polynomial.C (a 0) * Polynomial.X ^ k + descSum (fun j => a (j + 1)) k := by
  have e1 : descSum a (k + 1) = Polynomial.X * descSum a k + Polynomial.C (a k) := by
    rw [descSum, descSum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [show k - j = k - 1 - j + 1 by have := Finset.mem_range.1 hj; omega, pow_succ]
    ring
  rw [← e1, descSum, descSum, Finset.sum_range_succ', add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.add_sub_cancel, Nat.sub_sub, add_comm 1 j]

/-- Shifting the sequence is multiplication by the root, up to a multiple of `symmPoly f`. -/
theorem X_mul_traceDual {a : ℕ → ℤ}
    (ha : ∑ k ∈ Finset.range ((symmPoly f).natDegree + 1), (symmPoly f).coeff k * a k = 0) :
    Polynomial.X * traceDual f a =
      traceDual f (fun j => a (j + 1)) + Polynomial.C (a 0) * symmPoly f := by
  conv_rhs => arg 2; arg 2; rw [(symmPoly f).as_sum_range_C_mul_X_pow]
  rw [traceDual, traceDual, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have h0 : ∑ k ∈ Finset.range ((symmPoly f).natDegree + 1),
      Polynomial.C ((symmPoly f).coeff k) * Polynomial.C (a k) = 0 := by
    simp only [← Polynomial.C_mul]
    rw [← map_sum, ha, map_zero]
  rw [← add_zero (∑ k ∈ _, Polynomial.X * _), ← h0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  linear_combination Polynomial.C ((symmPoly f).coeff k) * X_mul_descSum a k

/-- The trace of the dual of a sequence is its first term. -/
theorem residueTrace_traceDual (h : f.eval 1 = 1) {a : ℕ → ℤ}
    (ha : ∑ k ∈ Finset.range ((symmPoly f).natDegree + 1), (symmPoly f).coeff k * a k = 0) :
    residueTrace h (intPart f (traceDual f a)) = (a 0 : ℚ) := by
  obtain ⟨hm, -, -⟩ := symmPoly_monic h
  rw [residueTrace_intPart]
  rcases Nat.eq_zero_or_pos (symmPoly f).natDegree with hd | hd
  · rw [hd, Finset.sum_range_one, hm.natDegree_eq_zero.1 hd, Polynomial.coeff_one_zero,
      one_mul] at ha
    rw [hm.natDegree_eq_zero.1 hd, Polynomial.modByMonic_one, Polynomial.coeff_zero, ha]
  have hco : ∀ k ≤ (symmPoly f).natDegree, ∀ n, (symmPoly f).natDegree - 1 ≤ n →
      (descSum a k).coeff n =
        if n = (symmPoly f).natDegree - 1 ∧ k = (symmPoly f).natDegree then a 0 else 0 := by
    intro k hk n hn
    rw [descSum, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hif
    · rw [Finset.sum_eq_single 0 (fun j hj hj0 => if_neg (by
          have := Finset.mem_range.1 hj; omega))
        (fun hn0 => absurd (Finset.mem_range.2 (by omega)) hn0), if_pos (by omega)]
    · exact Finset.sum_eq_zero fun j hj => if_neg (by have := Finset.mem_range.1 hj; omega)
  have hdeg : (traceDual f a).degree < (symmPoly f).degree := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, Polynomial.degree_lt_iff_coeff_zero]
    intro n hn
    rw [traceDual, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    have := Finset.mem_range.1 hk
    rw [Polynomial.coeff_C_mul, hco k (by omega) n (by omega), if_neg (by omega), mul_zero]
  rw [(Polynomial.modByMonic_eq_self_iff hm).2 hdeg, traceDual, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single (symmPoly f).natDegree
      (fun k hk hk' => by
        have := Finset.mem_range.1 hk
        rw [Polynomial.coeff_C_mul, hco k (by omega) _ le_rfl, if_neg (by omega), mul_zero])
      (fun hn0 => absurd (Finset.self_mem_range_succ _) hn0),
    Polynomial.coeff_C_mul, hco _ le_rfl _ le_rfl, if_pos ⟨rfl, rfl⟩, hm.coeff_natDegree,
    one_mul]

end Alexander.Blanchfield
