import Canon.AlgebraicGeometry.EtaleCohomology.LFunction
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown

universe u

open CategoryTheory Polynomial AlgebraicGeometry

noncomputable section

namespace LFunctionSanity

/-- `(1 - a tᵈ)⁻¹ = ∑_{d ∣ n} a^{n/d} tⁿ` in `K⟦t⟧`. -/
theorem inv_one_sub_C_mul_X_pow {K : Type*} [Field K] (a : K) {d : ℕ} (hd : 0 < d) :
    (1 - PowerSeries.C a * PowerSeries.X ^ d : PowerSeries K)⁻¹ =
      PowerSeries.mk fun n => if d ∣ n then a ^ (n / d) else 0 := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by
    simp only [map_sub, PowerSeries.constantCoeff_one, map_mul, PowerSeries.constantCoeff_C,
      map_pow, PowerSeries.constantCoeff_X, ne_eq, hd.ne', not_false_eq_true, zero_pow, mul_zero,
      sub_zero, one_ne_zero])]
  ext n
  rw [mul_sub, mul_one, mul_left_comm, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one]
  simp only [PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n d with h | h
  · rw [if_neg (not_le.2 h)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [dvd_zero, if_true, Nat.zero_div, pow_zero, mul_zero, sub_zero]
    · rw [if_neg (fun h' => absurd (Nat.le_of_dvd hn h') (not_le.2 h)), if_neg hn.ne']
      simp only [mul_zero, sub_zero]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [if_pos h, Nat.add_sub_cancel, if_neg (show m + d ≠ 0 by omega)]
    by_cases hm : d ∣ m
    · rw [if_pos ((Nat.dvd_add_left (dvd_refl d)).2 hm), if_pos hm, Nat.add_div_right _ hd,
        pow_succ]
      ring
    · rw [if_neg (mt (Nat.dvd_add_left (dvd_refl d)).1 hm), if_neg hm]
      ring

/-- The characteristic polynomial of `c` on `K` is `X - c`. -/
theorem charpoly_smul_id {K : Type*} [Field K] (c : K) :
    (c • LinearMap.id : Module.End K K).charpoly = X - C c := by
  rw [← LinearMap.charpoly_toMatrix (b := Module.Basis.singleton (Fin 1) K), Matrix.charpoly,
    Matrix.det_unique, Matrix.charmatrix_apply_eq]
  simp only [LinearMap.toMatrix_apply, Module.Basis.singleton_apply, Module.Basis.singleton_repr,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]

/-- The eigenvalues of `c` on `ℚ`, in `ℚ̄`: just `c`. -/
theorem aroots_charpoly_smul_id (c : ℚ) :
    (c • LinearMap.id : Module.End ℚ ℚ).charpoly.aroots (AlgebraicClosure ℚ) =
      {algebraMap ℚ _ c} := by
  rw [charpoly_smul_id, aroots_X_sub_C]

/-- A rational number is a Weil number of weight `w` for `q` iff `|c| = q^{w/2}`. -/
theorem isWeilNumber_algebraMap_iff (q : ℕ) (w : ℤ) (c : ℚ) :
    IsWeilNumber q w (algebraMap ℚ (AlgebraicClosure ℚ) c) ↔
      ‖algebraMap ℚ ℂ c‖ = (q : ℝ) ^ ((w : ℝ) / 2) := by
  unfold IsWeilNumber
  rw [minpoly.eq_X_sub_C]
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero, forall_eq]
  exact and_iff_right (isAlgebraic_algebraMap c)

/-- A non-zero multiple of an automorphism is an automorphism. -/
theorem isUnit_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {Φ : Module.End K V}
    (hΦ : IsUnit Φ) {c : K} (hc : c ≠ 0) : IsUnit (c • Φ) :=
  hΦ.smul (Units.mk0 c hc)

/-- The swap of the coordinates of `ℚ²`. -/
def swapEnd : Module.End ℚ (Fin 2 → ℚ) :=
  LinearMap.funLeft ℚ ℚ (Equiv.swap 0 1)

/-- The swap of the coordinates is an automorphism. -/
theorem isUnit_swapEnd : IsUnit swapEnd :=
  (Module.End.isUnit_iff _).2 (LinearEquiv.funCongrLeft ℚ ℚ (Equiv.swap 0 1)).bijective

/-- The characteristic polynomial of `c · swap` on `ℚ²` is `(X - c)(X + c)`. -/
theorem charpoly_smul_swapEnd (c : ℚ) :
    (c • swapEnd).charpoly = (X - C c) * (X - C (-c)) := by
  have hM : LinearMap.toMatrix (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 2)) (c • swapEnd) =
      !![0, c; c, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [LinearMap.toMatrix_eq_toMatrix', swapEnd, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        LinearMap.toMatrix'_apply, LinearMap.smul_apply, Pi.smul_apply, LinearMap.funLeft_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right, ne_eq, one_ne_zero, zero_ne_one,
        not_false_eq_true, Pi.single_eq_of_ne, Pi.single_eq_same, smul_eq_mul, mul_zero, mul_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
  rw [← LinearMap.charpoly_toMatrix (b := Pi.basisFun ℚ (Fin 2)), hM, Matrix.charpoly_fin_two,
    Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  simp only [add_zero, zero_mul, zero_sub, map_zero, map_neg, map_mul, sub_zero]
  ring

/-- The eigenvalues of `c · swap` on `ℚ²`, in `ℚ̄`: `c` and `-c`. -/
theorem aroots_charpoly_smul_swapEnd (c : ℚ) :
    (c • swapEnd).charpoly.aroots (AlgebraicClosure ℚ) =
      {algebraMap ℚ _ c, algebraMap ℚ _ (-c)} := by
  rw [charpoly_smul_swapEnd, aroots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    aroots_X_sub_C, aroots_X_sub_C]
  rfl

/-- `Spec k` of a field is a point. -/
instance (k : Type u) [Field k] : Unique (Spec (.of k)) :=
  inferInstanceAs (Unique (PrimeSpectrum k))

/-- The point of `Spec k` is closed. -/
theorem mem_closedPoints_spec {k : Type u} [Field k] (x : Spec (.of k)) :
    x ∈ closedPoints (Spec (.of k)) := by
  change IsClosed ({x} : Set (Spec (.of k)))
  rw [show ({x} : Set (Spec (.of k))) = Set.univ from
    Set.eq_univ_of_forall fun y => Subsingleton.elim y x]
  exact isClosed_univ

/-- The closed point of `Spec k`. -/
def specClosedPoint (k : Type u) [Field k] : closedPoints (Spec (.of k)) :=
  ⟨default, mem_closedPoints_spec _⟩

/-- `κ(x) ≃ F` when `x = ker (φ : R ↠ F)`, `F` a field. -/
def residueFieldEquivOfKer {R F : Type u} [CommRing R] [Field F] (x : Spec (.of R))
    (φ : R →+* F) (hφ : Function.Surjective φ) (hx : x.asIdeal = RingHom.ker φ) :
    (Spec (.of R)).residueField x ≃+* F :=
  haveI : x.asIdeal.IsMaximal := hx ▸ RingHom.ker_isMaximal_of_surjective φ hφ
  (Scheme.Spec.residueFieldIso (.of R) x).commRingCatIsoToRingEquiv.trans <|
    (RingEquiv.ofBijective _
      (Ideal.bijective_algebraMap_quotient_residueField x.asIdeal)).symm.trans
      ((Ideal.quotEquivOfEq hx).trans (RingHom.quotientKerEquivOfSurjective hφ))

/-- `#κ(x) = #κ(f x)^{[κ(x) : κ(f x)]}` for finite residue fields. -/
theorem natCard_residueField {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    [Finite (X.residueField x)] :
    Nat.card (X.residueField x) = Nat.card (Y.residueField (f x)) ^ f.residueDegree x := by
  let _ := (f.residueFieldMap x).hom.toAlgebra
  have : Module.Finite (Y.residueField (f x)) (X.residueField x) := Module.Finite.of_finite
  exact Module.natCard_eq_pow_finrank

/-- Over `Spec k`, `#κ(x) = #k^{deg x}` when `x = ker (φ : R ↠ F)`. -/
theorem natCard_eq_pow_residueDegree {k R F : Type u} [Field k] [Finite k] [CommRing R]
    [Field F] [Finite F] (f₀ : Spec (.of R) ⟶ Spec (.of k)) (x : Spec (.of R)) (φ : R →+* F)
    (hφ : Function.Surjective φ) (hx : x.asIdeal = RingHom.ker φ) :
    Nat.card F = Nat.card k ^ f₀.residueDegree x := by
  have e := residueFieldEquivOfKer x φ hφ hx
  have : Finite ((Spec (.of R)).residueField x) := Finite.of_equiv _ e.toEquiv.symm
  have ek := residueFieldEquivOfKer (f₀ x) (RingHom.id k) Function.surjective_id (by
    have := PrimeSpectrum.isPrime (R := k) (f₀ x)
    rw [Ideal.eq_bot_of_prime (f₀ x).asIdeal]
    exact ((RingHom.injective_iff_ker_eq_bot _).1 Function.injective_id).symm)
  rw [← Nat.card_congr e.toEquiv, natCard_residueField f₀ x, Nat.card_congr ek.toEquiv]

/-- `𝔽₄`. -/
abbrev F4 : Type := GaloisField 2 2

/-- `𝔽₂ × 𝔽₄`. -/
abbrev R4 : Type := ZMod 2 × F4

instance : Finite (Spec (.of R4)) := inferInstanceAs (Finite (PrimeSpectrum R4))

/-- `Spec (𝔽₂ × 𝔽₄) = Spec 𝔽₂ ⊔ Spec 𝔽₄` over `𝔽₂`. -/
def twoPoints : Spec (.of R4) ⟶ Spec (.of (ZMod 2)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) R4))

/-- `c` is an eigenvalue of `c · swap`. -/
theorem mem_aroots_charpoly_smul_swapEnd (c : ℚ) :
    algebraMap ℚ (AlgebraicClosure ℚ) c ∈ (c • swapEnd).charpoly.aroots (AlgebraicClosure ℚ) := by
  rw [aroots_charpoly_smul_swapEnd]
  simp only [eq_ratCast, Rat.cast_neg, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton, true_or]

/-- The points of `Spec (𝔽₂ × 𝔽₄)`: `𝔽₄ × 0`... i.e. the kernels of the two projections. -/
theorem asIdeal_twoPoints (x : Spec (.of R4)) :
    x.asIdeal = RingHom.ker (RingHom.fst (ZMod 2) F4) ∨
      x.asIdeal = RingHom.ker (RingHom.snd (ZMod 2) F4) := by
  have hx : x = (PrimeSpectrum.primeSpectrumProd _ _).symm
      (PrimeSpectrum.primeSpectrumProd (ZMod 2) F4 x) := (Equiv.symm_apply_apply _ _).symm
  rcases h : PrimeSpectrum.primeSpectrumProd (ZMod 2) F4 x with a | b <;> rw [h] at hx
  · left
    rw [hx, PrimeSpectrum.primeSpectrumProd_symm_inl_asIdeal, Ideal.eq_bot_of_prime a.asIdeal]
    ext ⟨p, q⟩
    simp only [Ideal.mem_prod, Ideal.mem_bot, Submodule.mem_top, and_true, RingHom.mem_ker,
      RingHom.coe_fst]
  · right
    rw [hx, PrimeSpectrum.primeSpectrumProd_symm_inr_asIdeal, Ideal.eq_bot_of_prime b.asIdeal]
    ext ⟨p, q⟩
    simp only [Ideal.mem_prod, Ideal.mem_bot, Submodule.mem_top, true_and, RingHom.mem_ker,
      RingHom.coe_snd]

/-- The point `0 × 𝔽₄` has degree `1`. -/
theorem residueDegree_twoPoints_of_fst (x : Spec (.of R4))
    (hx : x.asIdeal = RingHom.ker (RingHom.fst (ZMod 2) F4)) : twoPoints.residueDegree x = 1 := by
  have := natCard_eq_pow_residueDegree twoPoints x _ Prod.fst_surjective hx
  rw [Nat.card_zmod] at this
  exact Nat.pow_right_injective le_rfl (show 2 ^ _ = 2 ^ 1 by rw [pow_one]; exact this.symm)

/-- The point `𝔽₂ × 0` has degree `2`. -/
theorem residueDegree_twoPoints_of_snd (x : Spec (.of R4))
    (hx : x.asIdeal = RingHom.ker (RingHom.snd (ZMod 2) F4)) : twoPoints.residueDegree x = 2 := by
  have := natCard_eq_pow_residueDegree twoPoints x _ Prod.snd_surjective hx
  rw [Nat.card_zmod, GaloisField.card 2 2 two_ne_zero] at this
  exact Nat.pow_right_injective le_rfl this.symm

/-- Every point of `Spec (𝔽₂ × 𝔽₄)` is closed. -/
theorem mem_closedPoints_twoPoints (x : Spec (.of R4)) : x ∈ closedPoints (Spec (.of R4)) := by
  refine (PrimeSpectrum.isClosed_singleton_iff_isMaximal (R := R4) x).2 ?_
  rcases asIdeal_twoPoints x with h | h <;> rw [h]
  · exact RingHom.ker_isMaximal_of_surjective _ Prod.fst_surjective
  · exact RingHom.ker_isMaximal_of_surjective _ Prod.snd_surjective

/-- Every closed point of `Spec (𝔽₂ × 𝔽₄)` has degree `1` or `2`, and both occur. -/
theorem residueDegree_twoPoints :
    (∀ x : Spec (.of R4), twoPoints.residueDegree x = 1 ∨ twoPoints.residueDegree x = 2) ∧
      ∃ x y : closedPoints (Spec (.of R4)),
        twoPoints.residueDegree x = 1 ∧ twoPoints.residueDegree y = 2 := by
  refine ⟨fun x => (asIdeal_twoPoints x).imp (residueDegree_twoPoints_of_fst x)
    (residueDegree_twoPoints_of_snd x), ?_⟩
  let a : Spec (.of R4) := (PrimeSpectrum.primeSpectrumProd (ZMod 2) F4).symm (.inl default)
  let b : Spec (.of R4) := (PrimeSpectrum.primeSpectrumProd (ZMod 2) F4).symm (.inr default)
  refine ⟨⟨a, mem_closedPoints_twoPoints a⟩, ⟨b, mem_closedPoints_twoPoints b⟩,
    residueDegree_twoPoints_of_fst a ?_, residueDegree_twoPoints_of_snd b ?_⟩
  · change ((PrimeSpectrum.primeSpectrumProd (ZMod 2) F4).symm (.inl default)).asIdeal = _
    rw [PrimeSpectrum.primeSpectrumProd_symm_inl_asIdeal,
      Ideal.eq_bot_of_prime (default : PrimeSpectrum (ZMod 2)).asIdeal]
    ext ⟨p, q⟩
    simp only [Ideal.mem_prod, Ideal.mem_bot, Submodule.mem_top, and_true, RingHom.mem_ker,
      RingHom.coe_fst]
  · change ((PrimeSpectrum.primeSpectrumProd (ZMod 2) F4).symm (.inr default)).asIdeal = _
    rw [PrimeSpectrum.primeSpectrumProd_symm_inr_asIdeal,
      Ideal.eq_bot_of_prime (default : PrimeSpectrum F4).asIdeal]
    ext ⟨p, q⟩
    simp only [Ideal.mem_prod, Ideal.mem_bot, Submodule.mem_top, true_and, RingHom.mem_ker,
      RingHom.coe_snd]

/-- `Spec 𝔽₄ ⟶ Spec 𝔽₂`. -/
def f4Map : Spec (.of F4) ⟶ Spec (.of (ZMod 2)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) F4))

/-- The point of `Spec 𝔽₄` has degree `[𝔽₄ : 𝔽₂] = 2` over `𝔽₂`. -/
theorem residueDegree_f4Map (x : Spec (.of F4)) : f4Map.residueDegree x = 2 := by
  have := PrimeSpectrum.isPrime (R := F4) x
  have h := natCard_eq_pow_residueDegree f4Map x (RingHom.id F4) Function.surjective_id (by
    rw [Ideal.eq_bot_of_prime x.asIdeal]
    exact ((RingHom.injective_iff_ker_eq_bot _).1 Function.injective_id).symm)
  rw [Nat.card_zmod, GaloisField.card 2 2 two_ne_zero] at h
  exact Nat.pow_right_injective le_rfl h.symm

/-- The closed point `0 × 𝔽₄ = ker (𝔽₂ × 𝔽₄ → 𝔽₂)` of `Spec (𝔽₂ × 𝔽₄)`. -/
def twoPointsFst : closedPoints (Spec (.of R4)) :=
  ⟨(PrimeSpectrum.primeSpectrumProd (ZMod 2) F4).symm (.inl default),
    mem_closedPoints_twoPoints _⟩

/-- The closed point `𝔽₂ × 0 = ker (𝔽₂ × 𝔽₄ → 𝔽₄)` of `Spec (𝔽₂ × 𝔽₄)`. -/
def twoPointsSnd : closedPoints (Spec (.of R4)) :=
  ⟨(PrimeSpectrum.primeSpectrumProd (ZMod 2) F4).symm (.inr default),
    mem_closedPoints_twoPoints _⟩

/-- `twoPointsFst` is the kernel of the first projection. -/
theorem asIdeal_twoPointsFst :
    twoPointsFst.1.asIdeal = RingHom.ker (RingHom.fst (ZMod 2) F4) := by
  change ((PrimeSpectrum.primeSpectrumProd (ZMod 2) F4).symm (.inl default)).asIdeal = _
  rw [PrimeSpectrum.primeSpectrumProd_symm_inl_asIdeal,
    Ideal.eq_bot_of_prime (default : PrimeSpectrum (ZMod 2)).asIdeal]
  ext ⟨p, q⟩
  simp only [Ideal.mem_prod, Ideal.mem_bot, Submodule.mem_top, and_true, RingHom.mem_ker,
    RingHom.coe_fst]

/-- `twoPointsSnd` is the kernel of the second projection. -/
theorem asIdeal_twoPointsSnd :
    twoPointsSnd.1.asIdeal = RingHom.ker (RingHom.snd (ZMod 2) F4) := by
  change ((PrimeSpectrum.primeSpectrumProd (ZMod 2) F4).symm (.inr default)).asIdeal = _
  rw [PrimeSpectrum.primeSpectrumProd_symm_inr_asIdeal,
    Ideal.eq_bot_of_prime (default : PrimeSpectrum F4).asIdeal]
  ext ⟨p, q⟩
  simp only [Ideal.mem_prod, Ideal.mem_bot, Submodule.mem_top, true_and, RingHom.mem_ker,
    RingHom.coe_snd]

/-- The two closed points of `Spec (𝔽₂ × 𝔽₄)` are distinct. -/
theorem twoPointsFst_ne_twoPointsSnd : twoPointsFst ≠ twoPointsSnd := by
  intro h
  have h' := congrArg (fun x : closedPoints (Spec (.of R4)) => x.1.asIdeal) h
  simp only [asIdeal_twoPointsFst, asIdeal_twoPointsSnd] at h'
  have h1 : ((1 : ZMod 2), (0 : F4)) ∈ RingHom.ker (RingHom.snd (ZMod 2) F4) := by
    rw [RingHom.mem_ker, RingHom.coe_snd]
  rw [← h', RingHom.mem_ker, RingHom.coe_fst] at h1
  exact one_ne_zero h1

/-- `Spec (𝔽₂ × 𝔽₄)` has exactly the two closed points `twoPointsFst`, `twoPointsSnd`. -/
theorem eq_twoPointsFst_or_eq_twoPointsSnd (x : closedPoints (Spec (.of R4))) :
    x = twoPointsFst ∨ x = twoPointsSnd := by
  rcases asIdeal_twoPoints x.1 with h | h
  · exact Or.inl (Subtype.ext (PrimeSpectrum.ext (h.trans asIdeal_twoPointsFst.symm)))
  · exact Or.inr (Subtype.ext (PrimeSpectrum.ext (h.trans asIdeal_twoPointsSnd.symm)))

/-- The geometric Frobenius undoes `x ↦ x^q`. -/
theorem geometricFrobenius_apply_pow_card (K L : Type*) [Field K] [Fintype K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] (x : L) :
    FiniteField.geometricFrobenius K L (x ^ Fintype.card K) = x :=
  AlgEquiv.symm_apply_apply (FiniteField.frobeniusAlgEquivOfAlgebraic K L) x

/-- On `𝔽₂₇ / 𝔽₃`: `F(x³) = x`. Fails for the arithmetic `φ`, which sends `x³` to `x⁹`.
Catalogue: nt-def-geometric-frobenius. -/
theorem geometricFrobenius_galoisField_three (x : GaloisField 3 3) :
    FiniteField.geometricFrobenius (ZMod 3) (GaloisField 3 3) (x ^ 3) = x := by
  have h : FiniteField.geometricFrobenius (ZMod 3) (GaloisField 3 3)
      (x ^ Fintype.card (ZMod 3)) = x :=
    AlgEquiv.symm_apply_apply (FiniteField.frobeniusAlgEquivOfAlgebraic _ _) x
  rwa [ZMod.card] at h

/-- On `𝔽₂₇ / 𝔽₃` (Frobenius of order 3) the geometric Frobenius is not the arithmetic one. -/
theorem geometricFrobenius_ne_arithmetic :
    FiniteField.geometricFrobenius (ZMod 3) (GaloisField 3 3) ≠
      FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) (GaloisField 3 3) := by
  intro h
  have h' : (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) (GaloisField 3 3))⁻¹ =
      FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) (GaloisField 3 3) := h
  have h2 : FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) (GaloisField 3 3) ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 1 [← h']
    exact inv_mul_cancel _
  have h3 := orderOf_dvd_of_pow_eq_one h2
  rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, GaloisField.finrank 3 (by norm_num)] at h3
  norm_num at h3

/-- `det(1 - Φ t^d)` is the `t ↦ t^d` expansion of Mathlib's `det(1 - t M)` in any basis. -/
theorem localFactor_eq_expand_charpolyRev {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V)
    (Φ : Module.End K V) (d : ℕ) :
    Φ.localFactor d = Polynomial.expand K d (LinearMap.toMatrix b b Φ).charpolyRev := by
  rw [Module.End.localFactor, ← Matrix.reverse_charpoly, LinearMap.charpoly_toMatrix]

/-- On a line where `F_{x₀}` is `c`: `1 - c t^d`. -/
theorem localFactor_smul_id {K : Type*} [Field K] (c : K) (d : ℕ) :
    (c • LinearMap.id : Module.End K K).localFactor d = 1 - C c * X ^ d := by
  rw [localFactor_eq_expand_charpolyRev (Module.Basis.singleton (Fin 1) K), Matrix.charpolyRev,
    Matrix.det_unique]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
    LinearMap.toMatrix_apply, Module.Basis.singleton_apply, Module.Basis.singleton_repr,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one, map_sub, map_one, map_mul,
    expand_X, expand_C]
  ring

/-- On `ℚ²` with `F_{x₀} = c · swap` (eigenvalues `±c`): `det(1 - F_{x₀} t^d) = 1 - c²t^{2d}`. -/
theorem localFactor_smul_swapEnd (c : ℚ) (d : ℕ) :
    (c • swapEnd).localFactor d = 1 - C (c ^ 2) * X ^ (2 * d) := by
  rw [Module.End.localFactor, charpoly_smul_swapEnd,
    show (X - C c) * (X - C (-c)) = X ^ 2 - C (c ^ 2) by rw [map_neg, C_pow]; ring,
    reverse, natDegree_X_pow_sub_C, reflect_sub, reflect_monomial, reflect_C,
    revAt_le le_rfl, Nat.sub_self, pow_zero, map_sub, map_one, map_mul, expand_C,
    map_pow (expand ℚ d) X 2, expand_X, ← pow_mul, mul_comm d 2]

/-- `F_{x₀} = 2` on a line at a point of degree `3` gives `1 - 2t³` (not `t³ - 2`, the
unreversed `det(t - Φ)`, and not `1 - 2t`, the factor taken at `t`).
Catalogue: nt-not-local-factor-notation-det-1-f-x-0-t-deg-x-0-f-x-0-at-a-close. -/
theorem localFactor_two_smul_id :
    ((2 : ℚ) • LinearMap.id : Module.End ℚ ℚ).localFactor 3 = 1 - C 2 * X ^ 3 :=
  localFactor_smul_id 2 3

/-- On any line where `F_{x₀} = 1`: `1 - t^d`. -/
theorem localFactor_one_of_finrank_eq_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (h : Module.finrank K V = 1) (d : ℕ) :
    (1 : Module.End K V).localFactor d = 1 - X ^ d := by
  rw [localFactor_eq_expand_charpolyRev (Module.finBasisOfFinrankEq K V h), LinearMap.toMatrix_one,
    Matrix.charpolyRev, Matrix.det_unique]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, mul_one, map_sub, map_one, expand_X]

/-- On the zero space the local factor is `1`. -/
theorem localFactor_zero_space {K : Type*} [Field K] (Φ : Module.End K (Fin 0 → K)) (d : ℕ) :
    Φ.localFactor d = 1 := by
  rw [localFactor_eq_expand_charpolyRev (Pi.basisFun K (Fin 0)), Matrix.charpolyRev,
    Matrix.det_isEmpty, map_one]

/-- For `d > 0`, `det(1 - Φ t^d)` has constant term `1` (for `d = 0` it is the constant
`det(1 - Φ)`). -/
theorem coeff_zero_localFactor {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Φ : Module.End K V) {d : ℕ} (hd : 0 < d) :
    (Φ.localFactor d).coeff 0 = 1 := by
  rw [Module.End.localFactor, coeff_expand hd, if_pos (dvd_zero d), Nat.zero_div,
    coeff_zero_reverse]
  exact (LinearMap.charpoly_monic Φ).leadingCoeff

/-- `X₀ = Spec k` over itself with a line on which `F_{x₀}` is `c ≠ 0`. -/
def specPoint (K : Type*) [Field K] (k : Type u) [Field k] [Fintype k] (c : K) [NeZero c] :
    ClosedPointFrobenius K (𝟙 (Spec (.of k))) where
  deg_pos x := by rw [Scheme.Hom.residueDegree_id]; exact one_pos
  finite_deg_le _ := Set.toFinite _
  Stalk _ := K
  frob _ := c • LinearMap.id
  isUnit_frob _ := isUnit_smul isUnit_one (NeZero.ne c)
  exists_finrank_le := ⟨1, fun _ => (Module.finrank_self K).le⟩

/-- `Spec 𝔽₂` with the constant sheaf `ℚ`. -/
def specConstant : ClosedPointFrobenius ℚ (𝟙 (Spec (.of (ZMod 2)))) := specPoint ℚ (ZMod 2) 1

/-- `Z` has constant term `1`: no closed point has degree `0`. -/
theorem coeff_zero_lFunction {K : Type*} [Field K] {k : Type u} [Field k] [Fintype k]
    {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (.of k)} (D : ClosedPointFrobenius K f₀) :
    PowerSeries.coeff 0 D.lFunction = 1 := by
  have h : (D.finite_deg_le 0).toFinset = ∅ := Finset.eq_empty_of_forall_notMem fun y hy =>
    (D.deg_pos y).ne' (Nat.le_zero.1
      (show f₀.residueDegree y ≤ 0 from (D.finite_deg_le 0).mem_toFinset.1 hy))
  rw [ClosedPointFrobenius.lFunction, PowerSeries.coeff_mk, h, Finset.prod_empty,
    PowerSeries.coeff_one, if_pos rfl]

/-- Over `Spec k`, `Z = det(1 - F_{x₀} t)⁻¹` at the one closed point `x₀`. -/
theorem lFunction_spec {K : Type*} [Field K] {k : Type u} [Field k] [Fintype k]
    (D : ClosedPointFrobenius K (𝟙 (Spec (.of k)))) (x : closedPoints (Spec (.of k))) :
    D.lFunction = ((D.frob x).localFactor 1 : PowerSeries K)⁻¹ := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [coeff_zero_lFunction, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_inv, Polynomial.constantCoeff_coe, coeff_zero_localFactor _ one_pos,
      inv_one]
  · rw [ClosedPointFrobenius.lFunction, PowerSeries.coeff_mk,
      Finset.prod_eq_single_of_mem x ((Set.Finite.mem_toFinset _).2 (by
        change Scheme.Hom.residueDegree (𝟙 (Spec (.of k))) x.1 ≤ n
        rw [Scheme.Hom.residueDegree_id]
        exact hn)) (fun b _ hb => (hb (Subsingleton.elim _ _)).elim),
      Scheme.Hom.residueDegree_id]

/-- `Z = (1 - c t)⁻¹ = ∑ cⁿ tⁿ` for `Spec k` with `F_{x₀} = c` on a line. -/
theorem lFunction_specPoint {K : Type*} [Field K] (k : Type u) [Field k] [Fintype k] (c : K)
    [NeZero c] :
    (specPoint K k c).lFunction = PowerSeries.mk fun n => c ^ n := by
  rw [lFunction_spec _ (specClosedPoint k)]
  change (((c • LinearMap.id : Module.End K K).localFactor 1 : K[X]) : PowerSeries K)⁻¹ = _
  rw [localFactor_smul_id, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, inv_one_sub_C_mul_X_pow c one_pos]
  ext n
  simp only [PowerSeries.coeff_mk, one_dvd, if_true, Nat.div_one]

/-- For `Spec 𝔽₂` and the constant sheaf, `Z = (1 - t)⁻¹ = Z(Spec 𝔽₂, t)`. -/
theorem lFunction_specConstant : specConstant.lFunction = PowerSeries.mk 1 := by
  rw [specConstant, lFunction_specPoint]
  ext n
  simp only [PowerSeries.coeff_mk, one_pow, Pi.one_apply]

/-- In logarithmic form for `X₀ = Spec k` and any `F₀` of rank one with
`F_{x₀} = 1` (`F₀ = ℚ_ℓ`): `t Z'/Z = ∑ Nₙ tⁿ`, `Nₙ = ∑_{deg x₀ ∣ n} deg x₀ = #X₀(𝔽_{qⁿ}) = 1`
(`n ≥ 1`), i.e. `Z(X₀, ℚ_ℓ, t) = exp(∑ Nₙ tⁿ / n) = Z(X₀, t)`. -/
theorem test_lFunction_constant_spec {K : Type*} [Field K] {k : Type u} [Field k] [Fintype k]
    (D : ClosedPointFrobenius K (𝟙 (Spec (.of k))))
    (h1 : ∀ x, Module.finrank K (D.Stalk x) = 1) (hF : ∀ x, D.frob x = 1) :
    PowerSeries.X * PowerSeries.derivative K D.lFunction =
      D.lFunction * PowerSeries.mk fun n =>
        ∑ x ∈ (D.finite_deg_le n).toFinset with
            Scheme.Hom.residueDegree (𝟙 (Spec (.of k))) x.1 ∣ n,
          (Scheme.Hom.residueDegree (𝟙 (Spec (.of k))) x.1 : K) := by
  let pt := specClosedPoint k
  set f : PowerSeries K := PowerSeries.mk 1
  have hf : f * (1 - PowerSeries.X) = 1 := PowerSeries.mk_one_mul_one_sub_eq_one K
  have hZ : D.lFunction = f := by
    rw [lFunction_spec D pt, hF, localFactor_one_of_finrank_eq_one (h1 pt), pow_one,
      Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
    exact ((PowerSeries.eq_inv_iff_mul_eq_one (by simp)).2 hf).symm
  have hN : (PowerSeries.mk fun n =>
      ∑ x ∈ (D.finite_deg_le n).toFinset with
          Scheme.Hom.residueDegree (𝟙 (Spec (.of k))) x.1 ∣ n,
        (Scheme.Hom.residueDegree (𝟙 (Spec (.of k))) x.1 : K)) = PowerSeries.X * f := by
    ext n
    rw [PowerSeries.coeff_mk]
    rcases n with _ | n
    · rw [PowerSeries.coeff_zero_X_mul, Finset.sum_eq_zero]
      intro y hy
      have := (Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 hy).1
      change Scheme.Hom.residueDegree (𝟙 (Spec (.of k))) y.1 ≤ 0 at this
      rw [Scheme.Hom.residueDegree_id] at this
      exact absurd this (by norm_num)
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, Pi.one_apply,
        Finset.sum_eq_single_of_mem pt]
      · rw [Scheme.Hom.residueDegree_id, Nat.cast_one]
      · exact Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 (by
          simp only [Scheme.Hom.residueDegree_id, le_add_iff_nonneg_left, zero_le, Set.ofPred_true,
            Set.mem_univ]), by
          simp only [Scheme.Hom.residueDegree_id, isUnit_iff_eq_one, IsUnit.dvd]⟩
      · exact fun b _ hb => (hb (Subsingleton.elim _ _)).elim
  have hd : (1 - PowerSeries.X) * PowerSeries.derivative K f = f := by
    have := congrArg (PowerSeries.derivative K) hf
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, map_sub, Derivation.map_one_eq_zero,
      PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul] at this
    linear_combination this
  rw [hZ, hN]
  linear_combination (-(PowerSeries.X * PowerSeries.derivative K f)) * hf +
    (PowerSeries.X * f) * hd

/-- `X₀ = Spec (𝔽₂ × 𝔽₄)` over `𝔽₂` (closed points of degrees `1` and `2`) with the sheaf of rank
two on which `F_{x₀}` is `q_{x₀}⁻¹ · swap` (a Tate twist `(1)` of a sheaf whose Frobenius swaps a
basis). -/
def twoPointModel : ClosedPointFrobenius ℚ twoPoints where
  deg_pos x := by
    rcases residueDegree_twoPoints.1 x.1 with h | h <;> rw [h] <;> norm_num
  finite_deg_le _ := Set.toFinite _
  Stalk _ := Fin 2 → ℚ
  frob x := (1 / 2 ^ twoPoints.residueDegree x : ℚ) • swapEnd
  isUnit_frob x := isUnit_smul isUnit_swapEnd (by positivity)
  exists_finrank_le := ⟨2, fun _ => (Module.finrank_fin_fun ℚ).le⟩

/-- The model's `F_{x₀}` is not a scalar at any closed point. -/
theorem twoPointModel_frob_ne_smul_one (x : closedPoints (Spec (.of R4))) (c : ℚ) :
    twoPointModel.frob x ≠ c • 1 := by
  intro h
  have := congrArg (fun Φ : Module.End ℚ (Fin 2 → ℚ) => Φ (Pi.single 0 1) 1) h
  change (1 / 2 ^ twoPoints.residueDegree x : ℚ) * Pi.single (M := fun _ => ℚ) 0 1
    (Equiv.swap 0 1 1) = c * Pi.single (M := fun _ => ℚ) 0 1 1 at this
  rw [Equiv.swap_apply_right, Pi.single_eq_same, Pi.single_eq_of_ne one_ne_zero, mul_one,
    mul_zero, one_div, inv_eq_zero] at this
  exact pow_ne_zero _ two_ne_zero this

/-- `ℚ(-1)` on `X₀ = Spec 𝔽₄` over `𝔽₂`: one closed point, of degree `2`, `F_{x₀} = q_{x₀} = 4` on a
line. -/
def f4Point : ClosedPointFrobenius ℚ f4Map where
  deg_pos x := by simp only [residueDegree_f4Map, Order.lt_two_iff, zero_le]
  finite_deg_le _ := Set.toFinite _
  Stalk _ := ℚ
  frob _ := (4 : ℚ) • LinearMap.id
  isUnit_frob _ := isUnit_smul isUnit_one four_ne_zero
  exists_finrank_le := ⟨1, fun _ => (Module.finrank_self ℚ).le⟩

/-- At a closed point of degree `2`, `Z = (1 - 4t²)⁻¹`: its `t²`-coefficient is `4`. Fails if the
local factor is taken at `t` instead of `t^{deg x₀}` (then `16`), or if `Z` multiplies the local
factors instead of their inverses (then `0`).
Catalogue: nt-def-grothendieck-l-function-l-function-of-a-sheaf-over-a-finite. -/
theorem lFunction_f4Point_coeff_two : PowerSeries.coeff 2 f4Point.lFunction = 4 := by
  rw [ClosedPointFrobenius.lFunction, PowerSeries.coeff_mk,
    Finset.prod_eq_single_of_mem (specClosedPoint F4) ((Set.Finite.mem_toFinset _).2 (by
      simp only [residueDegree_f4Map, Std.le_refl, Set.ofPred_true, Set.mem_univ]))
      (fun b _ hb => (hb (Subsingleton.elim _ _)).elim)]
  change PowerSeries.coeff 2 ((((4 : ℚ) • LinearMap.id : Module.End ℚ ℚ).localFactor
    (f4Map.residueDegree (specClosedPoint F4).1) : PowerSeries ℚ)⁻¹) = 4
  rw [residueDegree_f4Map, localFactor_smul_id, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
    inv_one_sub_C_mul_X_pow _ two_pos, PowerSeries.coeff_mk]
  norm_num

/-- `X₀ = ∅`: no closed points, `Z = 1` (the empty Euler product).
Catalogue: nt-def-grothendieck-l-function-l-function-of-a-sheaf-over-a-finite. -/
theorem lFunction_of_isEmpty {K : Type*} [Field K] {k : Type u} [Field k] [Fintype k]
    {X₀ : Scheme.{u}} [IsEmpty X₀] {f₀ : X₀ ⟶ Spec (.of k)} (D : ClosedPointFrobenius K f₀) :
    D.lFunction = 1 := by
  ext n
  rw [ClosedPointFrobenius.lFunction, PowerSeries.coeff_mk,
    show (D.finite_deg_le n).toFinset = ∅ from
      Finset.eq_empty_of_forall_notMem fun y _ => isEmptyElim y.1, Finset.prod_empty]

/-- The Euler product over the two closed points of `twoPointModel` (degrees `1` and `2`, with
`F_{x₀} = ±1/2` and `±1/4`): `Z = (1 - t²/4)⁻¹ (1 - t⁴/16)⁻¹`, whose `t⁴`-coefficient
`1/16 + 1/16 = 1/8` needs both factors. Fails if only one factor is kept (`1/16`), if the local
factors are multiplied instead of inverted (`-1/16`), or if each is taken at `t` (`21/256`).
Catalogue: nt-def-grothendieck-l-function-l-function-of-a-sheaf-over-a-finite. -/
theorem lFunction_twoPointModel_coeff_four :
    PowerSeries.coeff 4 twoPointModel.lFunction = 1 / 8 := by
  classical
  have hfst := residueDegree_twoPoints_of_fst _ asIdeal_twoPointsFst
  have hsnd := residueDegree_twoPoints_of_snd _ asIdeal_twoPointsSnd
  have hS : (twoPointModel.finite_deg_le 4).toFinset = {twoPointsFst, twoPointsSnd} := by
    ext x
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun _ => eq_twoPointsFst_or_eq_twoPointsSnd x, ?_⟩
    rintro (rfl | rfl)
    · rw [hfst]; norm_num
    · rw [hsnd]; norm_num
  rw [ClosedPointFrobenius.lFunction, PowerSeries.coeff_mk, hS,
    Finset.prod_pair twoPointsFst_ne_twoPointsSnd]
  change PowerSeries.coeff 4
    ((((1 / 2 ^ twoPoints.residueDegree twoPointsFst.1 : ℚ) • swapEnd).localFactor
        (twoPoints.residueDegree twoPointsFst.1) : PowerSeries ℚ)⁻¹ *
      (((1 / 2 ^ twoPoints.residueDegree twoPointsSnd.1 : ℚ) • swapEnd).localFactor
        (twoPoints.residueDegree twoPointsSnd.1) : PowerSeries ℚ)⁻¹) = 1 / 8
  rw [hfst, hsnd, localFactor_smul_swapEnd, localFactor_smul_swapEnd]
  simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X]
  rw [inv_one_sub_C_mul_X_pow _ (by norm_num : 0 < 2 * 1),
    inv_one_sub_C_mul_X_pow _ (by norm_num : 0 < 2 * 2), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, PowerSeries.coeff_mk]
  norm_num

/-- The constant sheaf on `Spec 𝔽₂` is pure of weight `0`. -/
theorem isPure_constant : (specPoint ℚ (ZMod 2) 1).IsPure 0 := by
  intro x α hα
  change α ∈ ((1 : ℚ) • LinearMap.id : Module.End ℚ ℚ).charpoly.aroots (AlgebraicClosure ℚ) at hα
  rw [aroots_charpoly_smul_id, Multiset.mem_singleton] at hα
  subst hα
  rw [Scheme.Hom.residueDegree_id, isWeilNumber_algebraMap_iff]
  simp only [map_one, norm_one, Int.cast_zero, zero_div, Real.rpow_zero]

instance : NeZero (1 / 2 : ℚ) := ⟨by norm_num⟩

/-- `ℚ(1)` on `Spec 𝔽₂` (`F_{x₀} = q⁻¹ = 1/2`) is pure of weight `-2`. -/
theorem isPure_tateTwist : (specPoint ℚ (ZMod 2) (1 / 2)).IsPure (-2) := by
  intro x α hα
  change α ∈ ((1 / 2 : ℚ) • LinearMap.id : Module.End ℚ ℚ).charpoly.aroots
    (AlgebraicClosure ℚ) at hα
  rw [aroots_charpoly_smul_id, Multiset.mem_singleton] at hα
  subst hα
  rw [Scheme.Hom.residueDegree_id, isWeilNumber_algebraMap_iff, ZMod.card,
    show ((-2 : ℤ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  change ‖((1 / 2 : ℚ) : ℂ)‖ = _
  rw [Complex.norm_ratCast]
  norm_num

/-- `ℚ(-1)` on `Spec 𝔽₄` over `𝔽₂` (`F_{x₀} = 4`) is pure of weight `2`: `|4| = q_{x₀}^{2/2}` with
`q_{x₀} = 2^{deg x₀} = 4`. Fails if `q` replaces `q_{x₀}` (then `|4| = 2` is required).
Catalogue: nt-def-pure-sheaf-of-weight-adic-purity. -/
theorem isPure_f4Point : f4Point.IsPure 2 := by
  intro x α hα
  change α ∈ ((4 : ℚ) • LinearMap.id : Module.End ℚ ℚ).charpoly.aroots (AlgebraicClosure ℚ) at hα
  rw [aroots_charpoly_smul_id, Multiset.mem_singleton] at hα
  subst hα
  rw [residueDegree_f4Map, isWeilNumber_algebraMap_iff, ZMod.card,
    show ((2 : ℤ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  change ‖((4 : ℚ) : ℂ)‖ = _
  rw [Complex.norm_ratCast]
  norm_num

/-- The constant sheaf on `Spec 𝔽₂` is not pure of weight `-2`. -/
theorem not_isPure_constant : ¬ (specPoint ℚ (ZMod 2) 1).IsPure (-2) := by
  intro h
  have h1 := h (specClosedPoint (ZMod 2)) (algebraMap ℚ (AlgebraicClosure ℚ) 1) (by
    change _ ∈ ((1 : ℚ) • LinearMap.id : Module.End ℚ ℚ).charpoly.aroots (AlgebraicClosure ℚ)
    rw [aroots_charpoly_smul_id, Multiset.mem_singleton])
  rw [Scheme.Hom.residueDegree_id, isWeilNumber_algebraMap_iff, ZMod.card,
    show ((-2 : ℤ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one] at h1
  norm_num at h1

/-- The model is pure of weight `-2`: `F_{x₀}` has eigenvalues `±q_{x₀}⁻¹`, at the point of
degree `2` as at the point of degree `1`. -/
theorem isPure_twoPointModel : twoPointModel.IsPure (-2) := by
  intro x α hα
  change α ∈ ((1 / 2 ^ twoPoints.residueDegree x : ℚ) • swapEnd).charpoly.aroots
    (AlgebraicClosure ℚ) at hα
  rw [aroots_charpoly_smul_swapEnd, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hα
  rw [ZMod.card]
  rcases hα with rfl | rfl <;>
    rw [isWeilNumber_algebraMap_iff, show ((-2 : ℤ) : ℝ) / 2 = -1 by norm_num,
      Real.rpow_neg_one] <;>
    change ‖((_ : ℚ) : ℂ)‖ = _ <;> rw [Complex.norm_ratCast] <;> push_cast <;>
    simp only [one_div, abs_neg, abs_inv, abs_pow, Nat.abs_ofNat]

/-- The model has exactly one weight: it is pure of weight `w` iff `w = -2`. -/
theorem isPure_twoPointModel_iff (w : ℤ) : twoPointModel.IsPure w ↔ w = -2 := by
  refine ⟨fun h => ?_, fun h => h ▸ isPure_twoPointModel⟩
  obtain ⟨x, -, hx, -⟩ := residueDegree_twoPoints.2
  have h1 := h x _ (mem_aroots_charpoly_smul_swapEnd (1 / 2 ^ twoPoints.residueDegree x))
  rw [isWeilNumber_algebraMap_iff, hx, ZMod.card] at h1
  change ‖((1 / 2 ^ 1 : ℚ) : ℂ)‖ = _ at h1
  rw [Complex.norm_ratCast] at h1
  have h2 : ((2 ^ 1 : ℕ) : ℝ) ^ ((w : ℝ) / 2) = ((2 ^ 1 : ℕ) : ℝ) ^ (-1 : ℝ) := by
    rw [← h1, Real.rpow_neg_one]
    norm_num
  rw [Real.rpow_right_inj (by norm_num) (by norm_num)] at h2
  exact_mod_cast (by linarith : (w : ℝ) = -2)

/-- The removed set is closed (finitely many closed points). -/
theorem isClosed_removed {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]
    (S : FundamentalEstimateSetup k ℓ) : IsClosed S.removed := by
  have h := S.finite_removed.isClosed_biUnion (f := fun x => {x}) S.isClosed_removed
  simpa using h

/-- `U₀` misses only finitely many points of `ℙ¹`. -/
theorem finite_compl_range {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]
    (S : FundamentalEstimateSetup k ℓ) : (Set.range S.j.base)ᶜ.Finite := by
  rw [S.range_j, compl_compl]
  exact S.finite_removed

/-- `ℓ ∤ q`: `ℓ` is a prime different from `p = char 𝔽_q` and `q` is a power of `p`. -/
theorem coprime_card {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (S : FundamentalEstimateSetup k ℓ) : Nat.Coprime ℓ (Fintype.card k) := by
  obtain ⟨n, hp, hq⟩ := FiniteField.card k (ringChar k)
  rw [hq]
  refine Nat.Coprime.pow_right _ ((Nat.coprime_primes hℓ.out hp).2 fun h => S.natCast_ne_zero ?_)
  rw [h]
  exact ringChar.Nat.cast_ringChar

end LFunctionSanity

