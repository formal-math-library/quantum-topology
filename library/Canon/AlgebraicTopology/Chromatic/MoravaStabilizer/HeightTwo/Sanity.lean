import Canon.AlgebraicTopology.Chromatic.MoravaStabilizer.HeightTwo

noncomputable section

namespace FormalGroup.HeightTwoSanity

/-- `|Gal(𝔽_{p²}/𝔽_p)| = 2`. -/
theorem card_gal (p : ℕ) [Fact p.Prime] :
    Nat.card (GaloisField p 2 ≃ₐ[ZMod p] GaloisField p 2) = 2 := by
  rw [IsGalois.card_aut_eq_finrank, GaloisField.finrank p two_ne_zero]

/-- Two nontrivial elements of `Gal(𝔽_{p²}/𝔽_p)` are equal. -/
theorem gal_eq_of_ne_one {p : ℕ} [Fact p.Prime]
    {τ υ : GaloisField p 2 ≃ₐ[ZMod p] GaloisField p 2} (hτ : τ ≠ 1) (hυ : υ ≠ 1) : τ = υ := by
  obtain ⟨y, -, hy⟩ :=
    (Nat.card_eq_two_iff' (1 : GaloisField p 2 ≃ₐ[ZMod p] GaloisField p 2)).mp (card_gal p)
  exact (hy τ hτ).trans (hy υ hυ).symm

/-- The Frobenius of `𝔽_{p²}` is not the identity. -/
theorem frobenius_galoisField_two_ne_id (p : ℕ) [hp : Fact p.Prime] :
    frobenius (GaloisField p 2) p ≠ RingHom.id _ := by
  intro hF
  classical
  have : Fintype (GaloisField p 2) := Fintype.ofFinite _
  have hne := FiniteField.X_pow_card_sub_X_ne_zero (GaloisField p 2) hp.out.one_lt
  have hroot : ∀ x : GaloisField p 2,
      x ∈ (Polynomial.X ^ p - Polynomial.X : Polynomial (GaloisField p 2)).roots := by
    intro x
    rw [Polynomial.mem_roots hne]
    have := RingHom.congr_fun hF x
    simp only [frobenius_def, RingHom.id_apply] at this
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      this, sub_self]
  have hle : Fintype.card (GaloisField p 2) ≤ p := by
    calc Fintype.card (GaloisField p 2) = (Finset.univ : Finset (GaloisField p 2)).card := rfl
      _ ≤ (Polynomial.X ^ p - Polynomial.X : Polynomial (GaloisField p 2)).roots.toFinset.card :=
          Finset.card_le_card (fun x _ => Multiset.mem_toFinset.2 (hroot x))
      _ ≤ (Polynomial.X ^ p - Polynomial.X : Polynomial (GaloisField p 2)).roots.card :=
          Multiset.toFinset_card_le _
      _ ≤ (Polynomial.X ^ p - Polynomial.X : Polynomial (GaloisField p 2)).natDegree :=
          Polynomial.card_roots' _
      _ = p := FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.out.one_lt
  rw [Fintype.card_eq_nat_card, GaloisField.card p 2 (by norm_num)] at hle
  have h2 := hp.out.two_le
  nlinarith

/-- The Frobenius `σ ∈ Gal(𝔽_{p²}/𝔽_p)` is not the identity. -/
theorem frobenius_ne_one (p : ℕ) [Fact p.Prime] :
    FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p 2) ≠ 1 := by
  intro h
  apply frobenius_galoisField_two_ne_id p
  ext x
  have := DFunLike.congr_fun h x
  simp only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card, AlgEquiv.one_apply] at this
  simpa [frobenius_def] using this

/-- For `p` odd the Teichmüller lift of `-1 ∈ 𝔽_{p²}` is `-1`. -/
theorem teichmuller_neg_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    WittVector.teichmuller p (-1 : GaloisField p 2) = -1 := by
  have h2 : WittVector.teichmuller p (-1 : GaloisField p 2) *
      WittVector.teichmuller p (-1 : GaloisField p 2) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have h3 : (WittVector.teichmuller p (-1 : GaloisField p 2) - 1) *
      (WittVector.teichmuller p (-1 : GaloisField p 2) + 1) = 0 := by
    linear_combination h2
  rcases mul_eq_zero.mp h3 with h | h
  · exfalso
    have h1 := congrArg (fun w => WittVector.coeff w 0) (sub_eq_zero.mp h)
    simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h1
    have h4 : ((2 : ℕ) : GaloisField p 2) = 0 := by
      rw [Nat.cast_ofNat]
      linear_combination -h1
    rw [CharP.cast_eq_zero_iff (GaloisField p 2) p] at h4
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h4)
  · exact eq_neg_of_add_eq_zero_left h

/-- `ω(-1) = -1` in `O_{D₂}`. -/
theorem frobeniusDiag_neg_one (p : ℕ) [Fact p.Prime] :
    hondaFrobeniusDiag p 2 (-1) = -1 := by
  have hfix : ∀ k, (⇑(WittVector.map (frobenius (GaloisField p 2) p)))^[k]
      (-1 : WittVector p (GaloisField p 2)) = -1 :=
    fun k ↦ Function.iterate_fixed (by rw [map_neg, map_one]) k
  ext i j
  simp only [hondaFrobeniusDiag, Matrix.diagonal_apply, hfix, Matrix.neg_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- `ω(a) ξ ω(a) ξ = 3 a σ(a)` at `p = 3`, for every `a ∈ W(𝔽₉)`. -/
theorem frobeniusDiag_uniformizer_sq (a : WittVector 3 (GaloisField 3 2)) :
    hondaFrobeniusDiag 3 2 a * hondaUniformizer 3 2 * (hondaFrobeniusDiag 3 2 a *
      hondaUniformizer 3 2) = Matrix.scalar (Fin 2)
        (3 * (a * WittVector.map (frobenius (GaloisField 3 2) 3) a)) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [hondaFrobeniusDiag, hondaUniformizer, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `ξ² = p` in `O_{D₂}`. -/
theorem uniformizer_mul_self (p : ℕ) [Fact p.Prime] :
    hondaUniformizer p 2 * hondaUniformizer p 2 =
      Matrix.scalar (Fin 2) (p : WittVector p (GaloisField p 2)) := by
  rw [Matrix.scalar_apply]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [hondaUniformizer, Matrix.mul_apply, Fin.sum_univ_two]

/-- `p ≠ 0` in `Frac W(𝔽_{p²})`. -/
theorem natCast_ne_zero_fractionRing (p : ℕ) [Fact p.Prime] :
    (p : FractionRing (WittVector p (GaloisField p 2))) ≠ 0 := by
  rw [← map_natCast (algebraMap (WittVector p (GaloisField p 2)) _)]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (WittVector.p_nonzero p _)

/-- For `p` odd, `p ^ k ≠ -1` in `Frac W(𝔽_{p²})`: reduce to `𝔽_{p²}`, where `p = 0`, `1 ≠ -1`. -/
theorem natCast_zpow_ne_neg_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (k : ℤ) :
    (p : FractionRing (WittVector p (GaloisField p 2))) ^ k ≠ -1 := by
  have key (n : ℕ) : (p : FractionRing (WittVector p (GaloisField p 2))) ^ n ≠ -1 := by
    intro h
    rw [← map_natCast (algebraMap (WittVector p (GaloisField p 2)) _), ← map_pow,
      ← map_one (algebraMap (WittVector p (GaloisField p 2)) _), ← map_neg] at h
    have h' := congrArg WittVector.constantCoeff (IsFractionRing.injective _ _ h)
    rw [map_pow, map_natCast, map_neg, map_one, CharP.cast_eq_zero] at h'
    rcases n with _ | n
    · rw [pow_zero] at h'
      have h2 : ((2 : ℕ) : GaloisField p 2) = 0 := by
        rw [Nat.cast_ofNat]
        linear_combination h'
      rw [CharP.cast_eq_zero_iff (GaloisField p 2) p] at h2
      exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2)
    · rw [zero_pow (Nat.succ_ne_zero n)] at h'
      exact one_ne_zero (neg_eq_zero.mp h'.symm)
  rcases k with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact key n
  · rw [zpow_negSucc]
    intro h
    apply key (n + 1)
    rw [← inv_inv ((p : FractionRing (WittVector p (GaloisField p 2))) ^ (n + 1)), h, inv_neg,
      inv_one]

/-- An `M ∈ O_{D₂}` with `M² = ±p` is a unit of `D₂`, with inverse `±M p⁻¹`. -/
theorem exists_unit_of_mul_self (p : ℕ) [Fact p.Prime]
    {M : Matrix (Fin 2) (Fin 2) (WittVector p (GaloisField p 2))} (hM : M ∈ hondaMaximalOrder p 2)
    {u : ℤ} (hu : u * u = 1)
    (hMM : M * M = Matrix.scalar (Fin 2) ((u : WittVector p (GaloisField p 2)) * p)) :
    ∃ x : (hondaDivisionAlgebra p 2)ˣ,
      ((x : hondaDivisionAlgebra p 2) :
        Matrix (Fin 2) (Fin 2) (FractionRing (WittVector p (GaloisField p 2)))) =
        RingHom.mapMatrix (algebraMap (WittVector p (GaloisField p 2))
          (FractionRing (WittVector p (GaloisField p 2)))) M := by
  set φ := RingHom.mapMatrix (m := Fin 2) (algebraMap (WittVector p (GaloisField p 2))
    (FractionRing (WittVector p (GaloisField p 2))))
  have hp := natCast_ne_zero_fractionRing p
  have hφ : φ M ∈ hondaDivisionAlgebra p 2 := Subring.subset_closure (Or.inl ⟨M, hM, rfl⟩)
  set N := Matrix.scalar (Fin 2)
    ((u : FractionRing (WittVector p (GaloisField p 2))) * (p : FractionRing _)⁻¹)
  have hN : N ∈ hondaDivisionAlgebra p 2 := by
    simp only [N, map_mul, map_intCast]
    exact mul_mem (intCast_mem _ u) (Subring.subset_closure (Or.inr rfl))
  have hsq : φ M * φ M =
      Matrix.scalar (Fin 2) ((u : FractionRing (WittVector p (GaloisField p 2))) * p) := by
    rw [← map_mul, hMM]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [φ, Matrix.scalar_apply, hij]
  have h1 : φ M * φ M * N = 1 := by
    rw [hsq, ← map_mul, mul_mul_mul_comm, mul_inv_cancel₀ hp, mul_one, ← Int.cast_mul, hu,
      Int.cast_one, map_one]
  have hc : N * φ M = φ M * N := (Matrix.scalar_commute _ (fun r ↦ Commute.all _ r) _).eq
  refine ⟨⟨⟨_, hφ⟩, ⟨_, mul_mem hφ hN⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
  · change φ M * (φ M * N) = 1
    rw [← mul_assoc, h1]
  · change φ M * N * φ M = 1
    rw [mul_assoc, hc, ← mul_assoc, h1]

/-- The kernel `⟨ξ²⟩` of `D₂ˣ → D₂ˣ/⟨ξ²⟩` consists of scalars `p ^ k`. -/
theorem exists_zpow_of_mem_normalClosure (p : ℕ) [Fact p.Prime]
    {x : (hondaDivisionAlgebra p 2)ˣ}
    (hx : x ∈ Subgroup.normalClosure {x : (hondaDivisionAlgebra p 2)ˣ |
      ((x : hondaDivisionAlgebra p 2) :
        Matrix (Fin 2) (Fin 2) (FractionRing (WittVector p (GaloisField p 2)))) =
        RingHom.mapMatrix (algebraMap (WittVector p (GaloisField p 2))
          (FractionRing (WittVector p (GaloisField p 2)))) (hondaUniformizer p 2 ^ 2)}) :
    ∃ k : ℤ, ((x : hondaDivisionAlgebra p 2) :
        Matrix (Fin 2) (Fin 2) (FractionRing (WittVector p (GaloisField p 2)))) =
      Matrix.scalar (Fin 2) ((p : FractionRing (WittVector p (GaloisField p 2))) ^ k) := by
  have hp := natCast_ne_zero_fractionRing p
  have hc (c : FractionRing (WittVector p (GaloisField p 2)))
      (M : Matrix (Fin 2) (Fin 2) (FractionRing (WittVector p (GaloisField p 2)))) :
      Matrix.scalar (Fin 2) c * M = M * Matrix.scalar (Fin 2) c :=
    (Matrix.scalar_commute _ (fun r ↦ Commute.all _ r) _).eq
  let H : Subgroup (hondaDivisionAlgebra p 2)ˣ :=
    { carrier := {x | ∃ k : ℤ, ((x : hondaDivisionAlgebra p 2) :
        Matrix (Fin 2) (Fin 2) (FractionRing (WittVector p (GaloisField p 2)))) =
        Matrix.scalar (Fin 2) ((p : FractionRing (WittVector p (GaloisField p 2))) ^ k)}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by
        rintro a b ⟨k, hk⟩ ⟨l, hl⟩
        refine ⟨k + l, ?_⟩
        simp only [Units.val_mul, Subring.coe_mul, hk, hl, ← map_mul, zpow_add₀ hp]
      inv_mem' := by
        rintro a ⟨k, hk⟩
        refine ⟨-k, ?_⟩
        have h1 := congrArg (fun y : hondaDivisionAlgebra p 2 ↦
          (y : Matrix (Fin 2) (Fin 2) (FractionRing (WittVector p (GaloisField p 2)))))
          (Units.inv_mul a)
        simp only [Subring.coe_mul, Subring.coe_one, hk] at h1
        set A : Matrix (Fin 2) (Fin 2) (FractionRing (WittVector p (GaloisField p 2))) :=
          (((a⁻¹ : (hondaDivisionAlgebra p 2)ˣ) : hondaDivisionAlgebra p 2) :
            Matrix (Fin 2) (Fin 2) (FractionRing (WittVector p (GaloisField p 2))))
        calc A = A * (Matrix.scalar (Fin 2) ((p : FractionRing _) ^ k) *
                Matrix.scalar (Fin 2) ((p : FractionRing _) ^ (-k))) := by
                rw [← map_mul, ← zpow_add₀ hp, add_neg_cancel, zpow_zero, map_one, mul_one]
          _ = _ := by rw [← mul_assoc, h1, one_mul] }
  have hH : H.Normal := ⟨fun a ⟨k, hk⟩ g ↦ ⟨k, by
    have hg := congrArg (fun y : hondaDivisionAlgebra p 2 ↦
      (y : Matrix (Fin 2) (Fin 2) (FractionRing (WittVector p (GaloisField p 2)))))
      (Units.mul_inv g)
    simp only [Subring.coe_mul, Subring.coe_one] at hg
    simp only [Units.val_mul, Subring.coe_mul, hk]
    rw [← hc, mul_assoc, hg, mul_one]⟩⟩
  refine Subgroup.normalClosure_le_normal (N := H) (fun y hy ↦ ⟨1, ?_⟩) hx
  rw [Set.mem_ofPred_eq.mp hy, pow_two, uniformizer_mul_self, zpow_one]
  ext i j
  simp

/-- `2` is a unit of `W(𝔽₉)`. -/
theorem isUnit_two_witt : IsUnit (2 : WittVector 3 (GaloisField 3 2)) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  change WittVector.constantCoeff (2 : WittVector 3 (GaloisField 3 2)) ≠ 0
  rw [map_ofNat]
  intro h
  have := (CharP.cast_eq_zero_iff (GaloisField 3 2) 3 2).1 (by exact_mod_cast h)
  norm_num at this

/-- `-1 ≠ 1` in `M₂(W(𝔽₉))`. -/
theorem neg_one_ne_one_matrix :
    (-1 : Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))) ≠ 1 :=
  fun h ↦ isUnit_two_witt.ne_zero (by
    have h00 := congrFun₂ h 0 0
    simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h00
    linear_combination -h00)

/-- `ω(z)⁴ = -1` for a primitive 8th root of unity `z ∈ 𝔽₉`. -/
theorem teichmuller_pow_four {z : GaloisField 3 2} (hz : IsPrimitiveRoot z 8) :
    WittVector.teichmuller 3 z ^ 4 = -1 := by
  rw [← map_pow, (hz.pow_of_dvd (p := 4) (by norm_num) (by norm_num)).eq_neg_one_of_two_right,
    teichmuller_neg_one 3 (by norm_num)]

/-- `ω(z) ≠ 0` for a primitive 8th root of unity `z ∈ 𝔽₉`. -/
theorem teichmuller_ne_zero {z : GaloisField 3 2} (hz : IsPrimitiveRoot z 8) :
    WittVector.teichmuller 3 z ≠ 0 := fun h ↦
  hz.ne_zero (by norm_num) (by
    simpa only [WittVector.teichmuller_coeff_zero, WittVector.zero_coeff] using
      congrArg (fun w ↦ WittVector.coeff w 0) h)

/-- `t² = (ω(z)²)² = -1` in `O_{D₂}` for a primitive 8th root of unity `z ∈ 𝔽₉`. -/
theorem omega_sq_mul_self {z : GaloisField 3 2} (hz : IsPrimitiveRoot z 8) :
    hondaFrobeniusDiag 3 2 (WittVector.teichmuller 3 z) ^ 2 *
      hondaFrobeniusDiag 3 2 (WittVector.teichmuller 3 z) ^ 2 = -1 := by
  have h4 := teichmuller_pow_four hz
  set T := WittVector.teichmuller 3 z
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [hondaFrobeniusDiag, Matrix.mul_apply, Fin.sum_univ_two, pow_two, frobenius_def,
      map_pow, T] <;>
    first | linear_combination h4 | linear_combination (T ^ 8 - T ^ 4 + 1) * h4

/-- `y x = xᵏ y` gives `yᵐ xⁱ = x^{kᵐ i} yᵐ`. -/
theorem pow_mul_pow_of_mul_eq {G : Type*} [Group G] {x y : G} {k : ℕ} (h : y * x = x ^ k * y)
    (m i : ℕ) : y ^ m * x ^ i = x ^ (k ^ m * i) * y ^ m := by
  have h1 (i : ℕ) : y * x ^ i = x ^ (k * i) * y := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc, ← pow_add, mul_add, mul_one]
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc, h1, ← mul_assoc, ih, mul_assoc, ← pow_succ,
      show k ^ m * (k * i) = k ^ (m + 1) * i by ring]

/-- `xⁿ = 1` gives `x^{i mod n} = xⁱ`. -/
theorem pow_mod_of_pow_eq_one {G : Type*} [Monoid G] {x : G} {n : ℕ} (h : x ^ n = 1) (i : ℕ) :
    x ^ (i % n) = x ^ i := by
  conv_rhs => rw [← Nat.mod_add_div i n, pow_add, pow_mul, h, one_pow, mul_one]

/-- A property closed under left multiplication by `x` is closed under left multiplication by
the powers of `x`. -/
theorem pow_mul_induction {G : Type*} [Monoid G] {P : G → Prop} {x : G}
    (hx : ∀ y, P y → P (x * y)) (m : ℕ) (y : G) (hy : P y) : P (x ^ m * y) := by
  induction m with
  | zero => simpa using hy
  | succ m ih => rw [pow_succ', mul_assoc]; exact hx _ ih

/-- If `a³ = 1`, `b⁴ = 1` and `b a = a² b`, every element of `⟨a, b⟩` is `aⁱ bʲ`, `i < 3`,
`j < 4`. -/
theorem closure_pair_subset_range {G : Type*} [Group G] {a b : G} (ha : a ^ 3 = 1)
    (hb : b ^ 4 = 1) (hba : b * a = a ^ 2 * b) :
    (Subgroup.closure {a, b} : Set G) ⊆
      Set.range fun ij : Fin 3 × Fin 4 ↦ a ^ (ij.1 : ℕ) * b ^ (ij.2 : ℕ) := by
  let P : G → Prop := fun y ↦ ∃ i j : ℕ, y = a ^ i * b ^ j
  have hB1 (i : ℕ) : b * a ^ i = a ^ (2 * i) * b := by
    simpa using pow_mul_pow_of_mul_eq hba 1 i
  have hA : ∀ y, P y → P (a * y) := by
    rintro _ ⟨i, j, rfl⟩
    exact ⟨i + 1, j, by rw [pow_succ', mul_assoc]⟩
  have hB : ∀ y, P y → P (b * y) := by
    rintro _ ⟨i, j, rfl⟩
    refine ⟨2 * i, j + 1, ?_⟩
    rw [← mul_assoc, hB1, mul_assoc, pow_succ']
  have hainv : a⁻¹ = a ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', ha])
  have hbinv : b⁻¹ = b ^ 3 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hb])
  have key : ∀ y ∈ Subgroup.closure {a, b}, P y := by
    intro y hy
    induction hy using Subgroup.closure_induction_left with
    | one => exact ⟨0, 0, by simp⟩
    | mul_left x hx y _ ih =>
      rcases hx with rfl | rfl
      · exact hA _ ih
      · exact hB _ ih
    | inv_mul_cancel x hx y _ ih =>
      rcases hx with rfl | rfl
      · rw [hainv]; exact pow_mul_induction hA _ _ ih
      · rw [hbinv]; exact pow_mul_induction hB _ _ ih
  intro y hy
  obtain ⟨i, j, rfl⟩ := key y hy
  refine ⟨(⟨i % 3, Nat.mod_lt _ (by norm_num)⟩, ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩), ?_⟩
  simp only [pow_mod_of_pow_eq_one ha, pow_mod_of_pow_eq_one hb]

/-- If `aⁿ = 1`, `b⁴ = 1`, `c² = b²`, `b a = a² b`, `c a = a c` and `c b = b³ c`, every element
of `⟨a, b, c⟩` is `aⁱ bʲ cᵏ`, `i < n`, `j < 4`, `k < 2`. -/
theorem closure_triple_subset_range {G : Type*} [Group G] {a b c : G} (n : ℕ) [NeZero n]
    (ha : a ^ n = 1) (hb : b ^ 4 = 1) (hc : c ^ 2 = b ^ 2) (hba : b * a = a ^ 2 * b)
    (hca : c * a = a * c) (hcb : c * b = b ^ 3 * c) :
    (Subgroup.closure {a, b, c} : Set G) ⊆
      Set.range fun ijk : Fin n × Fin 4 × Fin 2 ↦
        a ^ (ijk.1 : ℕ) * b ^ (ijk.2.1 : ℕ) * c ^ (ijk.2.2 : ℕ) := by
  let P : G → Prop := fun y ↦ ∃ i j k : ℕ, y = a ^ i * b ^ j * c ^ k
  have hB1 (i : ℕ) : b * a ^ i = a ^ (2 * i) * b := by
    simpa using pow_mul_pow_of_mul_eq hba 1 i
  have hCa (i : ℕ) : c * a ^ i = a ^ i * c := by
    simpa using pow_mul_pow_of_mul_eq (k := 1) (by rw [pow_one]; exact hca) 1 i
  have hCb (j : ℕ) : c * b ^ j = b ^ (3 * j) * c := by
    simpa using pow_mul_pow_of_mul_eq hcb 1 j
  have hA : ∀ y, P y → P (a * y) := by
    rintro _ ⟨i, j, k, rfl⟩
    exact ⟨i + 1, j, k, by simp only [pow_succ', mul_assoc]⟩
  have hB : ∀ y, P y → P (b * y) := by
    rintro _ ⟨i, j, k, rfl⟩
    refine ⟨2 * i, j + 1, k, ?_⟩
    rw [show b * (a ^ i * b ^ j * c ^ k) = b * a ^ i * b ^ j * c ^ k by simp only [mul_assoc],
      hB1, pow_succ']
    simp only [mul_assoc]
  have hC : ∀ y, P y → P (c * y) := by
    rintro _ ⟨i, j, k, rfl⟩
    refine ⟨i, 3 * j, k + 1, ?_⟩
    rw [show c * (a ^ i * b ^ j * c ^ k) = c * a ^ i * b ^ j * c ^ k by simp only [mul_assoc],
      hCa, mul_assoc (a ^ i), hCb, pow_succ']
    simp only [mul_assoc]
  have hc4 : c ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, hc, ← pow_mul, hb]
  have hainv : a⁻¹ = a ^ (n - 1) := inv_eq_of_mul_eq_one_right (by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (NeZero.ne n)), ha])
  have hbinv : b⁻¹ = b ^ 3 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hb])
  have hcinv : c⁻¹ = c ^ 3 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hc4])
  have key : ∀ y ∈ Subgroup.closure {a, b, c}, P y := by
    intro y hy
    induction hy using Subgroup.closure_induction_left with
    | one => exact ⟨0, 0, 0, by simp⟩
    | mul_left x hx y _ ih =>
      rcases hx with rfl | rfl | rfl
      · exact hA _ ih
      · exact hB _ ih
      · exact hC _ ih
    | inv_mul_cancel x hx y _ ih =>
      rcases hx with rfl | rfl | rfl
      · rw [hainv]; exact pow_mul_induction hA _ _ ih
      · rw [hbinv]; exact pow_mul_induction hB _ _ ih
      · rw [hcinv]; exact pow_mul_induction hC _ _ ih
  intro y hy
  obtain ⟨i, j, k, rfl⟩ := key y hy
  refine ⟨(⟨i % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩,
    ⟨(j + 2 * (k / 2)) % 4, Nat.mod_lt _ (by norm_num)⟩, ⟨k % 2, Nat.mod_lt _ (by norm_num)⟩), ?_⟩
  simp only [pow_mod_of_pow_eq_one ha, pow_mod_of_pow_eq_one hb]
  conv_rhs => rw [← Nat.div_add_mod k 2, pow_add, pow_mul, hc, ← pow_mul]
  simp only [pow_add, mul_assoc]

/-- `a` of order 3, `b` of order 4 and `b a = a² b` generate a group of order 12. -/
theorem card_closure_pair {G : Type*} [Group G] {a b : G} (ha : orderOf a = 3)
    (hb : orderOf b = 4) (hba : b * a = a ^ 2 * b) :
    Nat.card (Subgroup.closure {a, b}) = 12 := by
  have hsub := closure_pair_subset_range (ha ▸ pow_orderOf_eq_one a) (hb ▸ pow_orderOf_eq_one b)
    hba
  have : Finite (Subgroup.closure {a, b}) := (Set.finite_range _).subset hsub
  have hle : Nat.card (Subgroup.closure {a, b}) ≤ 12 :=
    (Nat.card_mono (Set.finite_range _) hsub).trans ((Finite.card_range_le _).trans (by simp))
  have h3 := ha ▸ (Subgroup.closure {a, b}).orderOf_dvd_natCard
    (Subgroup.subset_closure (by simp) : a ∈ Subgroup.closure {a, b})
  have h4 := hb ▸ (Subgroup.closure {a, b}).orderOf_dvd_natCard
    (Subgroup.subset_closure (by simp) : b ∈ Subgroup.closure {a, b})
  exact le_antisymm hle (Nat.le_of_dvd Nat.card_pos
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h4))

/-- `a` of order 3, `b` of order 4, `c ∉ ⟨b⟩` with `c² = b²`, `b a = a² b`, `c a = a c` and
`c b = b³ c` generate a group of order 24 (`⟨b, c⟩ ≅ Q₈`). -/
theorem card_closure_triple {G : Type*} [Group G] {a b c : G} (ha : orderOf a = 3)
    (hb : orderOf b = 4) (hc : c ^ 2 = b ^ 2) (hba : b * a = a ^ 2 * b) (hca : c * a = a * c)
    (hcb : c * b = b ^ 3 * c) (hcm : ∀ m : ℕ, c ≠ b ^ m) :
    Nat.card (Subgroup.closure {a, b, c}) = 24 := by
  have hb4 : b ^ 4 = 1 := hb ▸ pow_orderOf_eq_one b
  have hsub := closure_triple_subset_range 3 (ha ▸ pow_orderOf_eq_one a) hb4 hc hba hca hcb
  have : Finite (Subgroup.closure {a, b, c}) := (Set.finite_range _).subset hsub
  have hle : Nat.card (Subgroup.closure {a, b, c}) ≤ 24 :=
    (Nat.card_mono (Set.finite_range _) hsub).trans ((Finite.card_range_le _).trans (by simp))
  have h3 := ha ▸ (Subgroup.closure {a, b, c}).orderOf_dvd_natCard
    (Subgroup.subset_closure (by simp) : a ∈ Subgroup.closure {a, b, c})
  set Q := Subgroup.closure ({1, b, c} : Set G)
  have hQsub := closure_triple_subset_range 1 (one_pow 1) hb4 hc (by simp) (by simp) hcb
  have hQ : Q ≤ Subgroup.closure {a, b, c} := by
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl)
    · exact one_mem _
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
  have : Finite Q := (Set.finite_range _).subset hQsub
  have hQle : Nat.card Q ≤ 8 :=
    (Nat.card_mono (Set.finite_range _) hQsub).trans ((Finite.card_range_le _).trans (by simp))
  have hbQ : b ∈ Q := Subgroup.subset_closure (by simp)
  have hcQ : c ∈ Q := Subgroup.subset_closure (by simp)
  have hcne (j j' : ℕ) : b ^ j * c ≠ b ^ j' := fun h ↦ hcm (3 * j + j') (by
    calc c = b ^ (3 * j) * (b ^ j * c) := by
          rw [← mul_assoc, ← pow_add, show 3 * j + j = 4 * j by ring, pow_mul, hb4, one_pow,
            one_mul]
      _ = b ^ (3 * j + j') := by rw [h, pow_add])
  have hbinj (j j' : Fin 4) (h : b ^ (j : ℕ) = b ^ (j' : ℕ)) : j = j' := by
    rw [pow_inj_mod, hb, Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt j'.2] at h
    exact Fin.ext h
  let f : Fin 4 × Fin 2 → Q := fun jk ↦ ⟨b ^ (jk.1 : ℕ) * c ^ (jk.2 : ℕ),
    mul_mem (pow_mem hbQ _) (pow_mem hcQ _)⟩
  have hf : Function.Injective f := by
    rintro ⟨j, k⟩ ⟨j', k'⟩ h
    have h' : b ^ (j : ℕ) * c ^ (k : ℕ) = b ^ (j' : ℕ) * c ^ (k' : ℕ) := congrArg Subtype.val h
    fin_cases k <;> fin_cases k' <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, pow_zero, pow_one, mul_one,
        mul_left_inj] at h' ⊢
    · rw [hbinj j j' h']
    · exact absurd h'.symm (hcne j' j)
    · exact absurd h' (hcne j j')
    · rw [hbinj j j' h']
  have h8 : Nat.card Q = 8 :=
    le_antisymm hQle (by simpa using Nat.card_le_card_of_injective f hf)
  have h8d := h8 ▸ Subgroup.card_dvd_of_le hQ
  exact le_antisymm hle (Nat.le_of_dvd Nat.card_pos
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 3 8) h3 h8d))

/-- `2M = 2N` in `M₂(W(𝔽₉))` gives `M = N` (`2` is a unit of `W(𝔽₉)`). -/
theorem eq_of_two_mul_eq {M N : Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))}
    (h : 2 * M = 2 * N) : M = N :=
  (isUnit_two_witt.smul_left_cancel).mp (by rw [two_smul, two_smul, ← two_mul, ← two_mul, h])

/-- The inclusion `O_{D₂}ˣ → D₂ˣ`, read on matrices over `Frac W(𝔽₉)`. -/
theorem exists_unitsMap_hondaMaximalOrder :
    ∃ ι : (hondaMaximalOrder 3 2)ˣ →* (hondaDivisionAlgebra 3 2)ˣ, ∀ u : (hondaMaximalOrder 3 2)ˣ,
      ((ι u : hondaDivisionAlgebra 3 2) :
        Matrix (Fin 2) (Fin 2) (FractionRing (WittVector 3 (GaloisField 3 2)))) =
        RingHom.mapMatrix (algebraMap (WittVector 3 (GaloisField 3 2))
          (FractionRing (WittVector 3 (GaloisField 3 2))))
          ((u : hondaMaximalOrder 3 2) : Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))) :=
  ⟨Units.map ((RingHom.mapMatrix (algebraMap (WittVector 3 (GaloisField 3 2))
    (FractionRing (WittVector 3 (GaloisField 3 2))))).comp
      (hondaMaximalOrder 3 2).subtype |>.codRestrict _
        fun m ↦ Subring.subset_closure (Or.inl ⟨m, m.2, rfl⟩)).toMonoidHom, fun _ ↦ rfl⟩

/-- `|F| = 2(p² - 1)`. -/
theorem heightTwoF_card (p : ℕ) [Fact p.Prime] : Nat.card (HeightTwoF p) = 2 * (p ^ 2 - 1) := by
  rw [SemidirectProduct.card, Nat.card_units, GaloisField.card p 2 two_ne_zero, card_gal, mul_comm]

/-- `|F| = 16` at `p = 3`. -/
theorem heightTwoF_card_three : Nat.card (HeightTwoF 3) = 16 :=
  (heightTwoF_card 3).trans (by norm_num)

/-- `F` is not abelian: the Frobenius does not commute with `𝔽_{p²}ˣ`. -/
theorem heightTwoF_not_commutative (p : ℕ) [Fact p.Prime] :
    ¬ ∀ a b : HeightTwoF p, a * b = b * a := by
  intro h
  apply frobenius_ne_one p
  ext x
  by_cases hx : x = 0
  · simp [hx, (Fact.out : p.Prime).ne_zero]
  · have := congrArg (fun g : HeightTwoF p ↦ ((g.left : (GaloisField p 2)ˣ) : GaloisField p 2))
      (h (SemidirectProduct.inr
          (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p 2)))
        (SemidirectProduct.inl (Units.mk0 x hx)))
    simpa [SemidirectProduct.mul_left] using this

/-- At `p = 3`, `F` has `a` of order 8 and `b` of order 2 with `bab⁻¹ = a³`: with `|F| = 16`
this is the presentation of the semidihedral group `SD₁₆`. -/
theorem heightTwoF_three_semidihedral :
    ∃ a b : HeightTwoF 3, orderOf a = 8 ∧ orderOf b = 2 ∧ b * a * b⁻¹ = a ^ 3 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField 3 2)ˣ)
  have hcard : Nat.card (GaloisField 3 2)ˣ = 8 := by
    rw [Nat.card_units, GaloisField.card 3 2 two_ne_zero]
    norm_num
  refine ⟨SemidirectProduct.inl g,
    SemidirectProduct.inr (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) (GaloisField 3 2)),
    ?_, ?_, ?_⟩
  · rw [orderOf_injective _ SemidirectProduct.inl_injective, hg, hcard]
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [orderOf_injective _ SemidirectProduct.inr_injective]
    have h := pow_card_eq_one' (x := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3)
      (GaloisField 3 2))
    rw [card_gal] at h
    exact orderOf_eq_prime h (frobenius_ne_one 3)
  · rw [← map_inv, ← SemidirectProduct.inl_aut, ← map_pow]
    congr 1

open scoped Classical in
/-- `ε(τ)` for `τ ≠ 1` is the sign of the transposition `(1 τ)` of `Gal`. -/
theorem galoisSign_eq_sign_swap (p : ℕ) [Fact p.Prime]
    (τ : GaloisField p 2 ≃ₐ[ZMod p] GaloisField p 2) (hτ : τ ≠ 1) :
    HeightTwoF.galoisSign p τ = Equiv.Perm.sign (Equiv.swap 1 τ) := by
  rw [HeightTwoF.galoisSign, MonoidHom.comp_apply]
  congr 1
  refine Equiv.ext fun g ↦ ?_
  change τ * g = Equiv.swap 1 τ g
  by_cases hg : g = 1
  · rw [hg, mul_one, Equiv.swap_apply_left]
  · rw [gal_eq_of_ne_one hg hτ, Equiv.swap_apply_right]
    by_contra h
    exact hτ (mul_left_cancel ((gal_eq_of_ne_one h hτ).trans (mul_one τ).symm))

open scoped Classical in
/-- `ε(σ) = -1` for the Frobenius `σ`. -/
theorem galoisSign_frobenius (p : ℕ) [Fact p.Prime] :
    HeightTwoF.galoisSign p (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p 2)) =
      -1 := by
  rw [galoisSign_eq_sign_swap p _ (frobenius_ne_one p),
    Equiv.Perm.sign_swap (frobenius_ne_one p).symm]

/-- In `χᵢ^-`, the Frobenius sends `1` to `-1` (`σ_*(x) = -x^σ`). -/
theorem chi_minus_frobenius (p : ℕ) [Fact p.Prime] (i : ZMod (p ^ 2 - 1)) :
    HeightTwoF.chi p (HeightTwoF.galoisSign p) i (SemidirectProduct.inr
      (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p 2))) 1 = -1 := by
  simp [HeightTwoF.chi, galoisSign_frobenius]

/-- In `χ₁^ε`, `a ∈ 𝔽_{p²}ˣ` sends `1` to its Teichmüller lift `ω(a)` (`ω_*(x) = ωⁱx`, `i = 1`). -/
theorem chi_inl (p : ℕ) [Fact p.Prime]
    (ε : (GaloisField p 2 ≃ₐ[ZMod p] GaloisField p 2) →* ℤˣ) (a : (GaloisField p 2)ˣ) :
    HeightTwoF.chi p ε 1 (SemidirectProduct.inl a) 1 =
      WittVector.teichmuller p (a : GaloisField p 2) := by
  have : Fact (1 < p ^ 2 - 1) := ⟨by
    have h2 := (Fact.out : p.Prime).two_le
    have h4 : 4 ≤ p ^ 2 := by nlinarith
    omega⟩
  simp [HeightTwoF.chi, ZMod.val_one]

/-- `χᵢ^ε` is a `W₂⟨F⟩`-module: `g(wx) = w^g·g(x)`. -/
theorem chi_semilinear (p : ℕ) [Fact p.Prime]
    (ε : (GaloisField p 2 ≃ₐ[ZMod p] GaloisField p 2) →* ℤˣ) (i : ZMod (p ^ 2 - 1))
    (g : HeightTwoF p) (w x : WittVector p (GaloisField p 2)) :
    HeightTwoF.chi p ε i g (w * x) =
      WittVector.map (g.right : GaloisField p 2 →+* GaloisField p 2) w *
        HeightTwoF.chi p ε i g x := by
  simp only [HeightTwoF.chi, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    map_mul]
  ring

/-- For `p` odd, `-1 = ω(-1)` lies in `F ≤ D₂ˣ/⟨ξ²⟩`. -/
theorem neg_one_mem_heightTwoFSubgroup (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ((-1 : (hondaDivisionAlgebra p 2)ˣ) : hondaStabilizerModel p 2) ∈ heightTwoFSubgroup p := by
  refine Subgroup.mem_map_of_mem _ (Subgroup.subset_closure ?_)
  refine ⟨hondaFrobeniusDiag p 2
    (WittVector.teichmuller p ((-1 : (GaloisField p 2)ˣ) : GaloisField p 2)), Or.inl ⟨-1, rfl⟩, ?_⟩
  show RingHom.mapMatrix _
    (hondaFrobeniusDiag p 2 (WittVector.teichmuller p (-1 : GaloisField p 2))) = -1
  rw [teichmuller_neg_one p hp, frobeniusDiag_neg_one, map_neg, map_one]

/-- `⟨ξ⟩ ≤ F`: the class of `ξ`, which acts as the Frobenius, lies in `F`. -/
theorem closure_uniformizer_le_heightTwoFSubgroup (p : ℕ) [Fact p.Prime] :
    Subgroup.closure (((↑) : (hondaDivisionAlgebra p 2)ˣ → hondaStabilizerModel p 2) '' {x |
      ((x : hondaDivisionAlgebra p 2) :
        Matrix (Fin 2) (Fin 2) (FractionRing (WittVector p (GaloisField p 2)))) =
        RingHom.mapMatrix (algebraMap (WittVector p (GaloisField p 2))
          (FractionRing (WittVector p (GaloisField p 2)))) (hondaUniformizer p 2)}) ≤
      heightTwoFSubgroup p := by
  rw [Subgroup.closure_le]
  rintro _ ⟨x, hx, rfl⟩
  exact Subgroup.mem_map_of_mem _ (Subgroup.subset_closure ⟨_, Or.inr rfl, hx.symm⟩)

/-- The unit `ξ` of `D₂` exists, and its class is a nontrivial element of `F ≤ D₂ˣ/⟨ξ²⟩`. -/
theorem exists_uniformizer_mem_heightTwoFSubgroup (p : ℕ) [Fact p.Prime] :
    ∃ x : (hondaDivisionAlgebra p 2)ˣ,
      ((x : hondaDivisionAlgebra p 2) :
        Matrix (Fin 2) (Fin 2) (FractionRing (WittVector p (GaloisField p 2)))) =
        RingHom.mapMatrix (algebraMap (WittVector p (GaloisField p 2))
          (FractionRing (WittVector p (GaloisField p 2)))) (hondaUniformizer p 2) ∧
      (x : hondaStabilizerModel p 2) ∈ heightTwoFSubgroup p ∧
      (x : hondaStabilizerModel p 2) ≠ 1 := by
  obtain ⟨x, hx⟩ := exists_unit_of_mul_self p (Subring.subset_closure (Or.inr rfl)) (u := 1)
    (by norm_num) (by rw [uniformizer_mul_self, Int.cast_one, one_mul])
  refine ⟨x, hx, Subgroup.mem_map_of_mem _ (Subgroup.subset_closure ⟨_, Or.inr rfl, hx.symm⟩),
    fun h ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_zpow_of_mem_normalClosure p ((QuotientGroup.eq_one_iff _).mp h)
  have h00 := congrFun₂ (hx.symm.trans hk) 0 0
  simp [hondaUniformizer, Matrix.scalar_apply] at h00
  exact zpow_ne_zero k (natCast_ne_zero_fractionRing p) h00.symm

variable (ζ : {ζ : GaloisField 3 2 // IsPrimitiveRoot ζ 8})

/-- `ψ² = -3`: `(ωξ)² = ω·ω^σ·ξ² = ω⁴·3`, `ω⁴ = -1`. -/
theorem g24Psi_mul_self : g24Psi ζ * g24Psi ζ = Matrix.scalar (Fin 2) (-3) := by
  have h4 : (ζ : GaloisField 3 2) ^ 4 = -1 :=
    (ζ.2.pow_of_dvd (p := 4) (by norm_num) (by norm_num)).eq_neg_one_of_two_right
  have hprod : WittVector.teichmuller 3 (ζ : GaloisField 3 2) *
      WittVector.map (frobenius (GaloisField 3 2) 3)
        (WittVector.teichmuller 3 (ζ : GaloisField 3 2)) = -1 := by
    rw [WittVector.map_teichmuller, frobenius_def, ← map_mul,
      show (ζ : GaloisField 3 2) * (ζ : GaloisField 3 2) ^ 3 = -1 by rw [← h4]; ring,
      teichmuller_neg_one 3 (by norm_num)]
  rw [g24Psi, frobeniusDiag_uniformizer_sq, hprod]
  congr 1
  ring

/-- `ψ_{01} = ω(ζ)`: the `(0, 1)` entry of `ψ = ωξ`. -/
theorem g24Psi_apply_zero_one :
    g24Psi ζ 0 1 = WittVector.teichmuller 3 (ζ : GaloisField 3 2) := by
  simp [g24Psi, hondaFrobeniusDiag, hondaUniformizer, Matrix.mul_apply]

/-- `ψ ∈ O_{D₂}`. -/
theorem g24Psi_mem_hondaMaximalOrder : g24Psi ζ ∈ hondaMaximalOrder 3 2 :=
  mul_mem (Subring.subset_closure (Or.inl ⟨_, rfl⟩)) (Subring.subset_closure (Or.inr rfl))

/-- `ψt = -tψ` for `t = ω²`: `ξ ω² = ω^{2p} ξ = ω⁶ ξ` and `ω⁴ = -1`. -/
theorem g24Psi_mul_omega_sq :
    g24Psi ζ * hondaFrobeniusDiag 3 2 (WittVector.teichmuller 3 (ζ : GaloisField 3 2)) ^ 2 =
      -(hondaFrobeniusDiag 3 2 (WittVector.teichmuller 3 (ζ : GaloisField 3 2)) ^ 2 *
        g24Psi ζ) := by
  have h4 := teichmuller_pow_four ζ.2
  set T := WittVector.teichmuller 3 (ζ : GaloisField 3 2)
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [g24Psi, hondaFrobeniusDiag, hondaUniformizer, Matrix.mul_apply, Fin.sum_univ_two,
      pow_two, frobenius_def, map_pow, T] <;>
    first | linear_combination T ^ 3 * h4 | linear_combination 3 * T ^ 5 * h4

/-- `tψ = ψt³` for `t = ω²` (Notation 5.15(2)). -/
theorem omega_sq_mul_g24Psi :
    hondaFrobeniusDiag 3 2 (WittVector.teichmuller 3 (ζ : GaloisField 3 2)) ^ 2 * g24Psi ζ =
      g24Psi ζ *
        (hondaFrobeniusDiag 3 2 (WittVector.teichmuller 3 (ζ : GaloisField 3 2)) ^ 2) ^ 3 := by
  have key (t : Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2)))
      (h1 : g24Psi ζ * t = -(t * g24Psi ζ)) (h2 : t * t = -1) :
      t * g24Psi ζ = g24Psi ζ * t ^ 3 := by
    rw [pow_succ', pow_two, ← mul_assoc, h1, h2, neg_mul_neg, mul_one]
  exact key _ (g24Psi_mul_omega_sq ζ) (omega_sq_mul_self ζ.2)

/-- `s = ½(1 + ψ)` is a unit of `O_{D₂}`: `s = h • (1 + ψ)` for `h = 2⁻¹ ∈ W(𝔽₉)`, `2s = 1 + ψ`,
`s² = s - 1` (from `ψ² = -3`), with inverse `1 - s`. -/
theorem exists_unit_half_one_add_g24Psi :
    ∃ (h : WittVector 3 (GaloisField 3 2)) (x : (hondaMaximalOrder 3 2)ˣ), h * 2 = 1 ∧
      ((x : hondaMaximalOrder 3 2) : Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))) =
        h • (1 + g24Psi ζ) ∧
      2 * h • (1 + g24Psi ζ) = 1 + g24Psi ζ ∧
      h • (1 + g24Psi ζ) * h • (1 + g24Psi ζ) = h • (1 + g24Psi ζ) - 1 := by
  obtain ⟨u, hu⟩ := isUnit_two_witt
  set h : WittVector 3 (GaloisField 3 2) := ↑u⁻¹
  have hh : h * 2 = 1 := by rw [← hu, Units.inv_mul]
  set σ := WittVector.map (p := 3) (frobenius (GaloisField 3 2) 3)
  have hσ : σ h = h := calc
    σ h = σ h * (2 * h) := by rw [mul_comm 2 h, hh, mul_one]
    _ = σ (h * 2) * h := by rw [map_mul, map_ofNat]; ring
    _ = h := by rw [hh, map_one, one_mul]
  have hD : hondaFrobeniusDiag 3 2 h = h • 1 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [hondaFrobeniusDiag]
    exact hσ
  have hS : h • (1 + g24Psi ζ) ∈ hondaMaximalOrder 3 2 := by
    rw [show h • (1 + g24Psi ζ) = hondaFrobeniusDiag 3 2 h * (1 + g24Psi ζ) by
      rw [hD, smul_mul_assoc, one_mul]]
    exact mul_mem (Subring.subset_closure (Or.inl ⟨_, rfl⟩))
      (add_mem (one_mem _) (g24Psi_mem_hondaMaximalOrder ζ))
  have h2 : 2 * h • (1 + g24Psi ζ) = 1 + g24Psi ζ := by
    rw [mul_smul_comm, two_mul, ← two_smul (WittVector 3 (GaloisField 3 2)), smul_smul, hh,
      one_smul]
  have hSS : h • (1 + g24Psi ζ) * h • (1 + g24Psi ζ) = h • (1 + g24Psi ζ) - 1 := by
    have hsq := g24Psi_mul_self ζ
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hsq
    rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, hsq]
    simp only [one_mul, mul_one]
    linear_combination (norm := module)
      hh • (h • g24Psi ζ - (h + 1) • (1 : Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))))
  refine ⟨h, ⟨⟨_, hS⟩, ⟨1 - h • (1 + g24Psi ζ), sub_mem (one_mem _) hS⟩, Subtype.ext ?_,
    Subtype.ext ?_⟩, hh, rfl, h2, hSS⟩
  · change h • (1 + g24Psi ζ) * (1 - h • (1 + g24Psi ζ)) = 1
    rw [mul_sub, mul_one, hSS, sub_sub_cancel]
  · change (1 - h • (1 + g24Psi ζ)) * h • (1 + g24Psi ζ) = 1
    rw [sub_mul, one_mul, hSS, sub_sub_cancel]

/-- `s ∈ C₃ ⋊ C₄`: a unit `y` with `2y = 1 + ψ`. -/
theorem s_mem_c3SemidirectC4 (x : (hondaMaximalOrder 3 2)ˣ)
    (hx : 2 * ((x : hondaMaximalOrder 3 2) :
      Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))) = 1 + g24Psi ζ) :
    x ∈ c3SemidirectC4 ζ :=
  Subgroup.subset_closure (Or.inl hx)

/-- `C₄ = ⟨t⟩ ≤ C₃ ⋊ C₄`, `t = ω²`. -/
theorem closure_omega_sq_le_c3SemidirectC4 :
    Subgroup.closure {x : (hondaMaximalOrder 3 2)ˣ |
      ((x : hondaMaximalOrder 3 2) : Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))) =
        hondaFrobeniusDiag 3 2 (WittVector.teichmuller 3 (ζ : GaloisField 3 2)) ^ 2} ≤
      c3SemidirectC4 ζ :=
  Subgroup.closure_mono fun _ hx ↦ Or.inr hx

/-- `t = ω² ∈ G₂₄`. -/
theorem omega_sq_mem_g24 (x : (hondaDivisionAlgebra 3 2)ˣ)
    (hx : ((x : hondaDivisionAlgebra 3 2) :
      Matrix (Fin 2) (Fin 2) (FractionRing (WittVector 3 (GaloisField 3 2)))) =
      RingHom.mapMatrix (algebraMap (WittVector 3 (GaloisField 3 2))
        (FractionRing (WittVector 3 (GaloisField 3 2))))
        (hondaFrobeniusDiag 3 2 (WittVector.teichmuller 3 (ζ : GaloisField 3 2)) ^ 2)) :
    (x : hondaStabilizerModel 3 2) ∈ g24 ζ :=
  Subgroup.mem_map_of_mem _ (Subgroup.subset_closure ⟨_, Or.inr (Or.inl rfl), hx.symm⟩)

/-- `⟨ψ⟩ ≤ G₂₄`: the Galois lift `ψ = ωξ` lies in `G₂₄`. -/
theorem closure_psi_le_g24 :
    Subgroup.closure (((↑) : (hondaDivisionAlgebra 3 2)ˣ → hondaStabilizerModel 3 2) '' {x |
      ((x : hondaDivisionAlgebra 3 2) :
        Matrix (Fin 2) (Fin 2) (FractionRing (WittVector 3 (GaloisField 3 2)))) =
        RingHom.mapMatrix (algebraMap (WittVector 3 (GaloisField 3 2))
          (FractionRing (WittVector 3 (GaloisField 3 2)))) (g24Psi ζ)}) ≤ g24 ζ := by
  rw [Subgroup.closure_le]
  rintro _ ⟨x, hx, rfl⟩
  exact Subgroup.mem_map_of_mem _ (Subgroup.subset_closure ⟨_, Or.inr (Or.inr rfl), hx.symm⟩)

/-- The unit `s = ½(1 + ψ)` exists in `C₃ ⋊ C₄ ≤ O_{D₂}ˣ` and has order 6: `s³ = -1`, since
`ψ² = -3` (the source's ⸤order 3⸥ holds for `s' = -s`, below). -/
theorem exists_orderOf_six_mem_c3SemidirectC4 :
    ∃ x : (hondaMaximalOrder 3 2)ˣ,
      2 * ((x : hondaMaximalOrder 3 2) :
        Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))) = 1 + g24Psi ζ ∧
      orderOf x = 6 ∧ x ∈ c3SemidirectC4 ζ := by
  obtain ⟨h, x, -, hx, h2, hSS⟩ := exists_unit_half_one_add_g24Psi ζ
  rw [← hx] at h2 hSS
  set S := ((x : hondaMaximalOrder 3 2) : Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2)))
  have hpow (n : ℕ) : (((x ^ n : (hondaMaximalOrder 3 2)ˣ) : hondaMaximalOrder 3 2) :
      Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))) = S ^ n := by
    simp [S]
  have h3 : S ^ 3 = -1 := by
    rw [pow_succ, pow_two, hSS, sub_mul, hSS, one_mul, sub_sub_cancel_left]
  have hne2 : x ^ 2 ≠ 1 := by
    intro hx2
    have h1 := hpow 2
    rw [hx2, pow_two, hSS] at h1
    have h01 := congrFun₂ h2 0 1
    rw [sub_eq_iff_eq_add.mp h1.symm, two_mul] at h01
    simp [g24Psi_apply_zero_one] at h01
    exact teichmuller_ne_zero ζ.2 h01.symm
  have hne3 : x ^ 3 ≠ 1 := by
    intro hx3
    have h1 := hpow 3
    rw [hx3, h3] at h1
    exact neg_one_ne_one_matrix (by simpa using h1.symm)
  have h6 : x ^ 6 = 1 := Units.ext <| Subtype.ext <| by
    rw [hpow, show 6 = 3 * 2 by rfl, pow_mul, h3, neg_one_sq]
    rfl
  refine ⟨x, h2, ?_, Subgroup.subset_closure (Or.inl h2)⟩
  have hd : orderOf x ∈ Nat.divisors 6 :=
    Nat.mem_divisors.2 ⟨orderOf_dvd_of_pow_eq_one h6, by norm_num⟩
  rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide] at hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with hd | hd | hd | hd
  · exact absurd (by rw [orderOf_eq_one_iff.mp hd, one_pow]) hne2
  · have := pow_orderOf_eq_one x
    rw [hd] at this
    exact absurd this hne2
  · have := pow_orderOf_eq_one x
    rw [hd] at this
    exact absurd this hne3
  · exact hd

/-- In `C₃ ⋊ C₄`, with `s = ½(1 + ψ)`, `s' = -s` and `t = ω²`: `s'` has order 3, `t` has order 4
and `t s' t⁻¹ = s'²`. -/
theorem exists_conj_omega_sq_mem_c3SemidirectC4 :
    ∃ x t : (hondaMaximalOrder 3 2)ˣ,
      2 * ((x : hondaMaximalOrder 3 2) :
        Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))) = 1 + g24Psi ζ ∧
      ((t : hondaMaximalOrder 3 2) : Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))) =
        hondaFrobeniusDiag 3 2 (WittVector.teichmuller 3 (ζ : GaloisField 3 2)) ^ 2 ∧
      x ∈ c3SemidirectC4 ζ ∧ t ∈ c3SemidirectC4 ζ ∧
      orderOf (-x) = 3 ∧ orderOf t = 4 ∧ t * (-x) * t⁻¹ = (-x) ^ 2 := by
  obtain ⟨h, x, hh, hx, h2, hSS⟩ := exists_unit_half_one_add_g24Psi ζ
  set Ω := hondaFrobeniusDiag 3 2 (WittVector.teichmuller 3 (ζ : GaloisField 3 2)) ^ 2
  have hΩ2 : Ω * Ω = -1 := omega_sq_mul_self ζ.2
  have hω : hondaFrobeniusDiag 3 2 (WittVector.teichmuller 3 (ζ : GaloisField 3 2)) ∈
      hondaMaximalOrder 3 2 := Subring.subset_closure (Or.inl ⟨_, rfl⟩)
  have hΩ : Ω ∈ hondaMaximalOrder 3 2 := pow_mem hω 2
  have hψΩ : g24Psi ζ * Ω = -(Ω * g24Psi ζ) := g24Psi_mul_omega_sq ζ
  let t : (hondaMaximalOrder 3 2)ˣ := ⟨⟨Ω, hΩ⟩, ⟨-Ω, neg_mem hΩ⟩,
    Subtype.ext (by change Ω * -Ω = 1; rw [mul_neg, hΩ2, neg_neg]),
    Subtype.ext (by change -Ω * Ω = 1; rw [neg_mul, hΩ2, neg_neg])⟩
  have hval (y : (hondaMaximalOrder 3 2)ˣ) (n : ℕ) :
      (((y ^ n : (hondaMaximalOrder 3 2)ˣ) : hondaMaximalOrder 3 2) :
        Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))) =
        ((y : hondaMaximalOrder 3 2) :
          Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))) ^ n := by
    simp
  refine ⟨x, t, hx ▸ h2, rfl, Subgroup.subset_closure (Or.inl (hx ▸ h2)),
    Subgroup.subset_closure (Or.inr rfl), ?_, ?_, ?_⟩
  · refine orderOf_eq_prime (Units.ext <| Subtype.ext ?_) fun h1 ↦ ?_
    · rw [hval]
      simp only [Units.val_neg, NegMemClass.coe_neg, hx, Odd.neg_pow (by decide : Odd 3)]
      rw [pow_succ, pow_two, hSS, sub_mul, hSS, one_mul, sub_sub_cancel_left, neg_neg]
      rfl
    · have h1' := congrArg (fun y : (hondaMaximalOrder 3 2)ˣ ↦ ((y : hondaMaximalOrder 3 2) :
        Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2)))) h1
      simp only [Units.val_neg, NegMemClass.coe_neg, Units.val_one, OneMemClass.coe_one,
        hx] at h1'
      have h01 := congrFun₂ h2 0 1
      rw [neg_eq_iff_eq_neg.mp h1', two_mul] at h01
      simp [g24Psi_apply_zero_one] at h01
      exact teichmuller_ne_zero ζ.2 h01.symm
  · refine orderOf_eq_prime_pow (p := 2) (n := 1) (fun h1 ↦ ?_) (Units.ext <| Subtype.ext ?_)
    · have h1' := congrArg (fun y : (hondaMaximalOrder 3 2)ˣ ↦ ((y : hondaMaximalOrder 3 2) :
        Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2)))) h1
      rw [hval] at h1'
      exact neg_one_ne_one_matrix (by simpa [t, pow_two, hΩ2] using h1')
    · rw [hval, show 2 ^ (1 + 1) = 2 * 2 by rfl, pow_mul]
      change (Ω ^ 2) ^ 2 = 1
      rw [pow_two Ω, hΩ2, neg_one_sq]
  · refine Units.ext <| Subtype.ext ?_
    rw [hval]
    change Ω * -((x : hondaMaximalOrder 3 2) :
      Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))) * -Ω = (-_) ^ 2
    rw [neg_sq, pow_two, hx, hSS, mul_neg, mul_neg, neg_mul, neg_neg, mul_smul_comm,
      smul_mul_assoc, mul_add, mul_one, add_mul, hΩ2, mul_assoc Ω, hψΩ, mul_neg, ← mul_assoc, hΩ2,
      neg_one_mul, neg_neg]
    linear_combination (norm := module)
      -(hh • (1 : Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))))

/-- `|C₃ ⋊ C₄| = 12`: `C₃ ⋊ C₄ = ⟨s', t⟩` with `s' = -s` of order 3, `t = ω²` of
order 4 and `t s' = s'² t`, so its elements are `s'ⁱ tʲ`, `i < 3`, `j < 4`, and `3, 4` divide its
order. -/
theorem card_c3SemidirectC4 : Nat.card (c3SemidirectC4 ζ) = 12 := by
  obtain ⟨x, t, hx, ht, -, -, h3, h4, hconj⟩ := exists_conj_omega_sq_mem_c3SemidirectC4 ζ
  have htt : t ^ 2 = -1 := Units.ext <| Subtype.ext <| by
    simp only [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, ht, Units.val_neg, Units.val_one,
      NegMemClass.coe_neg, OneMemClass.coe_one]
    rw [pow_two]
    exact omega_sq_mul_self ζ.2
  have hba : t * -x = (-x) ^ 2 * t := by rw [← hconj, inv_mul_cancel_right]
  have heq : c3SemidirectC4 ζ = Subgroup.closure {-x, t} := by
    apply le_antisymm
    · rw [c3SemidirectC4, Subgroup.closure_le]
      rintro y (hy | hy)
      · rw [show y = x from Units.ext <| Subtype.ext <| eq_of_two_mul_eq (hy.trans hx.symm)]
        have hmem : t ^ 2 * -x ∈ Subgroup.closure {-x, t} :=
          mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
            (Subgroup.subset_closure (by simp))
        rwa [htt, neg_one_mul, neg_neg] at hmem
      · rw [show y = t from Units.ext <| Subtype.ext <| hy.trans ht.symm]
        exact Subgroup.subset_closure (by simp)
    · rw [Subgroup.closure_le]
      rintro y (rfl | rfl)
      · have hmem := mul_mem
          (pow_mem (Subgroup.subset_closure (Or.inr ht) : t ∈ c3SemidirectC4 ζ) 2)
          (Subgroup.subset_closure (Or.inl hx) : x ∈ c3SemidirectC4 ζ)
        rwa [htt, neg_one_mul] at hmem
      · exact Subgroup.subset_closure (Or.inr ht)
  rw [heq]
  exact card_closure_pair h3 h4 hba

/-- The unit `ψ = ωξ` of `D₂` exists (`ψ² = -3`), and its class lies in `G₂₄`. -/
theorem exists_psi_mem_g24 :
    ∃ y : (hondaDivisionAlgebra 3 2)ˣ,
      ((y : hondaDivisionAlgebra 3 2) :
        Matrix (Fin 2) (Fin 2) (FractionRing (WittVector 3 (GaloisField 3 2)))) =
        RingHom.mapMatrix (algebraMap (WittVector 3 (GaloisField 3 2))
          (FractionRing (WittVector 3 (GaloisField 3 2)))) (g24Psi ζ) ∧
      (y : hondaStabilizerModel 3 2) ∈ g24 ζ := by
  obtain ⟨y, hy⟩ := exists_unit_of_mul_self 3 (g24Psi_mem_hondaMaximalOrder ζ) (u := -1)
    (by norm_num) (by rw [g24Psi_mul_self]; congr 1; push_cast; ring)
  exact ⟨y, hy, Subgroup.mem_map_of_mem _
    (Subgroup.subset_closure ⟨_, Or.inr (Or.inr rfl), hy.symm⟩)⟩

/-- In `D₂ˣ/⟨ξ²⟩`, `[ψ] ∈ G₂₄` has `[ψ]² = [-1] ≠ 1` (`ψ² = -ξ²`, and `-1 ∉ ⟨ξ²⟩ = {3ᵏ}`), so
`[ψ]` has order 4: `G₂₄ ≠ ⊥`. -/
theorem exists_psi_sq_eq_neg_one_g24 :
    ∃ y : (hondaDivisionAlgebra 3 2)ˣ,
      ((y : hondaDivisionAlgebra 3 2) :
        Matrix (Fin 2) (Fin 2) (FractionRing (WittVector 3 (GaloisField 3 2)))) =
        RingHom.mapMatrix (algebraMap (WittVector 3 (GaloisField 3 2))
          (FractionRing (WittVector 3 (GaloisField 3 2)))) (g24Psi ζ) ∧
      (y : hondaStabilizerModel 3 2) ∈ g24 ζ ∧
      (y : hondaStabilizerModel 3 2) ^ 2 =
        ((-1 : (hondaDivisionAlgebra 3 2)ˣ) : hondaStabilizerModel 3 2) ∧
      ((-1 : (hondaDivisionAlgebra 3 2)ˣ) : hondaStabilizerModel 3 2) ≠ 1 ∧
      orderOf (y : hondaStabilizerModel 3 2) = 4 := by
  obtain ⟨y, hy, hmem⟩ := exists_psi_mem_g24 ζ
  have hneg : ((-1 : (hondaDivisionAlgebra 3 2)ˣ) : hondaStabilizerModel 3 2) ≠ 1 := by
    intro h
    obtain ⟨k, hk⟩ := exists_zpow_of_mem_normalClosure 3 ((QuotientGroup.eq_one_iff _).mp h)
    have h00 := congrFun₂ hk 0 0
    simp [Matrix.scalar_apply] at h00
    exact natCast_zpow_ne_neg_one 3 (by norm_num) k (by exact_mod_cast h00.symm)
  have hsq : (y : hondaStabilizerModel 3 2) ^ 2 =
      ((-1 : (hondaDivisionAlgebra 3 2)ˣ) : hondaStabilizerModel 3 2) := by
    rw [← QuotientGroup.mk_pow]
    refine (QuotientGroup.eq.2 (Subgroup.subset_normalClosure ?_)).symm
    change ((((-1)⁻¹ * y ^ 2 : (hondaDivisionAlgebra 3 2)ˣ) : hondaDivisionAlgebra 3 2) :
      Matrix (Fin 2) (Fin 2) (FractionRing (WittVector 3 (GaloisField 3 2)))) = _
    simp only [inv_neg, inv_one, Units.val_neg, Units.val_pow_eq_pow_val, NegMemClass.coe_neg,
      SubmonoidClass.coe_pow, hy, neg_one_mul]
    rw [pow_two, ← map_mul, g24Psi_mul_self, pow_two, uniformizer_mul_self, ← map_neg]
    congr 1
    rw [← map_neg]
    congr 1
    push_cast
    ring
  refine ⟨y, hy, hmem, hsq, hneg, orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_⟩
  · rw [pow_one, hsq]
    exact hneg
  · rw [show 2 ^ (1 + 1) = 2 * 2 by rfl, pow_mul, hsq, ← QuotientGroup.mk_pow, neg_one_sq,
      QuotientGroup.mk_one]

section G24

variable {ι : (hondaMaximalOrder 3 2)ˣ →* (hondaDivisionAlgebra 3 2)ˣ}
  (hι : ∀ u : (hondaMaximalOrder 3 2)ˣ,
    ((ι u : hondaDivisionAlgebra 3 2) :
      Matrix (Fin 2) (Fin 2) (FractionRing (WittVector 3 (GaloisField 3 2)))) =
      RingHom.mapMatrix (algebraMap (WittVector 3 (GaloisField 3 2))
        (FractionRing (WittVector 3 (GaloisField 3 2))))
        ((u : hondaMaximalOrder 3 2) : Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))))
include hι

/-- `[s'] ≠ 1` in `D₂ˣ/⟨ξ²⟩` for `s' = -s`, `2s = 1 + ψ`: `s'` has a nonzero `(0, 1)` entry, the
elements of `⟨ξ²⟩` are scalars. -/
theorem neg_s_ne_one_hondaStabilizerModel (x : (hondaMaximalOrder 3 2)ˣ)
    (hx : 2 * ((x : hondaMaximalOrder 3 2) :
      Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))) = 1 + g24Psi ζ) :
    ((ι (-x) : (hondaDivisionAlgebra 3 2)ˣ) : hondaStabilizerModel 3 2) ≠ 1 := by
  have hX01 : ((x : hondaMaximalOrder 3 2) :
      Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))) 0 1 ≠ 0 := by
    intro h0
    have h01 := congrFun₂ hx 0 1
    rw [two_mul] at h01
    simp [g24Psi_apply_zero_one, h0] at h01
    exact teichmuller_ne_zero ζ.2 h01.symm
  intro h
  obtain ⟨k, hk⟩ := exists_zpow_of_mem_normalClosure 3 ((QuotientGroup.eq_one_iff _).mp h)
  have h01 := congrFun₂ hk 0 1
  rw [hι] at h01
  simp [Matrix.scalar_apply] at h01
  exact hX01 h01

/-- `ψ s' = s' ψ` in `D₂ˣ` (Notation 5.15(2): `ψ s = s ψ`), `s' = -s`, `2s = 1 + ψ`. -/
theorem psi_mul_neg_s (x : (hondaMaximalOrder 3 2)ˣ)
    (hx : 2 * ((x : hondaMaximalOrder 3 2) :
      Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))) = 1 + g24Psi ζ)
    (y : (hondaDivisionAlgebra 3 2)ˣ)
    (hy : ((y : hondaDivisionAlgebra 3 2) :
      Matrix (Fin 2) (Fin 2) (FractionRing (WittVector 3 (GaloisField 3 2)))) =
      RingHom.mapMatrix (algebraMap (WittVector 3 (GaloisField 3 2))
        (FractionRing (WittVector 3 (GaloisField 3 2)))) (g24Psi ζ)) :
    y * ι (-x) = ι (-x) * y := by
  refine Units.ext <| Subtype.ext ?_
  simp only [Units.val_mul, Subring.coe_mul, hι, hy]
  rw [← map_mul, ← map_mul]
  congr 1
  simp only [Units.val_neg, NegMemClass.coe_neg, mul_neg, neg_mul, neg_inj]
  refine eq_of_two_mul_eq ?_
  rw [← mul_assoc, ← mul_assoc, show (2 : Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2)))
    * g24Psi ζ = g24Psi ζ * 2 from (Commute.ofNat_left _ _).eq, mul_assoc, hx, mul_add, add_mul,
    mul_one, one_mul]

/-- `ψ t = t³ ψ` in `D₂ˣ` (Notation 5.15(2): `t ψ = ψ t³`), `t = ω²`. -/
theorem psi_mul_omega_sq (t : (hondaMaximalOrder 3 2)ˣ)
    (ht : ((t : hondaMaximalOrder 3 2) : Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))) =
      hondaFrobeniusDiag 3 2 (WittVector.teichmuller 3 (ζ : GaloisField 3 2)) ^ 2)
    (y : (hondaDivisionAlgebra 3 2)ˣ)
    (hy : ((y : hondaDivisionAlgebra 3 2) :
      Matrix (Fin 2) (Fin 2) (FractionRing (WittVector 3 (GaloisField 3 2)))) =
      RingHom.mapMatrix (algebraMap (WittVector 3 (GaloisField 3 2))
        (FractionRing (WittVector 3 (GaloisField 3 2)))) (g24Psi ζ)) :
    y * ι t = ι t ^ 3 * y := by
  refine Units.ext <| Subtype.ext ?_
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Subring.coe_mul, SubmonoidClass.coe_pow,
    hι, hy, ht]
  rw [← map_pow, ← map_mul, ← map_mul]
  congr 1
  have key (T : Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2)))
      (h1 : g24Psi ζ * T = -(T * g24Psi ζ)) (h2 : T * T = -1) :
      g24Psi ζ * T = T ^ 3 * g24Psi ζ := by
    rw [h1, pow_succ, pow_two, h2, neg_one_mul, neg_mul]
  exact key _ (g24Psi_mul_omega_sq ζ) (omega_sq_mul_self ζ.2)

/-- `[ψ]` is not a power of `[t]` in `D₂ˣ/⟨ξ²⟩`, `t = ω²`: `ψ` has zero diagonal and nonzero
`(0, 1)` entry, the powers of `t` are diagonal and the elements of `⟨ξ²⟩` scalar. -/
theorem psi_ne_omega_sq_pow (t : (hondaMaximalOrder 3 2)ˣ)
    (ht : ((t : hondaMaximalOrder 3 2) : Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))) =
      hondaFrobeniusDiag 3 2 (WittVector.teichmuller 3 (ζ : GaloisField 3 2)) ^ 2)
    (y : (hondaDivisionAlgebra 3 2)ˣ)
    (hy : ((y : hondaDivisionAlgebra 3 2) :
      Matrix (Fin 2) (Fin 2) (FractionRing (WittVector 3 (GaloisField 3 2)))) =
      RingHom.mapMatrix (algebraMap (WittVector 3 (GaloisField 3 2))
        (FractionRing (WittVector 3 (GaloisField 3 2)))) (g24Psi ζ)) (m : ℕ) :
    (y : hondaStabilizerModel 3 2) ≠ (ι t : hondaStabilizerModel 3 2) ^ m := by
  intro h
  rw [← QuotientGroup.mk_pow, ← map_pow] at h
  obtain ⟨k, hk⟩ := exists_zpow_of_mem_normalClosure 3 (QuotientGroup.eq.1 h.symm)
  have hmat : ((y : hondaDivisionAlgebra 3 2) :
      Matrix (Fin 2) (Fin 2) (FractionRing (WittVector 3 (GaloisField 3 2)))) =
      ((ι (t ^ m) : hondaDivisionAlgebra 3 2) :
        Matrix (Fin 2) (Fin 2) (FractionRing (WittVector 3 (GaloisField 3 2)))) *
      ((((ι (t ^ m))⁻¹ * y : (hondaDivisionAlgebra 3 2)ˣ) : hondaDivisionAlgebra 3 2) :
        Matrix (Fin 2) (Fin 2) (FractionRing (WittVector 3 (GaloisField 3 2)))) := by
    rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel_left]
  rw [hk, hy, hι] at hmat
  have hdiag : (((t : hondaMaximalOrder 3 2) :
      Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))) ^ m) 0 1 = 0 := by
    rw [ht, ← pow_mul, hondaFrobeniusDiag,
      Matrix.diagonal_pow, Matrix.diagonal_apply_ne _ (by decide)]
  have h01 := congrFun₂ hmat 0 1
  simp [Matrix.scalar_apply, Matrix.mul_diagonal, hdiag, g24Psi_apply_zero_one] at h01
  exact teichmuller_ne_zero ζ.2 h01

/-- `G₂₄ = ⟨[s'], [t], [ψ]⟩` in `D₂ˣ/⟨ξ²⟩`: the generators `s`, `t`, `ψ` of `g24`, with
`s = t²s'`. -/
theorem g24_eq_closure (x : (hondaMaximalOrder 3 2)ˣ)
    (hx : 2 * ((x : hondaMaximalOrder 3 2) :
      Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))) = 1 + g24Psi ζ)
    (t : (hondaMaximalOrder 3 2)ˣ)
    (ht : ((t : hondaMaximalOrder 3 2) : Matrix (Fin 2) (Fin 2) (WittVector 3 (GaloisField 3 2))) =
      hondaFrobeniusDiag 3 2 (WittVector.teichmuller 3 (ζ : GaloisField 3 2)) ^ 2)
    (htt : t ^ 2 = -1) (y : (hondaDivisionAlgebra 3 2)ˣ)
    (hy : ((y : hondaDivisionAlgebra 3 2) :
      Matrix (Fin 2) (Fin 2) (FractionRing (WittVector 3 (GaloisField 3 2)))) =
      RingHom.mapMatrix (algebraMap (WittVector 3 (GaloisField 3 2))
        (FractionRing (WittVector 3 (GaloisField 3 2)))) (g24Psi ζ)) :
    g24 ζ = Subgroup.closure {((ι (-x) : (hondaDivisionAlgebra 3 2)ˣ) : hondaStabilizerModel 3 2),
      ((ι t : (hondaDivisionAlgebra 3 2)ˣ) : hondaStabilizerModel 3 2),
      (y : hondaStabilizerModel 3 2)} := by
  have hxg : ((ι x : (hondaDivisionAlgebra 3 2)ˣ) : hondaStabilizerModel 3 2) ∈ g24 ζ :=
    Subgroup.mem_map_of_mem _ (Subgroup.subset_closure ⟨_, Or.inl hx, (hι x).symm⟩)
  have htg : ((ι t : (hondaDivisionAlgebra 3 2)ˣ) : hondaStabilizerModel 3 2) ∈ g24 ζ :=
    Subgroup.mem_map_of_mem _
      (Subgroup.subset_closure ⟨_, Or.inr (Or.inl rfl), by rw [hι, ht]⟩)
  have hyg : (y : hondaStabilizerModel 3 2) ∈ g24 ζ := Subgroup.mem_map_of_mem _
    (Subgroup.subset_closure ⟨_, Or.inr (Or.inr rfl), hy.symm⟩)
  have hxt : ι x = ι t ^ 2 * ι (-x) := by rw [← map_pow, ← map_mul, htt, neg_one_mul, neg_neg]
  apply le_antisymm
  · rw [g24, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨u, ⟨Y, hY, hYu⟩, rfl⟩
    rcases hY with hY | hY | hY
    · have hu : u = ι t ^ 2 * ι (-x) := by
        rw [← hxt]
        exact Units.ext <| Subtype.ext <| hYu.symm.trans <| by
          rw [hι, eq_of_two_mul_eq (hY.trans hx.symm)]
      rw [SetLike.mem_coe, QuotientGroup.mk'_apply, hu, QuotientGroup.mk_mul, QuotientGroup.mk_pow]
      exact mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
        (Subgroup.subset_closure (by simp))
    · have hu : u = ι t := Units.ext <| Subtype.ext <| hYu.symm.trans <| by rw [hY, hι, ht]
      rw [SetLike.mem_coe, QuotientGroup.mk'_apply, hu]
      exact Subgroup.subset_closure (by simp)
    · have hu : u = y := Units.ext <| Subtype.ext <| hYu.symm.trans <| by rw [hY, hy]
      rw [SetLike.mem_coe, QuotientGroup.mk'_apply, hu]
      exact Subgroup.subset_closure (by simp)
  · rw [Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl)
    · have hmem := mul_mem (pow_mem htg 2) hxg
      rwa [← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul, ← map_pow, ← map_mul, htt,
        neg_one_mul] at hmem
    · exact htg
    · exact hyg

end G24

/-- `|G₂₄| = 24`: in `D₂ˣ/⟨ξ²⟩`, `G₂₄ = ⟨[s'], [t], [ψ]⟩` with `[s']` of
order 3, `[t]` of order 4, `[ψ]² = [t]²`, `[t][s'] = [s']²[t]`, `[ψ][s'] = [s'][ψ]`,
`[ψ][t] = [t]³[ψ]` and `[ψ] ∉ ⟨[t]⟩`. So `⟨[t], [ψ]⟩ ≅ Q₈`, and the elements of `G₂₄` are
`[s']ⁱ[t]ʲ[ψ]ᵏ`, `i < 3`, `j < 4`, `k < 2`. -/
theorem card_g24 : Nat.card (g24 ζ) = 24 := by
  obtain ⟨x, t, hx, ht, -, -, h3, h4, hconj⟩ := exists_conj_omega_sq_mem_c3SemidirectC4 ζ
  obtain ⟨y, hy, -, hysq, hneg, -⟩ := exists_psi_sq_eq_neg_one_g24 ζ
  obtain ⟨ι, hι⟩ := exists_unitsMap_hondaMaximalOrder
  have htt : t ^ 2 = -1 := Units.ext <| Subtype.ext <| by
    simp only [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, ht, Units.val_neg, Units.val_one,
      NegMemClass.coe_neg, OneMemClass.coe_one]
    rw [pow_two]
    exact omega_sq_mul_self ζ.2
  have hba : t * -x = (-x) ^ 2 * t := by rw [← hconj, inv_mul_cancel_right]
  have hx3 : (-x) ^ 3 = 1 := by
    have := pow_orderOf_eq_one (-x)
    rwa [h3] at this
  have hι1 : ι (-1) = -1 := Units.ext <| Subtype.ext <| by
    rw [hι]
    simp only [Units.val_neg, Units.val_one, NegMemClass.coe_neg, OneMemClass.coe_one, map_neg,
      map_one]
  have hA : orderOf ((ι (-x) : (hondaDivisionAlgebra 3 2)ˣ) : hondaStabilizerModel 3 2) = 3 :=
    orderOf_eq_prime (by rw [← QuotientGroup.mk_pow, ← map_pow, hx3, map_one, QuotientGroup.mk_one])
      (neg_s_ne_one_hondaStabilizerModel ζ hι x hx)
  have hB2 : ((ι t : (hondaDivisionAlgebra 3 2)ˣ) : hondaStabilizerModel 3 2) ^ 2 =
      ((-1 : (hondaDivisionAlgebra 3 2)ˣ) : hondaStabilizerModel 3 2) := by
    rw [← QuotientGroup.mk_pow, ← map_pow, htt, hι1]
  have hB : orderOf ((ι t : (hondaDivisionAlgebra 3 2)ˣ) : hondaStabilizerModel 3 2) = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by rw [pow_one, hB2]; exact hneg)
      (by rw [show 2 ^ (1 + 1) = 2 * 2 by rfl, pow_mul, hB2, ← QuotientGroup.mk_pow, neg_one_sq,
        QuotientGroup.mk_one])
  rw [g24_eq_closure ζ hι x hx t ht htt y hy]
  refine card_closure_triple hA hB (hysq.trans hB2.symm) ?_ ?_ ?_
    (psi_ne_omega_sq_pow ζ hι t ht y hy)
  · rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul, ← map_mul,
      ← map_pow, ← map_mul, hba]
  · rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, psi_mul_neg_s ζ hι x hx y hy]
  · rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul,
      psi_mul_omega_sq ζ hι t ht y hy]

end FormalGroup.HeightTwoSanity

