import Canon.Lemmas.ComplementaryLemmas.FormalGroup.DivisorSum
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.HazewinkelMatrix

/-!
# Integrality of the universal strict isomorphism

Hazewinkel's Corollary (19.1.17): let `f(X)` over `ℚ[U;S]` have the coefficients
`Σ_{k ∣ n} A_k(U) S_{n / k}^{(k)}` of (19.1.11), the `S` being raised to the `k`-th power. Then
there are a formal group law over `ℤ[U;S]` with logarithm `f`, and a series `α` over `ℤ[U;S]` with
`f(α(X)) = h_U(X)`. (Without the `k`-th powers there are none.)
-/

noncomputable section

open Finset MvPowerSeries

namespace ComplementaryLemmas.FunctionalEquation

open MvFormalGroup

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {p : ℕ} {m : ℕ} (χ : HazewinkelChoice)

/-- Renaming the variables carries `ℤ_(p)[V]` into `ℤ_(p)[W]`. -/
theorem rename_mem_range [Fact p.Prime] {I J : Type*} (e : I → J) {f : MvPolynomial I ℚ}
    (h : f ∈ (algebraMap (MvPolynomial I (localInt p)) (MvPolynomial I ℚ)).range) :
    MvPolynomial.rename e f ∈
      (algebraMap (MvPolynomial J (localInt p)) (MvPolynomial J ℚ)).range := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨MvPolynomial.rename e g, by
    rw [algebraMap_mvPolynomial, algebraMap_mvPolynomial, MvPolynomial.map_rename]⟩

variable (p m) in
/-- The matrices `p⁻¹ U_{pⁱ}` over `ℚ[U;S]`. -/
def strictType (i : ℕ+) : Matrix (Fin m) (Fin m)
    (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) ℚ) :=
  (hazewinkelType p m i).map (MvPolynomial.rename Sum.inl)

/-- The matrices `p⁻¹ U_{pⁱ}` multiply the ideal `(p)` into `ℤ_(p)[U;S]`. -/
theorem strictType_mul_mem [Fact p.Prime] (i : ℕ+) (j k : Fin m) :
    ∀ a ∈ (localPolynomialData p (HazewinkelIndex m ⊕ HazewinkelIndex m)).𝔞,
      strictType p m i j k *
        algebraMap (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) (localInt p))
          (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) ℚ) a ∈
      (algebraMap (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) (localInt p))
        (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) ℚ)).range := by
  intro a ha
  rw [strictType, Matrix.map_apply, hazewinkelType, Matrix.smul_apply, map_smul]
  exact inv_smul_mul_mem (rename_mem_range _ ⟨hazewinkelU _ m _ _, map_hazewinkelU _ _ _⟩) ha

/-- The series `h_U` over `ℚ[U;S]`. -/
def logUS (j : Fin m) :
    MvPowerSeries (Fin m) (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) ℚ) :=
  (hazewinkelLog m χ j).map (MvPolynomial.rename Sum.inl).toRingHom

/-- The coefficients of `h_U` over `ℚ[U;S]`. -/
theorem coeff_logUS (n : Fin m →₀ ℕ) (j : Fin m) :
    coeff n (logUS χ j) = MvPolynomial.rename Sum.inl (hazewinkelLogCoeff m χ n j) :=
  coeff_map _ _ _

/-- `h_U` satisfies the functional equation at `p` over `ℚ[U;S]`. -/
theorem isOfType_logUS [Fact p.Prime] :
    IsOfType (localPolynomialData p (HazewinkelIndex m ⊕ HazewinkelIndex m)) (strictType p m)
      (logUS χ) := by
  refine isOfType_of_coeff (fun j ↦ ?_) fun n j ↦ ?_
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_logUS, hazewinkelLogCoeff_zero, map_zero]
  · have := rename_mem_range Sum.inl (J := HazewinkelIndex m ⊕ HazewinkelIndex m)
      (hazewinkelLogCoeff_sub_mem (p := p) χ n j)
    simp only [map_sub, map_sum, map_mul, MvPolynomial.rename_expand] at this
    simpa only [coeff_logUS, strictType, Matrix.map_apply] using this

variable {f : Fin m → MvPowerSeries (Fin m)
  (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) ℚ)}

/-- The indeterminates `S(i, n)` have integral coefficients. -/
theorem hazewinkelS_mem [Fact p.Prime] (i : Fin m) (n : Fin m →₀ ℕ) : hazewinkelS ℚ m i n ∈
    (algebraMap (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) (localInt p))
      (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) ℚ)).range :=
  rename_mem_range _ ⟨hazewinkelU _ m _ _, map_hazewinkelU _ _ _⟩

/-- Hazewinkel's Lemma (19.1.15): a series with the coefficients (19.1.11) satisfies the same
functional equations as `h_U`. -/
theorem isOfType_of_coeff_eq [Fact p.Prime] (h0 : ∀ j, constantCoeff (f j) = 0)
    (hf : ∀ n, n ≠ 0 → ∀ j, coeff n (f j) = ∑ k ∈ divisorsOf n, ∑ l,
      MvPolynomial.rename Sum.inl (hazewinkelA m χ k j l) *
        MvPolynomial.expand k (hazewinkelS ℚ m l (quot k n))) :
    IsOfType (localPolynomialData p (HazewinkelIndex m ⊕ HazewinkelIndex m)) (strictType p m)
      f := by
  refine isOfType_of_coeff h0 fun n j ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · rw [coeff_zero_eq_constantCoeff_apply, h0]
    simp [zero_mem]
  · refine divisorSum_sub_mem (T := fun k ↦ (hazewinkelA m χ k).map (MvPolynomial.rename Sum.inl))
      (s := fun n l ↦ hazewinkelS ℚ m l n) (b := fun n j ↦ coeff n (f j)) (fun k j l ↦ ?_)
      (fun n l ↦ hazewinkelS_mem l n) hf hn j
    have := rename_mem_range Sum.inl (J := HazewinkelIndex m ⊕ HazewinkelIndex m)
      (hazewinkelA_sub_mem (p := p) χ k j l)
    simp only [map_sub, map_sum, map_mul, MvPolynomial.rename_expand] at this
    exact this

/-- `A_1(U)` is the identity matrix. -/
theorem hazewinkelA_one : hazewinkelA m χ 1 = 1 := by
  refine Matrix.ext fun j k ↦ ?_
  rw [hazewinkelA, Matrix.of_apply, one_smul, hazewinkelLogCoeff_single_one, Matrix.one_apply]
  split_ifs
  · exact map_one _
  · exact map_zero _

/-- A series with the coefficients (19.1.11) is `≡ X` modulo degree `2`. -/
theorem modEqDegree_of_coeff_eq (h0 : ∀ j, constantCoeff (f j) = 0)
    (hf : ∀ n, n ≠ 0 → ∀ j, coeff n (f j) = ∑ k ∈ divisorsOf n, ∑ l,
      MvPolynomial.rename Sum.inl (hazewinkelA m χ k j l) *
        MvPolynomial.expand k (hazewinkelS ℚ m l (quot k n))) (j : Fin m) :
    ModEqDegree 2 (f j) (X j) := by
  intro n hn
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [coeff_zero_X, coeff_zero_eq_constantCoeff_apply, h0]
  obtain ⟨c, rfl⟩ := exists_eq_single_one (n := n) (by
    have := Nat.pos_of_ne_zero fun h ↦ hn0 ((Finsupp.degree_eq_zero_iff n).1 h)
    omega)
  have hdiv : divisorsOf (Finsupp.single c 1) = {1} := by
    ext k
    rw [mem_divisorsOf hn0, mem_singleton]
    refine ⟨fun h ↦ Nat.dvd_one.1 (by simpa using h c), ?_⟩
    rintro rfl l
    exact one_dvd _
  have hquot : quot 1 (Finsupp.single c 1) = Finsupp.single c 1 := by
    conv_lhs => rw [← one_smul ℕ (Finsupp.single c 1), quot_smul one_ne_zero]
  rw [hf _ hn0, hdiv, sum_singleton, hquot, hazewinkelA_one]
  simp only [MvPolynomial.expand_one_apply, hazewinkelS, hazewinkelU_single_one, Matrix.one_apply,
    coeff_X, Finsupp.single_left_inj one_ne_zero]
  simp [eq_comm]

/-- Hazewinkel's Corollary (19.1.17): a series with the coefficients (19.1.11) is the logarithm of a
commutative formal group law over `ℤ[U;S]`. -/
theorem exists_law_of_coeff_eq (h0 : ∀ j, constantCoeff (f j) = 0)
    (hf : ∀ n, n ≠ 0 → ∀ j, coeff n (f j) = ∑ k ∈ divisorsOf n, ∑ l,
      MvPolynomial.rename Sum.inl (hazewinkelA m χ k j l) *
        MvPolynomial.expand k (hazewinkelS ℚ m l (quot k n))) :
    ∃ F : MvFormalGroup (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) ℤ) m, F.IsComm ∧
      ∀ i, (f i).subst (fun j ↦ (F.toFun j).map (MvPolynomial.map (Int.castRingHom ℚ))) =
        (f i).subst (fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin m) _)) +
          (f i).subst (fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin m) _)) := by
  have hlin := modEqDegree_of_coeff_eq χ h0 hf
  obtain ⟨F, hF, -, h⟩ := exists_mvFormalGroup_of_lawOfLog
    (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective) hlin
    fun i e ↦ mem_range_map_intCast fun p _ ↦ (isOfType_of_coeff_eq (p := p) χ h0
      hf).coeff_lawOfLog_mem strictType_mul_mem hlin i e
  exact ⟨F, hF, h⟩

/-- Hazewinkel's Corollary (19.1.17): for a series `f` with the coefficients (19.1.11) there is a
series `α(X) ≡ X` over `ℤ[U;S]` with `f(α(X)) = h_U(X)`. -/
theorem exists_iso_of_coeff_eq (h0 : ∀ j, constantCoeff (f j) = 0)
    (hf : ∀ n, n ≠ 0 → ∀ j, coeff n (f j) = ∑ k ∈ divisorsOf n, ∑ l,
      MvPolynomial.rename Sum.inl (hazewinkelA m χ k j l) *
        MvPolynomial.expand k (hazewinkelS ℚ m l (quot k n))) :
    ∃ α : Fin m → MvPowerSeries (Fin m)
        (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) ℤ),
      (∀ i, coeff 0 (α i) = 0) ∧
        ∀ i, (f i).subst (fun j ↦ (α j).map (MvPolynomial.map (Int.castRingHom ℚ))) =
          (hazewinkelLog m χ i).map (MvPolynomial.rename Sum.inl).toRingHom := by
  have hlin := modEqDegree_of_coeff_eq χ h0 hf
  have hinj := MvPolynomial.map_injective (σ := HazewinkelIndex m ⊕ HazewinkelIndex m)
    (Int.castRingHom ℚ) Int.cast_injective
  have hg0 (j : Fin m) : constantCoeff (logUS χ j) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_logUS, hazewinkelLogCoeff_zero, map_zero]
  have hmem (i : Fin m) (e : Fin m →₀ ℕ) :
      coeff e ((FormalAModule.compInv f i).subst (logUS χ)) ∈
        (MvPolynomial.map (σ := HazewinkelIndex m ⊕ HazewinkelIndex m) (Int.castRingHom ℚ)).range :=
    mem_range_map_intCast fun p _ ↦ (isOfType_of_coeff_eq (p := p) χ h0
      hf).coeff_compInv_subst_mem strictType_mul_mem hlin (isOfType_logUS χ) i e
  obtain ⟨α, hα⟩ : ∃ α : Fin m → MvPowerSeries (Fin m)
      (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) ℤ), ∀ i,
      (α i).map (MvPolynomial.map (Int.castRingHom ℚ)) =
        (FormalAModule.compInv f i).subst (logUS χ) :=
    ⟨fun i e ↦ (hmem i e).choose, fun i ↦ MvPowerSeries.ext fun e ↦ (hmem i e).choose_spec⟩
  refine ⟨α, fun i ↦ hinj ?_, fun i ↦ ?_⟩
  · rw [← coeff_map, hα, map_zero, coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_compInv_subst hlin hg0 i
  · rw [funext hα, subst_compInv_subst hlin hg0]
    rfl

end ComplementaryLemmas.FunctionalEquation
