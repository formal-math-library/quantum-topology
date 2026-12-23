import Canon.CategoryTheory.Monoidal.Fusion.ModularData.Galois

noncomputable section

open Matrix

namespace GaloisSanity

/-- The one-point label set. -/
def unitLabels : LabelSet Unit := ⟨(), id, fun _ => rfl, rfl⟩

/-- The trivial rank-one modular fusion rule `N₀ = (1)`, `S̃ = (1)`. -/
def trivialRule : ModularFusionRule unitLabels where
  N _ := 1
  sTilde := 1
  sTilde_unit_unit := rfl
  sTilde_dual _ _ := by simp
  sTilde_ne_zero _ := by simp
  isSymm := isSymm_one
  unitary := by
    convert (unitaryGroup Unit ℂ).one_mem
    simp
  verlinde _ := by
    ext i j
    simp

/-- The rank-one modular symbol `S = (σ)`, `T = (1)`, for `σ² = 1`. -/
def rankOneSymbol (σ : ℂ) (hσ : σ ^ 2 = 1) : ModularSymbol unitLabels where
  toModularFusionRule := trivialRule
  S := σ • 1
  T := 1
  sTilde_eq := by
    have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
    ext i j
    simp [trivialRule, unitLabels, hσ0]
  N_nat _ _ _ := ⟨1, by simp [trivialRule]⟩
  isDiag_T := isDiag_one
  T_unit := by simp
  modular_rel := by
    ext i j
    simp [trivialRule, unitLabels, smul_pow]
    ring
  S_sq := by
    ext i j
    simp [smul_pow, hσ, LabelSet.chargeConjugation, unitLabels]
  norm_T _ := by simp
  T_dual _ := rfl

theorem trivialRule_totalQuantumOrder : trivialRule.totalQuantumOrder = 1 := by
  simp [ModularFusionRule.totalQuantumOrder, ModularFusionRule.globalQuantumDim,
    ModularFusionRule.quantumDim, trivialRule, unitLabels]

/-- The label set `ℤ/2`, every label self-dual. -/
def z2Labels : LabelSet (Fin 2) where
  unit := 0
  dual := id
  dual_involutive _ := rfl
  dual_unit := rfl

/-- The semion `S̃ = [[1, 1], [1, -1]]`. -/
def semS : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]

/-- The `ℤ/2` fusion matrices over `ℚ`. -/
def z2NQ : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ := fun i j k => if k = i + j then 1 else 0

theorem semS_mul_self : semS * semS = (2 : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [semS, mul_apply, Fin.sum_univ_two] <;> norm_num

theorem star_semS : star semS = semS := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [semS, star_apply]

theorem sqrt_two_inv_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2 = 1 := by
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = (1 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  exact_mod_cast hr

theorem semS_D : (Real.sqrt (∑ i, semS i z2Labels.unit ^ 2).re : ℂ)⁻¹ =
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rw [Complex.ofReal_inv]
  congr 3
  simp [semS, Fin.sum_univ_two, z2Labels]
  norm_num

/-- The semion modular fusion rule `(N; S̃)` on `ℤ/2`. -/
def semionRule : ModularFusionRule z2Labels where
  N := z2NQ
  sTilde := semS
  sTilde_unit_unit := by simp [semS, z2Labels]
  sTilde_dual i j := by fin_cases i <;> fin_cases j <;> simp [semS, z2Labels]
  sTilde_ne_zero i := by fin_cases i <;> simp [semS, z2Labels]
  isSymm := IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
  unitary := by
    rw [semS_D, mem_unitaryGroup_iff', star_smul, star_semS, Complex.star_def,
      Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, semS_mul_self, smul_smul,
      smul_smul, sqrt_two_inv_sq, one_smul]
  verlinde i := by
    ext j l
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [z2NQ, semS, z2Labels, mul_apply, Fin.sum_univ_two]

theorem semionRule_totalQuantumOrder : semionRule.totalQuantumOrder = Real.sqrt 2 := by
  simp only [ModularFusionRule.totalQuantumOrder, ModularFusionRule.globalQuantumDim,
    ModularFusionRule.quantumDim]
  congr 1
  simp [semionRule, semS, Fin.sum_univ_two, z2Labels]
  norm_num

/-- The semion `T = diag(1, i)`. -/
def semT : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, Complex.I]

theorem semS_mul_semT : semS * semT = !![1, Complex.I; 1, -Complex.I] := by
  ext i j
  simp only [mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [semS, semT]

theorem semS_mul_semT_cube : (semS * semT) ^ 3 = (2 + 2 * Complex.I) • 1 := by
  rw [pow_three, semS_mul_semT, mul_fin_two, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] <;> norm_num

/-- The semion modular symbol `S = 2^{-1/2} S̃`, `T = diag(1, i)`. -/
def semionSymbol : ModularSymbol z2Labels where
  toModularFusionRule := semionRule
  S := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • semS
  T := semT
  sTilde_eq := by
    show semS = _
    rw [smul_smul]
    simp [semS, z2Labels]
  N_nat i j l := ⟨if l = i + j then 1 else 0, by simp only [semionRule, z2NQ]; split_ifs <;> simp⟩
  isDiag_T := isDiag_diagonal _
  T_unit := by simp [semT, z2Labels]
  modular_rel := by
    show ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • semS * semT) ^ 3 =
      ((∑ i, semT i i * semS i 0 ^ 2) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • semS) 0 0) •
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • semS) ^ 2
    rw [Matrix.smul_mul, smul_pow, smul_pow, semS_mul_semT_cube, sq semS, semS_mul_self,
      smul_smul, smul_smul, smul_smul]
    congr 1
    simp [semS, semT, Fin.sum_univ_two]
    ring
  S_sq := by
    rw [smul_pow, sq semS, semS_mul_self, smul_smul, sq, sqrt_two_inv_sq, one_smul]
    ext i j
    simp [LabelSet.chargeConjugation, z2Labels, one_apply]
    by_cases h : i = j <;> simp [h]
  norm_T i := by fin_cases i <;> simp [semT]
  T_dual _ := rfl

theorem semionSymbol_twist_one : semionSymbol.twist 1 = Complex.I := by
  simp [ModularSymbol.twist, semionSymbol, semT]

/-- `i` is not rational. -/
theorem I_notMem_bot : Complex.I ∉ (⊥ : IntermediateField ℚ ℂ) := by
  intro h
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp h
  have := congrArg Complex.im hq
  simp at this

/-- A subfield of `ℂ` equal to `ℚ` has only the identity automorphism. -/
theorem subsingleton_algEquiv_of_eq_bot (K : IntermediateField ℚ ℂ) (hK : K = ⊥) :
    Subsingleton (K ≃ₐ[ℚ] K) := by
  refine ⟨fun f g => AlgEquiv.ext fun x => ?_⟩
  have hx' : (x : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) := hK ▸ x.2
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hx'
  have hx : x = algebraMap ℚ K q := Subtype.ext hq.symm
  rw [hx, AlgEquiv.commutes, AlgEquiv.commutes]

/-- The semion eigenvalues `s̃_{ia} / s̃_{0a}` are `±1`, so its eigenvalue field is `ℚ`. -/
theorem semionRule_eigenvalueField : semionRule.eigenvalueField = ⊥ := by
  rw [ModularFusionRule.eigenvalueField, IntermediateField.adjoin_eq_bot_iff]
  rintro _ ⟨⟨i, a⟩, rfl⟩
  fin_cases i <;> fin_cases a <;> simp [semionRule, semS, z2Labels]

/-- Every quantum dimension `d_a = λ_{a0}` lies in the eigenvalue field. -/
theorem quantumDim_mem_eigenvalueField {L : Type*} [Fintype L] [DecidableEq L] {Λ : LabelSet L}
    (F : ModularFusionRule Λ) (a : L) : F.quantumDim a ∈ F.eigenvalueField := by
  have h : F.sTilde a Λ.unit / F.sTilde Λ.unit Λ.unit = F.quantumDim a := by
    rw [F.sTilde_unit_unit, div_one]; rfl
  rw [← h]
  exact IntermediateField.subset_adjoin ℚ _ ⟨(a, Λ.unit), rfl⟩

/-- The semion fusion rule has trivial Galois group. -/
theorem semionRule_galoisGroup_subsingleton : Subsingleton semionRule.galoisGroup :=
  subsingleton_algEquiv_of_eq_bot _ semionRule_eigenvalueField

/-- Rank one: `K_N = ℚ(1, D = 1, θ₀ = 1) = ℚ`. -/
theorem rankOneSymbol_galoisField (σ : ℂ) (hσ : σ ^ 2 = 1) :
    (rankOneSymbol σ hσ).galoisField = ⊥ := by
  rw [ModularSymbol.galoisField, IntermediateField.adjoin_eq_bot_iff]
  rintro x ((⟨⟨⟨⟩, ⟨⟩⟩, rfl⟩ | hx) | ⟨⟨⟩, rfl⟩)
  · simp [rankOneSymbol, trivialRule]
  · rw [Set.mem_singleton_iff] at hx
    have hD : (rankOneSymbol σ hσ).totalQuantumOrder = 1 := trivialRule_totalQuantumOrder
    rw [hx, hD]
    simp
  · simp [ModularSymbol.twist, rankOneSymbol]

/-- Rank one: the Galois group of the modular data is trivial. -/
theorem rankOneSymbol_galoisGroup_subsingleton (σ : ℂ) (hσ : σ ^ 2 = 1) :
    Subsingleton (rankOneSymbol σ hσ).galoisGroup :=
  subsingleton_algEquiv_of_eq_bot _ (rankOneSymbol_galoisField σ hσ)

/-- The semion Galois field contains `D = √2`. -/
theorem semionSymbol_sqrt_two_mem : ((Real.sqrt 2 : ℝ) : ℂ) ∈ semionSymbol.galoisField := by
  have h : semionSymbol.totalQuantumOrder = Real.sqrt 2 := semionRule_totalQuantumOrder
  rw [← h]
  exact IntermediateField.subset_adjoin ℚ _ (Set.mem_union_left _ (Set.mem_union_right _ rfl))

/-- The semion Galois field contains `θ₁ = i`. -/
theorem semionSymbol_I_mem : Complex.I ∈ semionSymbol.galoisField := by
  rw [← semionSymbol_twist_one]
  exact IntermediateField.subset_adjoin ℚ _ (Set.mem_union_right _ ⟨1, rfl⟩)

/-- The semion Galois field is not `ℚ`, although its eigenvalue field is. -/
theorem semionSymbol_galoisField_ne_bot : semionSymbol.galoisField ≠ ⊥ := fun h =>
  I_notMem_bot (h ▸ semionSymbol_I_mem)

/-- Rank one: the conductor of `K_N = ℚ` is `1`. -/
theorem rankOneSymbol_conductor (σ : ℂ) (hσ : σ ^ 2 = 1) : (rankOneSymbol σ hσ).conductor = 1 := by
  have h1 : 1 ∈ {m : ℕ | 0 < m ∧ (rankOneSymbol σ hσ).galoisField ≤
      IntermediateField.adjoin ℚ {z : ℂ | z ^ m = 1}} :=
    ⟨one_pos, by rw [rankOneSymbol_galoisField]; exact bot_le⟩
  apply le_antisymm (csInf_le (OrderBot.bddBelow _) h1)
  exact le_csInf ⟨1, h1⟩ fun m hm => hm.1

/-- The semion Galois field `ℚ(i, √2)` lies in `ℚ(ζ₈)`: `ζ = (1 + i)/√2`, `i = ζ²`,
`√2 = ζ (1 - ζ²)`. -/
theorem semionSymbol_galoisField_le :
    semionSymbol.galoisField ≤ IntermediateField.adjoin ℚ {z : ℂ | z ^ 8 = 1} := by
  have h0 : Real.sqrt 2 ≠ 0 := by positivity
  have hss : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hsa : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ h0
  set K8 := IntermediateField.adjoin ℚ {z : ℂ | z ^ 8 = 1}
  set a : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hζ2 : ((1 + Complex.I) * a) ^ 2 = Complex.I := by
    linear_combination Complex.I * sqrt_two_inv_sq + a ^ 2 * Complex.I_sq
  have hζ : (1 + Complex.I) * a ∈ K8 := IntermediateField.subset_adjoin ℚ _ (by
    show ((1 + Complex.I) * a) ^ 8 = 1
    rw [show 8 = 2 * 4 from rfl, pow_mul, hζ2, Complex.I_pow_four])
  have hI : Complex.I ∈ K8 := hζ2 ▸ pow_mem hζ 2
  have hs : s ∈ K8 := by
    have e : s = (1 + Complex.I) * a * (1 - ((1 + Complex.I) * a) ^ 2) := by
      rw [hζ2]; linear_combination a * hss - s * hsa + a * Complex.I_sq
    rw [e]
    exact mul_mem hζ (sub_mem (one_mem _) (pow_mem hζ 2))
  rw [ModularSymbol.galoisField, IntermediateField.adjoin_le_iff]
  rintro x ((⟨⟨i, j⟩, rfl⟩ | hx) | ⟨i, rfl⟩)
  · fin_cases i <;> fin_cases j <;> simp [semionSymbol, semionRule, semS]
  · rw [Set.mem_singleton_iff] at hx
    have hD : semionSymbol.totalQuantumOrder = Real.sqrt 2 := semionRule_totalQuantumOrder
    rw [hx, hD]
    exact hs
  · fin_cases i <;> simp [ModularSymbol.twist, semionSymbol, semT, hI]

/-- The semion conductor lies in `(1, 8]` (it is `8`; excluding `2, …, 7` needs the degrees of
cyclotomic fields). -/
theorem semionSymbol_conductor : 1 < semionSymbol.conductor ∧ semionSymbol.conductor ≤ 8 := by
  have h8 : 8 ∈ {m : ℕ | 0 < m ∧ semionSymbol.galoisField ≤
      IntermediateField.adjoin ℚ {z : ℂ | z ^ m = 1}} := ⟨by norm_num, semionSymbol_galoisField_le⟩
  refine ⟨?_, csInf_le (OrderBot.bddBelow _) h8⟩
  have hmem : 0 < semionSymbol.conductor ∧ semionSymbol.galoisField ≤
      IntermediateField.adjoin ℚ {z : ℂ | z ^ semionSymbol.conductor = 1} := csInf_mem ⟨8, h8⟩
  by_contra hc
  have h1 : semionSymbol.conductor = 1 := by omega
  have hle := hmem.2
  rw [h1] at hle
  have hbot : IntermediateField.adjoin ℚ {z : ℂ | z ^ 1 = 1} ≤ ⊥ := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    change z ^ 1 = 1 at hz
    rw [pow_one] at hz
    rw [hz]
    exact one_mem _
  exact I_notMem_bot (hbot (hle semionSymbol_I_mem))

/-- Rank one: `ν₀ = 1`. -/
theorem rankOneSymbol_frobeniusSchurIndicator (σ : ℂ) (hσ : σ ^ 2 = 1) :
    (rankOneSymbol σ hσ).frobeniusSchurIndicator () = 1 := by
  simp [ModularSymbol.frobeniusSchurIndicator, ModularFusionRule.globalQuantumDim,
    ModularFusionRule.quantumDim, ModularSymbol.twist, rankOneSymbol, trivialRule, unitLabels]

/-- The semion label is self-dual with `ν₁ = -1`. -/
theorem semionSymbol_frobeniusSchurIndicator_one :
    semionSymbol.frobeniusSchurIndicator 1 = -1 := by
  simp [ModularSymbol.frobeniusSchurIndicator, ModularFusionRule.globalQuantumDim,
    ModularFusionRule.quantumDim, ModularSymbol.twist, semionSymbol, semionRule, semS, semT,
    z2NQ, z2Labels, Fin.sum_univ_two]
  norm_num

/-- The semion unit has `ν₀ = 1`. -/
theorem semionSymbol_frobeniusSchurIndicator_zero :
    semionSymbol.frobeniusSchurIndicator 0 = 1 := by
  simp [ModularSymbol.frobeniusSchurIndicator, ModularFusionRule.globalQuantumDim,
    ModularFusionRule.quantumDim, ModularSymbol.twist, semionSymbol, semionRule, semS, semT,
    z2NQ, z2Labels, Fin.sum_univ_two]

/-- Rank one with `S = (1)`: `D₊ s₀₀ = 1`, `c = 0`. -/
theorem rankOneSymbol_topologicalCentralCharge :
    (rankOneSymbol 1 (by norm_num)).topologicalCentralCharge = ((0 : ℝ) : AddCircle (8 : ℝ)) := by
  have h : (∑ i, (rankOneSymbol 1 (by norm_num)).twist i *
      (rankOneSymbol 1 (by norm_num)).quantumDim i ^ 2) *
      (rankOneSymbol 1 (by norm_num)).S unitLabels.unit unitLabels.unit = 1 := by
    simp [ModularSymbol.twist, ModularFusionRule.quantumDim, rankOneSymbol, trivialRule,
      unitLabels]
  rw [ModularSymbol.topologicalCentralCharge, h, Complex.arg_one, mul_zero]

/-- Rank one with `S = (-1)` (the other root `D = -1`): `D₊ s₀₀ = -1`, `c = 4`. -/
theorem rankOneSymbol_neg_topologicalCentralCharge :
    (rankOneSymbol (-1) (by norm_num)).topologicalCentralCharge = ((4 : ℝ) : AddCircle (8 : ℝ)) := by
  have h : (∑ i, (rankOneSymbol (-1) (by norm_num)).twist i *
      (rankOneSymbol (-1) (by norm_num)).quantumDim i ^ 2) *
      (rankOneSymbol (-1) (by norm_num)).S unitLabels.unit unitLabels.unit = -1 := by
    simp [ModularSymbol.twist, ModularFusionRule.quantumDim, rankOneSymbol, trivialRule,
      unitLabels]
  rw [ModularSymbol.topologicalCentralCharge, h, Complex.arg_neg_one,
    div_mul_cancel₀ _ Real.pi_ne_zero]

/-- The semion: `D₊ s₀₀ = (1 + i)/√2 = e^{iπ/4}`, `c = 1`. -/
theorem semionSymbol_topologicalCentralCharge :
    semionSymbol.topologicalCentralCharge = ((1 : ℝ) : AddCircle (8 : ℝ)) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : Real.sqrt 2 ≠ 0 := by positivity
  have hr : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := eq_div_of_mul_eq two_ne_zero (by
    rw [mul_comm, ← div_eq_mul_inv, div_eq_iff h0, hs])
  have hD : (∑ i, semionSymbol.twist i * semionSymbol.quantumDim i ^ 2) *
      semionSymbol.S z2Labels.unit z2Labels.unit =
      Complex.cos ((Real.pi / 4 : ℝ) : ℂ) + Complex.sin ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      ← hr]
    simp [ModularSymbol.twist, ModularFusionRule.quantumDim, semionSymbol, semionRule, semS, semT,
      z2Labels, Fin.sum_univ_two]
    ring
  have hθ : Real.pi / 4 ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [ModularSymbol.topologicalCentralCharge, hD, Complex.arg_cos_add_sin_mul_I hθ,
    div_mul_div_comm, mul_comm (4 : ℝ) Real.pi, div_self (by positivity)]

/-- If every generator of `ℚ(S) ⊆ ℂ` has its complex conjugate in `ℚ(S)`, then `ℚ(S)` is closed
under complex conjugation. -/
theorem conj_mem_adjoin (S : Set ℂ)
    (hS : ∀ x ∈ S, (starRingEnd ℂ) x ∈ IntermediateField.adjoin ℚ S) :
    ∀ x ∈ IntermediateField.adjoin ℚ S, (starRingEnd ℂ) x ∈ IntermediateField.adjoin ℚ S := by
  intro x hx
  have hle : (IntermediateField.adjoin ℚ S).map (starRingEnd ℂ).toRatAlgHom ≤
      IntermediateField.adjoin ℚ S := by
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    exact hS y hy
  exact hle (by rw [IntermediateField.mem_map]; exact ⟨x, hx, rfl⟩)

/-- A subfield of `ℂ` containing `i` and closed under complex conjugation has a non-identity
automorphism over `ℚ`: the restriction of complex conjugation, which sends `i` to `-i`. -/
theorem nontrivial_algEquiv_of_conj_mem (K : IntermediateField ℚ ℂ)
    (hK : ∀ x ∈ K, (starRingEnd ℂ) x ∈ K) (hI : Complex.I ∈ K) :
    Nontrivial (K ≃ₐ[ℚ] K) := by
  set c : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom with hc
  have hmap : K.map c = K := by
    apply le_antisymm
    · intro y hy
      rw [IntermediateField.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact hK x hx
    · intro x hx
      rw [IntermediateField.mem_map]
      exact ⟨(starRingEnd ℂ) x, hK x hx, by simp [c]⟩
  refine ⟨⟨(IntermediateField.equivMap K c).trans (IntermediateField.equivOfEq hmap), 1, ?_⟩⟩
  intro h
  have h' := congrArg (fun σ : K ≃ₐ[ℚ] K => ((σ ⟨Complex.I, hI⟩ : K) : ℂ)) h
  change (starRingEnd ℂ) Complex.I = Complex.I at h'
  have h'' := congrArg Complex.im h'
  rw [Complex.conj_I] at h''
  norm_num at h''

/-- The label set `ℤ/4`, with dual `j ↦ -j`. -/
def z4Labels : LabelSet (Fin 4) where
  unit := 0
  dual := ![0, 3, 2, 1]
  dual_involutive i := by fin_cases i <;> rfl
  dual_unit := rfl

/-- The `ℤ/4` character table `S̃_{jk} = i^{jk}`. -/
def z4S : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 1, 1, 1; 1, Complex.I, -1, -Complex.I; 1, -1, 1, -1; 1, -Complex.I, -1, Complex.I]

/-- The `ℤ/4` fusion matrices over `ℚ`, `n^k_{i,j} = [k = i + j]`. -/
def z4NQ : Fin 4 → Matrix (Fin 4) (Fin 4) ℚ := fun i j k => if k = i + j then 1 else 0

theorem z4S_D : (Real.sqrt (∑ i, z4S i z4Labels.unit ^ 2).re : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
  have h : (∑ i, z4S i z4Labels.unit ^ 2).re = 2 ^ 2 := by
    simp [z4S, z4Labels, Fin.sum_univ_four]
    norm_num
  rw [h, Real.sqrt_sq (by norm_num), Complex.ofReal_inv]

theorem star_z4S_mul : star z4S * z4S = (4 : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [z4S, mul_apply, Fin.sum_univ_four, star_apply, one_apply] <;>
    norm_num

/-- The pointed modular fusion rule on `ℤ/4`: `N_i N_j = N_{i+j}`, `S̃_{jk} = i^{jk}`. Its
eigenvalues `s̃_{ia} / s̃_{0a}` are the fourth roots of unity. -/
def z4Rule : ModularFusionRule z4Labels where
  N := z4NQ
  sTilde := z4S
  sTilde_unit_unit := by simp [z4S, z4Labels]
  sTilde_dual i j := by
    fin_cases i <;> fin_cases j <;> simp [z4S, z4Labels]
  sTilde_ne_zero i := by fin_cases i <;> simp [z4S, z4Labels]
  isSymm := IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
  unitary := by
    rw [z4S_D, mem_unitaryGroup_iff', star_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, star_z4S_mul, smul_smul, smul_smul]
    convert one_smul ℂ (1 : Matrix (Fin 4) (Fin 4) ℂ) using 2
    push_cast
    norm_num
  verlinde i := by
    ext j l
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [z4NQ, z4S, z4Labels, mul_apply, Fin.sum_univ_four]

/-- The eigenvalue field of the `ℤ/4` fusion rule is `ℚ(i)`, not the fallback `⊥ = ℚ`: its
eigenvalues are `±1, ±i`. Catalogue: qt-def-galois-group-of-a-modular-fusion-rule. -/
theorem z4Rule_eigenvalueField :
    z4Rule.eigenvalueField = IntermediateField.adjoin ℚ {Complex.I} ∧
      z4Rule.eigenvalueField ≠ ⊥ := by
  have hI : Complex.I ∈ z4Rule.eigenvalueField := by
    have h : z4Rule.sTilde 1 1 / z4Rule.sTilde z4Labels.unit 1 = Complex.I := by
      simp [z4Rule, z4S, z4Labels]
    rw [← h]
    exact IntermediateField.subset_adjoin ℚ _ ⟨(1, 1), rfl⟩
  refine ⟨le_antisymm ?_ ?_, fun h => I_notMem_bot (h ▸ hI)⟩
  · have hI' : Complex.I ∈ IntermediateField.adjoin ℚ {Complex.I} :=
      IntermediateField.mem_adjoin_simple_self ℚ _
    rw [ModularFusionRule.eigenvalueField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨⟨i, a⟩, rfl⟩
    fin_cases i <;> fin_cases a <;> simp [z4Rule, z4S, z4Labels, hI']
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact hI

/-- The Galois group `Gal(ℚ(i)/ℚ)` of the `ℤ/4` fusion rule is not the one-point (or empty)
fallback type: complex conjugation is a non-identity element. (The semion's is trivial.)
Catalogue: qt-def-galois-group-of-a-modular-fusion-rule. -/
theorem z4Rule_galoisGroup_nontrivial : Nontrivial z4Rule.galoisGroup := by
  have h := z4Rule_eigenvalueField.1
  have hI : Complex.I ∈ z4Rule.eigenvalueField := by
    rw [h]; exact IntermediateField.mem_adjoin_simple_self ℚ _
  refine nontrivial_algEquiv_of_conj_mem _ ?_ hI
  rw [h]
  apply conj_mem_adjoin
  rintro x rfl
  rw [Complex.conj_I]
  exact neg_mem (IntermediateField.mem_adjoin_simple_self ℚ _)

/-- The Galois group `Gal(K_N/ℚ)` of the semion modular data, `K_N = ℚ(i, √2)`, is not the
one-point (or empty) fallback type: complex conjugation restricts to a non-identity element.
Catalogue: qt-def-galois-group-of-a-modular-data. -/
theorem semionSymbol_galoisGroup_nontrivial : Nontrivial semionSymbol.galoisGroup := by
  refine nontrivial_algEquiv_of_conj_mem _ ?_ semionSymbol_I_mem
  rw [ModularSymbol.galoisField]
  apply conj_mem_adjoin
  rintro x ((⟨⟨i, j⟩, rfl⟩ | hx) | ⟨i, rfl⟩)
  · have h : (starRingEnd ℂ) (semionSymbol.sTilde i j) = semionSymbol.sTilde i j := by
      fin_cases i <;> fin_cases j <;> simp [semionSymbol, semionRule, semS]
    dsimp only
    rw [h]
    exact IntermediateField.subset_adjoin ℚ _
      (Set.mem_union_left _ (Set.mem_union_left _ ⟨(i, j), rfl⟩))
  · rw [Set.mem_singleton_iff] at hx
    rw [hx, Complex.conj_ofReal]
    exact IntermediateField.subset_adjoin ℚ _ (Set.mem_union_left _ (Set.mem_union_right _ rfl))
  · have hmem : semionSymbol.twist i ∈ IntermediateField.adjoin ℚ
        ((Set.range fun p : Fin 2 × Fin 2 => semionSymbol.sTilde p.1 p.2) ∪
          {(semionSymbol.totalQuantumOrder : ℂ)} ∪ Set.range semionSymbol.twist) :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_union_right _ ⟨i, rfl⟩)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp [ModularSymbol.twist, semionSymbol, semT]
    · rw [semionSymbol_twist_one] at hmem ⊢
      rw [Complex.conj_I]
      exact neg_mem hmem

/-- The integral fusion matrices `X_i X_j = X_{i+j}` of `ℤ/4` are those of `z4Rule`. -/
theorem z4N_cast (i j l : Fin 4) :
    ((if l = i + j then 1 else 0 : ℤ) : ℚ) = z4Rule.N i j l := by
  simp only [z4Rule, z4NQ]
  split_ifs <;> simp

/-- Some modular fusion rule (`ℤ/4`, Galois field `ℚ(i)`) has a fusion algebra at its Galois field
with `x² = -1`: the sign is negative, so the algebra is not a base change to `ℚ` (a real character
kills such `x`). Catalogue: qt-def-fusion-ring-2. -/
theorem exists_galoisFusionAlgebra_mul_self_eq_neg_one :
    ∃ (L : Type) (_ : Fintype L) (_ : DecidableEq L) (Λ : LabelSet L) (F : ModularFusionRule Λ)
      (N : L → Matrix L L ℤ) (hN : ∀ i j k, (N i j k : ℚ) = F.N i j k)
      (x : F.galoisFusionAlgebra N hN), x * x = -1 := by
  have hI : Complex.I ∈ z4Rule.eigenvalueField := by
    rw [z4Rule_eigenvalueField.1]
    exact IntermediateField.mem_adjoin_simple_self ℚ _
  have h : (⟨Complex.I, hI⟩ : z4Rule.eigenvalueField) * ⟨Complex.I, hI⟩ = -1 :=
    Subtype.ext (by simp)
  refine ⟨Fin 4, inferInstance, inferInstance, z4Labels, z4Rule,
    fun i j l => if l = i + j then 1 else 0, z4N_cast,
    (⟨Complex.I, hI⟩ : z4Rule.eigenvalueField) ⊗ₜ[ℤ] 1, ?_⟩
  rw [Algebra.TensorProduct.tmul_mul_tmul, h, mul_one, TensorProduct.neg_tmul,
    ← Algebra.TensorProduct.one_def]

end GaloisSanity
