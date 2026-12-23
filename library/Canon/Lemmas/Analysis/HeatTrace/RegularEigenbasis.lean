/-
Eigenbases of D*D and DD* from the regularity of the symmetric operator D + D*.
-/
import Canon.Lemmas.SpectralFlow.RegularOperator
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Eigenbases for the two halves of a regular graded operator

Let `D : P → M` and `D' : M → P` be adjoint operators between complex inner product spaces of
smooth sections, and let the symmetric operator `T` of the real space `S = P ⊕ M` exchange the
halves by them.  If `T` is regular, as a Dirac type operator on a closed manifold is, then
`D' D` has an orthonormal system of eigenvectors in `P` that satisfies Parseval's identity, and
its kernel is finite dimensional.  No completion and no resolvent is used: off a finite spectral
window `T` is bounded below, which bounds the remainder of the expansion.
-/

open Filter Module
open scoped Topology InnerProductSpace

noncomputable section

namespace HeatTrace

variable {P M S : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- The operator `T` on `S` exchanges its two halves `P` and `M` by the adjoint maps `D`, `D'`. -/
structure IsGradedOperator (D : P →ₗ[ℂ] M) (D' : M →ₗ[ℂ] P) (T : End ℝ S) (iP : P →ₗ[ℝ] S)
    (iM : M →ₗ[ℝ] S) : Prop where
  /-- The halves are adjoint. -/
  adjoint : ∀ a b, ⟪D a, b⟫_ℂ = ⟪a, D' b⟫_ℂ
  /-- The first half is embedded isometrically for the real part of the product. -/
  inner_plus : ∀ a b, ⟪iP a, iP b⟫_ℝ = (⟪a, b⟫_ℂ).re
  /-- The second half is embedded isometrically for the real part of the product. -/
  inner_minus : ∀ a b, ⟪iM a, iM b⟫_ℝ = (⟪a, b⟫_ℂ).re
  /-- The halves are orthogonal. -/
  inner_eq_zero : ∀ a b, ⟪iP a, iM b⟫_ℝ = 0
  /-- The halves span. -/
  exists_eq_add : ∀ s, ∃ a b, s = iP a + iM b
  /-- The operator on the first half. -/
  map_plus : ∀ a, T (iP a) = iM (D a)
  /-- The operator on the second half. -/
  map_minus : ∀ b, T (iM b) = iP (D' b)

namespace IsGradedOperator

variable {D : P →ₗ[ℂ] M} {D' : M →ₗ[ℂ] P} {T : End ℝ S} {iP : P →ₗ[ℝ] S} {iM : M →ₗ[ℝ] S}
  (h : IsGradedOperator D D' T iP iM)
include h

/-- Interchanging the two halves keeps the grading. -/
theorem swap : IsGradedOperator D' D T iM iP where
  adjoint a b := by rw [← inner_conj_symm, ← h.adjoint, inner_conj_symm]
  inner_plus := h.inner_minus
  inner_minus := h.inner_plus
  inner_eq_zero a b := by rw [real_inner_comm]; exact h.inner_eq_zero b a
  exists_eq_add s := by
    obtain ⟨a, b, rfl⟩ := h.exists_eq_add s
    exact ⟨b, a, add_comm _ _⟩
  map_plus := h.map_minus
  map_minus := h.map_plus

/-- The first embedding preserves norms. -/
theorem norm_plus (a : P) : ‖iP a‖ = ‖a‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    ← real_inner_self_eq_norm_sq, h.inner_plus, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

/-- An eigenvector of `D' D` has a nonnegative eigenvalue. -/
theorem eigenvalue_nonneg {a : P} {r : ℝ} (ha : D' (D a) = (r : ℂ) • a) (ha0 : a ≠ 0) :
    0 ≤ r := by
  have h1 := congrArg Complex.re (h.adjoint a (D a))
  rw [ha, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re] at h1
  exact nonneg_of_mul_nonneg_left (h1 ▸ sq_nonneg ‖D a‖) (by positivity)

/-- An eigenvector of `D' D` with eigenvalue in `[0, R²]` lies in the window `[-R, R]` of `T`. -/
theorem mem_spectralSubspace {a : P} {r R : ℝ} (ha : D' (D a) = (r : ℂ) • a) (hr : r ≤ R ^ 2)
    (hR : 0 ≤ R) :
    iP a ∈ SpectralFlow.spectralSubspace (T.toPMap ⊤) (Set.Icc (-R) R) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have hr0 := h.eigenvalue_nonneg ha ha0
  have hmem : ∀ μ : ℝ, |μ| ≤ R → ∀ s, T s = μ • s →
      s ∈ SpectralFlow.spectralSubspace (T.toPMap ⊤) (Set.Icc (-R) R) := fun μ hμ s hs =>
    SpectralFlow.eigenspace_le_spectralSubspace _ (Set.mem_Icc.2 (abs_le.1 hμ))
      (SpectralFlow.mem_eigenspace_toPMap_iff.2 hs)
  rcases hr0.eq_or_lt with rfl | hpos
  · refine hmem 0 (by simpa using hR) _ ?_
    have h1 := h.adjoint a (D a)
    rw [ha, Complex.ofReal_zero, zero_smul, inner_zero_right, inner_self_eq_zero] at h1
    simp [h.map_plus, h1]
  set μ := Real.sqrt r
  have hμ : 0 < μ := Real.sqrt_pos.2 hpos
  have hμR : |μ| ≤ R := by
    rw [abs_of_pos hμ]
    exact (Real.sqrt_le_sqrt hr).trans_eq (Real.sqrt_sq hR)
  set b := iM (D a)
  have hTb : T b = (μ * μ) • iP a := by
    rw [h.map_minus, ha, Complex.coe_smul, map_smul, Real.mul_self_sqrt hr0]
  have hplus : T (iP a + μ⁻¹ • b) = μ • (iP a + μ⁻¹ • b) := by
    rw [map_add, map_smul, h.map_plus, hTb, smul_add, smul_smul, smul_smul,
      mul_inv_cancel₀ hμ.ne', one_smul, add_comm]
    congr 1
    field_simp
  have hminus : T (iP a - μ⁻¹ • b) = (-μ) • (iP a - μ⁻¹ • b) := by
    rw [map_sub, map_smul, h.map_plus, hTb, smul_sub, smul_smul, smul_smul, neg_mul,
      mul_inv_cancel₀ hμ.ne', neg_smul, neg_smul, one_smul]
    rw [show μ⁻¹ * (μ * μ) = μ by field_simp]
    abel
  have hsum : iP a = (2⁻¹ : ℝ) • ((iP a + μ⁻¹ • b) + (iP a - μ⁻¹ • b)) := by module
  rw [hsum]
  exact Submodule.smul_mem _ _ (add_mem (hmem μ hμR _ hplus)
    (hmem (-μ) (by rwa [abs_neg]) _ hminus))

/-- **Eigenbasis from regularity.**  The first half has an orthonormal system of eigenvectors of
`D' D` with nonnegative eigenvalues that satisfies Parseval's identity. -/
theorem exists_eigenbasis (hT : SpectralFlow.RegularOperator T) :
    ∃ (ι : Type) (φ : ι → P) (eig : ι → ℝ), Orthonormal ℂ φ ∧
      (∀ i, D' (D (φ i)) = (eig i : ℂ) • φ i) ∧ (∀ i, 0 ≤ eig i) ∧
      ∀ v : P, HasSum (fun i => ‖⟪φ i, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2) := by
  classical
  set K : ℝ → Submodule ℂ P := fun r => LinearMap.ker (D' ∘ₗ D - (r : ℂ) • LinearMap.id)
  have hK : ∀ {r a}, a ∈ K r ↔ D' (D a) = (r : ℂ) • a := fun {r a} => by
    simp [K, sub_eq_zero]
  have hsymm : ∀ a b, ⟪D' (D a), b⟫_ℂ = ⟪a, D' (D b)⟫_ℂ := fun a b => by
    rw [h.swap.adjoint, h.adjoint]
  have hfin : ∀ r, FiniteDimensional ℂ (K r) := by
    intro r
    have := hT.finiteDimensional_spectralSubspace (-Real.sqrt |r|) (Real.sqrt |r|)
    set L : K r →ₗ[ℝ]
        SpectralFlow.spectralSubspace (T.toPMap ⊤) (Set.Icc (-Real.sqrt |r|) (Real.sqrt |r|)) :=
      { toFun := fun a => ⟨iP (a : P), h.mem_spectralSubspace (hK.1 a.2)
          ((le_abs_self r).trans (Real.sq_sqrt (abs_nonneg r)).ge) (Real.sqrt_nonneg _)⟩
        map_add' := fun a b => Subtype.ext (map_add iP (a : P) (b : P))
        map_smul' := fun c a => Subtype.ext (map_smul iP c (a : P)) }
    have : Module.Finite ℝ (K r) := by
      refine Module.Finite.of_injective L fun a b hab => ?_
      have e : iP ((a : P) - b) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact congrArg Subtype.val hab
      exact Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 (by rw [← h.norm_plus, e, norm_zero])))
    exact Module.Finite.of_restrictScalars_finite ℝ ℂ (K r)
  set ι := Σ r : ℝ, Fin (finrank ℂ (K r))
  set φ : ι → P := fun i => ((stdOrthonormalBasis ℂ (K i.1)) i.2 : K i.1)
  have heq : ∀ i, D' (D (φ i)) = (i.1 : ℂ) • φ i := fun i =>
    hK.1 ((stdOrthonormalBasis ℂ (K i.1)) i.2).2
  have horth : ∀ a b : P, ∀ r r' : ℝ, a ∈ K r → b ∈ K r' → r ≠ r' → ⟪a, b⟫_ℂ = 0 := by
    intro a b r r' ha hb hne
    have h1 := hsymm a b
    rw [hK.1 ha, hK.1 hb, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
    have h2 : ((r : ℂ) - r') * ⟪a, b⟫_ℂ = 0 := by rw [sub_mul, h1, sub_self]
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (by simpa using hne))
  have hon : Orthonormal ℂ φ := by
    rw [orthonormal_iff_ite]
    rintro ⟨r, k⟩ ⟨r', k'⟩
    rcases eq_or_ne r r' with rfl | hne
    · simp only [φ, ← Submodule.coe_inner,
        orthonormal_iff_ite.1 (stdOrthonormalBasis ℂ (K r)).orthonormal]
      by_cases hk : k = k'
      · subst hk; simp
      · rw [if_neg hk]
        symm
        rw [ite_eq_right_iff]
        intro e
        exact absurd (eq_of_heq (Sigma.mk.inj e).2) hk
    · rw [if_neg (fun e => hne (congrArg Sigma.fst e))]
      exact horth _ _ r r' ((stdOrthonormalBasis ℂ (K r)) k).2
        ((stdOrthonormalBasis ℂ (K r')) k').2 hne
  have hpos : ∀ i : ι, 0 ≤ i.1 := fun i => h.eigenvalue_nonneg (heq i) (hon.ne_zero i)
  refine ⟨ι, φ, fun i => i.1, hon, heq, hpos, fun v => ?_⟩
  refine hasSum_of_isLUB_of_nonneg _ (fun i => sq_nonneg _) ⟨?_, fun u hu => ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact hon.sum_inner_products_le v
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- a window large enough for the remainder
  set R := 1 + ‖D' (D v)‖ ^ 2 / ε + ‖D' (D v)‖
  have hR : 1 ≤ R := by
    have : 0 ≤ ‖D' (D v)‖ ^ 2 / ε := by positivity
    linarith [norm_nonneg (D' (D v))]
  have hWfin := hT.finiteDimensional_spectralSubspace (0 - R) (0 + R)
  set W := SpectralFlow.spectralSubspace (T.toPMap ⊤) (Set.Icc (0 - R) (0 + R))
  have hWmem : ∀ i : ι, i.1 ≤ R ^ 2 → iP (φ i) ∈ W := fun i hi => by
    simpa [W] using h.mem_spectralSubspace (heq i) hi (by linarith)
  have hsmall : {i : ι | i.1 ≤ R ^ 2}.Finite := by
    have hli : LinearIndependent ℝ
        (fun i : {i : ι // i.1 ≤ R ^ 2} => (⟨iP (φ i), hWmem i i.2⟩ : W)) := by
      refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i hi => ?_) fun i j hij => ?_
      · have := h.norm_plus (φ i)
        rw [show iP (φ i) = 0 from congrArg Subtype.val hi, norm_zero, hon.1] at this
        exact zero_ne_one this
      · show ⟪iP (φ i), iP (φ j)⟫_ℝ = 0
        rw [h.inner_plus, hon.2 (fun e => hij (Subtype.ext e))]
        rfl
    exact Set.finite_coe_iff.1 hli.finite
  set s := hsmall.toFinset
  set p := v - ∑ i ∈ s, ⟪φ i, v⟫_ℂ • φ i with hp
  have hps : ∀ i ∈ s, ⟪φ i, p⟫_ℂ = 0 := fun i hi => by
    rw [hp, inner_sub_right, inner_sum,
      Finset.sum_eq_single i (fun j _ hj => by simp [inner_smul_right, hon.2 hj.symm])
        (fun h' => absurd hi h'), inner_smul_right, inner_self_eq_norm_sq_to_K, hon.1]
    simp
  -- the remainder is orthogonal to the window
  have hperp : iP p ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal']
    intro w hw
    have hle : W ≤ LinearMap.ker (innerₛₗ ℝ (iP p)) := by
      refine iSup₂_le fun μ hμ e he => ?_
      rw [SpectralFlow.mem_eigenspace_toPMap_iff] at he
      obtain ⟨a, b, rfl⟩ := h.exists_eq_add e
      rw [LinearMap.mem_ker, innerₛₗ_apply_apply, inner_add_right, h.inner_eq_zero, add_zero,
        h.inner_plus]
      rw [map_add, h.map_plus, h.map_minus, smul_add, ← map_smul, ← map_smul] at he
      have hsplit : D' b = μ • a ∧ D a = μ • b := by
        have e1 : iP (D' b - μ • a) = iM (μ • b - D a) := by
          rw [map_sub, map_sub, sub_eq_sub_iff_add_eq_add]
          rw [add_comm (iP (D' b)), he, add_comm]
        have z1 : iP (D' b - μ • a) = 0 := by
          rw [← inner_self_eq_zero (𝕜 := ℝ)]
          nth_rw 2 [e1]
          exact h.inner_eq_zero _ _
        have z2 : iM (μ • b - D a) = 0 := e1 ▸ z1
        constructor
        · exact sub_eq_zero.1 (norm_eq_zero.1 (by rw [← h.norm_plus, z1, norm_zero]))
        · exact (sub_eq_zero.1 (norm_eq_zero.1 (by rw [← h.swap.norm_plus, z2, norm_zero]))).symm
      have haK : a ∈ K (μ * μ) := hK.2 (by
        rw [hsplit.2, ← Complex.coe_smul, map_smul, Complex.coe_smul, hsplit.1, smul_smul,
          ← Complex.coe_smul])
      have hμ2 : μ * μ ≤ R ^ 2 := by
        rw [Set.mem_Icc, zero_sub, zero_add] at hμ
        nlinarith
      have hexp := (stdOrthonormalBasis ℂ (K (μ * μ))).sum_repr ⟨a, haK⟩
      rw [show a = ((⟨a, haK⟩ : K (μ * μ)) : P) from rfl, ← hexp, Submodule.coe_sum, inner_sum,
        Finset.sum_eq_zero (fun k _ => ?_), Complex.zero_re]
      rw [Submodule.coe_smul, inner_smul_right, ← inner_conj_symm,
        show (((stdOrthonormalBasis ℂ (K (μ * μ))) k : K (μ * μ)) : P) = φ ⟨μ * μ, k⟩ from rfl,
        hps ⟨μ * μ, k⟩ (hsmall.mem_toFinset.2 hμ2), map_zero, mul_zero]
    simpa using hle hw
  obtain ⟨m, hm, -, hb⟩ := hT.exists_lt_norm_sub_of_orthogonal 0 R
  have hbp := hb _ hperp
  rw [zero_smul, sub_zero, h.map_plus, h.swap.norm_plus, h.norm_plus] at hbp
  have hDp : ‖D p‖ ^ 2 ≤ ‖p‖ * ‖D' (D v)‖ := by
    have e : (⟪D p, D p⟫_ℂ).re = (⟪p, D' (D v)⟫_ℂ).re := by
      rw [h.adjoint]
      conv_lhs => rw [hp, map_sub, map_sub, inner_sub_right, map_sum, map_sum, inner_sum]
      rw [← hp, Finset.sum_eq_zero fun i hi => ?_, sub_zero]
      rw [map_smul, map_smul, heq, smul_smul, inner_smul_right, ← inner_conj_symm p (φ i), hps i hi,
        map_zero, mul_zero]
    calc ‖D p‖ ^ 2 = (⟪D p, D p⟫_ℂ).re := by
          rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
      _ ≤ ‖p‖ * ‖D' (D v)‖ := e ▸ (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hsplit2 : ‖v‖ ^ 2 = (∑ i ∈ s, ‖⟪φ i, v⟫_ℂ‖ ^ 2) + ‖p‖ ^ 2 := by
    have h0 : ⟪∑ i ∈ s, ⟪φ i, v⟫_ℂ • φ i, p⟫_ℂ = 0 := by
      rw [sum_inner]
      exact Finset.sum_eq_zero fun i hi => by rw [inner_smul_left, hps i hi, mul_zero]
    have hv : v = (∑ i ∈ s, ⟪φ i, v⟫_ℂ • φ i) + p := by simp [hp]
    have hn : ‖∑ i ∈ s, ⟪φ i, v⟫_ℂ • φ i‖ ^ 2 = ∑ i ∈ s, ‖⟪φ i, v⟫_ℂ‖ ^ 2 := by
      rw [← Complex.ofReal_inj]
      push_cast
      rw [← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K, hon.inner_sum]
      exact Finset.sum_congr rfl fun i _ => Complex.conj_mul' _
    conv_lhs => rw [hv]
    rw [norm_add_sq (𝕜 := ℂ), h0, hn]
    simp
  have hpε : ‖p‖ ^ 2 ≤ ε := by
    have hm0 : 0 < m := by linarith
    have h2 : m ^ 2 * ‖p‖ ^ 2 ≤ ‖p‖ * ‖D' (D v)‖ := by
      calc m ^ 2 * ‖p‖ ^ 2 = (m * ‖p‖) ^ 2 := by ring
        _ ≤ ‖D p‖ ^ 2 := pow_le_pow_left₀ (by positivity) hbp 2
        _ ≤ _ := hDp
    have h3 : m ^ 2 * ‖p‖ ≤ ‖D' (D v)‖ := by
      rcases eq_or_ne ‖p‖ 0 with h0 | h0
      · rw [h0, mul_zero]; exact norm_nonneg _
      · exact le_of_mul_le_mul_right (by linarith [h2]) (by positivity : 0 < ‖p‖)
    have h4 : m ^ 2 * ‖p‖ ^ 2 ≤ ‖D' (D v)‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg p), norm_nonneg p,
        mul_le_mul h3 h3 (by positivity) (norm_nonneg _), sq_nonneg ‖p‖,
        mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith : (1 : ℝ) ≤ m) : (1 : ℝ) ≤ m ^ 2)
          (by positivity : (0 : ℝ) ≤ m ^ 2 * ‖p‖ ^ 2)]
    have h5 : ‖D' (D v)‖ ^ 2 ≤ ε * m ^ 2 := by
      have : ‖D' (D v)‖ ^ 2 / ε ≤ m ^ 2 := by nlinarith [norm_nonneg (D' (D v))]
      rwa [div_le_iff₀ hε, mul_comm] at this
    exact le_of_mul_le_mul_left (by linarith : m ^ 2 * ‖p‖ ^ 2 ≤ m ^ 2 * ε) (by positivity)
  calc ‖v‖ ^ 2 = (∑ i ∈ s, ‖⟪φ i, v⟫_ℂ‖ ^ 2) + ‖p‖ ^ 2 := hsplit2
    _ ≤ u + ε := add_le_add (hu ⟨s, rfl⟩) hpε

/-- The kernel of the first half of a regular graded operator is finite dimensional. -/
theorem finiteDimensional_ker (hT : SpectralFlow.RegularOperator T) :
    FiniteDimensional ℂ (LinearMap.ker D) := by
  have := hT.finiteDimensional_spectralSubspace (-0) 0
  have hmem : ∀ a : LinearMap.ker D,
      iP (a : P) ∈ SpectralFlow.spectralSubspace (T.toPMap ⊤) (Set.Icc (-0 : ℝ) 0) := fun a =>
    h.mem_spectralSubspace (r := 0) (by simp [LinearMap.mem_ker.1 a.2]) (by norm_num) le_rfl
  set L : LinearMap.ker D →ₗ[ℝ] SpectralFlow.spectralSubspace (T.toPMap ⊤) (Set.Icc (-0 : ℝ) 0) :=
    { toFun := fun a => ⟨iP (a : P), hmem a⟩
      map_add' := fun a b => Subtype.ext (map_add iP (a : P) (b : P))
      map_smul' := fun c a => Subtype.ext (map_smul iP c (a : P)) }
  have : Module.Finite ℝ (LinearMap.ker D) := by
    refine Module.Finite.of_injective L fun a b hab => ?_
    have e : iP ((a : P) - b) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val hab
    exact Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 (by rw [← h.norm_plus, e, norm_zero])))
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ (LinearMap.ker D)

/-- If the graded operator maps onto the orthogonal of its kernel, its first half maps onto the
orthogonal of the kernel of the adjoint. -/
theorem exists_apply_eq (hsolve : ∀ f ∈ (LinearMap.ker T)ᗮ, ∃ u, T u = f) {f : M}
    (hf : ∀ u, D' u = 0 → ⟪u, f⟫_ℂ = 0) : ∃ v, D v = f := by
  have hzero : ∀ {a : P} {b : M}, iP a + iM b = 0 → a = 0 ∧ b = 0 := fun {a b} hab => by
    have e : iP a = -iM b := eq_neg_of_add_eq_zero_left hab
    have z : iP a = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      nth_rw 2 [e]
      rw [inner_neg_right, h.inner_eq_zero, neg_zero]
    refine ⟨norm_eq_zero.1 (by rw [← h.norm_plus, z, norm_zero]), norm_eq_zero.1 ?_⟩
    rw [← h.swap.norm_plus, ← norm_neg, ← e, z, norm_zero]
  have hmem : iM f ∈ (LinearMap.ker T)ᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun e he => ?_
    obtain ⟨a, b, rfl⟩ := h.exists_eq_add e
    rw [LinearMap.mem_ker, map_add, h.map_plus, h.map_minus, add_comm] at he
    rw [inner_add_left, h.inner_eq_zero, zero_add, h.inner_minus, hf b (hzero he).1,
      Complex.zero_re]
  obtain ⟨u, hu⟩ := hsolve _ hmem
  obtain ⟨a, b, rfl⟩ := h.exists_eq_add u
  rw [map_add, h.map_plus, h.map_minus] at hu
  refine ⟨a, sub_eq_zero.1 (hzero (a := D' b) ?_).2⟩
  rw [map_sub, add_sub, add_comm, hu, sub_self]

end IsGradedOperator

end HeatTrace
