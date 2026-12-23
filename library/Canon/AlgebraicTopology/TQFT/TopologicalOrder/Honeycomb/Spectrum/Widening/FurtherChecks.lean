import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus


noncomputable section

namespace HoneycombSpectrumFurtherChecks

open Complex Matrix

theorem occupiedProjector_isHermitian_isIdempotentElem_range_eq {n : Type*} [Fintype n]
    [DecidableEq n] (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    (occupiedProjector H).IsHermitian ∧ IsIdempotentElem (occupiedProjector H) ∧
      LinearMap.range (toLin' (occupiedProjector H)) = occupiedSubspace H := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = Set.indicator (Set.Iio 0) 1 := ⟨_, rfl⟩
  have hPf : occupiedProjector H = cfc f H := by rw [hf, occupiedProjector]
  have hcont : ContinuousOn f (spectrum ℝ H) := Matrix.finite_real_spectrum.continuousOn _
  refine ⟨?_, ?_, ?_⟩
  · rw [hPf]
    exact cfc_predicate f H
  · rw [IsIdempotentElem, hPf, ← cfc_mul f f H hcont hcont]
    refine cfc_congr fun x _ => ?_
    by_cases hx : x < 0 <;> simp [hf, hx]
  · obtain ⟨U, hU⟩ : ∃ U : Matrix n n ℂ, U = (hH.eigenvectorUnitary : Matrix n n ℂ) := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D : Matrix n n ℂ, D = diagonal (RCLike.ofReal ∘ f ∘ hH.eigenvalues) :=
      ⟨_, rfl⟩
    have hUU : star U * U = 1 := by
      rw [hU]; exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hUU' : U * star U = 1 := by
      rw [hU]; exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hP : occupiedProjector H = U * D * star U := by
      rw [hPf, hH.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, hU, hD]
    have hHd : H = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U := by
      conv_lhs => rw [hH.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply, hU]
    have hcol : ∀ y : n → ℂ, U *ᵥ y = ∑ j, y j • ⇑(hH.eigenvectorBasis j) := by
      intro y
      ext i
      simp [hU, mulVec, dotProduct, Finset.sum_apply, mul_comm]
    apply le_antisymm
    · rintro v ⟨w, rfl⟩
      rw [toLin'_apply, hP, ← mulVec_mulVec, ← mulVec_mulVec, hcol]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hj : hH.eigenvalues j < 0
      · refine Submodule.smul_mem _ _ ?_
        refine Submodule.mem_iSup_of_mem (hH.eigenvalues j) (Submodule.mem_iSup_of_mem hj ?_)
        rw [Module.End.mem_eigenspace_iff, toLin'_apply, hH.mulVec_eigenvectorBasis]
        ext i
        simp
      · have h0 : (D *ᵥ (star U *ᵥ w)) j = 0 := by
          simp [hD, mulVec_diagonal, hf, Set.indicator, hj]
        rw [h0, zero_smul]
        exact Submodule.zero_mem _
    · refine iSup₂_le fun ε hε v hv => ?_
      rw [Module.End.mem_eigenspace_iff, toLin'_apply] at hv
      refine ⟨v, ?_⟩
      rw [toLin'_apply]
      obtain ⟨x, hx⟩ : ∃ x : n → ℂ, x = star U *ᵥ v := ⟨_, rfl⟩
      have hΛ : ∀ i, (hH.eigenvalues i : ℂ) * x i = ε * x i := by
        have h2 : star U *ᵥ (H *ᵥ v) = diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ x := by
          rw [hx, mulVec_mulVec, mulVec_mulVec]
          congr 1
          conv_lhs => rw [hHd]
          rw [← mul_assoc, ← mul_assoc, hUU, one_mul]
        have h1 : diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ x = (ε : ℂ) • x := by
          rw [← h2, hv, mulVec_smul, hx]
        intro i
        simpa [mulVec_diagonal] using congrFun h1 i
      have hDx : D *ᵥ x = x := by
        ext i
        rw [hD, mulVec_diagonal]
        by_cases hxi : x i = 0
        · simp [hxi]
        · have hei : hH.eigenvalues i = ε := by
            exact_mod_cast mul_right_cancel₀ hxi (hΛ i)
          simp [hf, Set.indicator, hei, hε]
      rw [hP, ← mulVec_mulVec, ← mulVec_mulVec, ← hx, hDx, hx, mulVec_mulVec, hUU', one_mulVec]

theorem cfc_mulVec_eq_smul_of_mulVec_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (hX : X.IsHermitian) (g : ℝ → ℝ) (μ : ℝ) (v : n → ℂ)
    (hv : X *ᵥ v = (μ : ℂ) • v) : cfc g X *ᵥ v = (g μ : ℂ) • v := by
  obtain ⟨U, hU⟩ : ∃ U : Matrix n n ℂ, U = (hX.eigenvectorUnitary : Matrix n n ℂ) := ⟨_, rfl⟩
  have hUU : star U * U = 1 := by
    rw [hU]; exact Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hUU' : U * star U = 1 := by
    rw [hU]; exact Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have hg : cfc g X = U * diagonal (RCLike.ofReal ∘ g ∘ hX.eigenvalues) * star U := by
    rw [hX.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, hU]
  have hXd : X = U * diagonal (RCLike.ofReal ∘ hX.eigenvalues) * star U := by
    conv_lhs => rw [hX.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, hU]
  obtain ⟨x, hx⟩ : ∃ x : n → ℂ, x = star U *ᵥ v := ⟨_, rfl⟩
  have hΛ : ∀ i, (hX.eigenvalues i : ℂ) * x i = μ * x i := by
    have h2 : star U *ᵥ (X *ᵥ v) = diagonal (RCLike.ofReal ∘ hX.eigenvalues) *ᵥ x := by
      rw [hx, mulVec_mulVec, mulVec_mulVec]
      congr 1
      conv_lhs => rw [hXd]
      rw [← mul_assoc, ← mul_assoc, hUU, one_mul]
    have h1 : diagonal (RCLike.ofReal ∘ hX.eigenvalues) *ᵥ x = (μ : ℂ) • x := by
      rw [← h2, hv, mulVec_smul, hx]
    intro i
    simpa [mulVec_diagonal] using congrFun h1 i
  have hDx : diagonal (RCLike.ofReal ∘ g ∘ hX.eigenvalues) *ᵥ x = (g μ : ℂ) • x := by
    ext i
    rw [mulVec_diagonal]
    by_cases hxi : x i = 0
    · simp [hxi]
    · have hei : hX.eigenvalues i = μ := by
        exact_mod_cast mul_right_cancel₀ hxi (hΛ i)
      simp [hei]
  rw [hg, ← mulVec_mulVec, ← mulVec_mulVec, ← hx, hDx, mulVec_smul, hx, mulVec_mulVec, hUU',
    one_mulVec]

theorem eq_cfc_of_forall_mulVec_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (hX : X.IsHermitian) (g : ℝ → ℝ) (M : Matrix n n ℂ)
    (hM : ∀ (μ : ℝ) (v : n → ℂ), X *ᵥ v = (μ : ℂ) • v → M *ᵥ v = (g μ : ℂ) • v) :
    M = cfc g X := by
  obtain ⟨U, hU⟩ : ∃ U : Matrix n n ℂ, U = (hX.eigenvectorUnitary : Matrix n n ℂ) := ⟨_, rfl⟩
  have hUU' : U * star U = 1 := by
    rw [hU]; exact Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have hb : ∀ j, X *ᵥ ⇑(hX.eigenvectorBasis j) =
      (hX.eigenvalues j : ℂ) • ⇑(hX.eigenvectorBasis j) := by
    intro j
    rw [hX.mulVec_eigenvectorBasis]
    ext i
    simp
  have hcol : M * U = cfc g X * U := by
    ext i j
    have h := congrFun ((hM _ _ (hb j)).trans
      (cfc_mulVec_eq_smul_of_mulVec_eq_smul X hX g _ _ (hb j)).symm) i
    simpa [hU, mulVec, dotProduct, mul_apply] using h
  calc M = M * U * star U := by rw [mul_assoc, hUU', mul_one]
    _ = cfc g X * U * star U := by rw [hcol]
    _ = cfc g X := by rw [mul_assoc, hUU', mul_one]

theorem fourierSpectralProjector_eq_sum_spectralProjector {G Λ : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] [Fintype Λ] [DecidableEq Λ] (A : Matrix (G × Λ) (G × Λ) ℝ)
    (hA : Aᵀ = -A) (hT : A.IsTranslationInvariant) (χ : AddChar G ℂ) :
    fourierSpectralProjector A χ =
      of fun a b => ∑ t : G, χ t * spectralProjector A (0, a) (t, b) := by
  obtain ⟨X, hXdef⟩ : ∃ X : Matrix (G × Λ) (G × Λ) ℂ, X = I • A.map ((↑) : ℝ → ℂ) := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : Matrix Λ Λ ℂ, Y = I • blochTransform A χ := ⟨_, rfl⟩
  have hAe : ∀ i j, A i j = -A j i := fun i j => by
    have h := congrFun (congrFun hA j) i
    simp only [transpose_apply, Matrix.neg_apply] at h
    exact h
  have hbt : ∀ a b, blochTransform A χ a b = ∑ t, χ t * (A (0, a) (t, b) : ℂ) := by
    intro a b
    simp [blochTransform, tsum_fintype]
  have hX : X.IsHermitian := by
    refine IsHermitian.ext fun i j => ?_
    rw [hXdef]
    simp [hAe i j]
  have h1 : ∀ a b t, star (χ t * (A (0, b) (t, a) : ℂ)) = -(χ (-t) * (A (0, a) (-t, b) : ℂ)) := by
    intro a b t
    rw [hAe (0, b) (t, a), hT t 0 a b, zero_sub, AddChar.map_neg_eq_conj]
    simp
  have hY : Y.IsHermitian := by
    refine IsHermitian.ext fun a b => ?_
    rw [hYdef, Matrix.smul_apply, Matrix.smul_apply, hbt, hbt, smul_eq_mul, smul_eq_mul,
      star_mul', star_sum,
      Finset.sum_congr rfl fun t _ => h1 a b t, Finset.sum_neg_distrib,
      Fintype.sum_equiv (Equiv.neg G) (fun t => χ (-t) * (A (0, a) (-t, b) : ℂ))
        (fun t => χ t * (A (0, a) (t, b) : ℂ)) fun t => rfl]
    simp
  obtain ⟨F, hF⟩ : ∃ F : Matrix (G × Λ) Λ ℂ, F = of fun p b => if p.2 = b then χ p.1 else 0 :=
    ⟨_, rfl⟩
  have hXF : X * F = F * Y := by
    ext ⟨s, a⟩ b
    have hL : (X * F) (s, a) b = ∑ t, I * (A (0, a) (t - s, b) : ℂ) * χ t := by
      rw [mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single b]
      · simp [hXdef, hF, hT s t a b]
      · intro c _ hc
        simp [hF, hc]
      · simp
    have hR : (F * Y) (s, a) b = χ s * (I * ∑ t, χ t * (A (0, a) (t, b) : ℂ)) := by
      rw [mul_apply, Finset.sum_eq_single a]
      · simp [hF, hYdef, hbt]
      · intro c _ hc
        simp [hF, Ne.symm hc]
      · simp
    rw [hL, hR, Finset.mul_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight s) _ _ fun t => ?_
    have hχ : χ s * χ (t - s) = χ t := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      abel
    simp only [Equiv.subRight_apply, ← hχ]
    ring
  obtain ⟨S, hS⟩ : ∃ S : Matrix (G × Λ) (G × Λ) ℂ, S = cfc Real.sign X := ⟨_, rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T : Matrix Λ Λ ℂ, T = cfc Real.sign Y := ⟨_, rfl⟩
  have hSF : S * F = F * T := by
    obtain ⟨U, hU⟩ : ∃ U : Matrix Λ Λ ℂ, U = (hY.eigenvectorUnitary : Matrix Λ Λ ℂ) := ⟨_, rfl⟩
    have hUU' : U * star U = 1 := by
      rw [hU]; exact Unitary.coe_mul_star_self hY.eigenvectorUnitary
    have hj : ∀ j, (S * F) *ᵥ ⇑(hY.eigenvectorBasis j) = (F * T) *ᵥ ⇑(hY.eigenvectorBasis j) := by
      intro j
      have hb : Y *ᵥ ⇑(hY.eigenvectorBasis j) =
          (hY.eigenvalues j : ℂ) • ⇑(hY.eigenvectorBasis j) := by
        rw [hY.mulVec_eigenvectorBasis]
        ext i
        simp
      have hFb : X *ᵥ (F *ᵥ ⇑(hY.eigenvectorBasis j)) =
          (hY.eigenvalues j : ℂ) • (F *ᵥ ⇑(hY.eigenvectorBasis j)) := by
        rw [mulVec_mulVec, hXF, ← mulVec_mulVec, hb, mulVec_smul]
      rw [← mulVec_mulVec, ← mulVec_mulVec, hS, hTd,
        cfc_mulVec_eq_smul_of_mulVec_eq_smul X hX _ _ _ hFb,
        cfc_mulVec_eq_smul_of_mulVec_eq_smul Y hY _ _ _ hb, mulVec_smul]
    have hcol : S * F * U = F * T * U := by
      ext i j
      have h := congrFun (hj j) i
      simpa [hU, mulVec, dotProduct, mul_apply] using h
    calc S * F = S * F * U * star U := by rw [Matrix.mul_assoc, hUU', Matrix.mul_one]
      _ = F * T * U * star U := by rw [hcol]
      _ = F * T := by rw [Matrix.mul_assoc, hUU', Matrix.mul_one]
  have hSFe : ∀ a b, ∑ t, χ t * S (0, a) (t, b) = T a b := by
    intro a b
    have h := congrFun (congrFun hSF (0, a)) b
    rw [mul_apply, Fintype.sum_prod_type, mul_apply, Finset.sum_eq_single a] at h
    · simp only [hF, of_apply, if_true, AddChar.map_zero_eq_one, one_mul] at h
      rw [← h]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single b]
      · simp [mul_comm]
      · intro c _ hc
        simp [hc]
      · simp
    · intro c _ hc
      simp [hF, Ne.symm hc]
    · simp
  have hconjX : ∀ i k, starRingEnd ℂ (X i k) = -X i k := by
    intro i k
    simp [hXdef]
  have hSc : -(S.map (starRingEnd ℂ)) = S := by
    rw [hS]
    refine eq_cfc_of_forall_mulVec_eq_smul X hX _ _ fun μ v hv => ?_
    have hv' : X *ᵥ (fun i => starRingEnd ℂ (v i)) =
        ((-μ : ℝ) : ℂ) • (fun i => starRingEnd ℂ (v i)) := by
      ext i
      have h := congrArg (starRingEnd ℂ) (congrFun hv i)
      simp only [mulVec, dotProduct, map_sum, map_mul, hconjX, Pi.smul_apply, smul_eq_mul,
        Complex.conj_ofReal, neg_mul, Finset.sum_neg_distrib] at h ⊢
      push_cast
      rw [neg_mul, ← h, neg_neg]
    have h2 := cfc_mulVec_eq_smul_of_mulVec_eq_smul X hX Real.sign _ _ hv'
    ext i
    have h3 := congrArg (starRingEnd ℂ) (congrFun h2 i)
    simp only [mulVec, dotProduct, map_sum, map_mul, Pi.smul_apply, smul_eq_mul,
      Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply, Real.sign_neg] at h3
    simp only [mulVec, dotProduct, Matrix.neg_apply, Matrix.map_apply, neg_mul,
      Finset.sum_neg_distrib, h3, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hre : ∀ p q, (S p q).re = 0 := by
    intro p q
    have h := congrArg Complex.re (congrFun (congrFun hSc p) q)
    simp only [Matrix.neg_apply, Matrix.map_apply, Complex.neg_re, Complex.conj_re] at h
    linarith
  have hSP : spectralProjector A = (1 / 2 : ℂ) • (1 - S) := by
    rw [spectralProjector, pairingMatrix, ← hXdef, ← hS]
    congr 2
    ext p q
    apply Complex.ext <;> simp [hre p q]
  ext a b
  have h1 : ∑ t : G, χ t * (1 : Matrix (G × Λ) (G × Λ) ℂ) (0, a) (t, b) =
      (1 : Matrix Λ Λ ℂ) a b := by
    rw [Finset.sum_eq_single 0]
    · simp [one_apply]
    · intro t _ ht
      simp [one_apply, Ne.symm ht]
    · simp
  rw [hSP, fourierSpectralProjector, ← hYdef, ← hTd]
  simp only [of_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  rw [← hSFe a b, ← h1, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

end HoneycombSpectrumFurtherChecks

end
