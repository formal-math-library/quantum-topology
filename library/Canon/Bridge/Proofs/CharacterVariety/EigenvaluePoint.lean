import Canon.Bridge.Proofs.CharacterVariety.APolynomial
import Canon.Bridge.Proofs.CharacterVariety.CurveOfIdeal
import Canon.Other.Proofs.Lemmas.CharacterVariety.NewtonSide.EigenvalueCurve
import Canon.Other.Proofs.Lemmas.CharacterVariety.NewtonSide.Place
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Eigenvalues over an ideal point as zeros of the A-polynomial

Two commuting matrices of determinant one over an algebraically closed field have a common
eigenvector, and a second one with the inverse eigenvalues unless both have eigenvalues `± 1`.
The eigenvalues on two elements of a representation over an extension of `ℂ` are a zero of the
A-polynomial of those elements when they are not both algebraic.  At a place where a monomial in
them is a unit exactly in the direction of a side of the Newton polygon, they or their inverses
give the monomials at the ends of the side the largest values.

## Main results

* `IsAPolynomial.aeval_eq_zero_of_mulVec_eq`: such eigenvalues are a zero of the A-polynomial.
* `CharacterVariety.exists_zero_mem_of_isNewtonSide`: a zero over an ideal point on the given side.
-/

noncomputable section

open scoped MatrixGroups
open Matrix

namespace Matrix.SpecialLinearGroup

variable {K : Type*} [Field K]

/-- Two eigenvectors of a matrix for one eigenvalue are dependent unless the matrix is scalar. -/
theorem eq_smul_one_of_mulVec_eq (a : SL(2, K)) {v w : Fin 2 → K} {l : K}
    (hv : a.1.mulVec v = l • v) (hw : a.1.mulVec w = l • w) (h : v 0 * w 1 - v 1 * w 0 ≠ 0) :
    a.1 = l • (1 : Matrix (Fin 2) (Fin 2) K) := by
  have v0 := congrFun hv 0
  have v1 := congrFun hv 1
  have w0 := congrFun hw 0
  have w1 := congrFun hw 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at v0 v1 w0 w1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> refine mul_right_cancel₀ h ?_
  · linear_combination w 1 * v0 - v 1 * w0
  · linear_combination v 0 * w0 - w 0 * v0
  · linear_combination w 1 * v1 - v 1 * w1
  · linear_combination v 0 * w1 - w 0 * v1

/-- A vector dependent on a non-zero one is a multiple of it. -/
theorem exists_eq_smul {v w : Fin 2 → K} (hv : v ≠ 0) (h : v 0 * w 1 - v 1 * w 0 = 0) :
    ∃ c : K, w = c • v := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> simp [h0, h1])
    refine ⟨w 1 / v 1, funext fun i => ?_⟩
    fin_cases i <;> simp_all
  · refine ⟨w 0 / v 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    · simp
      field_simp
      linear_combination h

/-- A matrix of determinant one over an algebraically closed field has an eigenvector. -/
theorem exists_mulVec_eq [IsAlgClosed K] (a : SL(2, K)) :
    ∃ (v : Fin 2 → K) (l : K), v ≠ 0 ∧ a.1.mulVec v = l • v := by
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue (Matrix.toLin' a.1)
  obtain ⟨v, hv⟩ := hl.exists_hasEigenvector
  exact ⟨v, l, hv.2, by simpa using hv.apply_eq_smul⟩

/-- Commuting matrices of determinant one over an algebraically closed field have a common
eigenvector. -/
theorem exists_common_mulVec_eq [IsAlgClosed K] {a b : SL(2, K)} (hab : Commute a b) :
    ∃ (v : Fin 2 → K) (l m : K), v ≠ 0 ∧ a.1.mulVec v = l • v ∧ b.1.mulVec v = m • v := by
  obtain ⟨v, l, hv, hl⟩ := exists_mulVec_eq a
  have hw : a.1.mulVec (b.1.mulVec v) = l • b.1.mulVec v := by
    rw [Matrix.mulVec_mulVec, ← SpecialLinearGroup.coe_mul, hab.eq, SpecialLinearGroup.coe_mul,
      ← Matrix.mulVec_mulVec, hl, Matrix.mulVec_smul]
  by_cases h : v 0 * (b.1.mulVec v) 1 - v 1 * (b.1.mulVec v) 0 = 0
  · obtain ⟨m, hm⟩ := exists_eq_smul hv h
    exact ⟨v, l, m, hv, hl, hm⟩
  · obtain ⟨u, m, hu, hm⟩ := exists_mulVec_eq b
    refine ⟨u, l, m, hu, ?_, hm⟩
    rw [eq_smul_one_of_mulVec_eq a hl hw h, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- With a common eigenvector of eigenvalues `l`, `m`, where `l ≠ l⁻¹`, commuting matrices of
determinant one have one of eigenvalues `l⁻¹`, `m⁻¹`. -/
theorem exists_inv_mulVec_eq {a b : SL(2, K)} (hab : Commute a b) {v : Fin 2 → K} (hv : v ≠ 0)
    {l m : K} (hl : a.1.mulVec v = l • v) (hm : b.1.mulVec v = m • v) (hne : l ≠ l⁻¹) :
    ∃ w : Fin 2 → K, w ≠ 0 ∧ a.1.mulVec w = l⁻¹ • w ∧ b.1.mulVec w = m⁻¹ • w := by
  obtain ⟨hl0, htr⟩ := Canon.CharacterVariety.trace_eq_add_inv_of_eigenvector a hv hl
  obtain ⟨w, hw, hlw⟩ : ∃ w : Fin 2 → K, w ≠ 0 ∧ a.1.mulVec w = l⁻¹ • w := by
    have hdet : (a.1 - l⁻¹ • (1 : Matrix (Fin 2) (Fin 2) K)).det = 0 := by
      have h1 := a.2
      rw [Matrix.det_fin_two] at h1
      rw [Matrix.trace_fin_two] at htr
      have h2 : l * l⁻¹ = 1 := mul_inv_cancel₀ hl0
      simp [Matrix.det_fin_two]
      linear_combination h1 - l⁻¹ * htr - h2
    obtain ⟨w, hw, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    refine ⟨w, hw, ?_⟩
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
  have hbw : a.1.mulVec (b.1.mulVec w) = l⁻¹ • b.1.mulVec w := by
    rw [Matrix.mulVec_mulVec, ← SpecialLinearGroup.coe_mul, hab.eq, SpecialLinearGroup.coe_mul,
      ← Matrix.mulVec_mulVec, hlw, Matrix.mulVec_smul]
  obtain ⟨m', hm'⟩ : ∃ m', b.1.mulVec w = m' • w := by
    refine exists_eq_smul hw (by_contra fun h => hne ?_)
    have := eq_smul_one_of_mulVec_eq a hlw hbw h
    rw [this, Matrix.smul_mulVec, Matrix.one_mulVec] at hl
    exact ((smul_left_injective K hv hl)).symm
  refine ⟨w, hw, hlw, ?_⟩
  obtain ⟨hm0, h1⟩ := Canon.CharacterVariety.trace_eq_add_inv_of_eigenvector b hv hm
  obtain ⟨hm'0, h2⟩ := Canon.CharacterVariety.trace_eq_add_inv_of_eigenvector b hw hm'
  have hcases : (m' - m) * (m' * m - 1) = 0 := by
    have h3 := h2.symm.trans h1
    field_simp at h3
    linear_combination h3
  rcases mul_eq_zero.1 hcases with h | h
  · rw [sub_eq_zero] at h
    subst h
    by_cases hd : v 0 * w 1 - v 1 * w 0 = 0
    · obtain ⟨c, rfl⟩ := exists_eq_smul hv hd
      have hc : c ≠ 0 := fun h => hw (by rw [h, zero_smul])
      rw [Matrix.mulVec_smul, hl, smul_smul, smul_smul] at hlw
      exact absurd (mul_left_cancel₀ hc ((smul_left_injective K hv hlw).trans (mul_comm _ _))) hne
    · have hb := congrArg Matrix.det (eq_smul_one_of_mulVec_eq b hm hm' hd)
      simp [b.2] at hb
      rw [hm', show m'⁻¹ = m' from inv_eq_of_mul_eq_one_left (by linear_combination -hb)]
  · rw [hm', inv_eq_of_mul_eq_one_left (sub_eq_zero.1 h)]

end Matrix.SpecialLinearGroup

namespace APolynomial

open MvPolynomial

/-- A finitely generated subalgebra of a field over `ℂ` has a point over `ℂ`. -/
theorem exists_algHom_adjoin {L : Type*} [Field L] [Algebra ℂ L] {E : Set L} (hE : E.Finite) :
    Nonempty (Algebra.adjoin ℂ E →ₐ[ℂ] ℂ) := by
  set S := Algebra.adjoin ℂ E
  have : Algebra.FiniteType ℂ S :=
    (Subalgebra.fg_iff_finiteType S).1 (Subalgebra.fg_def.2 ⟨E, hE, rfl⟩)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal S
  let := Ideal.Quotient.field M
  have : Module.Finite ℂ (S ⧸ M) := finite_of_finite_type_of_isJacobsonRing ℂ (S ⧸ M)
  exact ⟨((AlgEquiv.ofBijective (Algebra.ofId ℂ (S ⧸ M))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := S ⧸ M))).symm.toAlgHom).comp
      (Ideal.Quotient.mkₐ ℂ M)⟩

/-- A representation with values in a subalgebra, as one over it. -/
theorem exists_lift_of_forall_mem {G : Type*} [Group G] {L : Type*} [Field L] [Algebra ℂ L]
    (ρ : G →* SL(2, L)) (S : Subalgebra ℂ L) (hρ : ∀ γ i j, (ρ γ).1 i j ∈ S) :
    ∃ ρS : G →* SL(2, S), ∀ γ i j, ((ρS γ).1 i j : L) = (ρ γ).1 i j := by
  have hinj : Function.Injective (SpecialLinearGroup.map (n := Fin 2) S.val.toRingHom) :=
    fun a b h => Subtype.ext (Matrix.ext fun i j => Subtype.ext
      (congrFun (congrFun (congrArg Subtype.val h) i) j))
  let M : G → SL(2, S) := fun γ => ⟨Matrix.of fun i j => ⟨_, hρ γ i j⟩, Subtype.ext
    ((RingHom.map_det S.val.toRingHom _).trans
      ((congrArg Matrix.det (Matrix.ext fun i j => rfl :
      S.val.toRingHom.mapMatrix (Matrix.of fun i j => ⟨_, hρ γ i j⟩) = (ρ γ).1)).trans (ρ γ).2))⟩
  have hM : ∀ γ, SpecialLinearGroup.map S.val.toRingHom (M γ) = ρ γ := fun γ =>
    Subtype.ext (Matrix.ext fun i j => rfl)
  exact ⟨MonoidHom.mk' M fun x y => hinj (by rw [map_mul, hM, hM, hM, map_mul]),
    fun γ i j => rfl⟩

/-- A polynomial that does not vanish at the eigenvalues of two elements in a representation over
an extension of `ℂ` does not vanish on the eigenvalue set. -/
theorem exists_mem_eigenvalueSet_of_mulVec_eq {G : Type*} [Group G] [Group.FG G] {ℓ μ : G}
    {L : Type*} [Field L] [Algebra ℂ L] (ρ : G →* SL(2, L)) {v : Fin 2 → L} (hv : v ≠ 0)
    {l m : L} (hl : (ρ ℓ).1.mulVec v = l • v) (hm : (ρ μ).1.mulVec v = m • v)
    {g : MvPolynomial (Fin 2) ℂ} (h0 : aeval ![l, m] g ≠ 0) :
    ∃ x ∈ eigenvalueSet G ℓ μ, aeval x g ≠ 0 := by
  classical
  obtain ⟨T, hT, hTfin⟩ := Group.fg_iff.1 ‹Group.FG G›
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hv
  set E₀ : Set L := {l, m, v 0, v 1, (v i₀)⁻¹, (aeval ![l, m] g)⁻¹} with hE₀
  set E : Set L := (fun p : G × Fin 2 × Fin 2 => (ρ p.1).1 p.2.1 p.2.2) '' (T ×ˢ Set.univ) ∪ E₀
  obtain ⟨χ⟩ := exists_algHom_adjoin
    (show E.Finite from ((hTfin.prod Set.finite_univ).image _).union (Set.toFinite _))
  set S := Algebra.adjoin ℂ E
  have hE : ∀ {y}, y ∈ E₀ → y ∈ S := fun hy => Algebra.subset_adjoin (Or.inr hy)
  have hlS : l ∈ S := hE (Or.inl rfl)
  have hmS : m ∈ S := hE (Or.inr (Or.inl rfl))
  have hv0S : v 0 ∈ S := hE (Or.inr (Or.inr (Or.inl rfl)))
  have hv1S : v 1 ∈ S := hE (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hiS : (v i₀)⁻¹ ∈ S := hE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hgS : (aeval ![l, m] g)⁻¹ ∈ S := hE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  have hρS : ∀ γ i j, (ρ γ).1 i j ∈ S := fun γ => by
    refine Subgroup.closure_induction (k := T) (p := fun γ _ => ∀ i j, (ρ γ).1 i j ∈ S)
      (fun t ht i j => Algebra.subset_adjoin (Or.inl ⟨(t, i, j), ⟨ht, trivial⟩, rfl⟩))
      (fun i j => ?_) (fun x y _ _ hx hy i j => ?_)
      (fun x _ hx i j => ?_) (hT ▸ Subgroup.mem_top γ)
    · rw [map_one]
      show (1 : Matrix (Fin 2) (Fin 2) L) i j ∈ S
      rw [Matrix.one_apply]
      split_ifs
      · exact one_mem S
      · exact zero_mem S
    · rw [map_mul]
      show ((ρ x).1 * (ρ y).1) i j ∈ S
      rw [Matrix.mul_apply]
      exact sum_mem fun k _ => mul_mem (hx i k) (hy k j)
    · rw [map_inv]
      show (ρ x).1.adjugate i j ∈ S
      rw [Matrix.adjugate_fin_two]
      fin_cases i <;> fin_cases j <;>
        first | exact hx _ _ | exact neg_mem (hx _ _)
  obtain ⟨ρS, hρS⟩ := exists_lift_of_forall_mem ρ S hρS
  set ρC : G →* SL(2, ℂ) := (SpecialLinearGroup.map χ.toRingHom).comp ρS
  let w : Fin 2 → S := ![⟨v 0, hv0S⟩, ⟨v 1, hv1S⟩]
  have hw : ∀ i, (w i : L) = v i := fun i => by fin_cases i <;> rfl
  have heig : ∀ (γ : G) (c : S), (ρ γ).1.mulVec v = (c : L) • v →
      (ρC γ).1.mulVec (fun i => χ (w i)) = χ c • fun i => χ (w i) := fun γ c hc => by
    funext i
    have h1 : (ρS γ).1.mulVec w i = c * w i := Subtype.ext (by
      have := congrFun hc i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this ⊢
      push_cast
      simp only [hw, hρS]
      exact this)
    exact (RingHom.map_mulVec χ.toRingHom _ _ i).symm.trans
      ((congrArg χ h1).trans (map_mul χ _ _))
  have hw0 : (fun i => χ (w i)) ≠ 0 := fun h => by
    have h1 : w i₀ * ⟨_, hiS⟩ = 1 := Subtype.ext (by
      rw [MulMemClass.coe_mul, hw]
      exact mul_inv_cancel₀ hi₀)
    have := congrArg χ h1
    rw [map_mul, show χ (w i₀) = 0 from congrFun h i₀, zero_mul, map_one] at this
    exact zero_ne_one this
  refine ⟨![χ ⟨l, hlS⟩, χ ⟨m, hmS⟩], (mem_eigenvalueSet_iff_other ℓ μ (_, _)).1
    ⟨ρC, _, hw0, heig ℓ ⟨l, hlS⟩ hl, heig μ ⟨m, hmS⟩ hm⟩, fun h3 => ?_⟩
  let ψS : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] S := aeval ![⟨l, hlS⟩, ⟨m, hmS⟩]
  have h1 : χ.comp ψS = aeval ![χ ⟨l, hlS⟩, χ ⟨m, hmS⟩] := MvPolynomial.algHom_ext fun i => by
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    fin_cases i <;> rfl
  have h2 : S.val.comp ψS = aeval ![l, m] := MvPolynomial.algHom_ext fun i => by
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    fin_cases i <;> rfl
  have h4 : ψS g * ⟨_, hgS⟩ = 1 := Subtype.ext (by
    rw [MulMemClass.coe_mul, show ((ψS g : S) : L) = aeval ![l, m] g from DFunLike.congr_fun h2 g]
    exact mul_inv_cancel₀ h0)
  have := congrArg χ h4
  rw [map_mul, show χ (ψS g) = 0 from (DFunLike.congr_fun h1 g).trans h3, zero_mul, map_one]
    at this
  exact zero_ne_one this

end APolynomial

open APolynomial MvPolynomial in
/-- The eigenvalues of two elements in a representation over an extension of `ℂ`, with a common
eigenvector, are a zero of the A-polynomial if they are not both algebraic and the eigenvalue set
is not dense in the plane. -/
theorem IsAPolynomial.aeval_eq_zero_of_mulVec_eq {G : Type*} [Group G] [Group.FG G] {ℓ μ : G}
    {A : MvPolynomial (Fin 2) ℤ} (hA : IsAPolynomial G ℓ μ A)
    (hI : vanishingIdeal ℂ (eigenvalueSet G ℓ μ) ≠ ⊥) {L : Type*} [Field L] [Algebra ℂ L]
    (ρ : G →* SL(2, L)) {v : Fin 2 → L} (hv : v ≠ 0) {l m : L}
    (hl : (ρ ℓ).1.mulVec v = l • v) (hm : (ρ μ).1.mulVec v = m • v)
    (ht : Transcendental ℂ l ∨ Transcendental ℂ m) :
    aeval ![l, m] A = 0 := by
  classical
  set ψ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L := aeval ![l, m]
  -- the vanishing ideal lies in the kernel
  have hle : vanishingIdeal ℂ (eigenvalueSet G ℓ μ) ≤ RingHom.ker ψ := fun g hg => by
    by_contra h0
    obtain ⟨x, hx, hgx⟩ := exists_mem_eigenvalueSet_of_mulVec_eq ρ hv hl hm h0
    exact hgx (hg x hx)
  -- the component of the zero
  have hp : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  obtain ⟨P, hP, hPψ⟩ := Ideal.exists_minimalPrimes_le hle
  have := hP.1.1
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hdim : ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ P) = 1 := by
    refine le_antisymm ?_ ?_
    · have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
        (mem_nonZeroDivisors_of_ne_zero hr0)
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
        Nat.card_fin] at h1
      have h2 := ringKrullDim_le_of_surjective (Ideal.Quotient.factor
        ((Ideal.span_singleton_le_iff_mem _).2 (hP.1.2 hr))) (Ideal.Quotient.factor_surjective _)
      generalize ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {r}) = d at h1 h2
      refine h2.trans ?_
      induction d with
      | bot => exact bot_le
      | coe d =>
        induction d with
        | top => norm_cast at h1
        | coe d =>
          norm_cast at h1 ⊢
          have : d + 1 ≤ 2 := by exact_mod_cast h1
          omega
    · by_contra hlt
      have : Ring.KrullDimLE 0 (MvPolynomial (Fin 2) ℂ ⧸ P) := by
        rw [Ring.krullDimLE_iff]
        generalize ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ P) = d at hlt
        induction d with
        | bot => exact bot_le
        | coe d => norm_cast at hlt ⊢; exact (Order.lt_one_iff.1 (not_le.1 hlt)).le
      have hmax : P.IsMaximal :=
          Ideal.Quotient.maximal_of_isField _ Ring.KrullDimLE.isField_of_isDomain
      obtain ⟨x, hx⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.1 hmax
      have hz : ∀ i, ψ (X i) = algebraMap ℂ L (x i) := fun i => by
        have : X i - C (x i) ∈ P := by rw [hx, mem_vanishingIdeal_singleton_iff]; simp
        have := hPψ this
        rwa [RingHom.mem_ker, map_sub, sub_eq_zero, ← algebraMap_eq, ψ.commutes] at this
      rcases ht with h | h
      · exact h ((show algebraMap ℂ L (x 0) = l by simpa [ψ] using (hz 0).symm) ▸
          isAlgebraic_algebraMap _)
      · exact h ((show algebraMap ℂ L (x 1) = m by simpa [ψ] using (hz 1).symm) ▸
          isAlgebraic_algebraMap _)
  set f := map (Int.castRingHom ℂ) A with hf
  have hzero : zeroLocus ℂ (Ideal.span {f}) = purePart ℂ 1 (eigenvalueSet G ℓ μ) :=
    hA.2.2.trans (purePart_zeroLocus_vanishingIdeal 1 _)
  have hfP : f ∈ P := by
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P]
    intro x hx
    have hxf : x ∈ zeroLocus ℂ (Ideal.span {f}) := hzero ▸ mem_purePart.2 ⟨P, hP, hdim, hx⟩
    exact hxf f (Ideal.mem_span_singleton_self f)
  have := hPψ hfP
  rwa [RingHom.mem_ker, hf, ← algebraMap_int_eq, aeval_map_algebraMap] at this

namespace CharacterVariety

variable {L : Type*} [Field L] (O : ValuationSubring L)

/-- Let the monomials in `l`, `m` that are units at a place be those parallel to a vector `d` and
`E` a set of exponents on one side of the line through `u` and `u + d`.  Then for `(l, m)` or for
`(l⁻¹, m⁻¹)` the monomial at `u` is the largest of those of `E`. -/
theorem forall_zpow_mul_mem_or {l m : L} (hl : l ≠ 0) (hm : m ≠ 0) {d : ℤ × ℤ}
    (hunit : ∀ i j : ℤ, O.valuation (l ^ i * m ^ j) = 1 ↔ i * d.2 = j * d.1) {E : Set (ℤ × ℤ)}
    (hE : (∀ e ∈ E, 0 ≤ e.1 * d.2 - e.2 * d.1) ∨ ∀ e ∈ E, e.1 * d.2 - e.2 * d.1 ≤ 0) :
    (∀ e ∈ E, l ^ e.1 * m ^ e.2 ∈ O) ∨ ∀ e ∈ E, l⁻¹ ^ e.1 * m⁻¹ ^ e.2 ∈ O := by
  simp_rw [_root_.inv_zpow, ← mul_inv, ← O.valuation_le_one_iff, map_inv₀]
  set W : ℤ × ℤ → O.ValueGroup := fun e => O.valuation (l ^ e.1 * m ^ e.2) with hW
  set δ : ℤ × ℤ → ℤ := fun e => e.1 * d.2 - e.2 * d.1 with hδ
  have hpos : ∀ e, 0 < W e := fun e =>
    (Valuation.pos_iff _).2 (mul_ne_zero (zpow_ne_zero _ hl) (zpow_ne_zero _ hm))
  -- the value of a monomial depends on the distance from the line only
  have key : ∀ e e' : ℤ × ℤ, W e ^ δ e' = W e' ^ δ e := fun e e' => by
    have h := (hunit (e.1 * δ e' - e'.1 * δ e) (e.2 * δ e' - e'.2 *
        δ e)).2 (by simp only [hδ]; ring)
    have hsplit : l ^ (e.1 * δ e' - e'.1 * δ e) * m ^ (e.2 * δ e' - e'.2 * δ e) =
        (l ^ e.1 * m ^ e.2) ^ δ e' / (l ^ e'.1 * m ^ e'.2) ^ δ e := by
      rw [zpow_sub₀ hl, zpow_sub₀ hm, mul_zpow, mul_zpow, ← _root_.zpow_mul, ← _root_.zpow_mul,
        ← _root_.zpow_mul, ← _root_.zpow_mul, div_mul_div_comm]
    rw [hsplit, map_div₀, map_zpow₀, map_zpow₀,
      div_eq_one_iff_eq (zpow_ne_zero _ (hpos e').ne')] at h
    exact h
  have hzero : ∀ e, δ e = 0 → W e = 1 := fun e he => (hunit _ _).2 (sub_eq_zero.1 he)
  have hsign : ∀ e e' : ℤ × ℤ, 0 < δ e * δ e' → W e ≤ 1 → W e' ≤ 1 := fun e e' hpos' hle => by
    by_contra! hlt
    rcases lt_or_gt_of_ne (fun h : δ e = 0 => by simp [h] at hpos') with hneg | hp
    · have h' : δ e' < 0 := neg_of_mul_pos_right hpos' hneg.le
      have h1 : 1 ≤ W e ^ δ e' := one_le_zpow_of_nonpos₀ (hpos e) hle h'.le
      have h2 : W e' ^ δ e < 1 := zpow_lt_one_of_neg₀ hlt hneg
      exact (key e e' ▸ h1).not_gt h2
    · have h' : 0 < δ e' := pos_of_mul_pos_right hpos' hp.le
      have h1 : W e ^ δ e' ≤ 1 := zpow_le_one₀ (hpos e) hle h'.le
      have h2 : 1 < W e' ^ δ e := one_lt_zpow₀ hlt hp
      exact (key e e' ▸ h1).not_gt h2
  by_cases hall : ∀ e ∈ E, W e ≤ 1
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨e₀, he₀, hlt⟩ := hall
    refine Or.inr fun e he => inv_le_one_of_one_le₀ (le_of_not_gt fun h => ?_)
    have hd0 : δ e₀ ≠ 0 := fun h0 => hlt.ne' (hzero _ h0)
    have hd : δ e ≠ 0 := fun h0 => h.ne (hzero _ h0)
    refine hlt.not_ge (hsign e e₀ ?_ h.le)
    rcases hE with hE | hE
    · exact mul_pos (lt_of_le_of_ne (hE e he) hd.symm) (lt_of_le_of_ne (hE e₀ he₀) hd0.symm)
    · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (hE e he) hd)
        (lt_of_le_of_ne (hE e₀ he₀) hd0)

/-- An element of a field over `ℂ` that is no unit at a place containing `ℂ` is transcendental. -/
theorem transcendental_of_valuation_ne_one [Algebra ℂ L] (hC : ∀ c : ℂ, algebraMap ℂ L c ∈ O)
    {z : L} (hz : z ≠ 0) (hv : O.valuation z ≠ 1) : Transcendental ℂ z := fun halg => by
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one ℂ z
    (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible halg.isIntegral))
  refine hv (le_antisymm ((O.valuation_le_one_iff _).2 (hC c)) ?_)
  have h : O.valuation (algebraMap ℂ L c⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (hC c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 hz)] at h

/-- A non-zero element and its inverse have regular sum exactly at the places where it is a
unit. -/
theorem add_inv_mem_iff {z : L} (hz : z ≠ 0) : z + z⁻¹ ∈ O ↔ O.valuation z = 1 := by
  rw [← O.valuation_le_one_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 1 < O.valuation z⁻¹ := by
        rw [map_inv₀]; exact (one_lt_inv₀ ((Valuation.pos_iff _).2 hz)).2 hlt
      rw [Valuation.map_add_eq_of_lt_right _ (hlt.trans h1)] at h
      exact h1.not_ge h
    · have h1 : O.valuation z⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      rw [Valuation.map_add_eq_of_lt_left _ (h1.trans hgt)] at h
      exact hgt.not_ge h
  · exact (O.valuation.map_add _ _).trans (by rw [map_inv₀, h, inv_one, max_self])

/-- The exponents of a polynomial in two variables lie on one side of the line of each side of
its Newton polygon. -/
theorem exists_sign_of_isNewtonSide {A : MvPolynomial (Fin 2) ℤ} {u v : ℤ × ℤ}
    (h : A.IsNewtonSide u v) :
    (∀ e ∈ A.support, 0 ≤ ((e 0 : ℤ) - u.1) * (v.2 - u.2) - ((e 1 : ℤ) - u.2) * (v.1 - u.1)) ∨
      ∀ e ∈ A.support, ((e 0 : ℤ) - u.1) * (v.2 - u.2) - ((e 1 : ℤ) - u.2) * (v.1 - u.1) ≤ 0 := by
  obtain ⟨p, q, ⟨-, hpq, hsl⟩, hnonneg⟩ :=
    Canon.CharacterVariety.exists_conormal (APolynomial.isNewtonSide_exponentSupport h)
  have hpos : 0 < p ^ 2 + q ^ 2 := by
    rcases eq_or_ne p 0 with rfl | hp
    · rcases Int.isUnit_iff.1 (isCoprime_zero_left.1 hpq) with rfl | rfl <;> norm_num
    · positivity
  have key : ∀ e : Fin 2 →₀ ℕ, (((e 0 : ℤ) - u.1) * (v.2 - u.2) -
      ((e 1 : ℤ) - u.2) * (v.1 - u.1)) * (p ^ 2 + q ^ 2) =
      -((q * ((e 1 : ℤ) - u.2) - p * ((e 0 : ℤ) - u.1)) *
        (p * (v.2 - u.2) + q * (v.1 - u.1))) := fun e => by
    linear_combination
      (((e 0 : ℤ) - u.1) * q + ((e 1 : ℤ) - u.2) * p) * hsl
  have hD : ∀ e ∈ A.support, 0 ≤ q * ((e 1 : ℤ) - u.2) - p * ((e 0 : ℤ) - u.1) :=
    fun e he => hnonneg _ (by rw [APolynomial.exponentSupport_toIterated]; exact ⟨e, he, rfl⟩)
  rcases le_total (p * (v.2 - u.2) + q * (v.1 - u.1)) 0 with hs | hs
  · exact Or.inl fun e he => nonneg_of_mul_nonneg_left
      ((key e).symm ▸ neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hD e he) hs)) hpos
  · exact Or.inr fun e he => nonpos_of_mul_nonpos_left
      ((key e).symm ▸ neg_nonpos.2 (mul_nonneg (hD e he) hs)) hpos

/-- A lift of an ideal point of characters embeds the function field of the characters in that
of the representations, places and traces corresponding. -/
theorem exists_residueField_algHom_of_isLift {G : Type*} [Group G]
    {P : Ideal (Canon.CharacterVariety.coordinateRing G)} [P.IsPrime]
    {x : ValuationSubring P.ResidueField} {Q : Ideal (Canon.CharacterVariety.representationRing G)}
    [Q.IsPrime] {y : ValuationSubring Q.ResidueField}
    (h : Canon.CharacterVariety.IsLift P x Q y) :
    ∃ i : P.ResidueField →ₐ[ℂ] Q.ResidueField, (∀ z, z ∈ x ↔ i z ∈ y) ∧
      ∀ g, i (algebraMap _ P.ResidueField (Canon.CharacterVariety.regularTraceFunction G g)) =
        (Canon.CharacterVariety.tautologicalRepresentation Q g).1.trace := by
  have hsurj : Function.Surjective (Canon.CharacterVariety.characterPolynomialMap G) :=
    (AlgHom.range_eq_top _).mp Canon.CharacterVariety.characterPolynomialMap_range
  have hnt : Nontrivial (Canon.CharacterVariety.coordinateRing G ⧸ P) :=
    Ideal.Quotient.nontrivial_iff.2 (Ideal.IsPrime.ne_top ‹P.IsPrime›)
  obtain ⟨i, hi⟩ := Canon.CharacterVariety.exists_residueField_algHom hsurj
    (Canon.CharacterVariety.representationPolynomialMap G) h.dominant
  refine ⟨i, fun z => ?_, fun g => ?_⟩
  · obtain ⟨f, d, hd, rfl⟩ := IsFractionRing.div_surjective
      (A := Canon.CharacterVariety.coordinateRing G ⧸ P) z
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
    obtain ⟨f, rfl⟩ := hsurj f
    obtain ⟨d, rfl⟩ := hsurj d
    have hd' : Canon.CharacterVariety.characterPolynomialMap G d ∉ P := fun h' =>
      nonZeroDivisors.ne_zero hd (Ideal.Quotient.eq_zero_iff_mem.2 h')
    rw [Ideal.algebraMap_quotient_residueField_mk, Ideal.algebraMap_quotient_residueField_mk,
      map_div₀, hi, hi]
    exact h.lies_over f d hd'
  · have := hi (MvPolynomial.X g)
    simp only [Canon.CharacterVariety.characterPolynomialMap,
      Canon.CharacterVariety.representationPolynomialMap, MvPolynomial.aeval_X] at this
    rw [this]
    simp [Canon.CharacterVariety.tautologicalRepresentation, Canon.CharacterVariety.traceElement,
      Matrix.trace_fin_two]
    rfl

/-- Let `O` be a place over `ℂ` of an algebraically closed field at which the traces of the
images of commuting elements `ℓ ^ i * μ ^ j` in a representation are regular exactly in the
direction of a side of the Newton polygon of their A-polynomial.  Their eigenvalues give a zero of
the A-polynomial at which the monomials at the ends of the side are the largest. -/
theorem exists_zero_mem_of_trace_mem_iff {G : Type*} [Group G] [Group.FG G] {ℓ μ : G}
    (hcomm : Commute ℓ μ) {A : MvPolynomial (Fin 2) ℤ} (hA : IsAPolynomial G ℓ μ A)
    {u v : ℤ × ℤ} (hside : A.IsNewtonSide u v) {K : Type*} [Field K] [Algebra ℂ K] [IsAlgClosed K]
    (O : ValuationSubring K) (hC : ∀ c : ℂ, algebraMap ℂ K c ∈ O) (ρ : G →* SL(2, K))
    (hreg : ∀ i j : ℤ, (ρ (ℓ ^ i * μ ^ j)).1.trace ∈ O ↔
      i * (v.2 - u.2) = j * (v.1 - u.1)) :
    ∃ l m : K, l ≠ 0 ∧ m ≠ 0 ∧ MvPolynomial.aeval ![l, m] A = 0 ∧
      (∀ i j : ℤ, (ρ (ℓ ^ i * μ ^ j)).1.trace = l ^ i * m ^ j + (l ^ i * m ^ j)⁻¹) ∧
      ∀ a ∈ A.support, l ^ ((a 0 : ℤ) - u.1) * m ^ ((a 1 : ℤ) - u.2) ∈ O ∧
        l ^ ((a 0 : ℤ) - v.1) * m ^ ((a 1 : ℤ) - v.2) ∈ O := by
  -- eigenvalues on a common eigenvector
  have hρc : Commute (ρ ℓ) (ρ μ) := hcomm.map ρ
  have heig : ∀ {w : Fin 2 → K}, w ≠ 0 → ∀ {l m : K}, (ρ ℓ).1.mulVec w = l • w →
      (ρ μ).1.mulVec w = m • w → l ≠ 0 ∧ m ≠ 0 ∧
      (∀ i j : ℤ, (ρ (ℓ ^ i * μ ^ j)).1.trace = l ^ i * m ^ j + (l ^ i * m ^ j)⁻¹) ∧
      ∀ i j : ℤ, O.valuation (l ^ i * m ^ j) = 1 ↔ i * (v.2 - u.2) = j * (v.1 - u.1) := by
    intro w hw l m hl hm
    have hl0 := (Canon.CharacterVariety.trace_eq_add_inv_of_eigenvector _ hw hl).1
    have hm0 := (Canon.CharacterVariety.trace_eq_add_inv_of_eigenvector _ hw hm).1
    have htr : ∀ i j : ℤ,
        (ρ (ℓ ^ i * μ ^ j)).1.trace = l ^ i * m ^ j + (l ^ i * m ^ j)⁻¹ := by
      intro i j
      refine (Canon.CharacterVariety.trace_eq_add_inv_of_eigenvector _ hw ?_).2
      rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
        Canon.CharacterVariety.zpow_mulVec_eigenvector ρ hm0 hm, Matrix.mulVec_smul,
        Canon.CharacterVariety.zpow_mulVec_eigenvector ρ hl0 hl, smul_smul, mul_comm]
    refine ⟨hl0, hm0, htr, fun i j => ?_⟩
    rw [← hreg, ← add_inv_mem_iff O (mul_ne_zero (zpow_ne_zero _ hl0) (zpow_ne_zero _ hm0)),
      ← htr]
  obtain ⟨w, l, m, hw, hl, hm⟩ := Matrix.SpecialLinearGroup.exists_common_mulVec_eq hρc
  obtain ⟨hl0, hm0, htr, hunit⟩ := heig hw hl hm
  have hnon : O.valuation l ≠ 1 ∨ O.valuation m ≠ 1 := by
    by_contra! h
    have h1 := (hunit 1 0).1 (by rw [_root_.zpow_one, zpow_zero, mul_one]; exact h.1)
    have h2 := (hunit 0 1).1 (by rw [_root_.zpow_one, zpow_zero, one_mul]; exact h.2)
    exact hside.1 (Prod.ext (by omega) (by omega))
  have hI : MvPolynomial.vanishingIdeal ℂ (APolynomial.eigenvalueSet G ℓ μ) ≠ ⊥ := by
    obtain ⟨B, hB, -⟩ := hA.exists_isAPolynomialOf_isNewtonSide hside
    intro h0
    refine hB.planeVanishingIdeal_ne_bot (eq_bot_iff.2 fun p hp => ?_)
    obtain ⟨p, rfl⟩ := (APolynomial.toIterated (R := ℂ)).surjective p
    rw [APolynomial.toIterated_mem_planeVanishingIdeal_iff, h0, Ideal.mem_bot] at hp
    rw [hp, map_zero]
    exact Ideal.zero_mem _
  -- the two choices of eigenvector
  set d : ℤ × ℤ := (v.1 - u.1, v.2 - u.2) with hd
  set E : Set (ℤ × ℤ) := {z | ∃ a ∈ A.support,
    z = ((a 0 : ℤ) - u.1, (a 1 : ℤ) - u.2) ∨ z = ((a 0 : ℤ) - v.1, (a 1 : ℤ) - v.2)}
  have hE : (∀ z ∈ E, 0 ≤ z.1 * d.2 - z.2 * d.1) ∨ ∀ z ∈ E, z.1 * d.2 - z.2 * d.1 ≤ 0 := by
    rcases exists_sign_of_isNewtonSide hside with h | h
    · refine Or.inl ?_
      rintro z ⟨a, ha, rfl | rfl⟩ <;> have := h a ha <;> simp only [hd] <;> linarith
    · refine Or.inr ?_
      rintro z ⟨a, ha, rfl | rfl⟩ <;> have := h a ha <;> simp only [hd] <;> linarith
  have hzero : ∀ {w : Fin 2 → K}, w ≠ 0 → ∀ {l m : K}, (ρ ℓ).1.mulVec w = l • w →
      (ρ μ).1.mulVec w = m • w → (O.valuation l ≠ 1 ∨ O.valuation m ≠ 1) →
      MvPolynomial.aeval ![l, m] A = 0 := fun hw l m hl hm hne =>
    hA.aeval_eq_zero_of_mulVec_eq hI ρ hw hl hm (hne.imp
      (transcendental_of_valuation_ne_one O hC (heig hw hl hm).1)
      (transcendental_of_valuation_ne_one O hC (heig hw hl hm).2.1))
  rcases forall_zpow_mul_mem_or O hl0 hm0 hunit hE with h | h
  · exact ⟨l, m, hl0, hm0, hzero hw hl hm hnon, htr,
      fun a ha => ⟨h _ ⟨a, ha, Or.inl rfl⟩, h _ ⟨a, ha, Or.inr rfl⟩⟩⟩
  · obtain ⟨w', hw', hl', hm'⟩ : ∃ w' : Fin 2 → K, w' ≠ 0 ∧
        (ρ ℓ).1.mulVec w' = l⁻¹ • w' ∧ (ρ μ).1.mulVec w' = m⁻¹ • w' := by
      have hne : ∀ {z : K}, z ≠ 0 → O.valuation z ≠ 1 → z ≠ z⁻¹ := fun hz hv heq => hv (by
        have h1 := congrArg O.valuation heq
        rw [map_inv₀] at h1
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hlt.trans ((one_lt_inv₀ ((Valuation.pos_iff _).2 hz)).2 hlt)).ne h1
        · exact ((inv_lt_one_of_one_lt₀ hgt).trans hgt).ne' h1)
      rcases hnon with hn | hn
      · exact Matrix.SpecialLinearGroup.exists_inv_mulVec_eq hρc hw hl hm (hne hl0 hn)
      · obtain ⟨w', h1, h2, h3⟩ :=
          Matrix.SpecialLinearGroup.exists_inv_mulVec_eq hρc.symm hw hm hl (hne hm0 hn)
        exact ⟨w', h1, h3, h2⟩
    obtain ⟨hl'0, hm'0, htr', -⟩ := heig hw' hl' hm'
    exact ⟨l⁻¹, m⁻¹, hl'0, hm'0,
      hzero hw' hl' hm' (by simpa using hnon), htr',
      fun a ha => ⟨h _ ⟨a, ha, Or.inl rfl⟩, h _ ⟨a, ha, Or.inr rfl⟩⟩⟩

/-- Over an ideal point of characters at which the traces of commuting elements `ℓ ^ i * μ ^ j`
are regular exactly in the direction of a side of the Newton polygon of their A-polynomial, with a
lift, their eigenvalues give a zero of the A-polynomial at which the monomials at the ends of the
side are the largest. -/
theorem exists_zero_mem_of_isNewtonSide.{w} {G : Type w} [Group G] [Group.FG G] {ℓ μ : G}
    (hcomm : Commute ℓ μ) {A : MvPolynomial (Fin 2) ℤ} (hA : IsAPolynomial G ℓ μ A)
    {u v : ℤ × ℤ} (hside : A.IsNewtonSide u v)
    {P : Ideal (Canon.CharacterVariety.coordinateRing G)} [P.IsPrime]
    {x : ValuationSubring P.ResidueField} {Q : Ideal (Canon.CharacterVariety.representationRing G)}
    [Q.IsPrime] {y : ValuationSubring Q.ResidueField}
    (hlift : Canon.CharacterVariety.IsLift P x Q y)
    {C : AlgebraicSet.Curve (characterCoordinateRing G)} {x' : AlgebraicSet.Place ℂ C.functionField}
    (e : C.functionField →ₐ[ℂ] P.ResidueField) (hmem : ∀ z, z ∈ x'.ring ↔ e z ∈ x)
    (he : ∀ γ : G, e (curveTrace C γ) =
      algebraMap _ P.ResidueField (Canon.CharacterVariety.regularTraceFunction G γ))
    (hreg : ∀ i j : ℤ, curveTrace C (ℓ ^ i * μ ^ j) ∈ x'.ring ↔
      i * (v.2 - u.2) = j * (v.1 - u.1)) :
    ∃ (L : Type w) (_ : Field L) (φ : C.functionField →+* L) (O : ValuationSubring L) (l m : L),
      O.comap φ = x'.ring ∧ l ≠ 0 ∧ m ≠ 0 ∧ MvPolynomial.aeval ![l, m] A = 0 ∧
        (∀ i j : ℤ, φ (curveTrace C (ℓ ^ i * μ ^ j)) = l ^ i * m ^ j + (l ^ i * m ^ j)⁻¹) ∧
        ∀ a ∈ A.support, l ^ ((a 0 : ℤ) - u.1) * m ^ ((a 1 : ℤ) - u.2) ∈ O ∧
          l ^ ((a 0 : ℤ) - v.1) * m ^ ((a 1 : ℤ) - v.2) ∈ O := by
  obtain ⟨i₀, hxy, hi₀⟩ := exists_residueField_algHom_of_isLift hlift
  let K := AlgebraicClosure Q.ResidueField
  let κ : Q.ResidueField →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ _ _
  obtain ⟨O, hO⟩ := Canon.CharacterVariety.exists_valuationSubring_mem_iff κ.toRingHom y
  set φ : C.functionField →ₐ[ℂ] K := κ.comp (i₀.comp e)
  have hcomap : O.comap φ.toRingHom = x'.ring := SetLike.ext fun z => by
    rw [hmem, hxy]
    exact hO _
  set ρ : G →* SL(2, K) := (SpecialLinearGroup.map κ.toRingHom).comp
    (Canon.CharacterVariety.tautologicalRepresentation Q)
  have htrace : ∀ γ, (ρ γ).1.trace = φ (curveTrace C γ) := fun γ => by
    show _ = κ (i₀ (e (curveTrace C γ)))
    rw [he, hi₀, Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]
    rfl
  have hC : ∀ c : ℂ, algebraMap ℂ K c ∈ O := fun c => by
    rw [← φ.commutes c]
    exact (SetLike.ext_iff.1 hcomap _).2 (x'.algebraMap_mem c)
  obtain ⟨l, m, hl, hm, hzero, htr, hsupp⟩ := exists_zero_mem_of_trace_mem_iff hcomm hA hside O hC ρ
    fun i j => by
      rw [htrace, ← hreg i j, ← hcomap]
      rfl
  exact ⟨K, inferInstance, φ.toRingHom, O, l, m, hcomap, hl, hm, hzero,
    fun i j => (htrace _).symm.trans (htr i j), hsupp⟩

end CharacterVariety
