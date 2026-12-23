/-
Cusp data in the frame of one of the cusps.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CocycleExact
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEightRigidity

/-!
# The group in the frame of a cusp

The meridian and the longitude of a cusp are conjugates of translations by the frame, and the group
has an element that moves the point at infinity of the frame: otherwise every element would keep
the heights of the frame and the quotient would not be a core and cusps.

## Main results

* `LowDimensionalTopology.Tower.coe_meridian`
* `LowDimensionalTopology.Tower.exists_lower_ne_zero`
* `LowDimensionalTopology.Tower.exists_eq_sub_conj`
-/

noncomputable section

open Canon Canon.UpperHalfSpace3
open scoped MatrixGroups

namespace LowDimensionalTopology.Tower

/-- The entries of a conjugate of a translation. -/
theorem conj_translationMatrix (b : SL(2, ℂ)) (v : ℂ) :
    (b * translationMatrix v * b⁻¹).1 =
      !![1 - v * b 0 0 * b 1 0, v * b 0 0 ^ 2; -(v * b 1 0 ^ 2), 1 + v * b 0 0 * b 1 0] := by
  have hdet := b.det_coe
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, translationMatrix_coe]
  ext x y
  fin_cases x <;> fin_cases y <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination hdet | ring

/-- A matrix that fixes infinity scales heights. -/
theorem height_smul_of_lower_eq_zero {U : SL(2, ℂ)} (hU : U 1 0 = 0) (p : UpperHalfSpace3) :
    (U • p).height = p.height * Complex.normSq (U 0 0) := by
  have hdet := U.det_coe
  rw [Matrix.det_fin_two, hU, mul_zero, sub_zero] at hdet
  have h1 : Complex.normSq (U 0 0) * Complex.normSq (U 1 1) = 1 := by
    rw [← map_mul, hdet, map_one]
  show p.height / p.heightFactor U = _
  rw [show p.heightFactor U = Complex.normSq (U 1 1) by simp [heightFactor, hU],
    div_eq_iff (right_ne_zero_of_mul (h1.trans_ne one_ne_zero))]
  linear_combination -p.height * h1

variable {ι : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)}
  {h : ι → ℝ} {m l : ι → Γ} {τ : ι → ℂ}

/-- The meridian is a conjugate of the translation by one. -/
theorem coe_meridian (hD : IsCuspData Γ g h m l τ) (i : ι) :
    (m i).1 = toIsometryEquiv (g i * translationMatrix 1 * (g i)⁻¹) := by
  refine IsometryEquiv.ext fun p => ?_
  have h := hD.meridian_smul i ((g i)⁻¹ • p)
  rw [smul_inv_smul] at h
  show m i • p = (g i * translationMatrix 1 * (g i)⁻¹) • p
  rw [h, mul_smul, mul_smul]

/-- The longitude is a conjugate of the translation by the cusp parameter. -/
theorem coe_longitude (hD : IsCuspData Γ g h m l τ) (i : ι) :
    (l i).1 = toIsometryEquiv (g i * translationMatrix (τ i) * (g i)⁻¹) := by
  refine IsometryEquiv.ext fun p => ?_
  have h := hD.longitude_smul i ((g i)⁻¹ • p)
  rw [smul_inv_smul] at h
  show l i • p = (g i * translationMatrix (τ i) * (g i)⁻¹) • p
  rw [h, mul_smul, mul_smul]

/-- **A cusp is moved.**  Some generator has a nonzero lower left entry in the frame of a cusp. -/
theorem exists_lower_ne_zero (hD : IsCuspData Γ g h m l τ) {n : ℕ}
    {φ : FreeGroup (Fin n) →* Γ} (hφ : Function.Surjective φ) (i₀ : ι) (U : Fin n → SL(2, ℂ))
    (hU : ∀ j, toIsometryEquiv (g i₀ * U j * (g i₀)⁻¹) = (φ (FreeGroup.of j)).1) :
    ∃ j, U j 1 0 ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ u : FreeGroup (Fin n), (FreeGroup.lift U u) 1 0 = 0 ∧
      toIsometryEquiv (g i₀ * FreeGroup.lift U u * (g i₀)⁻¹) = (φ u).1 := by
    intro u
    induction u using FreeGroup.induction_on with
    | C1 => simp
    | of x => simpa using And.intro (hcon x) (hU x)
    | inv_of x hx =>
      refine ⟨by simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hcon x], ?_⟩
      rw [(FreeGroup.lift U).map_inv, φ.map_inv, Subgroup.coe_inv, ← hx.2,
        ← toIsometryEquiv.map_inv]
      congr 1
      group
    | mul x y hx hy =>
      refine ⟨?_, ?_⟩
      · rw [(FreeGroup.lift U).map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
          Fin.sum_univ_two, hx.1, hy.1, zero_mul, mul_zero, add_zero]
      · rw [(FreeGroup.lift U).map_mul, φ.map_mul, Subgroup.coe_mul, ← hx.2, ← hy.2,
          ← toIsometryEquiv.map_mul]
        congr 1
        group
  have hlat : ∀ γ : Γ, ∃ a b : ℤ, γ = m i₀ ^ a * l i₀ ^ b := by
    intro γ
    obtain ⟨u, rfl⟩ := hφ γ
    obtain ⟨h10, hu⟩ := hall u
    set W := FreeGroup.lift U u
    have hdet := W.det_coe
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
    have hpos : 0 < Complex.normSq (W 0 0) :=
      Complex.normSq_pos.2 (left_ne_zero_of_mul (hdet.trans_ne one_ne_zero))
    let H := h i₀ + h i₀ / Complex.normSq (W 0 0)
    have hHpos : 0 < H := add_pos (hD.height_pos i₀) (div_pos (hD.height_pos i₀) hpos)
    refine (hD.eq_of_height_le i₀ i₀ (φ u) (g i₀ • axisPoint H hHpos) ?_ ?_).2
    · rw [inv_smul_smul]
      exact le_add_of_nonneg_right (div_pos (hD.height_pos i₀) hpos).le
    · rw [show φ u • g i₀ • axisPoint H hHpos =
        (g i₀ * W * (g i₀)⁻¹) • g i₀ • axisPoint H hHpos from
        DFunLike.congr_fun hu.symm _, mul_smul, mul_smul, inv_smul_smul, inv_smul_smul,
        height_smul_of_lower_eq_zero h10, ← div_le_iff₀ hpos]
      exact le_add_of_nonneg_left (hD.height_pos i₀).le
  have huniq : ∀ i, i = i₀ := by
    intro i
    obtain ⟨u, hu⟩ := hφ (m i)
    obtain ⟨h10, hu'⟩ := hall u
    rw [hu, coe_meridian hD] at hu'
    set C := (g i₀)⁻¹ * g i with hC
    have hCT : (C * translationMatrix 1 * C⁻¹) 1 0 = 0 := by
      rcases eq_or_eq_neg_of_toIsometryEquiv_eq hu' with he | he
      · rw [show C * translationMatrix 1 * C⁻¹ = (g i₀)⁻¹ * (g i₀ * FreeGroup.lift U u *
          (g i₀)⁻¹) * g i₀ by rw [he, hC]; group,
          show (g i₀)⁻¹ * (g i₀ * FreeGroup.lift U u * (g i₀)⁻¹) * g i₀ = FreeGroup.lift U u by
            group]
        exact h10
      · rw [show C * translationMatrix 1 * C⁻¹ = (g i₀)⁻¹ * -(g i₀ * FreeGroup.lift U u *
          (g i₀)⁻¹) * g i₀ by rw [he, neg_neg, hC]; group,
          mul_neg, neg_mul,
          show (g i₀)⁻¹ * (g i₀ * FreeGroup.lift U u * (g i₀)⁻¹) * g i₀ = FreeGroup.lift U u by
            group]
        simp [h10]
    rw [conj_translationMatrix] at hCT
    have hC10 : C 1 0 = 0 := by simpa using hCT
    have hdet := C.det_coe
    rw [Matrix.det_fin_two, hC10, mul_zero, sub_zero] at hdet
    have hpos : 0 < Complex.normSq (C 0 0) :=
      Complex.normSq_pos.2 (left_ne_zero_of_mul (hdet.trans_ne one_ne_zero))
    let H := h i + h i₀ / Complex.normSq (C 0 0)
    have hHpos : 0 < H := add_pos (hD.height_pos i) (div_pos (hD.height_pos i₀) hpos)
    refine (hD.eq_of_height_le i i₀ 1 (g i • axisPoint H hHpos) ?_ ?_).1
    · rw [inv_smul_smul]
      exact le_add_of_nonneg_right (div_pos (hD.height_pos i₀) hpos).le
    · rw [one_smul, ← mul_smul, height_smul_of_lower_eq_zero hC10, ← div_le_iff₀ hpos]
      exact le_add_of_nonneg_left (hD.height_pos i).le
  obtain ⟨K, hK, hcov⟩ := hD.exists_isCompact
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (f := fun p : UpperHalfSpace3 => ((g i₀)⁻¹ • p).height⁻¹)
    ((continuous_height.comp (continuous_const_smul _)).inv₀
      fun p => ((g i₀)⁻¹ • p).height_pos.ne').continuousOn
  let ε := min (h i₀) (|M| + 1)⁻¹
  have hεpos : 0 < ε := lt_min (hD.height_pos i₀) (by positivity)
  obtain ⟨γ, hγ⟩ := hcov (g i₀ • axisPoint ε hεpos)
  obtain ⟨a, b, hab⟩ := hlat γ
  have hheight : ((g i₀)⁻¹ • γ • g i₀ • axisPoint ε hεpos).height = ε := by
    rw [hab, hD.height_lattice_smul, inv_smul_smul]
    rfl
  rcases hγ with hγK | ⟨i, hi⟩
  · have h1 := hM _ hγK
    rw [hheight, Real.norm_of_nonneg (inv_nonneg.2 hεpos.le)] at h1
    have h2 : |M| + 1 ≤ ε⁻¹ := (le_inv_comm₀ hεpos (by positivity)).1 (min_le_right _ _)
    linarith [le_abs_self M]
  · rw [huniq i, hheight] at hi
    exact (min_le_left _ _).not_gt hi

/-- **Rigidity in matrices.**  A cocycle on the words with diagonal sums zero that kills
the relations and has no class at the cusps is a coboundary. -/
theorem exists_eq_sub_conj [Finite ι] (hD : IsCuspData Γ g h m l τ) {n : ℕ}
    {φ : FreeGroup (Fin n) →* Γ} (hφ : Function.Surjective φ) (a : SL(2, ℂ))
    {A : FreeGroup (Fin n) →* SL(2, ℂ)} (hA : ∀ u, toIsometryEquiv (a * A u * a⁻¹) = (φ u).1)
    (μ : ι → FreeGroup (Fin n)) (hμ : ∀ i, φ (μ i) = m i)
    (κ : FreeGroup (Fin n) → Matrix (Fin 2) (Fin 2) ℂ)
    (hκ : ∀ u w, κ (u * w) = κ u + (A u).1 * κ w * (A u)⁻¹.1)
    (htr : ∀ u, κ u 0 0 + κ u 1 1 = 0) (hker : ∀ u ∈ φ.ker, κ u = 0)
    (hμκ : ∀ i, (κ (μ i) * (A (μ i)).1) 0 0 + (κ (μ i) * (A (μ i)).1) 1 1 = 0) :
    ∃ C, ∀ u, κ u = C - (A u).1 * C * (A u)⁻¹.1 := by
  have hfac : ∀ u w, φ u = φ w → κ u = κ w := by
    intro u w huw
    have hk : u⁻¹ * w ∈ φ.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, huw, inv_mul_cancel]
    have := hκ u (u⁻¹ * w)
    rw [mul_inv_cancel_left, hker _ hk, Matrix.mul_zero, Matrix.zero_mul, add_zero] at this
    exact this.symm
  have hinv : ∀ b : SL(2, ℂ), b⁻¹.1 * b.1 = 1 := fun b => by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  -- the cocycle on the group
  let κ' : Γ → Sl2 := fun γ => Sl2.ofMatrix (a.1 * κ (Function.surjInv hφ γ) * a⁻¹.1)
  have hκ'φ : ∀ u, κ' (φ u) = Sl2.ofMatrix (a.1 * κ u * a⁻¹.1) := fun u => by
    simp only [κ', hfac _ u (Function.surjInv_eq hφ _)]
  have hadj : ∀ (u : FreeGroup (Fin n)) (Z : Matrix (Fin 2) (Fin 2) ℂ),
      Sl2.adjoint (φ u).1 (Sl2.ofMatrix (a.1 * Z * a⁻¹.1)) =
        Sl2.ofMatrix (a.1 * ((A u).1 * Z * (A u)⁻¹.1) * a⁻¹.1) := fun u Z => by
    rw [← hA, Sl2.adjoint_toIsometryEquiv, ← Sl2.ofMatrix_conj]
    simp only [mul_inv_rev, inv_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc a⁻¹.1, hinv, Matrix.one_mul, ← Matrix.mul_assoc a⁻¹.1 a.1, hinv,
      Matrix.one_mul]
  have hcoc : ∀ γ δ : Γ, κ' (γ * δ) = κ' γ + Sl2.adjoint γ.1 (κ' δ) := by
    intro γ δ
    obtain ⟨u, rfl⟩ := hφ γ
    obtain ⟨w, rfl⟩ := hφ δ
    rw [← map_mul, hκ'φ, hκ'φ, hκ'φ, hκ, hadj, ← Sl2.ofMatrix_add, Matrix.mul_add,
      Matrix.add_mul]
  have hz : ∀ i, Sl2.frameAdjoint (g i) (κ' (m i)) 2 = 0 := by
    intro i
    set b := a⁻¹ * g i with hb
    set Z := κ (μ i) with hZ
    rw [← hμ i, hκ'φ, Sl2.frameAdjoint, Sl2.adjoint_toIsometryEquiv, ← Sl2.ofMatrix_conj,
      show ((g i)⁻¹).1 * (a.1 * Z * a⁻¹.1) * ((g i)⁻¹⁻¹).1 = b⁻¹.1 * Z * b.1 by
        simp only [hb, mul_inv_rev, inv_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]]
    show (b⁻¹.1 * Z * b.1) 1 0 = 0
    have hM : (A (μ i)).1 = (b * translationMatrix 1 * b⁻¹).1 ∨
        (A (μ i)).1 = -(b * translationMatrix 1 * b⁻¹).1 := by
      have h' := hA (μ i)
      rw [hμ, coe_meridian hD] at h'
      have he' : ∀ X : SL(2, ℂ), a * A (μ i) * a⁻¹ = X → A (μ i) = a⁻¹ * X * a := fun X hX => by
        rw [← hX]; group
      rcases eq_or_eq_neg_of_toIsometryEquiv_eq h' with he | he
      · refine Or.inl ?_
        rw [he' _ he, hb]
        simp [Matrix.mul_assoc]
      · refine Or.inr ?_
        rw [he' _ he, hb]
        simp [Matrix.mul_assoc]
    have h0 := htr (μ i)
    have h1 := hμκ i
    rw [← hZ] at h0 h1
    rw [conj_translationMatrix] at hM
    simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rcases hM with hM | hM <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hM, Matrix.neg_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        at h1
    · linear_combination h1 - h0
    · linear_combination -h1 - h0
  obtain ⟨k, c, r, hcov⟩ := hD.exists_isCoreCover
  obtain ⟨C, hC⟩ := hcov.exists_eq_sub_adjoint hD κ' hcoc hz
  refine ⟨a⁻¹.1 * Sl2.toMatrix C * a.1, fun u => ?_⟩
  have hback : ∀ Z : Matrix (Fin 2) (Fin 2) ℂ, Z 0 0 + Z 1 1 = 0 →
      Sl2.toMatrix (Sl2.ofMatrix Z) = Z := fun Z hZ => by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [Sl2.toMatrix, Sl2.ofMatrix] <;>
      linear_combination (-(1 : ℂ) / 2) * hZ
  have hsum : ∀ (b : SL(2, ℂ)) (Z : Matrix (Fin 2) (Fin 2) ℂ),
      (b.1 * Z * b⁻¹.1) 0 0 + (b.1 * Z * b⁻¹.1) 1 1 = Z 0 0 + Z 1 1 := fun b Z => by
    have hdet := b.det_coe
    rw [Matrix.det_fin_two] at hdet
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
    linear_combination (Z 0 0 + Z 1 1) * hdet
  have h := congrArg Sl2.toMatrix (hC (φ u))
  rw [hκ'φ, hback _ ((hsum _ _).trans (htr u)), Sl2.toMatrix_sub, ← hA,
    Sl2.adjoint_toIsometryEquiv, hback _ ((hsum _ _).trans (by simp [Sl2.toMatrix]))] at h
  have h' := congrArg (fun Z => a⁻¹.1 * Z * a.1) h
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, mul_inv_rev, inv_inv,
    Matrix.SpecialLinearGroup.coe_mul, hinv, Matrix.mul_one] at h'
  rw [← Matrix.mul_assoc a⁻¹.1 a.1, ← Matrix.mul_assoc a⁻¹.1 a.1, hinv, Matrix.one_mul,
    Matrix.one_mul] at h'
  simpa only [Matrix.mul_assoc] using h'

end LowDimensionalTopology.Tower

end
