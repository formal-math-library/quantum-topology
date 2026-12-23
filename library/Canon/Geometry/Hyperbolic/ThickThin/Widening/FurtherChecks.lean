import Canon.Geometry.Hyperbolic.ThickThin


namespace UpperHalfSpace

open scoped MatrixGroups
open Matrix.SpecialLinearGroup

theorem smul_toQuaternion (g : SL(2, ℂ)) (p : UpperHalfSpace) :
    (g • p).toQuaternion = g.moebiusQuaternion p.toQuaternion := by
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  have him := congrArg Complex.im hdet
  simp only [Complex.sub_im, Complex.mul_im, Complex.one_im] at him
  refine QuaternionAlgebra.ext rfl rfl rfl ?_
  change 0 = (g.moebiusQuaternion p.toQuaternion).imK
  rw [Matrix.SpecialLinearGroup.moebiusQuaternion, Quaternion.inv_def, mul_smul_comm]
  simp only [Quaternion.imK_smul, smul_eq_mul, UpperHalfSpace.toQuaternion_re,
    UpperHalfSpace.toQuaternion_imI, UpperHalfSpace.toQuaternion_imJ,
    UpperHalfSpace.toQuaternion_imK, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
    Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  refine (mul_eq_zero_of_right _ ?_).symm
  linear_combination (↑p : EuclideanSpace ℝ (Fin 3)) 2 * him

theorem injective_toQuaternion : Function.Injective UpperHalfSpace.toQuaternion := by
  intro p q h
  have h0 := congrArg (·.re) h
  have h1 := congrArg (·.imI) h
  have h2 := congrArg (·.imJ) h
  simp only [toQuaternion_re, toQuaternion_imI, toQuaternion_imJ] at h0 h1 h2
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem orbitRel_iff_exists_smul (Γ : Subgroup SL(2, ℂ)) (p q : UpperHalfSpace) :
    OrbitRel Γ p q ↔ ∃ g ∈ Γ, g • p = q := by
  simp only [OrbitRel, ← smul_toQuaternion, injective_toQuaternion.eq_iff]

theorem quot_mk_eq_iff (Γ : Subgroup SL(2, ℂ)) (p q : UpperHalfSpace) :
    Quot.mk (OrbitRel Γ) p = Quot.mk _ q ↔ ∃ g ∈ Γ, g • p = q := by
  have heq : Equivalence (OrbitRel Γ) := by
    refine ⟨fun x => (orbitRel_iff_exists_smul Γ x x).2 ⟨1, Γ.one_mem, one_smul _ _⟩,
      fun {x y} hxy => ?_, fun {x y z} hxy hyz => ?_⟩
    · obtain ⟨g, hg, rfl⟩ := (orbitRel_iff_exists_smul Γ _ _).1 hxy
      exact (orbitRel_iff_exists_smul Γ _ _).2 ⟨g⁻¹, Γ.inv_mem hg, inv_smul_smul g x⟩
    · obtain ⟨g, hg, rfl⟩ := (orbitRel_iff_exists_smul Γ _ _).1 hxy
      obtain ⟨h, hh, rfl⟩ := (orbitRel_iff_exists_smul Γ _ _).1 hyz
      exact (orbitRel_iff_exists_smul Γ _ _).2 ⟨h * g, Γ.mul_mem hh hg, mul_smul h g x⟩
  rw [Quot.eq, heq.eqvGen_iff, orbitRel_iff_exists_smul]

theorem neg_smul_eq (g : SL(2, ℂ)) (p : UpperHalfSpace) : (-g) • p = g • p := by
  apply injective_toQuaternion
  have hneg : ∀ z : ℂ, ((-z : ℂ) : Quaternion ℝ) = -(z : Quaternion ℝ) := fun z => by
    ext <;> simp
  rw [smul_toQuaternion, smul_toQuaternion]
  simp only [Matrix.SpecialLinearGroup.moebiusQuaternion, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.neg_apply, hneg, neg_mul, ← neg_add, inv_neg, mul_neg, neg_neg]

theorem parabolicTranslation_mul (a b : ℂ) :
    parabolicTranslation a * parabolicTranslation b = parabolicTranslation (a + b) := by
  apply Subtype.ext
  change !![(1 : ℂ), a; 0, 1] * !![1, b; 0, 1] = !![1, a + b; 0, 1]
  rw [Matrix.mul_fin_two]
  simp [add_comm]

theorem parabolicTranslation_zpow (a : ℂ) (m : ℤ) :
    parabolicTranslation a ^ m = parabolicTranslation (m * a) := by
  have h0 : parabolicTranslation 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [parabolicTranslation]
  have hinv : (parabolicTranslation a)⁻¹ = parabolicTranslation (-a) := by
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [parabolicTranslation_mul, neg_add_cancel, h0]
  induction m using Int.induction_on with
  | zero => simp [h0]
  | succ k ih =>
    rw [zpow_add_one, ih, parabolicTranslation_mul]
    push_cast
    ring_nf
  | pred k ih =>
    rw [zpow_sub_one, ih, hinv, parabolicTranslation_mul]
    push_cast
    ring_nf

theorem mem_translationLattice_iff (τ₁ τ₂ : ℂ) (g : SL(2, ℂ)) :
    g ∈ translationLattice τ₁ τ₂ ↔ ∃ m n : ℤ, g = parabolicTranslation (m * τ₁ + n * τ₂) := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    | one =>
      refine ⟨0, 0, ?_⟩
      simpa using parabolicTranslation_zpow 0 0
    | mul x y _ _ hx hy =>
      obtain ⟨m, n, rfl⟩ := hx
      obtain ⟨m', n', rfl⟩ := hy
      refine ⟨m + m', n + n', ?_⟩
      rw [parabolicTranslation_mul]
      push_cast
      ring_nf
    | inv x _ hx =>
      obtain ⟨m, n, rfl⟩ := hx
      refine ⟨-m, -n, ?_⟩
      rw [← zpow_neg_one, parabolicTranslation_zpow]
      push_cast
      ring_nf
  · rintro ⟨m, n, rfl⟩
    rw [← parabolicTranslation_mul, ← parabolicTranslation_zpow, ← parabolicTranslation_zpow]
    have h₁ : parabolicTranslation τ₁ ∈ translationLattice τ₁ τ₂ := by
      unfold translationLattice
      exact Subgroup.subset_closure (by simp)
    have h₂ : parabolicTranslation τ₂ ∈ translationLattice τ₁ τ₂ := by
      unfold translationLattice
      exact Subgroup.subset_closure (by simp)
    exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ h₁ m) (Subgroup.zpow_mem _ h₂ n)

end UpperHalfSpace
