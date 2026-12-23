/-
Tests for the cusp shapes of a complete hyperbolic 3-manifold: the model of a rank two cusp, whose
cusp shapes are all integral fractional linear images of its modulus, the cusp at infinity of a
congruence subgroup of the Picard group, and the first properties of cusp shapes.
-/
import Canon.Hyperbolic.CuspShape
import Canon.Lemmas.Hyperbolic.CuspShapeModel

namespace Hyperbolic

namespace CuspShapeSanity

open Complex Matrix UpperHalfSpace CompleteStructure

/-! ### Integral fractional linear images of a complex number -/

/-- The complex numbers `α` and `α'` are equivalent: `α' = (n α + m) / (p α + q)` for integers
`n`, `m`, `p`, `q` with `n q - m p ≠ 0`, the denominator `p α + q` being non-zero. This is the
relation between the shapes of commensurable tori. -/
def Equivalent (α α' : ℂ) : Prop :=
  ∃ n m p q : ℤ, n * q - m * p ≠ 0 ∧ (p : ℂ) * α + q ≠ 0 ∧ α' = (n * α + m) / (p * α + q)

/-- Every complex number is equivalent to itself. -/
theorem equivalent_refl (α : ℂ) : Equivalent α α :=
  ⟨1, 0, 0, 1, by norm_num, by simp, by simp⟩

/-- The equivalence is symmetric: the inverse of `α ↦ (n α + m) / (p α + q)` is
`α' ↦ (q α' - m) / (-p α' + n)`, with the same determinant. -/
theorem equivalent_symm {α α' : ℂ} (h : Equivalent α α') : Equivalent α' α := by
  obtain ⟨n, m, p, q, hdet, hden, rfl⟩ := h
  have hdet' : (n : ℂ) * q - m * p ≠ 0 := by exact_mod_cast hdet
  have e1 : ((-p : ℤ) : ℂ) * ((n * α + m) / (p * α + q)) + (n : ℤ) =
      (n * q - m * p) / (p * α + q) := by
    push_cast
    field_simp
    ring
  have e2 : ((q : ℤ) : ℂ) * ((n * α + m) / (p * α + q)) + ((-m : ℤ) : ℂ) =
      (n * q - m * p) * α / (p * α + q) := by
    rw [eq_div_iff hden, add_mul, mul_assoc, div_mul_cancel₀ _ hden]
    push_cast
    ring
  refine ⟨q, -m, -p, n, fun h0 => hdet (by linarith), ?_, ?_⟩
  · rw [e1]
    exact div_ne_zero hdet' hden
  · rw [e1, e2, div_div_div_cancel_right₀ hden, mul_div_cancel_left₀ _ hdet']

/-- The equivalence is transitive: fractional linear maps compose by the product of their integer
matrices, and determinants multiply. -/
theorem equivalent_trans {α α' α'' : ℂ} (h : Equivalent α α') (h' : Equivalent α' α'') :
    Equivalent α α'' := by
  obtain ⟨n, m, p, q, hdet, hden, rfl⟩ := h
  obtain ⟨n', m', p', q', hdet', hden', rfl⟩ := h'
  have e : ((p' * n + q' * p : ℤ) : ℂ) * α + ((p' * m + q' * q : ℤ) : ℂ) =
      (p' * ((n * α + m) / (p * α + q)) + q') * (p * α + q) := by
    push_cast
    field_simp
    ring
  have hden'' : ((p' * n + q' * p : ℤ) : ℂ) * α + ((p' * m + q' * q : ℤ) : ℂ) ≠ 0 := by
    rw [e]
    exact mul_ne_zero hden' hden
  refine ⟨n' * n + m' * p, n' * m + m' * q, p' * n + q' * p, p' * m + q' * q, ?_, hden'', ?_⟩
  · have : (n' * n + m' * p) * (p' * m + q' * q) - (n' * m + m' * q) * (p' * n + q' * p) =
        (n' * q' - m' * p') * (n * q - m * p) := by ring
    rw [this]
    exact mul_ne_zero hdet' hdet
  · have eN : ((n' * n + m' * p : ℤ) : ℂ) * α + ((n' * m + m' * q : ℤ) : ℂ) =
        (n' * ((n * α + m) / (p * α + q)) + m') * (p * α + q) := by
      push_cast
      field_simp
      ring
    rw [eN, e, mul_div_mul_right _ _ hden]

/-- The shapes `i` and `√2 i` of two tori that are not commensurable are not equivalent. -/
theorem not_equivalent_I_sqrt_two_mul_I : ¬ Equivalent I (Real.sqrt 2 * I) := by
  rintro ⟨n, m, p, q, hdet, hden, h⟩
  have h1 : (Real.sqrt 2 * I) * ((p : ℂ) * I + q) = n * I + m := by
    rw [eq_div_iff hden] at h
    exact h
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp at hre him
  have hp : p = 0 := by
    by_contra hp
    have hirr := irrational_sqrt_two.mul_intCast hp
    exact hirr.ne_int (-m) (by push_cast; linarith)
  have hq : q = 0 := by
    by_contra hq
    have hirr := irrational_sqrt_two.mul_intCast hq
    exact hirr.ne_int n (by linarith)
  apply hdet
  rw [hp, hq]
  ring


/-! ### Cusp shapes of the model of a rank two cusp -/

/-- The model of a rank two cusp: in the orbit space of `H³` by the translations by `1` and by
`τ`, the cusp has the cusp shape `τ`. -/
theorem isCuspShape_cuspModel (τ : ℂ) (h : LinearIndependent ℝ ![1, τ]) :
    IsCuspShape (cuspModel 1 τ h) ((cuspModel 1 τ h).proj '' {p | 1 ≤ p.t}) τ := by
  refine ⟨1, isCuspHoroball_one_cuspModel 1 τ h, by rw [closedHoroball_one_eq], 1, 1,
    translation 1, translation τ, rfl, fun p => ?_, fun p => ?_,
    fun γ => ⟨fun hγ => hγ.1, fun hγ => ⟨hγ, image_closedHoroball_one_cuspModel 1 τ h hγ⟩⟩⟩
  · rw [one_smul, one_smul]
    rfl
  · rw [one_smul, one_smul]
    rfl

/-- A cusp shape is never a real number: the two generators of the group of the cusp torus are
translations in linearly independent directions. -/
theorem im_ne_zero_of_isCuspShape {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    {C : Set X} {α : ℂ} (hα : IsCuspShape S C α) : α.im ≠ 0 := by
  obtain ⟨g₀, ⟨-, γ₁', γ₂', w₁, w₂, h1', h2', hli, hstab'⟩, -, g, h, γ₁, γ₂, -, h1, h2, hstab⟩ :=
    hα
  have m1 : γ₁' ∈ Subgroup.closure {γ₁, γ₂} :=
    (hstab γ₁').1 ((hstab' γ₁').2 (Subgroup.subset_closure (Set.mem_insert _ _)))
  have m2 : γ₂' ∈ Subgroup.closure {γ₁, γ₂} :=
    (hstab γ₂').1 ((hstab' γ₂').2 (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨a, b, hab⟩ := (mem_closure_pair_iff_of_translation h1 h2).1 m1
  obtain ⟨c, d, hcd⟩ := (mem_closure_pair_iff_of_translation h1 h2).1 m2
  have key : ∀ (η : UpperHalfSpace ≃ᵢ UpperHalfSpace) (v w : ℂ),
      (∀ p : UpperHalfSpace, η (g • p) = g • UpperHalfSpace.mk (p.z + v) p.t p.t_pos) →
      (∀ p : UpperHalfSpace, η (g₀ • p) = g₀ • UpperHalfSpace.shift w p) →
      ∀ p : UpperHalfSpace, translation v ((g⁻¹ * g₀) • p) =
        (g⁻¹ * g₀) • UpperHalfSpace.mk (p.z + w) p.t p.t_pos := by
    intro η v w hv hw p
    have hg : g • ((g⁻¹ * g₀) • p) = g₀ • p := by rw [← mul_smul, mul_inv_cancel_left]
    have hA := hv ((g⁻¹ * g₀) • p)
    rw [hg, hw p] at hA
    have hB : g • ((g⁻¹ * g₀) • UpperHalfSpace.shift w p) = g₀ • UpperHalfSpace.shift w p := by
      rw [← mul_smul, mul_inv_cancel_left]
    rw [← hB] at hA
    exact (MulAction.injective g hA).symm
  have e1 := key γ₁' _ w₁ hab h1'
  have e2 := key γ₂' _ w₂ hcd h2'
  have hw₁ : w₁ ≠ 0 := by simpa using hli.ne_zero 0
  have hc := lower_left_eq_zero_of_translation_smul hw₁ e1
  have v1 := translation_vector_eq hc e1
  have v2 := translation_vector_eq hc e2
  intro him
  have hα' : α = (α.re : ℂ) := Complex.ext rfl (by simp [him])
  rw [LinearIndependent.pair_iff] at hli
  obtain ⟨hs, ht⟩ := hli (c + d * α.re) (-(a + b * α.re)) (by
    have : ((c + d * α.re : ℝ) : ℂ) * w₁ + ((-(a + b * α.re) : ℝ) : ℂ) * w₂ = 0 := by
      push_cast
      rw [← hα']
      linear_combination w₁ * v2 - w₂ * v1
    simpa [Complex.real_smul] using this)
  have hu := diag_mul_eq_one_of_lower_left_eq_zero (g⁻¹ * g₀) hc
  have h0 : (g⁻¹ * g₀) 0 0 ^ 2 * w₁ = 0 := by
    rw [← v1, hα']
    have : ((a + b * α.re : ℝ) : ℂ) = 0 := by
      have : a + b * α.re = 0 := by linarith
      exact_mod_cast this
    push_cast at this
    linear_combination this
  rcases mul_eq_zero.1 h0 with h0 | h0
  · rw [pow_eq_zero_iff two_ne_zero] at h0
    rw [h0, zero_mul] at hu
    exact zero_ne_one hu
  · exact hw₁ h0


/-- In the model of a rank two cusp with modulus `τ` the cusp shapes are the modulus up to the
choice of the two generators: every cusp shape `α` of every cusp neighbourhood, whatever the
coordinate and the generators chosen, is `(n τ + m) / (p τ + q)` for integers `n`, `m`, `p`, `q`
with `n q - m p = ± 1`. -/
theorem exists_int_det_of_isCuspShape_cuspModel {τ : ℂ} {h : LinearIndependent ℝ ![1, τ]}
    {C : Set (MulAction.orbitRel.Quotient
      (Subgroup.closure {translation 1, translation τ}) UpperHalfSpace)} {α : ℂ}
    (hα : IsCuspShape (cuspModel 1 τ h) C α) :
    ∃ n m p q : ℤ, (n * q - m * p = 1 ∨ n * q - m * p = -1) ∧ (p : ℂ) * τ + q ≠ 0 ∧
      α = (n * τ + m) / (p * τ + q) := by
  obtain ⟨g₀, -, -, g, ht, γ₁, γ₂, hB, h1, h2, hstab⟩ := hα
  have m1 : γ₁ ∈ (cuspModel 1 τ h).Γ :=
    ((hstab γ₁).2 (Subgroup.subset_closure (Set.mem_insert _ _))).1
  have m2 : γ₂ ∈ (cuspModel 1 τ h).Γ :=
    ((hstab γ₂).2 (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))).1
  obtain ⟨m, n, rfl⟩ := mem_closure_pair_translation.1 m1
  obtain ⟨m', n', rfl⟩ := mem_closure_pair_translation.1 m2
  have hc := lower_left_eq_zero_of_translation_smul one_ne_zero h1
  have v1 := translation_vector_eq hc h1
  have v2 := translation_vector_eq hc h2
  have s1 : translation 1 ∈ Subgroup.closure
      {translation (m * 1 + n * τ), translation (m' * 1 + n' * τ)} :=
    (hstab _).1 ⟨Subgroup.subset_closure (Set.mem_insert _ _), by
      rw [hB]
      exact translation_image_smul_setOf_le_t hc ht 1⟩
  have s2 : translation τ ∈ Subgroup.closure
      {translation (m * 1 + n * τ), translation (m' * 1 + n' * τ)} :=
    (hstab _).1 ⟨Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl), by
      rw [hB]
      exact translation_image_smul_setOf_le_t hc ht τ⟩
  obtain ⟨a, b, hab⟩ := mem_closure_pair_translation.1 s1
  obtain ⟨c, d, hcd⟩ := mem_closure_pair_translation.1 s2
  have e1 : (1 : ℂ) = a * (m * 1 + n * τ) + b * (m' * 1 + n' * τ) := by
    have := congrArg (fun γ : UpperHalfSpace ≃ᵢ UpperHalfSpace =>
      (γ (UpperHalfSpace.mk 0 1 one_pos)).z) hab
    simpa using this
  have e2 : τ = c * (m * 1 + n * τ) + d * (m' * 1 + n' * τ) := by
    have := congrArg (fun γ : UpperHalfSpace ≃ᵢ UpperHalfSpace =>
      (γ (UpperHalfSpace.mk 0 1 one_pos)).z) hcd
    simpa using this
  obtain ⟨i1, i2⟩ := int_eq_zero_of_combination_eq_zero h
    (m := a * m + b * m' - 1) (n := a * n + b * n') (by
      push_cast
      linear_combination -e1)
  obtain ⟨i3, i4⟩ := int_eq_zero_of_combination_eq_zero h
    (m := c * m + d * m') (n := c * n + d * n' - 1) (by
      push_cast
      linear_combination -e2)
  have hdet : (n' * m - m' * n) * (a * d - b * c) = 1 := by
    linear_combination (c * n + d * n') * i1 + i4 - (c * m + d * m') * i2
  have hu := diag_mul_eq_one_of_lower_left_eq_zero g hc
  have hg : g 0 0 ^ 2 ≠ 0 := by
    intro h0
    rw [pow_eq_zero_iff two_ne_zero] at h0
    rw [h0, zero_mul] at hu
    exact zero_ne_one hu
  have hb : (n : ℂ) * τ + m ≠ 0 := by
    intro h0
    apply hg
    rw [← mul_one (g 0 0 ^ 2), ← v1]
    linear_combination h0
  have hαb : α * ((n : ℂ) * τ + m) = n' * τ + m' := by
    linear_combination α * v1 - v2
  refine ⟨n', m', n, m, ?_, hb, ?_⟩
  · exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hdet)
  · rw [eq_div_iff hb, hαb]

/-- In the model of a rank two cusp with modulus `τ`, every cusp shape of every cusp
neighbourhood is equivalent to `τ`. -/
theorem equivalent_of_isCuspShape_cuspModel {τ : ℂ} {h : LinearIndependent ℝ ![1, τ]}
    {C : Set (MulAction.orbitRel.Quotient
      (Subgroup.closure {translation 1, translation τ}) UpperHalfSpace)} {α : ℂ}
    (hα : IsCuspShape (cuspModel 1 τ h) C α) : Equivalent τ α := by
  obtain ⟨n, m, p, q, hdet, hden, hαe⟩ := exists_int_det_of_isCuspShape_cuspModel hα
  refine ⟨n, m, p, q, ?_, hden, hαe⟩
  rcases hdet with hdet | hdet <;> rw [hdet] <;> norm_num

/-- Commensurable manifolds have equivalent cusp shapes: the orbit space by the translations by
`1` and by `2 τ` is a double cover of the orbit space by the translations by `1` and by `τ`, and
every cusp shape `α'` of the first is an integral fractional linear image of every cusp shape `α`
of the second: `α' = (n α + m) / (p α + q)` for integers with `n q - m p ≠ 0`. -/
theorem exists_int_of_isCuspShape_cuspModel_two_mul {τ : ℂ} {h : LinearIndependent ℝ ![1, τ]}
    {h' : LinearIndependent ℝ ![1, 2 * τ]}
    {C : Set (MulAction.orbitRel.Quotient
      (Subgroup.closure {translation 1, translation τ}) UpperHalfSpace)}
    {C' : Set (MulAction.orbitRel.Quotient
      (Subgroup.closure {translation 1, translation (2 * τ)}) UpperHalfSpace)} {α α' : ℂ}
    (hα : IsCuspShape (cuspModel 1 τ h) C α) (hα' : IsCuspShape (cuspModel 1 (2 * τ) h') C' α') :
    ∃ n m p q : ℤ, n * q - m * p ≠ 0 ∧ (p : ℂ) * α + q ≠ 0 ∧ α' = (n * α + m) / (p * α + q) := by
  have h1 : Equivalent τ α := equivalent_of_isCuspShape_cuspModel hα
  have h2 : Equivalent (2 * τ) α' := equivalent_of_isCuspShape_cuspModel hα'
  have hτ : Equivalent τ (2 * τ) := ⟨2, 0, 0, 1, by norm_num, by simp, by simp⟩
  exact equivalent_trans (equivalent_symm h1) (equivalent_trans hτ h2)

/-- The number `√2 i` is not a cusp shape of the square cusp, the orbit space of `H³` by the
translations by `1` and by `i`. -/
theorem not_isCuspShape_cuspModel_I_sqrt_two_mul_I (h : LinearIndependent ℝ ![1, I])
    (C : Set (MulAction.orbitRel.Quotient
      (Subgroup.closure {translation 1, translation I}) UpperHalfSpace)) :
    ¬ IsCuspShape (cuspModel 1 I h) C (Real.sqrt 2 * I) := fun hα =>
  not_equivalent_I_sqrt_two_mul_I (equivalent_of_isCuspShape_cuspModel hα)

/-- The number `2 i`, a cusp shape of a double cover of the square cusp, is not a cusp shape of
the square cusp itself: the two translations have to generate the group of the cusp torus, not a
subgroup of finite index. -/
theorem not_isCuspShape_cuspModel_I_two_mul_I (h : LinearIndependent ℝ ![1, I])
    (C : Set (MulAction.orbitRel.Quotient
      (Subgroup.closure {translation 1, translation I}) UpperHalfSpace)) :
    ¬ IsCuspShape (cuspModel 1 I h) C (2 * I) := by
  intro hα
  obtain ⟨n, m, p, q, hdet, hden, hαe⟩ := exists_int_det_of_isCuspShape_cuspModel hα
  rw [eq_div_iff hden] at hαe
  have hre := congrArg Complex.re hαe
  have him := congrArg Complex.im hαe
  simp at hre him
  have hm : m = -(2 * p) := by
    have : (m : ℝ) = ((-(2 * p) : ℤ) : ℝ) := by
      push_cast
      exact hre.symm
    exact_mod_cast this
  have hn : n = 2 * q := by
    have : (n : ℝ) = ((2 * q : ℤ) : ℝ) := by
      push_cast
      exact him.symm
    exact_mod_cast this
  have e : n * q - m * p = 2 * (q * q + p * p) := by
    rw [hm, hn]
    ring
  rw [e] at hdet
  omega

/-! ### A cusp of a congruence subgroup of the Picard group -/

/-- The orbit space of the congruence subgroup of level `2 + i` of the Picard group: the group
of its cusp at infinity consists of the translations by the multiples of `2 + i`, generated by
the translations by `5` and by `2 + i`, so `(2 + i) / 5` is a cusp shape of this cusp. -/
theorem isCuspShape_picardModel :
    IsCuspShape picardModel (picardModel.proj '' {p | 1 ≤ p.t}) ((2 + I) / 5) := by
  have h5 : (0 : ℝ) < 5 := by norm_num
  refine ⟨1, isCuspHoroball_one_picardModel, by rw [closedHoroball_one_eq], dilationMatrix 5 h5,
    1 / 5, translation 5, translation (2 + I), ?_, fun p => ?_, fun p => ?_, fun γ => ?_⟩
  · rw [closedHoroball_one_eq, image_dilationMatrix_smul_setOf_le_t]
    norm_num
  · rw [translation_dilationMatrix_smul]
    congr 1
    apply UpperHalfSpace.ext
    · simp [UpperHalfSpace.shift]
    · rfl
  · rw [translation_dilationMatrix_smul]
    congr 1
  · rw [closedHoroball_one_eq]
    refine (picard_mem_and_image_eq_iff γ).trans ?_
    rw [mem_closure_pair_translation, mem_closure_pair_translation]
    constructor
    · rintro ⟨m, n, rfl⟩
      exact ⟨-n, m + 2 * n, by congr 1; push_cast; ring⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨2 * m + n, -m, by congr 1; push_cast; ring⟩

/-! ### Structures without cusps, and the choice of the second generator -/

/-- Hyperbolic space itself has no cusp: for a structure with trivial group, no number is a
cusp shape of any set. -/
theorem not_isCuspShape_of_Γ_eq_bot {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    (hS : S.Γ = ⊥) (C : Set X) (α : ℂ) : ¬ IsCuspShape S C α := by
  rintro ⟨g₀, -, -, g, h, γ₁, γ₂, -, h1, -, hstab⟩
  have m1 : γ₁ ∈ S.Γ := ((hstab γ₁).2 (Subgroup.subset_closure (Set.mem_insert _ _))).1
  rw [hS, Subgroup.mem_bot] at m1
  have e := h1 (UpperHalfSpace.mk 0 1 one_pos)
  rw [m1] at e
  have e' := congrArg UpperHalfSpace.z (MulAction.injective g e)
  simp [UpperHalfSpace.shift] at e'

/-- The cusp shape depends on the second generator: with `α`, also `α + 1` is a cusp shape of the
same cusp. -/
theorem isCuspShape_add_one {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {C : Set X}
    {α : ℂ} (hα : IsCuspShape S C α) : IsCuspShape S C (α + 1) := by
  obtain ⟨g₀, hg₀, hC, g, h, γ₁, γ₂, hB, h1, h2, hstab⟩ := hα
  refine ⟨g₀, hg₀, hC, g, h, γ₁, γ₁ * γ₂, hB, h1, fun p => ?_, fun γ => ?_⟩
  · change γ₁ (γ₂ (g • p)) = _
    rw [h2, h1]
    congr 1
    apply UpperHalfSpace.ext
    · simp [UpperHalfSpace.shift, add_assoc]
    · rfl
  · rw [hstab γ]
    have e : Subgroup.closure {γ₁, γ₁ * γ₂} = Subgroup.closure {γ₁, γ₂} := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        rintro x (rfl | hx)
        · exact Subgroup.subset_closure (Set.mem_insert _ _)
        · rw [Set.mem_singleton_iff.1 hx]
          exact Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert _ _))
            (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
      · rw [Subgroup.closure_le]
        rintro x (rfl | hx)
        · exact Subgroup.subset_closure (Set.mem_insert _ _)
        · rw [Set.mem_singleton_iff.1 hx]
          have hmem : γ₁⁻¹ * (γ₁ * γ₂) ∈ Subgroup.closure {γ₁, γ₁ * γ₂} :=
            Subgroup.mul_mem _
              (Subgroup.inv_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)))
              (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
          simpa using hmem
    rw [e]

/-- With `α`, also `-α` is a cusp shape of the same cusp: the second generator may be replaced by
its inverse. -/
theorem isCuspShape_neg {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {C : Set X}
    {α : ℂ} (hα : IsCuspShape S C α) : IsCuspShape S C (-α) := by
  obtain ⟨g₀, hg₀, hC, g, h, γ₁, γ₂, hB, h1, h2, hstab⟩ := hα
  refine ⟨g₀, hg₀, hC, g, h, γ₁, γ₂⁻¹, hB, h1, fun p => ?_, fun γ => ?_⟩
  · have e := h2 (UpperHalfSpace.shift (-α) p)
    have e2 : UpperHalfSpace.shift α (UpperHalfSpace.shift (-α) p) = p := by
      apply UpperHalfSpace.ext
      · simp [UpperHalfSpace.shift]
      · rfl
    rw [e2] at e
    rw [← e]
    exact γ₂.symm_apply_apply _
  · rw [hstab γ]
    have e : Subgroup.closure {γ₁, γ₂⁻¹} = Subgroup.closure {γ₁, γ₂} := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        rintro x (rfl | hx)
        · exact Subgroup.subset_closure (Set.mem_insert _ _)
        · rw [Set.mem_singleton_iff.1 hx]
          exact Subgroup.inv_mem _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
      · rw [Subgroup.closure_le]
        rintro x (rfl | hx)
        · exact Subgroup.subset_closure (Set.mem_insert _ _)
        · rw [Set.mem_singleton_iff.1 hx]
          have hmem : (γ₂⁻¹)⁻¹ ∈ Subgroup.closure {γ₁, γ₂⁻¹} :=
            Subgroup.inv_mem _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
          simpa using hmem
    rw [e]

/-! ### What the Picard model is -/

/-- The group of `picardModel`, spelled out: the Möbius transformations of the matrices of
determinant one with Gaussian integer entries that are congruent to the identity modulo `2 + i`. -/
theorem mem_Γ_picardModel_iff (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    g ∈ picardModel.Γ ↔ ∃ A : SpecialLinearGroup (Fin 2) GaussianInt,
      ((⟨2, 1⟩ : GaussianInt) ∣ A 0 0 - 1 ∧ (⟨2, 1⟩ : GaussianInt) ∣ A 0 1 ∧
        (⟨2, 1⟩ : GaussianInt) ∣ A 1 0 ∧ (⟨2, 1⟩ : GaussianInt) ∣ A 1 1 - 1) ∧
      g = moebius (SpecialLinearGroup.map GaussianInt.toComplex A) :=
  Picard.mem_isomGamma_iff g

/-- The group of `picardModel` is larger than the group of its cusp at infinity: one of its
elements moves the closed horoball of height one off itself. -/
theorem exists_mem_Γ_picardModel_disjoint :
    ∃ γ ∈ picardModel.Γ, Disjoint (γ '' {p : UpperHalfSpace | 1 ≤ p.t}) {p | 1 ≤ p.t} := by
  let G : SpecialLinearGroup (Fin 2) GaussianInt :=
    ⟨!![1, 0; ⟨2, 1⟩, 1], by simp [Matrix.det_fin_two]⟩
  have hG : G ∈ Picard.Gamma := by
    rw [Picard.mem_Gamma_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [G, Picard.red5_apply]
    decide
  have hc : G 1 0 ≠ 0 := by
    intro h
    have h2 := congrArg Zsqrtd.re h
    simp [G] at h2
  exact ⟨(moebius.comp Picard.toSL) G, Subgroup.mem_map_of_mem _ hG,
    Picard.disjoint_image_of_lower_left_ne_zero hG hc⟩

/-- So the stabiliser clause of a cusp shape is a real condition in the Picard model: not every
element of the group maps the horoball onto itself. -/
theorem exists_mem_Γ_picardModel_image_ne :
    ∃ γ ∈ picardModel.Γ, γ '' {p : UpperHalfSpace | 1 ≤ p.t} ≠ {p | 1 ≤ p.t} := by
  obtain ⟨γ, hγ, hd⟩ := exists_mem_Γ_picardModel_disjoint
  refine ⟨γ, hγ, fun h => ?_⟩
  rw [h, disjoint_self, Set.bot_eq_empty] at hd
  have hp : (UpperHalfSpace.mk 0 1 one_pos) ∈ ({p | 1 ≤ p.t} : Set UpperHalfSpace) :=
    le_refl (1 : ℝ)
  rw [hd] at hp
  exact hp

/-- The cusp shape of the Picard model is the shape of a cusp of a group that is larger than the
group of the cusp: the group consists of the Möbius transformations of the matrices of
`SL(2, ℤ[i])` congruent to the identity modulo `2 + i`, one of its elements moves the horoball
of height one off itself, and `(2 + i) / 5` is a cusp shape of the cusp at infinity. -/
theorem isCuspShape_picardModel_of_larger_group :
    (∀ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, g ∈ picardModel.Γ ↔
      ∃ A : SpecialLinearGroup (Fin 2) GaussianInt,
        ((⟨2, 1⟩ : GaussianInt) ∣ A 0 0 - 1 ∧ (⟨2, 1⟩ : GaussianInt) ∣ A 0 1 ∧
          (⟨2, 1⟩ : GaussianInt) ∣ A 1 0 ∧ (⟨2, 1⟩ : GaussianInt) ∣ A 1 1 - 1) ∧
        g = moebius (SpecialLinearGroup.map GaussianInt.toComplex A)) ∧
    (∃ γ ∈ picardModel.Γ, Disjoint (γ '' {p : UpperHalfSpace | 1 ≤ p.t}) {p | 1 ≤ p.t}) ∧
    IsCuspShape picardModel (picardModel.proj '' {p | 1 ≤ p.t}) ((2 + I) / 5) :=
  ⟨mem_Γ_picardModel_iff, exists_mem_Γ_picardModel_disjoint, isCuspShape_picardModel⟩

end CuspShapeSanity

end Hyperbolic
