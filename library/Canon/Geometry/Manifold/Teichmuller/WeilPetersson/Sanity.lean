import Canon.Geometry.Manifold.Teichmuller.WeilPetersson

open MeasureTheory Polynomial UpperHalfPlane LieAlgebra.SpecialLinear CuspForm
open scoped MatrixGroups ComplexConjugate

noncomputable section

namespace TeichmullerWeilPeterssonSanity

/-- `E = (0 1; 0 0) ∈ sl(2, ℂ)`. -/
def slE : sl (Fin 2) ℂ :=
  ⟨!![0, 1; 0, 0], show Matrix.traceLinearMap (Fin 2) ℂ ℂ _ = 0 by simp [Matrix.trace_fin_two]⟩

/-- `H = (1 0; 0 -1) ∈ sl(2, ℂ)`. -/
def slH : sl (Fin 2) ℂ :=
  ⟨!![1, 0; 0, -1], show Matrix.traceLinearMap (Fin 2) ℂ ℂ _ = 0 by simp [Matrix.trace_fin_two]⟩

/-- `F = (0 0; 1 0) ∈ sl(2, ℂ)`. -/
def slF : sl (Fin 2) ℂ :=
  ⟨!![0, 0; 1, 0], show Matrix.traceLinearMap (Fin 2) ℂ ℂ _ = 0 by simp [Matrix.trace_fin_two]⟩

/-- The translation `z ↦ z + 2`. -/
def translationTwo : GL (Fin 2) ℝ :=
  ⟨!![1, 2; 0, 1], !![1, -2; 0, 1], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩

/-- `(dA)⁻¹(dx, dy) = y²`. -/
theorem poincareBivector_re_im (z : ℍ) :
    poincareBivector z Complex.reLm Complex.imLm = z.im ^ 2 := by
  simp only [poincareBivector, LinearMap.smul_apply, LinearMap.mk₂_apply, Complex.reLm_coe,
    Complex.one_re, Complex.imLm_coe, Complex.I_im, mul_one, Complex.I_re, Complex.one_im, mul_zero,
    sub_zero, smul_eq_mul]

/-- The identity `(Pu)ᵀ J (P A adj P) (Pu) = det² uᵀ J A u` for `u = (z, 1)`,
`Pu = (cz + d) (w, 1)`, solved for the field at `w = Pz`. -/
theorem conj_field_identity (a b c d p q r s w z : ℂ) (hdet : a * d - b * c = 1)
    (hw : w * (c * z + d) = a * z + b) :
    ((c * d * p + d ^ 2 * r - c ^ 2 * q - c * d * s) * w ^ 2 +
      ((-b * c * p - b * d * r + a * c * q + a * d * s) - (a * d * p + b * d * r - a * c * q -
        b * c * s)) * w - (-a * b * p - b ^ 2 * r + a ^ 2 * q + a * b * s)) * (c * z + d) ^ 2 =
      r * z ^ 2 + (s - p) * z - q := by
  linear_combination ((c * d * p + d ^ 2 * r - c ^ 2 * q - c * d * s) * (w * (c * z + d) +
    (a * z + b)) + ((-b * c * p - b * d * r + a * c * q + a * d * s) - (a * d * p + b * d * r -
      a * c * q - b * c * s)) * (c * z + d)) * hw +
    ((a * d - b * c) + 1) * (r * z ^ 2 + (s - p) * z - q) * hdet

/-- Characterisation: `ρ` is a Lie algebra homomorphism, `ρ⁅A, B⁆ = ρ(A) ρ(B)' - ρ(A)' ρ(B)`.
Catches the fundamental-vector-field sign `A ↦ -ρ(A)`, an anti-homomorphism.
Catalogue: qt-con-sl-2-represented-by-quadratic-vector-fields-on-the-line-riem. -/
theorem quadraticVectorField_lie (A B : sl (Fin 2) ℂ) :
    quadraticVectorField ⁅A, B⁆ = quadraticVectorField A * derivative (quadraticVectorField B) -
      derivative (quadraticVectorField A) * quadraticVectorField B := by
  apply Polynomial.funext
  intro x
  simp [quadraticVectorField, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Characterisation: `ρ` is injective (`sl(2, ℂ)` is represented faithfully).
Catches a field that forgets a coefficient.
Catalogue: qt-con-sl-2-represented-by-quadratic-vector-fields-on-the-line-riem. -/
theorem quadraticVectorField_injective : Function.Injective quadraticVectorField := by
  refine (injective_iff_map_eq_zero _).2 fun A hA => ?_
  have hc (n : ℕ) : (quadraticVectorField A).coeff n = 0 := by rw [hA, Polynomial.coeff_zero]
  have h0 : -(A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
    rw [← hc 0]; simp [quadraticVectorField]
  have h1 : (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 - (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by
    rw [← hc 1]; simp [quadraticVectorField]
  have h2 : (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    rw [← hc 2]; simp [quadraticVectorField]
  have htr : (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
    simpa [Matrix.trace_fin_two] using
      (show Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ) = 0 from A.2)
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination (htr - h1) / 2
  · linear_combination -h0
  · linear_combination h2
  · linear_combination (htr + h1) / 2

/-- Characterisation: for `det g = 1` the adjoint action is conjugation by `g` and its adjugate
`(d -b; -c a)`. Catches the trivial action and the inverse-transpose action.
Catalogue: qt-con-sl-2-represented-by-quadratic-vector-fields-on-the-line-riem. -/
theorem complexAdSl2_coe (g : GL (Fin 2) ℝ) (hg : g.det.val = 1) (A : sl (Fin 2) ℂ) :
    ((Matrix.GeneralLinearGroup.complexAdSl2 g A : sl (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      (g : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal * (A : Matrix (Fin 2) (Fin 2) ℂ) *
        !![(g 1 1 : ℂ), -g 0 1; -g 1 0, g 0 0] := by
  have hdet : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := hg
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at h
    exact_mod_cast h
  show ((Matrix.GeneralLinearGroup.map Complex.ofRealHom g : GL (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ) *
      (((Matrix.GeneralLinearGroup.map Complex.ofRealHom g)⁻¹ : GL (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = (g : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal *
          (A : Matrix (Fin 2) (Fin 2) ℂ) * !![(g 1 1 : ℂ), -g 0 1; -g 1 0, g 0 0]
  rw [Matrix.coe_units_inv,
    Matrix.inv_eq_left_inv (B := !![(g 1 1 : ℂ), -g 0 1; -g 1 0, g 0 0])]
  · rfl
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination hdet | ring

/-- Instance: the global field `z² ∂/∂z` is a section of `𝒫(𝔤^ℂ)` over `ℂ`.
Catches a sheaf with fewer sections (e.g. only the constant fields).
Catalogue: qt-def-sheaf-of-germs-of-quadratic-vector-fields. -/
theorem quadraticVectorFieldSheaf_sq :
    ∃ s : quadraticVectorFieldSheaf.presheaf.obj (Opposite.op ⊤), ∀ x, s.1 x = (x.1 : ℂ) ^ 2 :=
  ⟨⟨fun x => (x.1 : ℂ) ^ 2, TopCat.PrelocalPredicate.sheafifyOf
    ⟨slF, fun x => by simp [slF, quadraticVectorField]⟩⟩, fun _ => rfl⟩

/-- Non-instance: the cubic field `z³ ∂/∂z` is not a section of `𝒫(𝔤^ℂ)` over `ℂ` (not even near
`0`).
Catches ⸢locally polynomial⸣ and degree bounds above 2.
Catalogue: qt-def-sheaf-of-germs-of-quadratic-vector-fields. -/
theorem quadraticVectorFieldSheaf_not_cube :
    ¬ ∃ s : quadraticVectorFieldSheaf.presheaf.obj (Opposite.op ⊤), ∀ x, s.1 x = (x.1 : ℂ) ^ 3 := by
  rintro ⟨⟨f, hf⟩, hfx⟩
  obtain ⟨V, hV, i, A, hA⟩ := hf ⟨(0 : ℂ), trivial⟩
  have hS : Set.Infinite {y : ℂ | eval y (X ^ 3 : ℂ[X]) = eval y (quadraticVectorField A)} := by
    refine Set.Infinite.mono (fun y hy => ?_)
      (infinite_of_mem_nhds (0 : ℂ) (V.isOpen.mem_nhds hV))
    show eval y (X ^ 3 : ℂ[X]) = eval y (quadraticVectorField A)
    rw [eval_pow, eval_X]
    exact (hfx ⟨y, i.le hy⟩).symm.trans (hA ⟨y, hy⟩)
  have h3 := congrArg (Polynomial.coeff · 3) (eq_of_infinite_eval_eq _ _ hS)
  simp [quadraticVectorField] at h3

/-- In the basis dual to `{z² ∂, z ∂, ∂} = {ρ(F), ρ(-H/2), ρ(-E)}`, `Z = (z², z, 1)`.
Catches the value at `z̄` and a reversed basis.
Catalogue: qt-con-canonical-sheaf-homomorphism-tautological-section-z. -/
theorem tautologicalSection_basis (z : ℂ) :
    tautologicalSection z slF = z ^ 2 ∧ tautologicalSection z (-(1 / 2 : ℂ) • slH) = z ∧
      tautologicalSection z (-slE) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [tautologicalSection, Polynomial.leval, quadraticVectorField, slF]
  · simp [tautologicalSection, Polynomial.leval, quadraticVectorField, slH]
    ring
  · simp [tautologicalSection, Polynomial.leval, quadraticVectorField, slE]

/-- Characterisation: `Z` is invariant under `SL(2, ℝ)`: `Z(γz)(Ad γ · A) γ'(z)⁻¹ = Z(z)(A)`, i.e.
`Z(γz)(Ad γ · A) (cz + d)² = Z(z)(A)` (the source's transformation law by `(Ad γ)ᵀ`).
Catches the value at `z̄`, a reversed basis, and a wrong adjoint action.
Catalogue: qt-con-canonical-sheaf-homomorphism-tautological-section-z. -/
theorem tautologicalSection_smul (g : GL (Fin 2) ℝ) (hg : g.det.val = 1) (z : ℍ)
    (A : sl (Fin 2) ℂ) :
    tautologicalSection (g • z : ℍ) (Matrix.GeneralLinearGroup.complexAdSl2 g A) *
      denom g z ^ 2 = tautologicalSection z A := by
  have hdet : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := hg
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at h
    exact_mod_cast h
  have hw : ((g • z : ℍ) : ℂ) * denom g z = num g z := by
    rw [coe_smul_of_det_pos (by rw [hg]; exact one_pos) z, div_mul_cancel₀ _ (denom_ne_zero g z)]
  have key := conj_field_identity (g 0 0) (g 0 1) (g 1 0) (g 1 1)
    ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
    ((A : Matrix (Fin 2) (Fin 2) ℂ) 1 0) ((A : Matrix (Fin 2) (Fin 2) ℂ) 1 1) (g • z : ℍ) z hdet hw
  generalize ((g • z : ℍ) : ℂ) = w at key ⊢
  simp [tautologicalSection, Polynomial.leval, quadraticVectorField, complexAdSl2_coe g hg A,
    Matrix.mul_apply, Fin.sum_univ_two, denom]
  linear_combination key

/-- `Z · Ξ = ξ(z) (z², z, 1) dz`; its `z² ∂`-coordinate is `ξ(z) z²`.
Catches `ξ̄` in place of `ξ`.
Catalogue: qt-con-the-1-0-form-z-xi-attached-to-a-quadratic-differential. -/
theorem eichlerForm_slF (ξ : ℍ → ℂ) (z : ℍ) : eichlerForm ξ z slF = ξ z * (z : ℂ) ^ 2 := by
  simp [eichlerForm, tautologicalSection, Polynomial.leval, quadraticVectorField, slF]

/-- Characterisation: for `ξ` of weight 4 under `γ` (`det γ = 1`), `Z · Ξ` is invariant:
`(Z · Ξ)(γz)(Ad γ · A) = (cz + d)² (Z · Ξ)(z)(A)`, i.e. `γ^*(Z · Ξ) = γ · (Z · Ξ)`.
Catches `ξ̄` in place of `ξ` and a wrong weight.
Catalogue: qt-con-the-1-0-form-z-xi-attached-to-a-quadratic-differential. -/
theorem eichlerForm_smul (ξ : ℍ → ℂ) (g : GL (Fin 2) ℝ) (hg : g.det.val = 1)
    (hξ : ∀ z, ξ (g • z) = denom g z ^ 4 * ξ z) (z : ℍ) (A : sl (Fin 2) ℂ) :
    eichlerForm ξ (g • z) (Matrix.GeneralLinearGroup.complexAdSl2 g A) =
      denom g z ^ 2 * eichlerForm ξ z A := by
  have h := tautologicalSection_smul g hg z A
  simp only [eichlerForm, LinearMap.smul_apply, smul_eq_mul, hξ]
  linear_combination (denom g z ^ 2 * ξ z) * h

/-- For `ξ = 1`, `z₀ = i` and `γ = (z ↦ z + 2)`, `u(γ)(E) = -∫_i^{i+2} dz = -2`
(`ρ(E) = -∂/∂z`). Catches `γ⁻¹ z₀` for `γ z₀`, the reversed path, a reversed basis, and `-ρ`.
Catalogue: qt-con-period-map-period-cocycle-associated-to-an-automorphic-form. -/
theorem periodCocycle_translation :
    periodCocycle (fun _ => 1) UpperHalfPlane.I translationTwo slE = -2 := by
  have hpos : 0 < translationTwo.det.val := by
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    norm_num [translationTwo, Matrix.det_fin_two]
  have hT : ((translationTwo • UpperHalfPlane.I : ℍ) : ℂ) = Complex.I + 2 := by
    rw [coe_smul_of_det_pos hpos]
    simp [num, denom, translationTwo]
  simp [periodCocycle, eichlerIntegral, hT, Fin.sum_univ_three, curveIntegral_segment_const,
    quadraticVectorField, slE, Polynomial.coeff_one]

/-- Degenerate case: the identity has period `0`, `u(1) = 0`, for every `ξ` and basepoint.
Catalogue: qt-con-period-map-period-cocycle-associated-to-an-automorphic-form. -/
theorem periodCocycle_one (ξ : ℍ → ℂ) (z₀ : ℍ) : periodCocycle ξ z₀ 1 = 0 := by
  rw [periodCocycle, one_smul, map_one, Module.End.one_apply, sub_self]

/-- The group `{±1} = ⟨-1⟩ ≤ GL(2, ℝ)`, acting trivially on `ℍ`. -/
abbrev pmOne : Subgroup (GL (Fin 2) ℝ) := Subgroup.zpowers (-1)

/-- `{±1}` has determinant one. -/
instance : pmOne.HasDetOne := ⟨fun {g} hg => by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  rw [map_zpow]
  have : (-1 : GL (Fin 2) ℝ).det = 1 := by
    ext; simp [Matrix.det_fin_two]
  rw [this, one_zpow]⟩

/-- `ℍ` is a fundamental domain for the (trivial) image of `{±1}` in `PGL(2, ℝ)`. -/
theorem univ_isFundamentalDomain_pmOne :
    IsFundamentalDomain (pmOne.map (Matrix.ProjGenLinGroup.mk : GL (Fin 2) ℝ →* PGL(2, ℝ)))
      (Set.univ : Set ℍ) := by
  refine .mk' nullMeasurableSet_univ fun x => ⟨1, Set.mem_univ _, fun g _ => ?_⟩
  obtain ⟨_, ⟨h, hh, rfl⟩⟩ := g
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hh
  ext1
  simp only [map_zpow, OneMemClass.coe_one]
  rw [show Matrix.ProjGenLinGroup.mk (-1 : GL (Fin 2) ℝ) = 1 by
    rw [Matrix.ProjGenLinGroup.mk_eq_one]
    exact Subgroup.mem_center_iff.2 fun g => by simp, one_zpow]

/-- Instance: for `Γ = {±1}`, which contains `-1`, the product is defined with `X = ℍ`, and is
`∫_ℍ ψ̄ ξ y⁴ dvol`. Catches a carrier empty for every countable `Γ ∋ -1` (fundamental domains of
`Γ` itself, on which `-1` acts trivially), which admits no `X` here.
Catalogue: qt-def-weil-petersson-metric-petersson-inner-product-on-holomorphic. -/
theorem weilPeterssonProduct_pmOne :
    ∃ X, ∀ ξ ψ : CuspForm pmOne 4, weilPeterssonProduct X ξ ψ = ∫ τ, petersson 4 ψ ξ τ :=
  ⟨⟨Set.univ, univ_isFundamentalDomain_pmOne⟩, fun ξ ψ => by
    rw [weilPeterssonProduct, Measure.restrict_univ]⟩

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]

/-- Agreement: on a measurable fundamental domain `X`, `⟨Ξ, Ψ⟩ = ∫_X ξ ψ̄ y² dx dy` (Lebesgue
measure),
the source's classical expression. Catches the slots swapped and a wrong weight of `y`.
Catalogue: qt-def-weil-petersson-metric-petersson-inner-product-on-holomorphic. -/
theorem weilPeterssonProduct_eq_lebesgue (X : {X : Set ℍ // IsFundamentalDomain
      (Γ.map (Matrix.ProjGenLinGroup.mk : GL (Fin 2) ℝ →* PGL(2, ℝ))) X})
    (hX : MeasurableSet X.1) (ξ ψ : CuspForm Γ 4) :
    weilPeterssonProduct X ξ ψ = ∫ τ in X.1, ξ τ * conj (ψ τ) * (τ.im : ℂ) ^ 2
      ∂(volume.comap UpperHalfPlane.coe) := by
  rw [weilPeterssonProduct]
  generalize X.1 = S at hX ⊢
  rw [UpperHalfPlane.volume_def, setIntegral_withDensity_eq_setIntegral_smul _ _ hX]
  · refine setIntegral_congr_fun hX fun τ _ => ?_
    have := τ.im_pos.ne'
    simp [petersson, NNReal.smul_def]
    field_simp
  · have hm : Measurable fun x : ℍ => NNReal.mk x.im x.im_pos.le :=
      Measurable.subtype_mk (Complex.measurable_im.comp measurable_coe)
    exact (hm.const_div 1).pow_const 2

/-- Characterisation: the product is Hermitian, `⟨Ξ, Ψ⟩ = conj ⟨Ψ, Ξ⟩`.
Catches a bilinear (unconjugated) pairing.
Catalogue: qt-def-weil-petersson-metric-petersson-inner-product-on-holomorphic. -/
theorem weilPeterssonProduct_conj (X : {X : Set ℍ // IsFundamentalDomain
      (Γ.map (Matrix.ProjGenLinGroup.mk : GL (Fin 2) ℝ →* PGL(2, ℝ))) X})
    (ξ ψ : CuspForm Γ 4) : weilPeterssonProduct X ξ ψ = conj (weilPeterssonProduct X ψ ξ) := by
  rw [weilPeterssonProduct, weilPeterssonProduct, ← integral_conj]
  congr 1
  ext τ
  simp only [petersson, map_mul, map_zpow₀, starRingEnd_self_apply, Complex.conj_ofReal]
  ring

/-- Characterisation: `⟨Ξ, Ξ⟩` is a nonnegative real number.
Catches the sign `-∫` and a bilinear pairing.
Catalogue: qt-def-weil-petersson-metric-petersson-inner-product-on-holomorphic. -/
theorem weilPeterssonProduct_self (X : {X : Set ℍ // IsFundamentalDomain
      (Γ.map (Matrix.ProjGenLinGroup.mk : GL (Fin 2) ℝ →* PGL(2, ℝ))) X})
    (ξ : CuspForm Γ 4) : ∃ r : ℝ, 0 ≤ r ∧ weilPeterssonProduct X ξ ξ = r := by
  refine ⟨∫ τ in X.1, Complex.normSq (ξ τ) * τ.im ^ 4,
    integral_nonneg fun τ => mul_nonneg (Complex.normSq_nonneg _) (pow_nonneg τ.im_pos.le 4), ?_⟩
  rw [weilPeterssonProduct, ← integral_complex_ofReal]
  congr 1
  ext τ
  simp only [petersson, zpow_ofNat]
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]

/-- Characterisation: `μ_Ξ` is a `(-1, 1)`-form on `ℍ/Γ`: `μ(γz) (cz + d)² = μ(z) (c z̄ + d)²`
for `γ ∈ Γ`. Catches `ξ` in place of `ξ̄` and the weight `y⁻²`.
Catalogue: qt-def-harmonic-beltrami-differential. -/
theorem harmonicBeltrami_smul (ξ : CuspForm Γ 4) {γ : GL (Fin 2) ℝ} (hγ : γ ∈ Γ) (z : ℍ) :
    harmonicBeltrami ξ (γ • z) * denom γ z ^ 2 =
      harmonicBeltrami ξ z * conj (denom γ z) ^ 2 := by
  have hd : denom γ z ≠ 0 := denom_ne_zero γ z
  have hd' : conj (denom γ z) ≠ 0 := (_root_.map_ne_zero _).2 hd
  have hξ : ξ (γ • z) = denom γ z ^ (4 : ℤ) * ξ z := SlashInvariantForm.slash_action_eqn'' ξ hγ z
  have him : (γ • z).im = z.im / Complex.normSq (denom γ z) := by
    rw [im_smul_eq_div_normSq, Subgroup.HasDetOne.det_eq hγ]
    simp
  rw [harmonicBeltrami, harmonicBeltrami, poincareBivector_re_im, poincareBivector_re_im, hξ, him]
  simp only [map_mul, map_pow, zpow_ofNat]
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  field_simp

/-- Characterisation (duality): `μ_Ξ` is dual to `Ξ` under the Weil–Petersson pairing,
`∫_X Ψ · μ_Ξ = ⟨Ψ, Ξ⟩`.  The contraction `Ψ · μ_Ξ` is the two-form `ψ μ dz ∧ dz̄`, whose value on
`(∂/∂x, ∂/∂y)` is `ψ μ (1 · ī - i · 1̄) = -2i ψ μ`.
Catches `ξ` in place of `ξ̄` and a wrong constant, such as `2i` in place of `i/2`.
Catalogue: qt-def-harmonic-beltrami-differential. -/
theorem harmonicBeltrami_pairing (X : {X : Set ℍ // IsFundamentalDomain
      (Γ.map (Matrix.ProjGenLinGroup.mk : GL (Fin 2) ℝ →* PGL(2, ℝ))) X})
    (hX : MeasurableSet X.1) (ξ ψ : CuspForm Γ 4) :
    ∫ τ in X.1, ψ τ * harmonicBeltrami ξ τ * (1 * conj Complex.I - Complex.I * conj 1)
        ∂(volume.comap UpperHalfPlane.coe) = weilPeterssonProduct X ψ ξ := by
  rw [weilPeterssonProduct_eq_lebesgue X hX]
  congr 1
  ext τ
  rw [harmonicBeltrami, poincareBivector_re_im, Complex.conj_I, map_one]
  push_cast
  linear_combination (-ψ τ * conj (ξ τ) * (τ.im : ℂ) ^ 2) * Complex.I_mul_I

/-- Characterisation: `μ_Ξ = -¼ Ξ̄ · (dA)⁻¹`.  The coefficient of `dz̄ ⊗ ∂/∂z` in `Ξ̄ · (dA)⁻¹` is
`ξ̄ (dA)⁻¹(dz, dz̄)`, where `dz = dx + i dy`, `dz̄ = dx - i dy` and the bivector is extended to be
complex bilinear. Catches a factor that is not the one of the Weil–Petersson pairing.
Catalogue: qt-def-harmonic-beltrami-differential. -/
theorem harmonicBeltrami_eq_contraction (ξ : CuspForm Γ 4) (z : ℍ) :
    harmonicBeltrami ξ z = -(1 / 4) * (conj (ξ z) *
      ((poincareBivector z Complex.reLm Complex.reLm : ℝ) +
        (poincareBivector z Complex.imLm Complex.imLm : ℝ) +
        Complex.I * ((poincareBivector z Complex.imLm Complex.reLm : ℝ) -
          (poincareBivector z Complex.reLm Complex.imLm : ℝ)))) := by
  simp only [harmonicBeltrami, poincareBivector, LinearMap.smul_apply, LinearMap.mk₂_apply,
    Complex.reLm_coe, Complex.one_re, Complex.imLm_coe, Complex.I_im, mul_one, Complex.I_re,
    Complex.one_im, mul_zero, sub_zero, smul_eq_mul, sub_self, zero_sub]
  push_cast
  ring

/-- Every element of `{±1} = ⟨-1⟩` is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_mem_pmOne {g : GL (Fin 2) ℝ} (hg : g ∈ pmOne) :
    g = 1 ∨ g = -1 := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  rcases Int.even_or_odd n with h | h
  · exact Or.inl h.neg_one_zpow
  · exact Or.inr h.neg_one_zpow

/-- No element of `{±1}` is parabolic: both are scalar matrices. -/
theorem not_isParabolic_of_mem_pmOne {g : GL (Fin 2) ℝ} (hg : g ∈ pmOne) : ¬ g.IsParabolic := by
  rcases eq_one_or_eq_neg_one_of_mem_pmOne hg with rfl | rfl
  · exact fun h => h.1 ⟨1, by simp⟩
  · exact fun h => h.1 ⟨-1, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- The invariant measure of `ℍ` charges every nonempty open set. -/
theorem volume_ne_zero_of_isOpen {U : Set ℍ} (hU : IsOpen U) (hne : U.Nonempty) :
    volume U ≠ 0 := by
  have := Measure.IsOpenPosMeasure.comap (volume : Measure ℂ) isOpenEmbedding_coe
  have hm : Measurable fun x : ℍ => NNReal.mk x.im x.im_pos.le :=
    Measurable.subtype_mk (Complex.measurable_im.comp measurable_coe)
  rw [volume_def, Ne, withDensity_apply_eq_zero'
    ((hm.const_div 1).pow_const 2).coe_nnreal_ennreal.aemeasurable]
  have hall : {z : ℍ | (((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2 : NNReal) : ENNReal) ≠ 0} =
      Set.univ := Set.eq_univ_of_forall fun z => ENNReal.coe_ne_zero.2 <| pow_ne_zero _ <|
        one_div_ne_zero (ne_of_gt (show (0 : NNReal) < NNReal.mk z.im z.im_pos.le from
          NNReal.coe_pos.1 z.im_pos))
  rw [hall, Set.univ_inter]
  exact hU.measure_ne_zero _ hne

/-- The constant function `1` as a weight-4 cusp form for `{±1}`: `-1` acts trivially in even
weight and `{±1}` has no parabolic element, hence no cusp (test object). -/
def oneCuspFormPmOne : CuspForm pmOne 4 where
  toFun := fun _ => 1
  slash_action_eq' γ hγ := by
    rcases eq_one_or_eq_neg_one_of_mem_pmOne hγ with rfl | rfl
    · exact SlashAction.slash_one _ _
    · ext τ
      norm_num [ModularForm.slash_apply, denom, Matrix.det_neg]
  holo' := mdifferentiable_const
  zero_at_cusps' hc := by
    obtain ⟨g, hg, hp, -⟩ := hc
    exact absurd hp (not_isParabolic_of_mem_pmOne hg)

/-- `oneCuspFormPmOne` is the constant `1`. -/
theorem oneCuspFormPmOne_apply (z : ℍ) : oneCuspFormPmOne z = 1 := rfl

/-- For `ξ = 1` on `ℍ/{±1}` at `z = i` (`y = 1`), `μ_Ξ(i) = (i/2) ξ̄(i) y² = i/2`; rules
out the junk value `0` (and a missing factor `i`). Catalogue: qt-def-harmonic-beltrami-differential.
-/
theorem harmonicBeltrami_one_I :
    harmonicBeltrami oneCuspFormPmOne UpperHalfPlane.I = Complex.I / 2 := by
  rw [harmonicBeltrami, poincareBivector_re_im, oneCuspFormPmOne_apply]
  simp

/-- Test (hypothesis on the input `ξ`: a nonzero cusp form whose Petersson integrand is
integrable): on `ℍ/{±1}`, with the fundamental domain `X = ℍ`, `⟨Ξ, Ξ⟩ ≠ 0`; rules out the junk
value `0` of the (totalised) integral. Catalogue:
qt-def-weil-petersson-metric-petersson-inner-product-on-holomorphic. -/
theorem weilPeterssonProduct_ne_zero (ξ : CuspForm pmOne 4)
    (hint : Integrable fun τ => petersson 4 ξ ξ τ) (hξ : ξ ≠ 0) :
    weilPeterssonProduct ⟨Set.univ, univ_isFundamentalDomain_pmOne⟩ ξ ξ ≠ 0 := by
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ, ξ τ ≠ 0 := by
    by_contra h
    push Not at h
    exact hξ (DFunLike.ext _ _ fun τ => by simpa using h τ)
  set g : ℍ → ℝ := fun τ => Complex.normSq (ξ τ) * τ.im ^ 4 with hgdef
  have hg : ∀ τ, petersson 4 ξ ξ τ = (g τ : ℂ) := by
    intro τ
    simp only [hgdef, petersson, zpow_ofNat]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self]
  have hgi : Integrable g :=
    hint.re.congr (Filter.Eventually.of_forall fun τ => by simp [hg τ])
  have hg0 : 0 ≤ g := fun τ => mul_nonneg (Complex.normSq_nonneg _) (pow_nonneg τ.im_pos.le 4)
  have hξc : Continuous ξ := (ModularFormClass.holo ξ).continuous
  have hgc : Continuous g :=
    (Complex.continuous_normSq.comp hξc).mul (UpperHalfPlane.continuous_im.pow 4)
  have hpos : 0 < ∫ τ, g τ := by
    rw [integral_pos_iff_support_of_nonneg hg0 hgi]
    exact pos_iff_ne_zero.2 (volume_ne_zero_of_isOpen (isOpen_ne_fun hgc continuous_const)
      ⟨τ₀, mul_ne_zero (Complex.normSq_pos.2 hτ₀).ne' (pow_pos τ₀.im_pos 4).ne'⟩)
  have hint' : ∫ τ, petersson 4 ξ ξ τ = ((∫ τ, g τ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall hg)
  rw [weilPeterssonProduct, Measure.restrict_univ, hint']
  exact_mod_cast hpos.ne'

end TeichmullerWeilPeterssonSanity
