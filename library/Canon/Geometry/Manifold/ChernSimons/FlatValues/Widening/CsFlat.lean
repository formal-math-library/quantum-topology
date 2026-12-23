import Canon.Geometry.Manifold.ChernSimons.FlatValues.Widening.McFlat

open scoped Manifold ContDiff

namespace ChernSimons.FlatValuesS3

variable {𝔤 ι : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]

/-- `Σ_{a,b} B(e_a, e_b) α_a β_b = B(Σ α_a e_a, Σ β_b e_b)`. -/
theorem form_sum_sum (B : LinearMap.BilinForm ℝ 𝔤) (e : Module.Basis ι ℝ 𝔤) (α β : ι → ℝ) :
    ∑ a, ∑ b, B (e a) (e b) * (α a * β b) = B (∑ a, α a • e a) (∑ b, β b • e b) := by
  symm
  simp_rw [LinearMap.BilinForm.sum_left, LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.sum_right, LinearMap.BilinForm.smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- `Σ_{a,b,c} B(⁅e_a, e_b⁆, e_c) α_a β_b γ_c = B(⁅Σ α_a e_a, Σ β_b e_b⁆, Σ γ_c e_c)`. -/
theorem form_bracket_sum (B : LinearMap.BilinForm ℝ 𝔤) (e : Module.Basis ι ℝ 𝔤)
    (α β γ : ι → ℝ) :
    ∑ a, ∑ b, ∑ c, B ⁅e a, e b⁆ (e c) * (α a * (β b * γ c)) =
      B ⁅∑ a, α a • e a, ∑ b, β b • e b⁆ (∑ c, γ c • e c) := by
  have hbr : ⁅∑ a, α a • e a, ∑ b, β b • e b⁆ = ∑ a, ∑ b, (α a * β b) • ⁅e a, e b⁆ := by
    rw [sum_lie]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_lie, lie_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [lie_smul, smul_smul]
  calc ∑ a, ∑ b, ∑ c, B ⁅e a, e b⁆ (e c) * (α a * (β b * γ c))
      = ∑ a, ∑ b, (α a * β b) * B ⁅e a, e b⁆ (∑ c, γ c • e c) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [LinearMap.BilinForm.sum_right, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [LinearMap.BilinForm.smul_right]
        ring
    _ = B (∑ a, ∑ b, (α a * β b) • ⁅e a, e b⁆) (∑ c, γ c • e c) := by
        rw [LinearMap.BilinForm.sum_left]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [LinearMap.BilinForm.sum_left]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [LinearMap.BilinForm.smul_left]
    _ = B ⁅∑ a, α a • e a, ∑ b, β b • e b⁆ (∑ c, γ c • e c) := by rw [hbr]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- For a flat field, `Σ_b (dA(v, z))_b e_b = −⁅A v, A z⁆`. -/
theorem sum_dForm_of_isFlatField (e : Module.Basis ι ℝ 𝔤)
    (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) (hA : IsFlatField e A) (x : M)
    (v z : TangentSpace (𝓡 3) x) :
    ∑ b, dForm A x v z b • e b = -⁅∑ a, A x v a • e a, ∑ c, A x z c • e c⁆ := by
  have hk : ∀ k, dForm A x v z k = -(e.repr ⁅∑ a, A x v a • e a, ∑ c, A x z c • e c⁆ k) := by
    intro k
    have h := congrFun (hA.2 x v z) k
    have h' : dForm A x v z k + ∑ a, ∑ c, A x v a * A x z c * e.repr ⁅e a, e c⁆ k = 0 := h
    rw [bracket_sum_basis] at h'
    linarith
  simp_rw [hk, neg_smul, Finset.sum_neg_distrib, e.sum_repr]

/-- The Chern–Simons 3-form of a flat real field is `−Tr(⁅A u, A v⁆ A z)`, with
`A u = Σ_a A_x(u)_a e_a` in the generators of the trace. -/
theorem csForm_of_isFlatField (tr : GaugeTrace 𝔤 ι)
    (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) (hA : IsFlatField tr.basis A) (x : M)
    (u v z : TangentSpace (𝓡 3) x) :
    csForm tr ⟨A, 0⟩ x u v z = ((-tr.form ⁅∑ a, A x u a • tr.basis a, ∑ b, A x v b • tr.basis b⁆
      (∑ c, A x z c • tr.basis c) : ℝ) : ℂ) := by
  have hz : ∀ (u : TangentSpace (𝓡 3) x) (a : ι),
      (0 : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) x u a = 0 := fun _ _ ↦ rfl
  have hd0 : ∀ (v z : TangentSpace (𝓡 3) x),
      dForm (0 : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) x v z = 0 := by
    intro v z
    have h : ∀ y, ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) (ι → ℝ)
        (0 : Fin 1) ((0 : TangentSpace (𝓡 3) ((extChartAt (𝓡 3) x).symm y) →L[ℝ] (ι → ℝ)) ∘L
          mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y) = 0 := fun y ↦ by ext w; rfl
    show extDeriv (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3))
      (ι → ℝ) (0 : Fin 1) ((0 : TangentSpace (𝓡 3) ((extChartAt (𝓡 3) x).symm y) →L[ℝ] (ι → ℝ)) ∘L
        mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y)) (extChartAt (𝓡 3) x x) ![v, z] = 0
    simp only [h, extDeriv, fderiv_const_apply,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    simp
  have hR : csForm tr ⟨A, 0⟩ x u v z = ((∑ a, ∑ b, tr.form (tr.basis a) (tr.basis b) *
      (A x u a * dForm A x v z b) - ∑ a, ∑ b, tr.form (tr.basis a) (tr.basis b) *
      (A x v a * dForm A x u z b) + ∑ a, ∑ b, tr.form (tr.basis a) (tr.basis b) *
      (A x z a * dForm A x u v b) + 2 * ∑ a, ∑ b, ∑ c, tr.form ⁅tr.basis a, tr.basis b⁆
      (tr.basis c) * (A x u a * (A x v b * A x z c)) : ℝ) : ℂ) := by
    simp only [csForm, GaugeField.coeff, hz, hd0]
    push_cast
    simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero, mul_sub, mul_add,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc]
  rw [hR, form_sum_sum, form_sum_sum, form_sum_sum, form_bracket_sum,
    sum_dForm_of_isFlatField tr.basis A hA, sum_dForm_of_isFlatField tr.basis A hA,
    sum_dForm_of_isFlatField tr.basis A hA]
  set P := ∑ a, A x u a • tr.basis a
  set Q := ∑ a, A x v a • tr.basis a
  set S := ∑ a, A x z a • tr.basis a
  have hs : ∀ X Y : 𝔤, tr.form X Y = tr.form Y X := fun X Y ↦ by
    simpa using tr.isSymm.eq X Y
  have hi : ∀ X Y Z : 𝔤, tr.form ⁅X, Y⁆ Z = -tr.form Y ⁅X, Z⁆ := tr.lieInvariant
  have h1 : tr.form P ⁅Q, S⁆ = tr.form ⁅P, Q⁆ S := by
    rw [hs, hi, hs, ← lie_skew, map_neg, LinearMap.neg_apply, neg_neg]
  have h2 : tr.form Q ⁅P, S⁆ = -tr.form ⁅P, Q⁆ S := by rw [hi, neg_neg]
  have h3 : tr.form S ⁅P, Q⁆ = tr.form ⁅P, Q⁆ S := hs _ _
  simp only [map_neg, h1, h2, h3]
  push_cast
  ring

attribute [local instance 100] LieRing.ofAssociativeRing

open ThreeSphere in
/-- The Chern–Simons 3-form of the Maurer–Cartan field on `S³`, for the trace `quatGaugeTrace`
(`2 Re(XY)`): `−2 Re(⁅x̄ p, x̄ q⁆ x̄ r)` with `p, q, r` the images of `u, v, z` in `ℝ⁴ ≅ ℍ`. -/
theorem csForm_mcField (x : S3) (u v z : TangentSpace (𝓡 3) x) :
    csForm quatGaugeTrace ⟨mcField, 0⟩ x u v z =
      ((-(2 * (⁅star (toQuat (x : E4)) * toQuat (J x u), star (toQuat (x : E4)) * toQuat (J x v)⁆ *
        (star (toQuat (x : E4)) * toQuat (J x z))).re) : ℝ) : ℂ) := by
  rw [csForm_of_isFlatField quatGaugeTrace mcField isFlatField_mcField, sum_mcField, sum_mcField,
    sum_mcField, quatGaugeTrace_form]

end ChernSimons.FlatValuesS3
