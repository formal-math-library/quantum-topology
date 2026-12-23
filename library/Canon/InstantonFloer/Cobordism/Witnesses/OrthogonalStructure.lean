/-
The orthogonal structure of an almost complex structure on a cobordism, for all data.
-/
import Canon.InstantonFloer.Cobordism.Witnesses.OrthogonalPart
import Canon.Lemmas.InstantonFloer.FieldStructure
import Canon.Lemmas.Links3.Riemannian.SmoothInverse
import Canon.Lemmas.FurtherProofs.SingularCobordism.Frame

/-!
# The orthogonal structure that belongs to an almost complex structure on a cobordism

The metric on a cobordism is a product in its collars, where the orthogonal structure is the one that
belongs to a vector field on the sphere.  An almost complex structure does not have to be an isometry
there, nor elsewhere.  Its orthogonal structure is made in two steps: in the collars the structure is
brought to the one of the vector field, and the nearest orthogonal structure of the result is taken.
Off the surface both steps work for all data.

## Main results

* `SingularInstanton.AlmostComplexStructure.orthogonal_isometry`: the result is an orthogonal almost
  complex structure, which induces the orientation.
* `SingularInstanton.AlmostComplexStructure.contDiffOn_orthogonal`: the result is smooth.
-/

open scoped Quaternion Manifold ContDiff
open Matrix Metric

noncomputable section

namespace SingularInstanton

/-- In the collar of an end the endomorphism between an almost complex structure and the one of its
vector field has a self-dual part that is not zero. -/
theorem selfDualEnd_collar_ne_zero {J : Matrix (Fin 4) (Fin 4) ℝ} {g : Matrix (Fin 3) (Fin 3) ℝ}
    (hG : (productGram g).PosDef) (hJ : J * J = -1) (hp : IsPositive J) {v : Fin 3 → ℝ} {r : ℝ}
    (hr : 0 < r) (hv : ∀ k : Fin 3, J k.succ 0 = r * v k) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    selfDualEnd (productGram g) ((1 - s) • J + s • timeTo v) ≠ 0 := by
  have ht (i) : timeTo v i 0 = vecCons 0 v i := by rw [timeTo, vecMulVec_apply]; simp
  have ht' (i) (k : Fin 3) : timeTo v i k.succ = 0 := by rw [timeTo, vecMulVec_apply]; simp
  have h1 : selfDualEnd (productGram g) (timeTo v) *ᵥ Pi.single 0 1 = vecCons 0 v := by
    have hu : IsUnit (productGram g).det := hG.det_pos.ne'.isUnit
    have h2 : productGram g *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
      ext i
      rw [mulVec_single_one]
      exact Fin.cases rfl (fun k => by simp [productGram]) i
    have h3 : timeTo v *ᵥ Pi.single 0 1 = vecCons 0 v := by
      ext i
      rw [mulVec_single_one]
      exact ht i
    have h4 : (productGram g * timeTo v)ᵀ *ᵥ Pi.single 0 1 = 0 := by
      rw [transpose_mul, isHermitian_iff_isSymm.1 hG.1, ← mulVec_mulVec, h2, mulVec_single_one]
      ext i
      exact Fin.cases (ht 0) (ht' 0) i
    have h5 : dualMatrix (productGram g * timeTo v - (productGram g * timeTo v)ᵀ) *ᵥ
        Pi.single 0 1 = 0 := by
      have h6 (i) (k : Fin 3) : (productGram g * timeTo v) i k.succ = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun l _ => by rw [ht', mul_zero]
      have h7 (k l : Fin 3) :
          (productGram g * timeTo v - (productGram g * timeTo v)ᵀ) k.succ l.succ = 0 := by
        rw [Matrix.sub_apply, transpose_apply, h6, h6, sub_zero]
      ext i
      rw [mulVec_single_one]
      fin_cases i
      exacts [rfl, h7 2 1, h7 0 2, h7 1 0]
    rw [selfDualEnd, add_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h2, h5, smul_zero,
      add_zero, sub_mulVec, h4, sub_zero, ← mulVec_mulVec, h3, mulVec_mulVec, nonsing_inv_mul _ hu,
      one_mulVec]
  have h2 : 0 < J *ᵥ Pi.single 0 1 ⬝ᵥ productGram g *ᵥ vecCons 0 v := by
    have h3 : J *ᵥ Pi.single 0 1 = J 0 0 • Pi.single 0 1 + r • vecCons 0 v := by
      ext i
      rw [mulVec_single_one]
      refine Fin.cases ?_ (fun k => ?_) i <;> simp [hv]
    have h4 : (Pi.single 0 1 : Fin 4 → ℝ) ⬝ᵥ productGram g *ᵥ vecCons 0 v = 0 := by
      simp [productGram, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    have h5 : vecCons 0 v ≠ 0 := fun h0 => by
      have h6 := congrFun (congrFun hJ 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ => by
        rw [hv, show v k = 0 from congrFun h0 k.succ, mul_zero, mul_zero]] at h6
      simp at h6
      nlinarith [mul_self_nonneg (J 0 0)]
    rw [h3, add_dotProduct, smul_dotProduct, smul_dotProduct, h4, smul_zero, zero_add]
    exact mul_pos hr (hG.dotProduct_mulVec_pos h5)
  intro h0
  have h3 := dotProduct_selfDualEnd_pos hG hJ hp (v := Pi.single 0 1)
    (Pi.single_ne_zero_iff.2 one_ne_zero)
  have h4 : J *ᵥ Pi.single 0 1 ⬝ᵥ productGram g *ᵥ
      (selfDualEnd (productGram g) ((1 - s) • J + s • timeTo v) *ᵥ Pi.single 0 1) = 0 := by
    rw [h0, zero_mulVec, mulVec_zero, dotProduct_zero]
  rw [selfDualEnd_add, add_mulVec, smul_mulVec, smul_mulVec, h1, mulVec_add, mulVec_smul,
    mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h4
  rcases hs.eq_or_lt with rfl | hs
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 hs1) h3.le, mul_pos hs h2]

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
  {A B : E → Matrix (Fin 4) (Fin 4) ℝ}

/-- The product of two smooth fields of endomorphisms is smooth. -/
theorem contDiffOn_matrix_mul (hA : ∀ μ ν, ContDiffOn ℝ ∞ (fun p => A p μ ν) U)
    (hB : ∀ μ ν, ContDiffOn ℝ ∞ (fun p => B p μ ν) U) (μ ν : Fin 4) :
    ContDiffOn ℝ ∞ (fun p => (A p * B p) μ ν) U := by
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun i _ => (hA μ i).mul (hB i ν)

/-- The orthogonal part of a smooth field of endomorphisms is smooth. -/
theorem contDiffOn_orthogonalPart (hA : ∀ μ ν, ContDiffOn ℝ ∞ (fun p => A p μ ν) U)
    (hB : ∀ μ ν, ContDiffOn ℝ ∞ (fun p => B p μ ν) U) (hG : ∀ p ∈ U, (A p).PosDef)
    (h : ∀ p ∈ U, selfDualEnd (A p) (B p) ≠ 0) (μ ν : Fin 4) :
    ContDiffOn ℝ ∞ (fun p => orthogonalPart (A p) (B p) μ ν) U := by
  have h0 : ∀ p ∈ U, (A p).det ≠ 0 := fun p hp => (hG p hp).det_pos.ne'
  have h1 (μ ν) : ContDiffOn ℝ ∞ (fun p => (A p * B p - (A p * B p)ᵀ) μ ν) U := by
    simp only [Matrix.sub_apply, Matrix.transpose_apply]
    exact (contDiffOn_matrix_mul hA hB μ ν).sub (contDiffOn_matrix_mul hA hB ν μ)
  have h2 (μ ν) : ContDiffOn ℝ ∞ (fun p => dualMatrix (A p * B p - (A p * B p)ᵀ) μ ν) U := by
    fin_cases μ <;> fin_cases ν
    all_goals first | exact contDiffOn_const | exact h1 _ _
  have h3 (μ ν) : ContDiffOn ℝ ∞ (fun p => selfDualEnd (A p) (B p) μ ν) U := by
    simp only [selfDualEnd, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (contDiffOn_matrix_mul (Published3.Riemannian.contDiffOn_matrix_inv hA h0) h1 μ ν).add
      (((((Published3.Riemannian.contDiffOn_det hA).sqrt h0).inv fun p hp =>
        (Real.sqrt_pos.2 (hG p hp).det_pos).ne')).mul (contDiffOn_matrix_mul h2 hA μ ν))
  simp only [orthogonalPart, Matrix.smul_apply, smul_eq_mul]
  have h4 : ∀ p ∈ U, 0 < -(selfDualEnd (A p) (B p) * selfDualEnd (A p) (B p)) 0 0 := fun p hp => by
    obtain ⟨q, hq, e⟩ := exists_selfDualEnd_mul_self (hG p hp) (h p hp)
    simpa [e] using hq
  exact (((contDiffOn_matrix_mul h3 h3 0 0).neg.sqrt fun p hp => (h4 p hp).ne').inv fun p hp =>
    (Real.sqrt_pos.2 (h4 p hp)).ne').mul (h3 μ ν)

end Smooth

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {S : Set (ℝ × ℍ[ℝ])}
  {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link}
  {J₀ : TangentField Γ₀.link}

/-- The endomorphism from which the orthogonal structure of an almost complex structure on a
cobordism is made: the structure itself, brought to those of the vector fields in the collars. -/
def AlmostComplexStructure.collared (j : AlmostComplexStructure S J₁ J₀) (t : ℝ) (x : ℍ[ℝ]) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (1 - Real.smoothTransition (0 - t) - Real.smoothTransition (t - 1)) • j.toFun t x +
    Real.smoothTransition (0 - t) • timeTo (J₁.toFun · x) +
      Real.smoothTransition (t - 1) • timeTo (J₀.toFun · x)

/-- Off the surface its self-dual part is not zero. -/
theorem AlmostComplexStructure.selfDualEnd_collared_ne_zero (j : AlmostComplexStructure S J₁ J₀)
    (c : CobordismData S a₁ a₀) {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hS : (t, x) ∉ S) :
    selfDualEnd (c.metric t x) (j.collared t x) ≠ 0 := by
  have hG := c.isOrbifoldMetricAlong.posDef hx hS
  have hJ := j.isAlmostComplex.mul_self t x hx
  have hp := j.isAlmostComplex.isPositive t x hx
  rw [collared]
  rcases le_total t 0 with ht | ht
  · have e := c.metric_ends.1 t ht x hx fun i θ e => hS ((c.mem_iff_of_nonpos t ht x).2 ⟨i, θ, e⟩)
    obtain ⟨r, hr, hv⟩ := j.field₁ x hx
    rw [e] at hG ⊢
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : t - 1 ≤ 0), zero_smul, add_zero,
      sub_zero]
    exact selfDualEnd_collar_ne_zero hG hJ hp hr (fun k => by rw [j.invariant.1 t ht x hx, hv])
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : 0 - t ≤ 0), zero_smul, add_zero, sub_zero]
  rcases le_total 1 t with ht' | ht'
  · have e := c.metric_ends.2 t ht' x hx fun i θ e => hS ((c.mem_iff_of_one_le t ht' x).2 ⟨i, θ, e⟩)
    obtain ⟨r, hr, hv⟩ := j.field₀ x hx
    rw [e] at hG ⊢
    exact selfDualEnd_collar_ne_zero hG hJ hp hr (fun k => by rw [j.invariant.2 t ht' x hx, hv])
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : t - 1 ≤ 0), zero_smul, add_zero,
      sub_zero, one_smul]
    exact selfDualEnd_ne_zero hG hJ hp

/-- **The orthogonal structure that belongs to an almost complex structure** on a cobordism is, off
the surface, an almost complex structure and an isometry, for all data on the cobordism. -/
theorem AlmostComplexStructure.orthogonal_isometry (j : AlmostComplexStructure S J₁ J₀)
    (c : CobordismData S a₁ a₀) {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hS : (t, x) ∉ S) :
    j.orthogonal c.metric t x * j.orthogonal c.metric t x = -1 ∧
      IsPositive (j.orthogonal c.metric t x) ∧
      (j.orthogonal c.metric t x)ᵀ * c.metric t x * j.orthogonal c.metric t x = c.metric t x :=
  orthogonalPart_isometry (c.isOrbifoldMetricAlong.posDef hx hS)
    (j.selfDualEnd_collared_ne_zero c hx hS)

/-- The coefficients of a vector field on the sphere, extended along the rays, are smooth. -/
theorem TangentField.contDiffOn_toFun {n : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (J : TangentField K) (k : Fin 3) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => J.toFun k (‖p.2‖⁻¹ • p.2)) {p | p.2 ≠ 0} := by
  have h1 : ContDiffOn ℝ ∞ (fun x : ℍ[ℝ] => J.toFun k (‖x‖⁻¹ • x))
      {x | ‖x‖⁻¹ • x ∈ sphere (0 : ℍ[ℝ]) 1} := J.smoothOn k
  exact h1.comp contDiff_snd.contDiffOn fun p hp =>
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hp)

/-- **The orthogonal structure that belongs to an almost complex structure** on a cobordism is
smooth off the surface, for all data on the cobordism. -/
theorem AlmostComplexStructure.contDiffOn_orthogonal (j : AlmostComplexStructure S J₁ J₀)
    (c : CobordismData S a₁ a₀) (μ ν : Fin 4) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => j.orthogonal c.metric p.1 (‖p.2‖⁻¹ • p.2) μ ν)
      {p | ‖p.2‖⁻¹ • p.2 ∈ c.complement p.1} := by
  have h0 : {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ c.complement p.1} ⊆ {p | p.2 ≠ 0} :=
    fun p hp h => by simpa [h] using hp.1
  have hs {f : ℝ × ℍ[ℝ] → ℝ} (hf : ContDiff ℝ ∞ f) :
      ContDiffOn ℝ ∞ (fun p => Real.smoothTransition (f p))
        {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ c.complement p.1} :=
    (Real.smoothTransition.contDiff.comp hf).contDiffOn
  have h1 := hs (f := fun p => 0 - p.1) (contDiff_const.sub contDiff_fst)
  have h2 := hs (f := fun p => p.1 - 1) (contDiff_fst.sub contDiff_const)
  have ht {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      (J : TangentField K) (μ ν : Fin 4) : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] =>
        timeTo (J.toFun · (‖p.2‖⁻¹ • p.2)) μ ν) {p | ‖p.2‖⁻¹ • p.2 ∈ c.complement p.1} := by
    simp only [timeTo, vecMulVec_apply]
    refine ContDiffOn.mul ?_ contDiffOn_const
    exact Fin.cases contDiffOn_const (fun k => (J.contDiffOn_toFun k).mono h0) μ
  refine contDiffOn_orthogonalPart c.isOrbifoldMetricAlong.isSmoothOver (fun μ ν => ?_)
    (fun p hp => c.isOrbifoldMetricAlong.posDef hp.1 hp.2.1)
    (fun p hp => j.selfDualEnd_collared_ne_zero c hp.1 hp.2.1) μ ν
  simp only [collared, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((((contDiffOn_const.sub h1).sub h2).mul ((j.isAlmostComplex.contDiffOn μ ν).mono h0)).add
    (h1.mul (ht J₁ μ ν))).add (h2.mul (ht J₀ μ ν))

end SingularInstanton
