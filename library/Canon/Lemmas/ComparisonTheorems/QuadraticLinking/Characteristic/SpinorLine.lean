/-
The line of positive spinors of a complex structure which is not orthogonal.
-/
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Characteristic.AdaptedBasis
import Canon.Lemmas.Manifold.SpincFour.Existence.LocalData
import Canon.Lemmas.Topology.PoleDegree

/-!
# The spinors of a complex structure

Clifford multiplication `γ` on an oriented four-dimensional tangent space and a complex structure
`J` which induces the orientation give the matrix `∑ γ(b l)ᴴ γ(J b l)`, `b` an orthonormal basis.
Its part without trace is not zero; for an eigenvector `ψ` of it with positive imaginary eigenvalue
the complex linear map `v ↦ γ(v) ψ - i γ(J v) ψ` is injective.

## Main definitions

* `ComparisonTheorems.QuadraticLinking.IsCliffordMap`: Clifford multiplications.
* `ComparisonTheorems.QuadraticLinking.cliffordForm`: the matrix.
* `ComparisonTheorems.QuadraticLinking.pole`: the vector of its part without trace.

## Main results

* `ComparisonTheorems.QuadraticLinking.IsCliffordMap.pole_ne_zero`.
* `ComparisonTheorems.QuadraticLinking.IsCliffordMap.eq_zero_of_isSpinor`.
-/

open Bundle Matrix Module Set PoleDegree
open scoped Manifold ContDiff Matrix Topology ComplexConjugate ComplexOrder

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

open Manifold.SpincStructureFour.Existence

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Manifold.Orientation (𝓡 4) M} {x : M}

/-- The map `γ` is a Clifford multiplication by quaternions. -/
structure IsCliffordMap (g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)) (o : Manifold.Orientation (𝓡 4) M)
    (γ : TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  /-- Its values are quaternions. -/
  isQuaternion : ∀ v, IsQuaternion (γ v)
  /-- Positive orthonormal bases give Clifford frames. -/
  frame : ∀ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x),
    (∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) → IsPositiveBasis o b →
      IsCliffordFrameFour fun l => γ (b l)

/-- The Clifford multiplication of frame lifts is one. -/
theorem isCliffordMap_clifford {ι : Type} (L : FrameLifts g o ι) {i : ι} (hx : x ∈ L.baseSet i) :
    IsCliffordMap g o (L.clifford i x) := by
  have hq := L.conjTranspose_clifford_mul i x hx
  have hd := L.det_clifford i x hx
  refine ⟨fun v => ?_, fun b hb hp => ⟨fun k l => ?_, L.clifford_orientation i x hx b hb hp⟩⟩
  · rcases eq_or_ne v 0 with rfl | hv
    · rw [map_zero]
      constructor <;> simp
    · have hne : (g.inner x v v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (g.pos x v hv).ne'
      have h1 : (L.clifford i x v)ᴴ = (L.clifford i x v).adjugate := by
        have h := congrArg (· * (L.clifford i x v).adjugate) (hq v)
        simp only [Matrix.mul_assoc, Matrix.mul_adjugate, hd, Matrix.smul_mul, Matrix.one_mul,
          Matrix.mul_smul, Matrix.mul_one] at h
        exact smul_right_injective _ hne h
      rw [Matrix.adjugate_fin_two] at h1
      have e1 := congrFun (congrFun h1 0) 0
      have e2 := congrFun (congrFun h1 1) 0
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e1 e2
      exact ⟨e1.symm, by rw [e2, neg_neg]⟩
  · have hpol : ∀ u w, (L.clifford i x u)ᴴ * L.clifford i x w +
        (L.clifford i x w)ᴴ * L.clifford i x u = ((2 * g.inner x u w : ℝ) : ℂ) • 1 := fun u w => by
      have h := hq (u + w)
      rw [map_add, map_add, map_add, _root_.add_apply, _root_.add_apply, g.symm x w u,
        conjTranspose_add, add_mul, mul_add, mul_add, hq, hq] at h
      rw [← sub_eq_zero] at h ⊢
      rw [← h]
      push_cast
      module
    rw [hpol, hb]
    by_cases h : k = l <;> simp [h, two_smul, one_add_one_eq_two]

/-- The sum `∑ γ(b l)ᴴ γ(J b l)` over a frame. -/
def cliffordForm (γ : TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (J : TangentSpace (𝓡 4) x →ₗ[ℝ] TangentSpace (𝓡 4) x) (b : Fin 4 → TangentSpace (𝓡 4) x) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ l, (γ (b l))ᴴ * γ (J (b l))

/-- Real multiples come out of adjoints. -/
theorem conjTranspose_real_smul (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) : (r • A)ᴴ = r • Aᴴ := by
  ext i j
  simp [Complex.real_smul]

/-- The sum is the same for all orthonormal bases. -/
theorem cliffordForm_eq {γ : TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    {J : TangentSpace (𝓡 4) x →ₗ[ℝ] TangentSpace (𝓡 4) x}
    {b c : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x)}
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0)
    (hc : ∀ k l, g.inner x (c k) (c l) = if k = l then 1 else 0) :
    cliffordForm γ J b = cliffordForm γ J c := by
  have e₁ : ∀ l, b l = ∑ k, g.inner x (c k) (b l) • c k := fun l => by
    conv_lhs => rw [← c.sum_repr (b l)]
    simp only [repr_eq_inner hc]
  have e₂ : ∀ k, c k = ∑ l, g.inner x (c k) (b l) • b l := fun k => by
    conv_lhs => rw [← b.sum_repr (c k)]
    simp only [repr_eq_inner hb, g.symm x (b _) (c k)]
  calc cliffordForm γ J b = ∑ l, ∑ k, g.inner x (c k) (b l) • ((γ (c k))ᴴ * γ (J (b l))) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        have h : (γ (b l))ᴴ = ∑ k, g.inner x (c k) (b l) • (γ (c k))ᴴ := by
          conv_lhs => rw [e₁ l]
          simp only [map_sum, map_smul, conjTranspose_sum, conjTranspose_real_smul]
        rw [h, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => Matrix.smul_mul _ _ _
    _ = ∑ k, ∑ l, g.inner x (c k) (b l) • ((γ (c k))ᴴ * γ (J (b l))) := Finset.sum_comm
    _ = cliffordForm γ J c := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have h : γ (J (c k)) = ∑ l, g.inner x (c k) (b l) • γ (J (b l)) := by
          conv_lhs => rw [e₂ k]
          simp only [map_sum, map_smul]
        rw [h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => (Matrix.mul_smul _ _ _).symm

/-- The vector of the part without trace of a quaternion. -/
def pole (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ × ℂ := ((A 0 0).im, -Complex.I * A 1 0)

/-- A quaternion acts on the spinors of its vector by one number with imaginary part not
negative. -/
theorem mulVec_of_isSpinor {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsQuaternion A) {ψ : Fin 2 → ℂ}
    (hψ : IsSpinor (pole A) (ψ 0, ψ 1)) :
    A *ᵥ ψ = (((A 0 0).re : ℂ) + len (pole A) * Complex.I) • ψ := by
  obtain ⟨h1, h2⟩ := hA
  obtain ⟨e1, e2⟩ := hψ
  have h00 := Complex.re_add_im (A 0 0)
  have h01 : A 0 1 = -star (A 1 0) := by rw [h2]; simp
  generalize len (pole A) = n at e1 e2 ⊢
  funext i
  simp only [pole, map_mul, map_neg, Complex.conj_I, Complex.ofReal_sub, Complex.ofReal_add]
    at e1 e2
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, Fin.zero_eta, Pi.smul_apply,
      smul_eq_mul, Complex.star_def]
    linear_combination (-ψ 0) * h00 + Complex.I * e1 - starRingEnd ℂ (A 1 0) * ψ 1 * Complex.I_sq
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1, Fin.mk_one, Pi.smul_apply,
      smul_eq_mul, Complex.star_def]
    have h11 := congrArg (starRingEnd ℂ) h00
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I] at h11
    linear_combination (-ψ 1) * h11 + Complex.I * e2 + A 1 0 * ψ 0 * Complex.I_sq

section Product

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (γ : V →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
  (ψ : Fin 2 → ℂ)

/-- The product `⟨γ(u) ψ, γ(w) ψ⟩`. -/
def spinorProd (u w : V) : ℂ := star (γ u *ᵥ ψ) ⬝ᵥ (γ w *ᵥ ψ)

/-- It is the value of the product of matrices. -/
theorem spinorProd_eq (u w : V) : spinorProd γ ψ u w = star ψ ⬝ᵥ (((γ u)ᴴ * γ w) *ᵥ ψ) := by
  rw [spinorProd, star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-- It is additive in the second vector. -/
theorem spinorProd_add (u w w' : V) :
    spinorProd γ ψ u (w + w') = spinorProd γ ψ u w + spinorProd γ ψ u w' := by
  rw [spinorProd, map_add, Matrix.add_mulVec, dotProduct_add]
  rfl

/-- It is homogeneous in the second vector. -/
theorem spinorProd_smul (u w : V) (r : ℝ) :
    spinorProd γ ψ u (r • w) = r * spinorProd γ ψ u w := by
  rw [spinorProd, map_smul, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]
  rfl

end Product

variable {γ : TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
  {J : TangentSpace (𝓡 4) x →ₗ[ℝ] TangentSpace (𝓡 4) x}

/-- **The value of the form on a spinor turned by `J` the wrong way** is a negative multiple of
`i`. -/
theorem IsCliffordMap.exists_value_eq (hγ : IsCliffordMap g o γ) (hJ : IsPositiveComplex o J)
    {b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x)} (hb : IsAdaptedBasis g o J b) {ψ : Fin 2 → ℂ}
    (hψ : γ (b 1) *ᵥ ψ = -Complex.I • (γ (b 0) *ᵥ ψ)) :
    ∃ c : ℝ, 0 < c ∧
      star ψ ⬝ᵥ (cliffordForm γ J b *ᵥ ψ) = -(c * Complex.I) * (star ψ ⬝ᵥ ψ) := by
  have hP := hγ.frame b hb.ortho hb.positive
  have hU := hP.isQuaternionTriple
  obtain ⟨α, β, hβ, hJ0⟩ := hb.map_zero
  obtain ⟨p, q, r, δ, hδ, hJ2⟩ := hb.map_two
  have hJ1 : J (b 1) = (-(1 + α ^ 2) / β) • b 0 + (-α) • b 1 := by
    have h := congrArg J hJ0
    rw [hJ.sq, map_add, map_smul, map_smul, hJ0] at h
    have h2 : β • J (b 1) = β • ((-(1 + α ^ 2) / β) • b 0 + (-α) • b 1) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hβ.ne']
      linear_combination (norm := module) -h
    exact smul_right_injective _ hβ.ne' h2
  obtain ⟨s, t, hJ3⟩ : ∃ s t : ℝ, J (b 3) =
      s • b 0 + t • b 1 + (-(1 + r ^ 2) / δ) • b 2 + (-r) • b 3 := by
    have h := congrArg J hJ2
    rw [hJ.sq, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hJ0, hJ1,
      hJ2] at h
    refine ⟨-(p * α - q * ((1 + α ^ 2) / β) + r * p) / δ, -(p * β - q * α + r * q) / δ,
      smul_right_injective _ hδ.ne' ?_⟩
    simp only [smul_add, smul_smul, mul_div_cancel₀ _ hδ.ne']
    linear_combination (norm := module) -h
  -- the products of the basis
  set N : ℂ := star ψ ⬝ᵥ ψ with hN
  have hkk : ∀ k, spinorProd γ ψ (b k) (b k) = N := fun k => by
    rw [spinorProd_eq, hP.conjTranspose_mul, Matrix.one_mulVec]
  have hsum : ∀ k l, k ≠ l → spinorProd γ ψ (b k) (b l) + spinorProd γ ψ (b l) (b k) = 0 :=
    fun k l hkl => by
      rw [spinorProd_eq, spinorProd_eq, ← dotProduct_add, ← Matrix.add_mulVec,
        (hP.rel k l).trans (if_neg hkl), Matrix.zero_mulVec, dotProduct_zero]
  have h1 : ∀ u, spinorProd γ ψ u (b 1) = -Complex.I * spinorProd γ ψ u (b 0) ∧
      spinorProd γ ψ (b 1) u = Complex.I * spinorProd γ ψ (b 0) u := fun u => by
    constructor
    · rw [spinorProd, hψ, dotProduct_smul]
      rfl
    · rw [spinorProd, hψ, star_smul, smul_dotProduct]
      simp [spinorProd]
  have hψ3 : γ (b 3) *ᵥ ψ = -Complex.I • (γ (b 2) *ᵥ ψ) := by
    have e0 : ((γ (b 0))ᴴ * γ (b 1)) *ᵥ ψ = -Complex.I • ψ := by
      rw [← Matrix.mulVec_mulVec, hψ, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        hP.conjTranspose_mul, Matrix.one_mulVec]
    have e2 : (γ (b 0))ᴴ * γ (b 3) = (γ (b 0))ᴴ * γ (b 2) * ((γ (b 0))ᴴ * γ (b 1)) :=
      neg_injective (hU.mul_zero_one.symm.trans (hU.anticomm 0 1 (by decide)))
    rw [← hP.cancel (γ (b 3)), e2, Matrix.mul_assoc, hP.cancel, ← Matrix.mulVec_mulVec, e0,
      Matrix.mulVec_smul]
  have h3 : ∀ u, spinorProd γ ψ u (b 3) = -Complex.I * spinorProd γ ψ u (b 2) ∧
      spinorProd γ ψ (b 3) u = Complex.I * spinorProd γ ψ (b 2) u := fun u => by
    constructor
    · rw [spinorProd, hψ3, dotProduct_smul]
      rfl
    · rw [spinorProd, hψ3, star_smul, smul_dotProduct]
      simp [spinorProd]
  have h20 : spinorProd γ ψ (b 2) (b 0) = 0 := by
    have e1 := hsum 0 2 (by decide)
    have e2 := hsum 1 2 (by decide)
    rw [(h1 _).1, (h1 _).2] at e2
    linear_combination e1 / 2 + Complex.I / 2 * e2 -
      (spinorProd γ ψ (b 0) (b 2) - spinorProd γ ψ (b 2) (b 0)) / 2 * Complex.I_sq
  refine ⟨β + (1 + α ^ 2) / β + δ + (1 + r ^ 2) / δ, by positivity, ?_⟩
  have hval : star ψ ⬝ᵥ (cliffordForm γ J b *ᵥ ψ) = spinorProd γ ψ (b 0) (J (b 0)) +
      spinorProd γ ψ (b 1) (J (b 1)) + spinorProd γ ψ (b 2) (J (b 2)) +
      spinorProd γ ψ (b 3) (J (b 3)) := by
    simp only [cliffordForm, Fin.sum_univ_four, Matrix.add_mulVec, dotProduct_add, spinorProd_eq]
  rw [hval, hJ0, hJ1, hJ2, hJ3]
  simp only [spinorProd_add, spinorProd_smul, h1, h3, hkk, h20]
  push_cast
  linear_combination (α + r) * N * Complex.I_sq

/-- A vector along which some spinor is turned the wrong way. -/
theorem IsCliffordMap.exists_turned (hγ : IsCliffordMap g o γ)
    {b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x)}
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) (hp : IsPositiveBasis o b) :
    ∃ ψ : Fin 2 → ℂ, ψ ≠ 0 ∧ γ (b 1) *ᵥ ψ = -Complex.I • (γ (b 0) *ᵥ ψ) := by
  have hP := hγ.frame b hb hp
  have hU := hP.isQuaternionTriple
  set U : Matrix (Fin 2) (Fin 2) ℂ := (γ (b 0))ᴴ * γ (b 1) with hUdef
  have hsq : U * U = -1 := hU.sq 0
  have htr : U.trace = 0 := hU.trace_eq_zero 0
  have hne : U - Complex.I • 1 ≠ 0 := fun h => by
    have h1 := congrArg Matrix.trace h
    rw [Matrix.trace_sub, Matrix.trace_smul, htr, Matrix.trace_one] at h1
    simp at h1
  obtain ⟨ξ, hξ⟩ : ∃ ξ, (U - Complex.I • 1) *ᵥ ξ ≠ 0 := by
    by_contra hall
    rw [not_exists] at hall
    exact hne (Matrix.ext_of_mulVec_single fun i => by
      rw [Matrix.zero_mulVec]
      exact not_not.1 (hall _))
  refine ⟨_, hξ, ?_⟩
  have h1 : U * (U - Complex.I • 1) = -Complex.I • (U - Complex.I • 1) := by
    rw [Matrix.mul_sub, hsq, Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul, neg_mul,
      Complex.I_mul_I, neg_neg, one_smul, neg_smul]
    abel
  rw [← hP.cancel (γ (b 1)), ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec _ ((γ (b 0))ᴴ * γ (b 1)), h1, Matrix.smul_mulVec, Matrix.mulVec_smul]

/-- The form is a quaternion. -/
theorem IsCliffordMap.isQuaternion_cliffordForm (hγ : IsCliffordMap g o γ)
    (b : Fin 4 → TangentSpace (𝓡 4) x) : IsQuaternion (cliffordForm γ J b) :=
  IsQuaternion.sum _ fun _ _ => (hγ.isQuaternion _).conjTranspose.mul (hγ.isQuaternion _)

/-- A spinor turned the wrong way is none of the form. -/
theorem IsCliffordMap.not_isSpinor (hγ : IsCliffordMap g o γ) (hJ : IsPositiveComplex o J)
    {b c : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x)} (hc : IsAdaptedBasis g o J c)
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) {ψ : Fin 2 → ℂ} (hψ0 : ψ ≠ 0)
    (hψ : γ (c 1) *ᵥ ψ = -Complex.I • (γ (c 0) *ᵥ ψ)) :
    ¬IsSpinor (pole (cliffordForm γ J b)) (ψ 0, ψ 1) := by
  intro hs
  obtain ⟨r, hr, hv⟩ := hγ.exists_value_eq hJ hc hψ
  rw [cliffordForm_eq hc.ortho hb, mulVec_of_isSpinor (hγ.isQuaternion_cliffordForm _) hs,
    dotProduct_smul, smul_eq_mul] at hv
  have h := congrArg Complex.im (mul_right_cancel₀ (dotProduct_star_self_eq_zero.not.2 hψ0) hv)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.I_re, mul_one, mul_zero, add_zero, zero_add, Complex.neg_im] at h
  linarith [show 0 ≤ len (pole (cliffordForm γ J b)) from Real.sqrt_nonneg _]

/-- **The part without trace of the form is not zero.** -/
theorem IsCliffordMap.pole_ne_zero (hγ : IsCliffordMap g o γ) (hJ : IsPositiveComplex o J)
    {b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x)}
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) :
    pole (cliffordForm γ J b) ≠ 0 := by
  intro h0
  obtain ⟨c, hc, -⟩ := exists_adaptedBasis (g := g) hJ (b.ne_zero 0)
  obtain ⟨ψ, hψ0, hψ⟩ := hγ.exists_turned hc.ortho hc.positive
  refine hγ.not_isSpinor hJ hc hb hψ0 hψ ?_
  rw [h0]
  simp [IsSpinor, len]

/-- **On the spinors of the form the complex linear map is injective.** -/
theorem IsCliffordMap.eq_zero_of_isSpinor (hγ : IsCliffordMap g o γ) (hJ : IsPositiveComplex o J)
    {b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x)}
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) {ψ : Fin 2 → ℂ} (hψ0 : ψ ≠ 0)
    (hψ : IsSpinor (pole (cliffordForm γ J b)) (ψ 0, ψ 1)) {v : TangentSpace (𝓡 4) x}
    (hv : γ v *ᵥ ψ = Complex.I • (γ (J v) *ᵥ ψ)) : v = 0 := by
  by_contra hv0
  obtain ⟨c, hc, ρ, hρ, rfl⟩ := exists_adaptedBasis (g := g) hJ hv0
  refine hγ.not_isSpinor hJ hc hb hψ0 ?_ hψ
  obtain ⟨α, β, hβ, hJ0⟩ := hc.map_zero
  have hP := hγ.frame c hc.ortho hc.positive
  have hsq := hP.isQuaternionTriple.sq 0
  have hβ' : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  -- the spinor is an eigenvector of the product of the first two matrices
  have h1 : γ (c 0) *ᵥ ψ = Complex.I • (γ (α • c 0 + β • c 1) *ᵥ ψ) := by
    rw [map_smul, map_smul, map_smul, Matrix.smul_mulVec, Matrix.smul_mulVec,
      smul_comm Complex.I ρ] at hv
    rw [← hJ0]
    exact smul_right_injective _ hρ.ne' hv
  have h2 : ((γ (c 0))ᴴ * γ (c 1)) *ᵥ ψ = (-(α + Complex.I) / β) • ψ := by
    have h := congrArg ((γ (c 0))ᴴ *ᵥ ·) h1
    simp only [map_add, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, hP.conjTranspose_mul, Matrix.one_mulVec] at h
    funext i
    have hi := congrFun h i
    simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul] at hi ⊢
    field_simp
    linear_combination Complex.I * hi +
      (α * ψ i + β * (((γ (c 0))ᴴ * γ (c 1)) *ᵥ ψ) i) * Complex.I_sq
  have h3 : (-(α + Complex.I) / β) ^ 2 = -1 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hψ0
    have h : (-1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ψ =
        (-(α + Complex.I) / β) • (-(α + Complex.I) / β) • ψ := by
      rw [← hsq, ← Matrix.mulVec_mulVec]
      exact (congrArg _ h2).trans (by rw [Matrix.mulVec_smul]; exact congrArg _ h2)
    have h' := congrFun h i
    simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h'
    exact mul_right_cancel₀ hi (by linear_combination -h')
  have h4 : ((α : ℂ) + Complex.I) ^ 2 = -(β : ℂ) ^ 2 := by
    field_simp at h3
    linear_combination h3
  have hα : α = 0 := by
    have h := congrArg Complex.im h4
    simp [sq] at h
    linarith
  have hβ1 : β = 1 := by
    have h := congrArg Complex.re h4
    simp [sq, hα] at h
    nlinarith
  rw [← hP.cancel (γ (c 1)), ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul, hα, hβ1]
  simp

end ComparisonTheorems.QuadraticLinking

end
