/-
The orthogonal complex structure nearest to a complex structure of a tangent space.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.Readings
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.TwoStructures

/-!
# The nearest orthogonal complex structure

Let `J` be a complex structure of a tangent space of dimension four that induces the orientation.
Among the orthogonal ones with this property exactly one, `K`, makes the sum of the diagonal entries
of `K J` minimal.  In a positive orthonormal frame it is the multiplication by the quaternion that
is the sum of the `J e · conj e` over `e = 1, i, j, k`, divided by its length.

## Main definitions and results

* `FloerAnalysis.IsNearest g oX x J K`: the structure `K` is the nearest one.
* `FloerAnalysis.IsQuaternionFrame.isNearest_iff`: the nearest structure in a frame.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Bundle Set Module
open FloerAnalysis.QuaternionFrames

noncomputable section

namespace FloerAnalysis

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

variable (g : ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : X => TangentSpace (𝓡∂ 4) x)) (oX : Manifold.Orientation (𝓡∂ 4) X) (x : X) in
/-- The orthogonal complex structures of a tangent space that induce the orientation. -/
def orthogonalStructures : Set (TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x) :=
  {K | (∀ v, K (K v) = -v) ∧ InducesOrientationAt oX x K ∧
    ∀ v w, g.inner x (K v) (K w) = g.inner x v w}

variable (g : ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : X => TangentSpace (𝓡∂ 4) x)) (oX : Manifold.Orientation (𝓡∂ 4) X) (x : X) in
/-- The orthogonal complex structure `K` is **nearest** to `J`. -/
def IsNearest (J K : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x) : Prop :=
  K ∈ orthogonalStructures g oX x ∧ IsMinOn (fun K =>
    LinearMap.trace ℝ (TangentSpace (𝓡∂ 4) x) ↑(K.comp J)) (orthogonalStructures g oX x) K

/-- The sum of the `M e · conj e` over `e = 1, i, j, k`, for the values `m` of `M`. -/
def conjSum (m : Fin 4 → ℍ[ℝ]) : ℍ[ℝ] := ∑ l, m l * star (quaternionUnit l)

variable {g : ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : X => TangentSpace (𝓡∂ 4) x)} {oX : Manifold.Orientation (𝓡∂ 4) X} {x : X}
  {V : Set X} {A : ∀ x : X, ℍ[ℝ] →L[ℝ] TangentSpace (𝓡∂ 4) x}
  {J K : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x} {m : Fin 4 → ℍ[ℝ]} {q : ℍ[ℝ]}

theorem quaternionBasis_apply (l : Fin 4) : quaternionBasis l = quaternionUnit l := by
  refine Basis.apply_eq_iff.2 (Finsupp.ext fun m => ?_)
  rw [quaternionBasis_repr]
  fin_cases l <;> fin_cases m <;> simp [quaternionUnit]

/-- An imaginary quaternion of length one has the square `-1`. -/
theorem mul_self_of_re_eq_zero (hq : q.re = 0) (h0 : q ≠ 0) :
    (‖q‖⁻¹ • q) * (‖q‖⁻¹ • q) = -1 := by
  have h : (‖q‖⁻¹ • q).re = 0 := by rw [Quaternion.re_smul, hq, smul_zero]
  rw [← sq, Quaternion.sq_eq_neg_normSq.2 h, Quaternion.normSq_eq_norm_mul_self, norm_smul,
    norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), one_mul, Quaternion.coe_one]

/-- Products with an imaginary quaternion are inner products. -/
theorem re_mul_eq_neg_inner (hq : q.re = 0) (p : ℍ[ℝ]) : (p * q).re = -⟪p, q⟫ := by
  rw [Quaternion.inner_def, Quaternion.star_eq_neg.2 hq, mul_neg, Quaternion.re_neg, neg_neg]

theorem re_smul_mul_self (hq : q.re = 0) (h0 : q ≠ 0) : ((‖q‖⁻¹ • q) * q).re = -‖q‖ := by
  rw [re_mul_eq_neg_inner hq, real_inner_smul_left, real_inner_self_eq_norm_mul_norm,
    inv_mul_cancel_left₀ (norm_ne_zero_iff.2 h0)]

namespace IsQuaternionFrame

/-- The sum of the diagonal entries in a frame. -/
theorem trace_comp_eq (hA : IsQuaternionFrame g oX V A) (hx : x ∈ V)
    (hJ : ∀ l, J (A x (quaternionUnit l)) = A x (m l)) (hK : ∀ v, K (A x v) = A x (q * v)) :
    LinearMap.trace ℝ (TangentSpace (𝓡∂ 4) x) ↑(K.comp J) = (q * conjSum m).re := by
  have h : ∀ l, LinearMap.toMatrix (quaternionBasis.map (hA.equiv hx))
      (quaternionBasis.map (hA.equiv hx)) (K.comp J).toLinearMap l l =
        (q * (m l * star (quaternionUnit l))).re := fun l => by
    rw [LinearMap.toMatrix_apply, Basis.map_apply, quaternionBasis_apply, equiv_apply]
    change (quaternionBasis.map (hA.equiv hx)).repr (K (J (A x (quaternionUnit l)))) l = _
    rw [hJ, hK, Basis.map_repr, ← mul_assoc, ← Quaternion.inner_def, inner_quaternionUnit,
      ← quaternionBasis_repr]
    exact congrArg (quaternionBasis.repr · l) ((hA.equiv hx).symm_apply_apply _)
  rw [LinearMap.trace_eq_matrix_trace ℝ (quaternionBasis.map (hA.equiv hx)), Matrix.trace, conjSum,
    Finset.mul_sum]
  simp only [Matrix.diag_apply, h, Fin.sum_univ_four, Quaternion.re_add]

/-- The sum is imaginary. -/
theorem re_conjSum (hA : IsQuaternionFrame g oX V A) (hx : x ∈ V)
    (hJ : ∀ l, J (A x (quaternionUnit l)) = A x (m l)) (hJ2 : ∀ v, J (J v) = -v) :
    (conjSum m).re = 0 := by
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 4) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  obtain ⟨b, h1, h3⟩ := exists_quadruple_basis
    (J := (J : TangentSpace (𝓡∂ 4) x →ₗ[ℝ] _)) finrank_euclideanSpace_fin hJ2
  have h := hA.trace_comp_eq hx hJ (K := .id ℝ _) (q := 1) fun v => by rw [one_mul]; rfl
  rw [one_mul] at h
  have h1' : J (b 1) = -b 0 := by rw [h1]; exact hJ2 _
  have h3' : J (b 3) = -b 2 := by rw [h3]; exact hJ2 _
  have h1 : J (b 0) = b 1 := h1.symm
  have h3 : J (b 2) = b 3 := h3.symm
  rw [← h, ContinuousLinearMap.id_comp, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  simp [Fin.sum_univ_four, LinearMap.toMatrix_apply, h1, h3, h1', h3']

/-- The sum is not zero. -/
theorem conjSum_ne_zero (hA : IsQuaternionFrame g oX V A) (hx : x ∈ V)
    (hJ : ∀ l, J (A x (quaternionUnit l)) = A x (m l)) (hJ2 : ∀ v, J (J v) = -v)
    (hJo : InducesOrientationAt oX x J) : conjSum m ≠ 0 := by
  have h1 : A x 1 ≠ 0 := fun h => one_ne_zero ((hA.bijective hx).1 (h.trans (map_zero _).symm))
  have h0 : J (A x 1) = (m 0).re • A x 1 + A x (m 0 - (m 0).re • 1) := by
    rw [← map_smul, ← map_add, add_sub_cancel]
    exact hJ 0
  have hy : m 0 - (m 0).re • 1 ≠ 0 := fun hy => by
    rw [hy, map_zero, add_zero] at h0
    have h2 := hJ2 (A x 1)
    rw [h0, map_smul, h0, smul_smul] at h2
    have h3 : ((m 0).re * (m 0).re + 1) • A x 1 = 0 := by linear_combination (norm := module) h2
    exact h1 ((smul_eq_zero.1 h3).resolve_left (by nlinarith [mul_self_nonneg (m 0).re]))
  have hre : (m 0 - (m 0).re • 1).re = 0 := by simp
  obtain ⟨K, hK⟩ := hA.exists_mul hx (‖m 0 - (m 0).re • 1‖⁻¹ • (m 0 - (m 0).re • 1))
  have hq := mul_self_of_re_eq_zero hre hy
  have h := hA.of_unit hx hq hK
  have hc := mul_trace_comp_neg hJ2 h.1 hJo h.2.1 h1 (a := (m 0).re)
    (c := ‖m 0 - (m 0).re • 1‖) (h0.trans (congrArg _ (by
      rw [hK, ← map_smul, mul_one, smul_inv_smul₀ (norm_ne_zero_iff.2 hy)])))
  rw [hA.trace_comp_eq hx hJ hK] at hc
  intro h0
  rw [h0, mul_zero, Quaternion.re_zero, mul_zero] at hc
  exact hc.false

/-- **The nearest structure in a frame.** -/
theorem isNearest_iff (hA : IsQuaternionFrame g oX V A) (hx : x ∈ V)
    (hJ : ∀ l, J (A x (quaternionUnit l)) = A x (m l)) (hJ2 : ∀ v, J (J v) = -v)
    (hJo : InducesOrientationAt oX x J) :
    IsNearest g oX x J K ↔ ∀ v, K (A x v) = A x (‖conjSum m‖⁻¹ • conjSum m * v) := by
  have h0 := hA.conjSum_ne_zero hx hJ hJ2 hJo
  have hre := hA.re_conjSum hx hJ hJ2
  have hq := mul_self_of_re_eq_zero hre h0
  have hs := re_mul_eq_neg_inner hre
  have hm := re_smul_mul_self hre h0
  have hn : ∀ q : ℍ[ℝ], q * q = -1 → ‖q‖ = 1 := fun q hq => by
    have h := congrArg norm hq
    rw [norm_mul, norm_neg, norm_one] at h
    nlinarith [norm_nonneg q]
  obtain ⟨K₀, hK₀⟩ := hA.exists_mul hx (‖conjSum m‖⁻¹ • conjSum m)
  have hK₀' : K₀ ∈ orthogonalStructures g oX x := hA.of_unit hx hq hK₀
  refine ⟨fun h => ?_, fun h => ⟨hA.of_unit hx hq h, fun K' hK' => ?_⟩⟩
  · obtain ⟨q, hq2, hK⟩ := hA.exists_unit hx h.1.1 h.1.2.1 h.1.2.2
    have h1 : LinearMap.trace ℝ (TangentSpace (𝓡∂ 4) x) ↑(K.comp J) ≤
      LinearMap.trace ℝ (TangentSpace (𝓡∂ 4) x) ↑(K₀.comp J) := h.2 hK₀'
    rw [hA.trace_comp_eq hx hJ hK, hA.trace_comp_eq hx hJ hK₀, hm, hs, neg_le_neg_iff] at h1
    have h2 : ⟪q, conjSum m⟫ = ‖q‖ * ‖conjSum m‖ :=
      le_antisymm (real_inner_le_norm _ _) (by rwa [hn q hq2, one_mul])
    have h3 := inner_eq_norm_mul_iff_real.1 h2
    rw [hn q hq2, one_smul] at h3
    rwa [← h3, norm_smul, norm_norm, hn q hq2, mul_one, inv_smul_smul₀ (norm_ne_zero_iff.2 h0)]
  · obtain ⟨q, hq2, hK⟩ := hA.exists_unit hx hK'.1 hK'.2.1 hK'.2.2
    change LinearMap.trace ℝ (TangentSpace (𝓡∂ 4) x) ↑(K.comp J) ≤
      LinearMap.trace ℝ (TangentSpace (𝓡∂ 4) x) ↑(K'.comp J)
    rw [hA.trace_comp_eq hx hJ hK, hA.trace_comp_eq hx hJ h, hm, hs, neg_le_neg_iff]
    simpa [hn q hq2] using real_inner_le_norm q (conjSum m)

end IsQuaternionFrame

namespace IsNearest

variable (g) in
/-- Every complex structure that induces the orientation has a nearest orthogonal one. -/
theorem exists_of (hJ2 : ∀ v, J (J v) = -v) (hJo : InducesOrientationAt oX x J) :
    ∃ K, IsNearest g oX x J K := by
  obtain ⟨V, A, -, hx, hA⟩ := exists_isQuaternionFrame g oX x
  choose m hm using fun l => (hA.bijective hx).2 (J (A x (quaternionUnit l)))
  obtain ⟨K, hK⟩ := hA.exists_mul hx (‖conjSum m‖⁻¹ • conjSum m)
  exact ⟨K, (hA.isNearest_iff hx (fun l => (hm l).symm) hJ2 hJo).2 hK⟩

/-- The structure is on the same side as the nearest one. -/
theorem trace_comp_neg (h : IsNearest g oX x J K) (hJ2 : ∀ v, J (J v) = -v)
    (hJo : InducesOrientationAt oX x J) :
    LinearMap.trace ℝ (TangentSpace (𝓡∂ 4) x) ↑(K.comp J) < 0 := by
  obtain ⟨V, A, -, hx, hA⟩ := exists_isQuaternionFrame g oX x
  choose m hm using fun l => (hA.bijective hx).2 (J (A x (quaternionUnit l)))
  have hm' := fun l => (hm l).symm
  have h0 := hA.conjSum_ne_zero hx hm' hJ2 hJo
  rw [hA.trace_comp_eq hx hm' ((hA.isNearest_iff hx hm' hJ2 hJo).1 h),
    re_smul_mul_self (hA.re_conjSum hx hm' hJ2) h0]
  exact neg_neg_of_pos (norm_pos_iff.2 h0)

/-- An orthogonal structure is its own nearest one. -/
theorem eq_self (h : IsNearest g oX x J K) (hJ : J ∈ orthogonalStructures g oX x) : K = J := by
  obtain ⟨V, A, -, hx, hA⟩ := exists_isQuaternionFrame g oX x
  obtain ⟨u, hu, hJu⟩ := hA.exists_unit hx hJ.1 hJ.2.1 hJ.2.2
  have hK := (hA.isNearest_iff hx (fun l => hJu (quaternionUnit l)) hJ.1 hJ.2.1).1 h
  have h1 : ‖u‖ = 1 := by
    have h := congrArg norm hu
    rw [norm_mul, norm_neg, norm_one] at h
    nlinarith [norm_nonneg u]
  have h4 : conjSum (fun l => u * quaternionUnit l) = (4 : ℝ) • u := by
    have h : ∀ l, quaternionUnit l * star (quaternionUnit l) = 1 := fun l => by
      rw [Quaternion.self_mul_star, Quaternion.normSq_def']
      fin_cases l <;> simp [quaternionUnit]
    simp only [conjSum, mul_assoc, h, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  ext v
  obtain ⟨q, rfl⟩ := (hA.bijective hx).2 v
  rw [hK, hJu, h4, norm_smul, h1, mul_one, Real.norm_of_nonneg (by norm_num),
    inv_smul_smul₀ (by norm_num)]

end IsNearest

end FloerAnalysis
