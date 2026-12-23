/-
Almost complex structures of a four-manifold in positive orthonormal frames.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.Coordinates

/-!
# Almost complex structures in quaternion frames

In a positive orthonormal frame with quaternions as coordinates the orthogonal almost complex
structures that induce the orientation are the multiplications from the left by imaginary units.

## Main definitions and results

* `FloerAnalysis.IsOrthogonalOn g U J`: the structure `J` is orthogonal over `U`.
* `FloerAnalysis.IsAlmostComplexFamilyOn.of_forall_exists`: families are a local notion.
* `FloerAnalysis.IsQuaternionFrame.exists_unit`, `FloerAnalysis.IsQuaternionFrame.of_unit`:
  orthogonal structures of one tangent space.
* `FloerAnalysis.IsQuaternionFrame.exists_reading`: orthogonal structures in a frame.
* `FloerAnalysis.IsQuaternionFrame.isAlmostComplexFamilyOn`: structures from imaginary units.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Bundle Set Module

noncomputable section

namespace FloerAnalysis

namespace QuaternionFrames

/-- The basis `1, i, j, k`. -/
abbrev quaternionBasis : Basis (Fin 4) ℝ ℍ[ℝ] := QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)

/-- The coordinates of a quaternion. -/
theorem quaternionBasis_repr (q : ℍ[ℝ]) (m : Fin 4) :
    quaternionBasis.repr q m = ![q.re, q.imI, q.imJ, q.imK] m :=
  rfl

/-- The determinant of four quaternions is that of their coordinates. -/
theorem quaternionBasis_det (a b c d : ℍ[ℝ]) :
    quaternionBasis.det ![a, b, c, d] =
      (!![a.re, b.re, c.re, d.re; a.imI, b.imI, c.imI, d.imI; a.imJ, b.imJ, c.imJ, d.imJ;
        a.imK, b.imK, c.imK, d.imK] : Matrix (Fin 4) (Fin 4) ℝ).det := by
  rw [Basis.det_apply]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The determinant with the first vector `1`. -/
theorem quaternionBasis_det_one (a b c : ℍ[ℝ]) :
    quaternionBasis.det ![1, a, b, c] = a.imI * (b.imJ * c.imK - b.imK * c.imJ) -
      a.imJ * (b.imI * c.imK - b.imK * c.imI) + a.imK * (b.imI * c.imJ - b.imJ * c.imI) := by
  rw [quaternionBasis_det]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The inner product of quaternions in coordinates. -/
theorem inner_quaternion (a b : ℍ[ℝ]) :
    ⟪a, b⟫ = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  rw [Quaternion.inner_def]
  simp

/-- The relations between the coefficients of a positive orthogonal structure. -/
theorem eq_of_relations {a b c d e f : ℝ} (n0 : a * a + b * b + c * c = 1)
    (n1 : a * a + d * d + e * e = 1) (n2 : b * b + d * d + f * f = 1)
    (n3 : c * c + e * e + f * f = 1) (n01 : b * d + c * e = 0) (n02 : c * f - a * d = 0)
    (n03 : a * e + b * f = 0) (d1 : c * d - b * e ≠ 0 → 0 < c * d - b * e)
    (d2 : a * f + c * d ≠ 0 → 0 < a * f + c * d) : d = c ∧ e = -b ∧ f = a := by
  obtain ⟨t, ht⟩ : ∃ t, t = c * d - b * e + a * f := ⟨_, rfl⟩
  have hd : d = c * t := by rw [ht]; linear_combination (-d) * n0 + b * n01 - a * n02
  have he : e = -b * t := by rw [ht]; linear_combination (-e) * n0 + c * n01 + a * n03
  have hf : f = a * t := by rw [ht]; linear_combination (-f) * n0 + c * n02 + b * n03
  have ht2 : t * t = 1 := by
    have h1 : d * d + e * e + f * f = 1 := by linarith
    rw [hd, he, hf] at h1
    linear_combination h1 - t * t * n0
  have e1 : c * d - b * e = t * (b * b + c * c) := by rw [hd, he]; ring
  have e2 : a * f + c * d = t * (a * a + c * c) := by rw [hd, hf]; ring
  rw [e1] at d1
  rw [e2] at d2
  have ht0 : 0 < t := by
    have h0 : t ≠ 0 := fun h => by simp [h] at ht2
    by_cases h : b * b + c * c = 0
    · have h' : 0 < a * a + c * c := by nlinarith [mul_self_nonneg b, mul_self_nonneg c]
      exact pos_of_mul_pos_left (d2 (mul_ne_zero h0 h'.ne')) h'.le
    · exact pos_of_mul_pos_left (d1 (mul_ne_zero h0 h))
        (add_nonneg (mul_self_nonneg b) (mul_self_nonneg c))
  have h1 : t = 1 := by nlinarith
  subst h1
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Vectors with their images are positive when they are independent. -/
theorem det_pos_of_ne_zero {M : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]}
    (h : ∀ b : Basis (Fin 4) ℝ ℍ[ℝ], b 1 = M (b 0) → b 3 = M (b 2) → 0 < quaternionBasis.det b)
    {a c : ℍ[ℝ]} (hd : quaternionBasis.det ![a, M a, c, M c] ≠ 0) :
    0 < quaternionBasis.det ![a, M a, c, M c] := by
  obtain ⟨h₁, h₂⟩ := (Module.Basis.is_basis_iff_det quaternionBasis).2 hd.isUnit
  have := h (.mk h₁ h₂.ge) (by simp) (by simp)
  rwa [Basis.coe_mk] at this

/-- A square root of `-1` has no real part and length one. -/
theorem re_eq_zero_of_mul_self {u : ℍ[ℝ]} (hu : u * u = -1) :
    u.re = 0 ∧ u.imI * u.imI + u.imJ * u.imJ + u.imK * u.imK = 1 := by
  have h0 := congrArg (fun q : ℍ[ℝ] => q.re) hu
  have h1 := congrArg (fun q : ℍ[ℝ] => q.imI) hu
  have h2 := congrArg (fun q : ℍ[ℝ] => q.imJ) hu
  have h3 := congrArg (fun q : ℍ[ℝ] => q.imK) hu
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
    Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one] at h0 h1 h2 h3
  have hr : u.re = 0 := by
    by_contra hr
    have e1 : u.imI = 0 := mul_left_cancel₀ hr (by linarith)
    have e2 : u.imJ = 0 := mul_left_cancel₀ hr (by linarith)
    have e3 : u.imK = 0 := mul_left_cancel₀ hr (by linarith)
    rw [e1, e2, e3] at h0
    linarith [mul_self_nonneg u.re]
  rw [hr] at h0
  exact ⟨hr, by linarith⟩

/-- Multiplication by a unit is orthogonal. -/
theorem inner_mul_mul {u : ℍ[ℝ]} (hu : u * u = -1) (v w : ℍ[ℝ]) : ⟪u * v, u * w⟫ = ⟪v, w⟫ := by
  obtain ⟨hr, h1⟩ := re_eq_zero_of_mul_self hu
  simp only [inner_quaternion, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, hr]
  linear_combination (v.re * w.re + v.imI * w.imI + v.imJ * w.imJ + v.imK * w.imK) * h1

/-- Multiplication by an imaginary unit is positive. -/
theorem det_pos_of_mul_self {u : ℍ[ℝ]} (hu : u * u = -1) {q : Basis (Fin 4) ℝ ℍ[ℝ]}
    (h1 : q 1 = u * q 0) (h3 : q 3 = u * q 2) : 0 < quaternionBasis.det q := by
  have hq : (q : Fin 4 → ℍ[ℝ]) = ![q 0, u * q 0, q 2, u * q 2] := by
    funext l
    fin_cases l <;> simp [h1, h3]
  have hne : quaternionBasis.det q ≠ 0 := (Basis.isUnit_det _ _).ne_zero
  obtain ⟨hr, -⟩ := re_eq_zero_of_mul_self hu
  have h (a c : ℍ[ℝ]) : quaternionBasis.det ![a, u * a, c, u * c] =
      (u.imJ * (a.re * c.imK - a.imK * c.re + a.imI * c.imJ - a.imJ * c.imI) -
        u.imK * (a.re * c.imJ - a.imJ * c.re - a.imI * c.imK + a.imK * c.imI)) ^ 2 +
      (u.imK * (a.re * c.imI - a.imI * c.re + a.imJ * c.imK - a.imK * c.imJ) -
        u.imI * (a.re * c.imK - a.imK * c.re + a.imI * c.imJ - a.imJ * c.imI)) ^ 2 +
      (u.imI * (a.re * c.imJ - a.imJ * c.re - a.imI * c.imK + a.imK * c.imI) -
        u.imJ * (a.re * c.imI - a.imI * c.re + a.imJ * c.imK - a.imK * c.imJ)) ^ 2 := by
    rw [quaternionBasis_det]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, hr]
    ring
  rw [hq, h] at hne ⊢
  exact lt_of_le_of_ne (by positivity) hne.symm

/-- **A positive orthogonal structure** of the quaternions is a multiplication from the left. -/
theorem eq_mul_of_det_pos {M : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]} (hM : ∀ v w, ⟪M v, M w⟫ = ⟪v, w⟫)
    (hM2 : ∀ v, M (M v) = -v)
    (h : ∀ b : Basis (Fin 4) ℝ ℍ[ℝ], b 1 = M (b 0) → b 3 = M (b 2) → 0 < quaternionBasis.det b)
    (v : ℍ[ℝ]) : M v = M 1 * v := by
  have hs : ∀ v w, ⟪M v, w⟫ = -⟪v, M w⟫ := fun v w => by
    rw [← hM v (M w), hM2, inner_neg_right, neg_neg]
  obtain ⟨i, hi0, hi1, hi2, hi3⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨j, hj0, hj1, hj2, hj3⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 0 ∧ i.imJ = 1 ∧ i.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨l, hl0, hl1, hl2, hl3⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 0 ∧ i.imJ = 0 ∧ i.imK = 1 :=
    ⟨⟨0, 0, 0, 1⟩, rfl, rfl, rfl, rfl⟩
  have hv : ∀ v, M v = v.re • M 1 + v.imI • M i + v.imJ • M j + v.imK • M l := fun v => by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, ← map_add]
    congr 1
    ext <;> simp [*]
  have s00 := hs 1 1
  have s01 := hs 1 i
  have s02 := hs 1 j
  have s03 := hs 1 l
  have s11 := hs i i
  have s12 := hs i j
  have s13 := hs i l
  have s22 := hs j j
  have s23 := hs j l
  have s33 := hs l l
  have n0 := hM 1 1
  have n1 := hM i i
  have n2 := hM j j
  have n3 := hM l l
  have n01 := hM 1 i
  have n02 := hM 1 j
  have n03 := hM 1 l
  have d1 := det_pos_of_ne_zero h (a := 1) (c := i)
  have d2 := det_pos_of_ne_zero h (a := 1) (c := j)
  rw [quaternionBasis_det_one] at d1 d2
  simp only [inner_quaternion, hi0, hi1, hi2, hi3, hj0, hj1, hj2, hj3, hl0, hl1, hl2, hl3,
    Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, mul_one,
    mul_zero, zero_mul, one_mul, add_zero, zero_add] at *
  have r0 : (M 1).re = 0 := by linarith
  have r1 : (M i).imI = 0 := by linarith
  have r2 : (M j).imJ = 0 := by linarith
  have r3 : (M l).imK = 0 := by linarith
  have q1 : (M i).re = -(M 1).imI := by linarith
  have q2 : (M j).re = -(M 1).imJ := by linarith
  have q3 : (M l).re = -(M 1).imK := by linarith
  have q4 : (M j).imI = -(M i).imJ := by linarith
  have q5 : (M l).imI = -(M i).imK := by linarith
  have q6 : (M l).imJ = -(M j).imK := by linarith
  rw [r0] at n0 n01 n02 n03
  rw [r1, q1] at n1 n01
  rw [r2, q2, q4] at n2 n02
  rw [r3, q3, q5, q6] at n3 n03
  rw [q4] at d2
  clear s00 s01 s02 s03 s11 s12 s13 s22 s23 s33
  obtain ⟨hd, he, hf⟩ := eq_of_relations (a := (M 1).imI) (b := (M 1).imJ) (c := (M 1).imK)
    (d := (M i).imJ) (e := (M i).imK) (f := (M j).imK) (by linear_combination n0)
    (by linear_combination n1) (by linear_combination n2) (by linear_combination n3)
    (by linear_combination n01) (by linear_combination n02)
    (by linear_combination -n03)
    (fun h => by linarith [d1 fun h' => h (by linear_combination h')])
    (fun h => by linarith [d2 fun h' => h (by linear_combination h')])
  rw [hv v]
  ext
  · simp only [Quaternion.re_add, Quaternion.re_smul, Quaternion.re_mul, smul_eq_mul, r0, q1, q2,
      q3]
    ring
  · simp only [Quaternion.imI_add, Quaternion.imI_smul, Quaternion.imI_mul, smul_eq_mul, r0, r1, q4,
      q5, hd, he]
    ring
  · simp only [Quaternion.imJ_add, Quaternion.imJ_smul, Quaternion.imJ_mul, smul_eq_mul, r0, r2, q6,
      hd, hf]
    ring
  · simp only [Quaternion.imK_add, Quaternion.imK_smul, Quaternion.imK_mul, smul_eq_mul, r0, r3, he,
      hf]
    ring

end QuaternionFrames

open QuaternionFrames

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
  {g : ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : X => TangentSpace (𝓡∂ 4) x)}
  {oX : Manifold.Orientation (𝓡∂ 4) X} {U V : Set X}
  {A : ∀ x : X, ℍ[ℝ] →L[ℝ] TangentSpace (𝓡∂ 4) x}
  {H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}

variable (g) in
/-- The endomorphisms `J x` of the tangent spaces are orthogonal over the set `U`. -/
def IsOrthogonalOn (U : Set X) (J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x) :
    Prop :=
  ∀ x ∈ U, ∀ v w, g.inner x (J x v) (J x w) = g.inner x v w

/-- Being a family of almost complex structures is a local property. -/
theorem IsAlmostComplexFamilyOn.of_forall_exists
    (h : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ IsAlmostComplexFamilyOn oX (U ∩ V) H) :
    IsAlmostComplexFamilyOn oX U H := by
  refine ⟨fun p hp => ?_, fun t ht x hx => ?_⟩
  · obtain ⟨V, hV, hpV, h⟩ := h _ hp.2
    refine (h.1 p ⟨hp.1, hp.2, hpV⟩).mono_of_mem_nhdsWithin ?_
    have h1 : (fun p : ℝ × TangentBundle (𝓡∂ 4) X => p.2.1) ⁻¹' V ∈ nhds p :=
      (hV.preimage ((FiberBundle.continuous_proj _ _).comp continuous_snd)).mem_nhds hpV
    exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds h1)) fun q hq => ⟨hq.1.1, hq.1.2, hq.2⟩
  · obtain ⟨V, -, hxV, h⟩ := h x hx
    exact h.2 t ht x ⟨hx, hxV⟩

namespace IsQuaternionFrame

/-- The frame as an isomorphism. -/
def equiv (hA : IsQuaternionFrame g oX V A) {x : X} (hx : x ∈ V) :
    ℍ[ℝ] ≃ₗ[ℝ] TangentSpace (𝓡∂ 4) x :=
  .ofBijective (A x : ℍ[ℝ] →ₗ[ℝ] TangentSpace (𝓡∂ 4) x) (hA.bijective hx)

/-- The isomorphism has the values of the frame. -/
theorem equiv_apply (hA : IsQuaternionFrame g oX V A) {x : X} (hx : x ∈ V) (q : ℍ[ℝ]) :
    hA.equiv hx q = A x q :=
  rfl

/-- The multiplication by a quaternion in a frame. -/
theorem exists_mul (hA : IsQuaternionFrame g oX V A) {x : X} (hx : x ∈ V) (q : ℍ[ℝ]) :
    ∃ K : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x, ∀ v, K (A x v) = A x (q * v) := by
  have : T2Space (TangentSpace (𝓡∂ 4) x) := inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin 4)))
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 4) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  refine ⟨LinearMap.toContinuousLinearMap ((hA.equiv hx).toLinearMap ∘ₗ LinearMap.mulLeft ℝ q ∘ₗ
    (hA.equiv hx).symm.toLinearMap), fun v => ?_⟩
  exact congrArg (fun w => A x (q * w)) ((hA.equiv hx).symm_apply_apply v)

/-- A basis is positive when its coordinates are. -/
theorem orientation_eq_iff (hA : IsQuaternionFrame g oX V A) {x : X} (hx : x ∈ V)
    (b : Basis (Fin 4) ℝ ℍ[ℝ]) :
    ((b.map (hA.equiv hx)).reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      oX.toFun x ↔ 0 < quaternionBasis.det b := by
  have he := hA.positive x hx (quaternionBasis.map (hA.equiv hx)) fun l => by
    rw [Basis.map_apply, equiv_apply]
    refine congrArg (A x) (Basis.apply_eq_iff.2 (Finsupp.ext fun m => ?_))
    rw [quaternionBasis_repr]
    fin_cases l <;> fin_cases m <;> simp [quaternionUnit]
  rw [← he, Basis.orientation_reindex, Basis.orientation_reindex,
    (Orientation.reindex ℝ (TangentSpace (𝓡∂ 4) x) _).injective.eq_iff, eq_comm,
    Basis.orientation_eq_iff_det_pos, Basis.det_map]
  simp [Function.comp_def]

/-- An orthogonal complex structure of one tangent space that induces the orientation is the
multiplication by an imaginary unit. -/
theorem exists_unit (hA : IsQuaternionFrame g oX V A) {x : X} (hx : x ∈ V)
    {K : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x} (hK : ∀ v, K (K v) = -v)
    (hKo : ∀ b : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x), b 1 = K (b 0) → b 3 = K (b 2) →
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oX.toFun x)
    (hKg : ∀ v w, g.inner x (K v) (K w) = g.inner x v w) :
    ∃ u : ℍ[ℝ], u * u = -1 ∧ ∀ v, K (A x v) = A x (u * v) := by
  let E := hA.equiv hx
  let M : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] := E.symm.toLinearMap ∘ₗ
    (K : TangentSpace (𝓡∂ 4) x →ₗ[ℝ] TangentSpace (𝓡∂ 4) x) ∘ₗ E.toLinearMap
  have hAM : ∀ v, A x (M v) = K (A x v) := fun v => E.apply_symm_apply _
  have hM2 : ∀ v, M (M v) = -v := fun v => (hA.bijective hx).1 (by rw [hAM, hAM, hK, map_neg])
  have key := eq_mul_of_det_pos (M := M) (fun v w => by
    rw [← hA.inner_apply x hx, hAM, hAM, hKg, hA.inner_apply x hx]) hM2
    fun b h1 h3 => (hA.orientation_eq_iff hx b).1 (hKo _ (by
      rw [Basis.map_apply, Basis.map_apply, equiv_apply, equiv_apply, h1, hAM]) (by
      rw [Basis.map_apply, Basis.map_apply, equiv_apply, equiv_apply, h3, hAM]))
  exact ⟨M 1, (key _).symm.trans (hM2 1), fun v => by rw [← key, hAM]⟩

/-- The multiplication by an imaginary unit is an orthogonal complex structure that induces the
orientation. -/
theorem of_unit (hA : IsQuaternionFrame g oX V A) {x : X} (hx : x ∈ V) {u : ℍ[ℝ]}
    {K : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x} (hu : u * u = -1)
    (hK : ∀ v, K (A x v) = A x (u * v)) :
    (∀ v, K (K v) = -v) ∧
      (∀ b : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x), b 1 = K (b 0) → b 3 = K (b 2) →
        (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oX.toFun x) ∧
        ∀ v w, g.inner x (K v) (K w) = g.inner x v w := by
  refine ⟨fun v => ?_, fun b h1 h3 => ?_, fun v w => ?_⟩
  · obtain ⟨q, rfl⟩ := (hA.bijective hx).2 v
    rw [hK, hK, ← mul_assoc, hu, neg_one_mul, map_neg]
  · obtain ⟨q, rfl⟩ : ∃ q : Basis (Fin 4) ℝ ℍ[ℝ], b = q.map (hA.equiv hx) :=
      ⟨b.map (hA.equiv hx).symm, by ext; simp⟩
    rw [Basis.map_apply, Basis.map_apply, equiv_apply, equiv_apply, hK] at h1 h3
    exact (hA.orientation_eq_iff hx q).2 (det_pos_of_mul_self hu ((hA.bijective hx).1 h1)
      ((hA.bijective hx).1 h3))
  · obtain ⟨q, rfl⟩ := (hA.bijective hx).2 v
    obtain ⟨q', rfl⟩ := (hA.bijective hx).2 w
    rw [hK, hK, hA.inner_apply x hx, inner_mul_mul hu, hA.inner_apply x hx]

/-- **Orthogonal structures in a frame** are the multiplications by imaginary units. -/
theorem exists_reading (hA : IsQuaternionFrame g oX V A) (hUV : U ⊆ V)
    (hH : IsAlmostComplexFamilyOn oX U H) (hg : ∀ t ∈ Icc (0 : ℝ) 1, IsOrthogonalOn g U (H t)) :
    ∃ u : ℝ × X → ℍ[ℝ], ContinuousOn u (Icc 0 1 ×ˢ U) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U,
      u (t, x) * u (t, x) = -1 ∧ ∀ v, H t x (A x v) = A x (u (t, x) * v) := by
  obtain ⟨c, hc, hcA⟩ := hA.exists_coord
  refine ⟨fun p => c ⟨p.2, H p.1 p.2 (A p.2 1)⟩, ?_, fun t ht x hx => ?_⟩
  · have h1 : ContinuousOn (fun p : ℝ × X => (⟨p.2, A p.2 1⟩ : TangentBundle (𝓡∂ 4) X))
        (Icc 0 1 ×ˢ U) :=
      hA.continuousOn.comp (f := fun p : ℝ × X => (p.2, (1 : ℍ[ℝ]))) (by fun_prop)
        fun p hp => ⟨hUV hp.2, mem_univ _⟩
    exact hc.comp (f := fun p : ℝ × X =>
      (⟨p.2, H p.1 p.2 (A p.2 1)⟩ : TangentBundle (𝓡∂ 4) X))
      (hH.1.comp (continuousOn_fst.prodMk h1) fun p hp => ⟨hp.1, hp.2⟩) fun p hp => hUV hp.2
  · obtain ⟨u, hu, hK⟩ :=
      hA.exists_unit (hUV hx) (hH.2 t ht x hx).1 (hH.2 t ht x hx).2 (hg t ht x hx)
    have h1 : c ⟨x, H t x (A x 1)⟩ = u := by rw [hK, mul_one, (hcA x (hUV hx)).2]
    simpa only [h1] using ⟨hu, hK⟩

/-- **Structures from imaginary units** in a frame. -/
theorem isAlmostComplexFamilyOn (hA : IsQuaternionFrame g oX V A) (hUV : U ⊆ V)
    {u : ℝ × X → ℍ[ℝ]} (hu : ContinuousOn u (Icc 0 1 ×ˢ U))
    (hu2 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, u (t, x) * u (t, x) = -1)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, ∀ v, H t x (A x v) = A x (u (t, x) * v)) :
    IsAlmostComplexFamilyOn oX U H ∧ ∀ t ∈ Icc (0 : ℝ) 1, IsOrthogonalOn g U (H t) := by
  obtain ⟨c, hc, hcA⟩ := hA.exists_coord
  have h := fun t ht x hx => hA.of_unit (hUV hx) (hu2 t ht x hx) (hH t ht x hx)
  refine ⟨⟨?_, fun t ht x hx => ⟨(h t ht x hx).1, (h t ht x hx).2.1⟩⟩,
    fun t ht x hx => (h t ht x hx).2.2⟩
  have h1 : ContinuousOn (fun p : ℝ × TangentBundle (𝓡∂ 4) X => (p.1, p.2.1))
      (Icc 0 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' U)) :=
    (continuous_fst.prodMk ((FiberBundle.continuous_proj _ _).comp continuous_snd)).continuousOn
  refine (hA.continuousOn.comp (f := fun p : ℝ × TangentBundle (𝓡∂ 4) X =>
    (p.2.1, u (p.1, p.2.1) * c p.2)) (h1.snd.prodMk ((hu.comp h1 fun p hp => hp).mul
      (hc.comp continuousOn_snd fun p hp => hUV hp.2))) fun p hp => ⟨hUV hp.2, mem_univ _⟩).congr
    fun p hp => congrArg (fun v => (⟨p.2.1, v⟩ : TangentBundle (𝓡∂ 4) X)) ?_
  rw [← hH _ hp.1 _ hp.2, (hcA _ (hUV hp.2)).1]

end IsQuaternionFrame

end FloerAnalysis
