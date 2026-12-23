/-
Vector fields of the three-sphere given in ambient coordinates, and their Euler structures.
-/
import Canon.EulerStructure.VectorFieldClass
import Canon.Lemmas.EulerStructure.SphereField
import Canon.Lemmas.Manifold.QuaternionFrame
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Vector fields of the three-sphere in ambient coordinates

A map `V : ℝ⁴ → ℝ⁴` with `⟪x, V x⟫ = 0` on the unit sphere is a field of the sphere.  In the
quaternion frame its coefficients are the products with `x i`, `x j`, `x k`, so it is continuous
or smooth where `V` is.  Every field without zeros has continuous coefficients, so all fields
without zeros of the sphere give one Euler structure.

## Main results

* `FloerAnalysis.SphereVectorField.mvfderiv_coe_field`: seen in `ℝ⁴` the field of `V` is `V`.
* `FloerAnalysis.SphereVectorField.mfderiv_comp_field`: its derivative of a function of `ℝ⁴`.
* `FloerAnalysis.SphereVectorField.contMDiff_field`: it is smooth when `V` is.
* `FloerAnalysis.SphereVectorField.subsingleton_vectorFieldClass`: one Euler structure.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Metric Manifold Module Filter

noncomputable section

namespace FloerAnalysis.SphereVectorField

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The scalar products of `a` with `x i`, `x j` and `x k`. -/
def coeff (x a : E4) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => ⟪a, quatMul x (EuclideanSpace.single i 1)⟫_ℝ

/-- The field of the sphere whose coefficients are those of `V`. -/
def field (V : E4 → E4) (q : S3) : TangentSpace (𝓡 3) q :=
  quatFrame q (coeff q (V q))

/-- The product of `x` with the coefficients of a vector `a` orthogonal to the unit vector `x` is
`a`. -/
theorem quatMul_coeff {x a : E4} (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1)
    (ha : x 0 * a 0 + x 1 * a 1 + x 2 * a 2 + x 3 * a 3 = 0) : quatMul x (coeff x a) = a := by
  ext i
  fin_cases i <;>
    simp [coeff, PiLp.inner_apply, Fin.sum_univ_four, quatMul_apply_zero, quatMul_apply_one,
      quatMul_apply_two, quatMul_apply_three]
  · linear_combination a 0 * hx - x 0 * ha
  · linear_combination a 1 * hx - x 1 * ha
  · linear_combination a 2 * hx - x 2 * ha
  · linear_combination a 3 * hx - x 3 * ha

/-- The coefficients depend continuously on both vectors. -/
theorem continuous_coeff : Continuous fun p : E4 × E4 => coeff p.1 p.2 := by
  unfold coeff quatMul
  fun_prop

/-- The coefficients of a field with values orthogonal to `x` vanish only with it. -/
theorem field_eq_zero_iff {V : E4 → E4} {q : S3}
    (hV : (q : E4) 0 * V q 0 + (q : E4) 1 * V q 1 + (q : E4) 2 * V q 2 + (q : E4) 3 * V q 3 = 0) :
    field V q = 0 ↔ V q = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← quatMul_coeff (sum_sq_of_mem_sphere_fin_four q) hV, (quatFrame q).map_eq_zero_iff.1 h]
    ext i
    fin_cases i <;> simp [quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two,
      quatMul_apply_three]
  · refine (quatFrame q).map_eq_zero_iff.2 ?_
    ext i
    simp [coeff, h]

variable {V : E4 → E4}
  (hV : ∀ q : S3,
    (q : E4) 0 * V q 0 + (q : E4) 1 * V q 1 + (q : E4) 2 * V q 2 + (q : E4) 3 * V q 3 = 0)

include hV

/-- Seen in `ℝ⁴` the field is `V`. -/
theorem mvfderiv_coe_field (q : S3) :
    mvfderiv (𝓡 3) (Subtype.val : S3 → E4) q (field V q) = V q := by
  rw [field, mvfderiv_coe_quatFrame, quatMul_coeff (sum_sq_of_mem_sphere_fin_four q) (hV q)]

/-- The derivative along the field of the restriction of a function of `ℝ⁴`. -/
theorem mfderiv_comp_field {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E4 → F}
    (q : S3) (hg : DifferentiableAt ℝ g (q : E4)) :
    (show F from mfderiv (𝓡 3) 𝓘(ℝ, F) (g ∘ Subtype.val) q (field V q)) =
      fderiv ℝ g (q : E4) (V q) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  rw [mfderiv_comp q hg.mdifferentiableAt ((contMDiff_coe_sphere q).mdifferentiableAt one_ne_zero),
    mfderiv_eq_fderiv]
  exact congrArg (fderiv ℝ g (q : E4)) (mvfderiv_coe_field hV q)

/-- The field of a smooth map is smooth. -/
theorem contMDiff_field (hs : ContDiff ℝ ∞ V) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun q => (⟨q, field V q⟩ : TangentBundle (𝓡 3) S3)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  intro p
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  set v : E4 := ((-p : S3) : E4)
  set U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3
    (show v ≠ 0 from ne_zero_of_mem_unit_sphere (-p))).repr
  let g : E4 → EuclideanSpace ℝ (Fin 3) := fun x => U (stereoToFun v x)
  have hsrc : ∀ q ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) p).source, ⟪v, (q : E4)⟫_ℝ ≠ 1 := by
    intro q hq h
    have h1 : (chartAt (EuclideanSpace ℝ (Fin 3)) p).source = {-p}ᶜ := stereographic'_source (-p)
    rw [h1] at hq
    rw [inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _)] at h
    exact hq (Subtype.ext h).symm
  have hg : ∀ q ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) p).source,
      ContDiffAt ℝ ∞ g (q : E4) := fun q hq =>
    (U.toContinuousLinearEquiv.contDiff.comp_contDiffOn contDiffOn_stereoToFun).contDiffAt
      ((isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds (hsrc q hq))
  have hc : ContDiffAt ℝ ∞ (fun x : E4 => fderiv ℝ g x (V x)) (p : E4) :=
    ((hg p (mem_chart_source _ p)).fderiv_right (m := ∞) (by simp)).clm_apply hs.contDiffAt
  refine (hc.contMDiffAt.comp p (contMDiff_coe_sphere p)).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (EuclideanSpace ℝ (Fin 3)) p).open_source.mem_nhds
    (mem_chart_source _ p)] with q hq
  have h1 := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 3) hq
  have hb : q ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) p).baseSet := hq
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hb, h1]
  exact mfderiv_comp_field hV q ((hg q hq).differentiableAt (by simp))

omit hV

/-- The derivative of a smooth function along a continuous field is continuous. -/
theorem continuous_mvfderiv_apply {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) {u : ∀ q : M, TangentSpace I q}
    (hu : Continuous fun q => (⟨q, u q⟩ : TangentBundle I M)) :
    Continuous fun q => mvfderiv I f q (u q) := by
  have h := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).continuous.comp
    ((hf.continuous_tangentMap (by simp)).comp hu)
  exact (continuous_snd.comp h).congr fun q => rfl

/-- The coefficients in the quaternion frame of a continuous field are continuous. -/
theorem continuous_quatFrame_symm {u : ∀ q : S3, TangentSpace (𝓡 3) q}
    (hu : Continuous fun q => (⟨q, u q⟩ : TangentBundle (𝓡 3) S3)) :
    Continuous fun q => (quatFrame q).symm (u q) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞ (Subtype.val : S3 → E4) := contMDiff_coe_sphere
  have hA := continuous_mvfderiv_apply (I := 𝓡 3) (M := S3) (F := E4) (f := Subtype.val) h1 hu
  have hB := continuous_coeff.comp' (continuous_subtype_val.prodMk hA)
  have key : (fun q : S3 => coeff q (mvfderiv (𝓡 3) (Subtype.val : S3 → E4) q (u q))) =
      fun q => (quatFrame q).symm (u q) := by
    funext q
    ext i
    rw [quatFrame_symm_apply]
    simp only [coeff, PiLp.toLp_apply]
  exact key ▸ hB

/-- All fields without zeros of the three-sphere have one class. -/
theorem subsingleton_vectorFieldClass : Subsingleton (Manifold.VectorFieldClass (𝓡 3) S3) := by
  refine ⟨fun s t => Quotient.inductionOn₂ s t ?_⟩
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  refine Quotient.sound fun x => ?_
  have hne : ∀ (u : ∀ q : S3, TangentSpace (𝓡 3) q),
      SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u → ∀ q, (quatFrame q).symm (u q) ≠ 0 :=
    fun u hu q h => hu.2.1 q (by simpa using congrArg (quatFrame q) h)
  obtain ⟨F, hF, hne', hends⟩ := SmoothEulerStructure.exists_homotopy_quatFrame
    (continuous_quatFrame_symm hu.1) (continuous_quatFrame_symm hv.1) (hne u hu) (hne v hv) x
  refine ⟨F, hF.mono (prod_mono (subset_univ _) fun y hy => hy.2),
    fun t _ y hy => ⟨hne' t y hy.2, fun hb => ?_⟩, fun y hy => ?_⟩
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact absurd hb (notMem_empty y)
  · simpa using hends y hy.2

end FloerAnalysis.SphereVectorField
