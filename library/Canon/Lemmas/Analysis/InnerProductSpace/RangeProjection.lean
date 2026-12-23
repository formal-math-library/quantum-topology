import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Projections onto the ranges of injective maps

For an injective map `A : W → V` of finite-dimensional real inner product spaces the operator
`(A† A)⁻¹ A†` is a left inverse and `A (A† A)⁻¹ A†` is the orthogonal projection onto the range.
Both are smooth, in particular continuous, in `A`, and commute with isometric embeddings of `V`.

## Main definitions and results

* `RangeProjection.leftInv A`: the left inverse.
* `RangeProjection.rightInv L`: the right inverse `(leftInv L†)†` of a surjective map.
* `RangeProjection.proj A`: the orthogonal projection onto the range of `A`.
* `RangeProjection.proj_eq_of_range_eq`: it depends on the range alone.
* `RangeProjection.proj_comp`: it commutes with isometric embeddings.
-/

open ContinuousLinearMap

open scoped ContDiff InnerProductSpace

namespace RangeProjection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The left inverse `(A† A)⁻¹ A†` of an injective map `A`. -/
noncomputable def leftInv (A : W →L[ℝ] V) : V →L[ℝ] W :=
  (Ring.inverse ((adjoint A).comp A)).comp (adjoint A)

/-- The right inverse `(leftInv L†)†` of a surjective map `L`. -/
noncomputable def rightInv (L : V →L[ℝ] W) : W →L[ℝ] V :=
  adjoint (leftInv (adjoint L))

/-- The operator `A (A† A)⁻¹ A†`. -/
noncomputable def proj (A : W →L[ℝ] V) : V →L[ℝ] V :=
  A.comp (leftInv A)

variable {A : W →L[ℝ] V}

/-- The Gram operator of an injective map is injective. -/
theorem injective_gram (hA : Function.Injective A) :
    Function.Injective ((adjoint A).comp A) :=
  (injective_iff_map_eq_zero _).2 fun v (h : adjoint A (A v) = 0) =>
    (injective_iff_map_eq_zero A).1 hA v (inner_self_eq_zero (𝕜 := ℝ).1 (by
      rw [← adjoint_inner_left, h, inner_zero_left]))

/-- The Gram operator of an injective map is invertible. -/
theorem isUnit_gram (hA : Function.Injective A) : IsUnit ((adjoint A).comp A) :=
  ContinuousLinearMap.isUnit_iff_bijective.2 ⟨injective_gram hA,
    LinearMap.surjective_of_injective (f := ((adjoint A).comp A).toLinearMap) (injective_gram hA)⟩

/-- The left inverse is one. -/
theorem leftInv_comp (hA : Function.Injective A) : (leftInv A).comp A = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_gram hA)

/-- The left inverse is one, on vectors. -/
theorem leftInv_apply (hA : Function.Injective A) (v : W) : leftInv A (A v) = v :=
  DFunLike.congr_fun (leftInv_comp hA) v

/-- The projection fixes the range. -/
theorem proj_apply (hA : Function.Injective A) (v : W) : proj A (A v) = A v :=
  congrArg A (leftInv_apply hA v)

/-- The range of the projection is the range of the map. -/
theorem range_proj (hA : Function.Injective A) : (proj A).range = A.range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨A v, proj_apply hA v⟩

/-- The projection is the orthogonal projection onto the range. -/
theorem proj_eq_starProjection (hA : Function.Injective A) : proj A = A.range.starProjection := by
  ext v
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (LinearMap.mem_range.2 ⟨leftInv A v, rfl⟩) ?_).symm
  rintro _ ⟨w, rfl⟩
  have h : adjoint A (proj A v) = adjoint A v :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (isUnit_gram hA)) (adjoint A v)
  change ⟪v - proj A v, A w⟫_ℝ = 0
  rw [← adjoint_inner_left, map_sub, h, sub_self, inner_zero_left]

/-- The projection depends on the range alone. -/
theorem proj_eq_of_range_eq {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
    [FiniteDimensional ℝ W'] {B : W' →L[ℝ] V} (hA : Function.Injective A)
    (hB : Function.Injective B) (h : A.range = B.range) : proj A = proj B := by
  rw [proj_eq_starProjection hA, proj_eq_starProjection hB]
  simp only [h]

/-- The projection is one. -/
theorem isStarProjection_proj (hA : Function.Injective A) : IsStarProjection (proj A) :=
  proj_eq_starProjection hA ▸ isStarProjection_starProjection

/-- The rank of the projection. -/
theorem finrank_range_proj (hA : Function.Injective A) :
    Module.finrank ℝ (proj A).range = Module.finrank ℝ W := by
  rw [range_proj hA]
  exact LinearMap.finrank_range_of_inj hA

/-- A star projection whose range has the dimension of `W` and contains that of `A` is the
projection of `A`. -/
theorem proj_eq {P : V →L[ℝ] V} (hA : Function.Injective A) (hP : IsStarProjection P)
    (hd : Module.finrank ℝ P.range = Module.finrank ℝ W) (h : P.comp A = A) : proj A = P := by
  have hr : A.range = P.range := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ((LinearMap.finrank_range_of_inj hA).trans hd.symm)
    rintro _ ⟨v, rfl⟩
    exact ⟨A v, DFunLike.congr_fun h v⟩
  obtain ⟨K, hK, hPK⟩ := isStarProjection_iff_eq_starProjection.1 hP
  rw [proj_eq_starProjection hA]
  have hKA : K = A.range := by rw [hr, hPK, Submodule.range_starProjection]
  subst hKA
  exact hPK.symm

/-- A right inverse. -/
theorem comp_rightInv {L : V →L[ℝ] W} (hL : Function.Injective (adjoint L)) :
    L.comp (rightInv L) = 1 := by
  have h := congrArg adjoint (leftInv_comp hL)
  rwa [adjoint_comp, adjoint_adjoint, ← star_eq_adjoint (1 : W →L[ℝ] W), star_one] at h

/-- The left inverse is smooth at the injective maps. -/
theorem contDiffAt_leftInv (hA : Function.Injective A) :
    ContDiffAt ℝ ∞ (leftInv (V := V) (W := W)) A := by
  have hadj : ContDiff ℝ ∞ fun B : W →L[ℝ] V => adjoint B :=
    ((adjoint (𝕜 := ℝ) (E := W) (F := V)).toLinearIsometry.toContinuousLinearMap).contDiff
  obtain ⟨u, hu⟩ := isUnit_gram hA
  have hg : ContDiffAt ℝ ∞ (fun B : W →L[ℝ] V => (adjoint B).comp B) A :=
    (hadj.clm_comp contDiff_id).contDiffAt
  have hi : ContDiffAt ℝ ∞ (Ring.inverse (M₀ := W →L[ℝ] W)) ((adjoint A).comp A) :=
    hu ▸ contDiffAt_ringInverse ℝ u
  exact (ContDiffAt.comp (f := fun B : W →L[ℝ] V => (adjoint B).comp B) A hi hg).clm_comp
    hadj.contDiffAt

/-- The left inverse is continuous in a parameter. -/
theorem continuous_leftInv {X : Type*} [TopologicalSpace X] {B : X → W →L[ℝ] V}
    (hB : Continuous B) (hinj : ∀ x, Function.Injective (B x)) :
    Continuous fun x => leftInv (B x) :=
  continuous_iff_continuousAt.2 fun x =>
    (contDiffAt_leftInv (hinj x)).continuousAt.comp hB.continuousAt

/-- The projection is continuous in a parameter. -/
theorem continuous_proj {X : Type*} [TopologicalSpace X] {B : X → W →L[ℝ] V}
    (hB : Continuous B) (hinj : ∀ x, Function.Injective (B x)) :
    Continuous fun x => proj (B x) :=
  hB.clm_comp (continuous_leftInv hB hinj)

section Isometry

variable {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  (φ : V →ₗᵢ[ℝ] V') (A)

/-- The left inverse commutes with isometric embeddings. -/
theorem leftInv_comp_isometry :
    leftInv (φ.toContinuousLinearMap.comp A) =
      (leftInv A).comp (adjoint φ.toContinuousLinearMap) := by
  unfold leftInv
  rw [adjoint_comp, ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc (adjoint φ.toContinuousLinearMap),
    φ.adjoint_comp_self]
  rfl

/-- The projection commutes with isometric embeddings. -/
theorem proj_comp :
    proj (φ.toContinuousLinearMap.comp A) =
      φ.toContinuousLinearMap.comp ((proj A).comp (adjoint φ.toContinuousLinearMap)) := by
  rw [proj, leftInv_comp_isometry]
  rfl

end Isometry

end RangeProjection
