import Canon.Homfly.FramedAnnulus.SkeinCount.AlmostComplexOrientation
import Canon.Lemmas.Manifold.AlmostComplexShear
import Canon.Manifold.ComplexOrientation

/-!
# Tests for the orientation of an almost complex manifold

The dimension is even, and every basis `v₀, Jv₀, v₁, Jv₁, …` is positive.  Multiplication by `i` on
a complex manifold gives the complex orientation.  On the plane `1, i` is positive for `i` and negative for `-i`.
-/

noncomputable section

open Module SkeinCount.AlmostComplex
open scoped Manifold ContDiff

namespace SkeinCount.AlmostComplexOrientationSanity

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- A basis in which every second vector is `J` of the one before is positive. -/
theorem orientation_eq_of_basis (hJ : IsAlmostComplexStructure J) {x : X}
    {b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) x)}
    (hb : ∀ k l : Fin (finrank ℝ E), Even (k : ℕ) → (l : ℕ) = k + 1 → b l = J x (b k)) :
    b.orientation = (almostComplexOrientation hJ).toFun x :=
  frame_orientation_eq hJ hb (exists_frame hJ x).choose_spec

omit [FiniteDimensional ℝ E] in
/-- The dimension is even. -/
theorem even_finrank (hJ : IsAlmostComplexStructure J) (x : X) : Even (finrank ℝ E) := by
  let A : E →ₗ[ℝ] E := (J x).toLinearMap
  have h : A ∘ₗ A = (-1 : ℝ) • LinearMap.id := LinearMap.ext fun v =>
    (DFunLike.congr_fun (hJ.comp_self x) v).trans (neg_one_smul ℝ v).symm
  have h' := congrArg LinearMap.det h
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one] at h'
  by_contra hn
  rw [(Nat.not_even_iff_odd.1 hn).neg_one_pow] at h'
  exact absurd h' (by nlinarith [mul_self_nonneg (LinearMap.det A)])

end General

/-- On a complex manifold the structure `i` gives the complex orientation. -/
theorem isComplexOrientation {m : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℂ (Fin m)) X] [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) ω X]
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) x}
    (hJ : IsAlmostComplexStructure J)
    (hi : ∀ x (v : EuclideanSpace ℂ (Fin m)), J x v = Complex.I • v) :
    Manifold.IsComplexOrientation m (almostComplexOrientation hJ) := by
  intro x
  refine (orientation_eq_of_basis hJ (b := Manifold.complexRealBasis m) fun k l hk hl => ?_).symm
  exact (smulTower_succ (EuclideanSpace.basisFun (Fin m) ℂ).toBasis _ hk hl).trans (hi x _).symm

/-- The basis `1, i` of the plane. -/
def planeBasis : Basis (Fin (finrank ℝ ℂ)) ℝ ℂ :=
  Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)

/-- In dimension two there is one pair of successive vectors. -/
theorem apply_succ_plane {b : Basis (Fin (finrank ℝ ℂ)) ℝ ℂ} {c : ℂ}
    (h : b (finCongr Complex.finrank_real_complex.symm 1) =
      c * b (finCongr Complex.finrank_real_complex.symm 0))
    {k l : Fin (finrank ℝ ℂ)} (hl : (l : ℕ) = k + 1) : b l = c * b k := by
  have hl2 := l.2
  simp only [Complex.finrank_real_complex] at hl2
  obtain rfl : k = finCongr Complex.finrank_real_complex.symm 0 := Fin.ext (by simp; omega)
  obtain rfl : l = finCongr Complex.finrank_real_complex.symm 1 := Fin.ext (by simp [hl])
  exact h

/-- Multiplication by `c` on the tangent spaces of the plane. -/
def mul (c : ℂ) : ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x :=
  fun _ => (c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ

/-- The square roots of `-1` are almost complex structures of the plane. -/
theorem isAlmostComplexStructure_mul {c : ℂ} (hc : c * c = -1) :
    IsAlmostComplexStructure (mul c) where
  comp_self _ := ContinuousLinearMap.ext fun v =>
    (mul_assoc c c (show ℂ from v)).symm.trans (by rw [hc, neg_one_mul]; rfl)
  contMDiff x₀ := (contMDiffAt_endSection_model_iff _ x₀).2 contDiffAt_const

/-- On the plane `1, i` is positive for `i`. -/
theorem orientation_plane (x : ℂ) :
    (almostComplexOrientation (isAlmostComplexStructure_mul Complex.I_mul_I)).toFun x =
      planeBasis.orientation :=
  (orientation_eq_of_basis _ (b := planeBasis) fun _ _ _ hl =>
    apply_succ_plane (by simp [planeBasis]) hl).symm

/-- On the plane `1, i` is negative for `-i`. -/
theorem orientation_plane_neg (x : ℂ) :
    (almostComplexOrientation (isAlmostComplexStructure_mul (c := -Complex.I) (by simp))).toFun x =
      -planeBasis.orientation := by
  rw [← Basis.orientation_neg_single _ (finCongr Complex.finrank_real_complex.symm 1)]
  exact (orientation_eq_of_basis _ fun _ _ _ hl =>
    apply_succ_plane (by simp [planeBasis, Basis.unitsSMul_apply]) hl).symm

end SkeinCount.AlmostComplexOrientationSanity

end
