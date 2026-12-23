/-
Oriented lens spaces as oriented surgeries on the great circle.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.LensSpace.CoordSphere
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.Manifold3.UnknotSurgery
import Canon.Manifold3.OrientedLensSpace
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Oriented lens spaces as surgeries on the great circle

The lens space `L(p, q)`, oriented from the sphere, is the surgery with coefficient `p / (-q)` on
the great circle.  The exchange of the two complex coordinates preserves the orientation of the
sphere, so `L(p, q) = L(p, q')` for `q q' ≡ 1`.  For a projection onto `L(p, m)` and `n m ≡ 1` the
point with coordinates `(t, z)` of the complement of the great circle goes to the class of that
with coordinates `(t / p, z e^{i n t / p})`; both sides are tubes of a great circle, so no
derivative is computed.

## Main results

* `FarFloer.LensSpace.isOrientedLensSpace_of_mul_modEq_one`: `L(p, q) = L(p, q')`.
* `FarFloer.LensSpace.exists_isSurgeryMap_of_projection`: the surgery map of a projection.
* `FarFloer.LensSpace.isOrientedDehnSurgery_tube_zero`: the surgery.
-/

open Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensSpace

open Knot.SphereTube Manifold3.UnknotSurgery

attribute [local instance] Manifold3.finrank_real_complexPlane_eq_three_add_one

/-- The exchange of the two complex coordinates of `ℝ⁴ = ℂ²`. -/
def coordSwap : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3)

/-- The exchange of coordinates is `(z, w) ↦ (w, z)`. -/
theorem coordSwap_apply (y : EuclideanSpace ℝ (Fin 4)) :
    coordSwap y = ofCoords (wCoord y) (zCoord y) := by
  ext i
  fin_cases i <;> simp [coordSwap, ofCoords, zCoord, wCoord, Equiv.piCongrLeft'_apply] <;> rfl

/-- A point of `ℝ⁴ = ℂ²` is determined by its complex coordinates. -/
theorem ext_coords {y y' : EuclideanSpace ℝ (Fin 4)} (hz : zCoord y = zCoord y')
    (hw : wCoord y = wCoord y') : y = y' := by
  rw [← ofCoords_zCoord_wCoord y, ← ofCoords_zCoord_wCoord y', hz, hw]

/-- The exchange of the two complex coordinates of the sphere. -/
abbrev sphereSwap : S3 ≃ S3 :=
  Manifold.sphereEquiv coordSwap

/-- The exchange of coordinates preserves the orientation of the sphere. -/
theorem preserves_sphereSwap :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) sphereSwap := by
  refine (Manifold.preserves_sphereEquiv_iff 3 coordSwap).2 ?_
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (coordSwap.toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3).permMatrix ℝ := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [coordSwap_apply, ofCoords, zCoord, wCoord, Equiv.swap_apply_of_ne_of_ne]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, h,
    Matrix.det_permutation, map_mul, Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide)]
  norm_num

/-- The exchange of coordinates is smooth. -/
theorem contMDiff_sphereSwap : ContMDiff (𝓡 3) (𝓡 3) ∞ sphereSwap := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact (Manifold.contMDiff_sphereEquiv coordSwap).of_le le_top

/-- The first coordinate after the exchange. -/
theorem zCoord_sphereSwap (x : S3) :
    zCoord (sphereSwap x : EuclideanSpace ℝ (Fin 4)) = wCoord (x : EuclideanSpace ℝ (Fin 4)) := by
  rw [Manifold.coe_sphereEquiv, coordSwap_apply, zCoord_ofCoords]

/-- The second coordinate after the exchange. -/
theorem wCoord_sphereSwap (x : S3) :
    wCoord (sphereSwap x : EuclideanSpace ℝ (Fin 4)) = zCoord (x : EuclideanSpace ℝ (Fin 4)) := by
  rw [Manifold.coe_sphereEquiv, coordSwap_apply, wCoord_ofCoords]

/-- The exchange is an involution. -/
theorem sphereSwap_sphereSwap (x : S3) : sphereSwap (sphereSwap x) = x :=
  Subtype.ext <| ext_coords
    (by rw [zCoord_sphereSwap, wCoord_sphereSwap]) (by rw [wCoord_sphereSwap, zCoord_sphereSwap])

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {p : ℕ}

/-- **`L(p, q) = L(p, q')` as oriented manifolds, for `q q' ≡ 1`.** -/
theorem isOrientedLensSpace_of_mul_modEq_one {q q' : ℤ} {o : Manifold.Orientation (𝓡 3) M}
    (h : Manifold3.IsOrientedLensSpace p q o) (hq : q * q' ≡ 1 [ZMOD p]) :
    Manifold3.IsOrientedLensSpace p q' o := by
  obtain ⟨hp, π, hπ, ho⟩ := h
  have hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π := by
    refine Manifold3.isLocalDiffeomorph_of_comp_coordSphere (p := p) (q := q) ?_
    rwa [show (Manifold3.coordSphere : _ → S3) = Manifold3.complexCoordinates from
      funext fun x => Subtype.ext rfl]
  refine ⟨hp, π ∘ sphereSwap, ?_, fun x => ?_⟩
  · have e : (π ∘ sphereSwap) ∘ Manifold3.complexCoordinates =
        (π ∘ Manifold3.complexCoordinates) ∘ Manifold3.ComplexSphere.swap := funext fun x =>
      congrArg π <| Subtype.ext <| ext_coords
        (by rw [zCoord_sphereSwap]; rfl) (by rw [wCoord_sphereSwap]; rfl)
    rw [e]
    exact hπ.comp_swap hq
  · exact (ho (sphereSwap x)).comp (preserves_sphereSwap x)
      ((hd.contMDiff _).mdifferentiableAt (by simp))
      ((contMDiff_sphereSwap x).mdifferentiableAt (by simp))

/-- The class of `q` modulo `p` determines `L(p, q)`. -/
theorem isOrientedLensSpace_of_modEq {q q' : ℤ} {o : Manifold.Orientation (𝓡 3) M}
    (h : Manifold3.IsOrientedLensSpace p q o) (hq : q ≡ q' [ZMOD p]) :
    Manifold3.IsOrientedLensSpace p q' o := by
  obtain ⟨hp, π, hπ, ho⟩ := h
  exact ⟨hp, π, hπ.of_modEq hq, ho⟩

/-- The tube `(t, w) ↦ T_k (t / p, w)`. -/
def scaledTube (p : ℕ) (k : ℤ) (x : ℝ × ℂ) : S3 :=
  tubeMap k (Manifold3.angleChange ((p : ℝ)⁻¹) 0 0 1 x)

/-- The coordinates of the scaled tube. -/
theorem scaledTube_eq (p : ℕ) (k : ℤ) (x : ℝ × ℂ) :
    scaledTube p k x = tubeMap k (x.1 / p, x.2) := by
  rw [scaledTube, Manifold3.angleChange_apply]
  congr 2
  · ring
  · apply Complex.ext <;> simp

/-- The scaled tube is smooth. -/
theorem contMDiff_scaledTube (p : ℕ) (k : ℤ) : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (scaledTube p k) :=
  ((tube k).contMDiff_self 0).comp (Manifold3.angleChange ((p : ℝ)⁻¹) 0 0 1).contMDiff

/-- The scaled tube preserves orientation. -/
theorem preserves_scaledTube (hp : 0 < p) (k : ℤ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (Manifold.sphereOrientation 3) (scaledTube p k) := fun x =>
  Manifold.Orientation.PreservesAt.comp (g := tubeMap k)
    (f := Manifold3.angleChange ((p : ℝ)⁻¹) 0 0 1)
    (Knot.SphereTube.preserves_sphereOrientation k 0 _)
    (Manifold3.preservesAt_angleChange (by simp; positivity) x)
    (((tube k).contMDiff_self 0).mdifferentiableAt (by simp))
    (Manifold3.angleChange ((p : ℝ)⁻¹) 0 0 1).differentiableAt.mdifferentiableAt

/-- The scaled tube is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_scaledTube (hp : 0 < p) (k : ℤ) (x : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (scaledTube p k) x := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun _ => (contMDiff_scaledTube p k).contMDiffAt) ?_
  obtain ⟨A, hA, -⟩ := preserves_scaledTube hp k x
  exact (funext hA : _ = ⇑(mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (scaledTube p k) x)) ▸ A.bijective

variable {m n : ℤ} {π : S3 → M}

/-- Two points of the sphere with one image under a projection. -/
theorem projection_eq_iff
    (hπ : Manifold3.IsLensSpaceProjection (𝓡 3) p m (π ∘ Manifold3.complexCoordinates)) (x y : S3) :
    π x = π y ↔ ∃ k : ℤ,
      zCoord (y : EuclideanSpace ℝ (Fin 4)) = (Circle.exp (2 * Real.pi / p) ^ k : Circle) *
          zCoord (x : EuclideanSpace ℝ (Fin 4)) ∧
        wCoord (y : EuclideanSpace ℝ (Fin 4)) = (Circle.exp (2 * Real.pi / p) ^ (m * k) : Circle) *
          wCoord (x : EuclideanSpace ℝ (Fin 4)) := by
  have hc : ∀ z : S3, Manifold3.complexCoordinates (Manifold3.coordSphere.symm z) = z := fun z =>
    (Subtype.ext rfl).trans (Manifold3.coordSphere.apply_symm_apply z)
  have h := hπ.eq_iff_exists_zpow (Manifold3.coordSphere.symm x) (Manifold3.coordSphere.symm y)
  simp only [comp_apply, hc] at h
  rw [h]
  have e : ∀ z : S3, (Manifold3.coordSphere.symm z : EuclideanSpace ℂ (Fin 2)) 0 =
      zCoord (z : EuclideanSpace ℝ (Fin 4)) ∧
      (Manifold3.coordSphere.symm z : EuclideanSpace ℂ (Fin 2)) 1 =
      wCoord (z : EuclideanSpace ℝ (Fin 4)) := fun z => ⟨rfl, rfl⟩
  simp only [(e x).1, (e x).2, (e y).1, (e y).2]

/-- The map `(t, z) ↦ π (z e^{i n t / p}, e^{i t / p})` up to the norm. -/
def sideMap (π : S3 → M) (p : ℕ) (n : ℤ) (x : ℝ × ℂ) : M :=
  π (sphereSwap (scaledTube p n x))

/-- The coordinates of the point of the side map on the sphere. -/
theorem coords_scaledTube (p : ℕ) (k : ℤ) (x : ℝ × ℂ) :
    zCoord (scaledTube p k x : EuclideanSpace ℝ (Fin 4)) =
        ((rho x)⁻¹ : ℝ) * Complex.exp (((x.1 / p : ℝ) : ℂ) * Complex.I) ∧
      wCoord (scaledTube p k x : EuclideanSpace ℝ (Fin 4)) =
        ((rho x)⁻¹ : ℝ) * (Complex.exp ((k : ℂ) * (x.1 / p : ℝ) * Complex.I) * x.2) := by
  rw [scaledTube_eq, coe_tubeMap]
  exact ⟨zCoord_tubeFun k _, wCoord_tubeFun k _⟩

/-- A power of the generator is an exponential. -/
theorem zpow_generator (p : ℕ) (k : ℤ) :
    ((Circle.exp (2 * Real.pi / p) ^ k : Circle) : ℂ) =
      Complex.exp (((k * (2 * Real.pi / p) : ℝ) : ℂ) * Complex.I) := by
  rw [← Circle.coe_exp, ← Circle.exp_zsmul, zsmul_eq_mul]

/-- The parametrisation `(t, z) ↦ (z, e^{it}) / √(1 + |z|²)` of the complement of the great
circle is the exchanged standard tube. -/
theorem coe_complMap (x : ℝ × ℂ) : ((complMap x : _) : S3) = sphereSwap (tubeMap 0 x) :=
  Subtype.ext (coordSwap_apply (tubeFun 0 x)).symm

/-- The side map factors through the parametrisation of the complement. -/
theorem sideMap_eq_iff (hp : 0 < p) (hmn : m * n ≡ 1 [ZMOD p])
    (hπ : Manifold3.IsLensSpaceProjection (𝓡 3) p m (π ∘ Manifold3.complexCoordinates))
    (x y : ℝ × ℂ) : sideMap π p n x = sideMap π p n y ↔ complMap x = complMap y := by
  obtain ⟨j, hj⟩ := Int.modEq_iff_dvd.1 hmn
  have hj' : ((m : ℝ) * n) = 1 - p * j := by exact_mod_cast (by linarith : m * n = 1 - (p : ℤ) * j)
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [sideMap, sideMap, projection_eq_iff hπ, zCoord_sphereSwap, zCoord_sphereSwap,
    wCoord_sphereSwap, wCoord_sphereSwap, (coords_scaledTube p n x).1, (coords_scaledTube p n x).2,
    (coords_scaledTube p n y).1, (coords_scaledTube p n y).2]
  constructor
  · rintro ⟨k, hw, hz⟩
    rw [zpow_generator] at hw hz
    have hρ : rho y = rho x := by
      have h := congrArg norm hz
      simp only [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, one_mul, mul_one,
        Real.norm_eq_abs, abs_inv, inv_inj, abs_of_pos (rho_pos _)] at h
      exact h
    have hne : (((rho x)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero (rho_pos x).ne'
    rw [hρ, mul_left_comm, ← Complex.exp_add, ← add_mul] at hz
    obtain ⟨N, hN⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hne hz)
    have hN' : y.1 = x.1 + ((m * k + N * p : ℤ) : ℝ) * (2 * Real.pi) := by
      have h := congrArg Complex.im hN
      simp at h
      push_cast
      field_simp at h
      linarith
    have hz' : x.2 = y.2 := by
      rw [hρ, mul_left_comm _ (((rho x)⁻¹ : ℝ) : ℂ), ← mul_assoc _ (Complex.exp _) x.2,
        ← Complex.exp_add] at hw
      have h := mul_left_cancel₀ hne hw
      refine (mul_left_cancel₀ (Complex.exp_ne_zero _) (h.trans ?_)).symm
      congr 1
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨j * k - n * N, ?_⟩
      rw [hN']
      have hj'' : (m : ℂ) * n = 1 - p * j := by exact_mod_cast hj'
      have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      push_cast
      field_simp
      linear_combination (-(2 * (k : ℂ) * Real.pi)) * hj''
    refine Subtype.ext ((coe_complMap x).trans ((congrArg sphereSwap ?_).trans
      (coe_complMap y).symm))
    exact ((tube 0).apply_eq_iff (i := 0) (j := 0)).2
      ⟨rfl, hz', -(m * k + N * p), by push_cast [hN']; ring⟩
  · intro h
    have h' := congrArg (fun v : Knot.SphereTube.greatCircle.complement => sphereSwap (v : S3)) h
    simp only [coe_complMap, sphereSwap_sphereSwap] at h'
    obtain ⟨hz, N, hN⟩ := tubeMap_injective 0 h'
    have hρ : rho x = rho y := by rw [rho, rho, hz]
    refine ⟨-n * N, ?_, ?_⟩
    · rw [zpow_generator, hρ, hz, mul_left_comm _ (((rho y)⁻¹ : ℝ) : ℂ),
        ← mul_assoc (Complex.exp _) (Complex.exp _) y.2, ← Complex.exp_add]
      congr 3
      rw [show y.1 = x.1 - N * (2 * Real.pi) by linarith]
      push_cast
      ring
    · rw [zpow_generator, hρ, mul_left_comm, ← Complex.exp_add]
      congr 1
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-j * N, ?_⟩
      rw [show y.1 = x.1 - N * (2 * Real.pi) by linarith]
      have hj'' : (m : ℂ) * n = 1 - p * j := by exact_mod_cast hj'
      have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      push_cast
      field_simp
      linear_combination (2 * (N : ℂ) * Real.pi) * hj''

/-- The map of the complement of the great circle into the lens space. -/
def sideEmbedding (π : S3 → M) (p : ℕ) (n : ℤ) (y : greatCircle.complement) : M :=
  sideMap π p n (Function.surjInv surjective_complMap y)

/-- **A projection onto `L(p, m)` gives the surgery with coefficient `p / (-n)`, `m n ≡ 1`**, by a
map that is the side map in the parametrisation of the complement. -/
theorem exists_isSurgeryMap_of_projection {o : Manifold.Orientation (𝓡 3) M} (hp : 0 < p)
    (hπ : Manifold3.IsLensSpaceProjection (𝓡 3) p m (π ∘ Manifold3.complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves o π) (hmn : m * n ≡ 1 [ZMOD p]) :
    ∃ g : S3 → M, Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0)
      (fun _ => (p : ℤ)) (fun _ => -n) o g ∧ ∀ x, g (complMap x) = sideMap π p n x := by
  classical
  have hπd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π := by
    refine Manifold3.isLocalDiffeomorph_of_comp_coordSphere (p := p) (q := m) ?_
    rwa [show (Manifold3.coordSphere : _ → S3) = Manifold3.complexCoordinates from
      funext fun x => Subtype.ext rfl]
  set F := sideMap π p n with hF
  set e := sideEmbedding π p n with he
  have hes : ∀ x, e (complMap x) = F x := fun x =>
    (sideMap_eq_iff hp hmn hπ _ _).2 (Function.surjInv_eq surjective_complMap _)
  -- the parametrisation of the complement
  set c : ℝ × ℂ → S3 := fun x => ((complMap x : greatCircle.complement) : S3) with hc
  have hc' : c = sphereSwap ∘ tubeMap 0 := funext coe_complMap
  have hcs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ c := by
    rw [hc']
    exact contMDiff_sphereSwap.comp ((tube 0).contMDiff_self 0)
  have hcompl : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ complMap :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 hcs
  have hco : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves (Manifold.sphereOrientation 3) c := fun x => by
    rw [hc']
    exact (preserves_sphereSwap _).comp (Knot.SphereTube.preserves_sphereOrientation 0 0 x)
      ((contMDiff_sphereSwap _).mdifferentiableAt (by simp))
      (((tube 0).contMDiff_self 0).mdifferentiableAt (by simp))
  have hcd : ∀ x, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ c x := fun x => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun _ => hcs.contMDiffAt) ?_
    obtain ⟨A, hA, -⟩ := hco x
    exact (funext hA : _ = ⇑(mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) c x)) ▸ A.bijective
  have hswap : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves (Manifold.sphereOrientation 3)
      (sphereSwap ∘ scaledTube p n) := fun x =>
    (preserves_sphereSwap _).comp (preserves_scaledTube hp n x)
      ((contMDiff_sphereSwap _).mdifferentiableAt (by simp))
      ((contMDiff_scaledTube p n).mdifferentiableAt (by simp))
  have hFs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ F :=
    hπd.contMDiff.comp (contMDiff_sphereSwap.comp (contMDiff_scaledTube p n))
  have hFo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves o F := fun x =>
    Manifold.Orientation.PreservesAt.comp (g := π) (f := sphereSwap ∘ scaledTube p n)
      (ho _) (hswap x) ((hπd.contMDiff _).mdifferentiableAt (by simp))
      ((contMDiff_sphereSwap.comp (contMDiff_scaledTube p n)).mdifferentiableAt (by simp))
  have hFopen : IsOpenMap F := by
    refine hπd.isLocalHomeomorph.isOpenMap.comp
      (IsOpenMap.comp ?_ (fun U hU => ?_) : IsOpenMap (sphereSwap ∘ scaledTube p n))
    · exact fun U hU => by
        rw [Equiv.image_eq_preimage_symm, Manifold.sphereEquiv_symm]
        have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
          ⟨finrank_euclideanSpace_fin⟩
        exact hU.preimage (Manifold.contMDiff_sphereEquiv (n := 3) coordSwap.symm).continuous
    · exact (IsLocalDiffeomorph.isLocalHomeomorph
        (isLocalDiffeomorphAt_scaledTube hp n)).isOpenMap U hU
  have hes' : ContMDiff (𝓡 3) (𝓡 3) ∞ e := by
    intro y
    obtain ⟨x, rfl⟩ := surjective_complMap y
    have hg : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞
        ((hcd x).localInverse ∘ (Subtype.val : greatCircle.complement → S3)) (complMap x) :=
      (hcd x).localInverse_contMDiffAt.comp (complMap x) contMDiff_subtype_val.contMDiffAt
    refine (hFs.contMDiffAt.comp _ hg).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_subtype_val.continuousAt).eventually
      (hcd x).localInverse_eventuallyEq_right] with z hz
    have hz' : complMap ((hcd x).localInverse (z : S3)) = z := Subtype.ext hz
    simp only [comp_apply]
    rw [← hes, hz']
  have heo : ((Manifold.sphereOrientation 3).restrictOpens greatCircle.complement).Preserves o e :=
    fun y => by
    obtain ⟨x, rfl⟩ := surjective_complMap y
    have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt
        ((Manifold.sphereOrientation 3).restrictOpens greatCircle.complement) complMap x := by
      obtain ⟨A, hA, hAo⟩ := hco x
      refine ⟨A, fun v => (hA v).trans ?_, hAo⟩
      have hcd : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Subtype.val ∘ complMap) x =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) complMap x := by
        rw [mfderiv_comp x ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
          (hcompl.mdifferentiableAt (by simp)), Manifold.mfderiv_opens_subtype_val]
        exact ContinuousLinearMap.id_comp _
      exact congrArg (fun L => L v) hcd
    have h2 := hFo x
    rw [show F = e ∘ complMap from funext fun z => (hes z).symm] at h2
    exact h1.of_comp_right h2 (hes'.mdifferentiableAt (by simp))
      (hcompl.mdifferentiableAt (by simp))
  have hinj : Injective e := fun y y' h => by
    obtain ⟨x, rfl⟩ := surjective_complMap y
    obtain ⟨x', rfl⟩ := surjective_complMap y'
    rw [hes, hes] at h
    exact (sideMap_eq_iff hp hmn hπ x x').1 h
  have hopen : IsOpenMap e := fun U hU => by
    have : e '' U = F '' (complMap ⁻¹' U) := by
      conv_lhs => rw [← Set.image_preimage_eq U surjective_complMap, Set.image_image]
      exact Set.image_congr fun x _ => hes x
    rw [this]
    exact hFopen _ (hU.preimage continuous_complMap)
  obtain ⟨j, hj⟩ := Int.modEq_iff_dvd.1 hmn
  have hM := hπ.t2Space hp
  set g : S3 → M := fun v => if hv : v ∈ greatCircle.complement then e ⟨v, hv⟩ else π v
  have hge : (fun y : greatCircle.complement => g y) = e := funext fun y => dif_pos y.2
  have he' : Topology.IsOpenEmbedding e :=
    .of_continuous_injective_isOpenMap hes'.continuous hinj hopen
  have hho : ∀ _i : Fin 1, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves o (π ∘ scaledTube p m) := fun _ x =>
    (ho (scaledTube p m x)).comp (preserves_scaledTube hp m x)
      ((hπd.contMDiff _).mdifferentiableAt (by simp))
      ((contMDiff_scaledTube p m).mdifferentiableAt (by simp))
  have hhs : ∀ _i : Fin 1, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (π ∘ scaledTube p m) := fun _ =>
    hπd.contMDiff.comp (contMDiff_scaledTube p m)
  have hdet : ∀ _i : Fin 1, j * (p : ℤ) - -n * m = 1 := fun _ => by linarith
  suffices hsurg : (Set.range e ∪ ⋃ _i : Fin 1, Set.range (π ∘ scaledTube p m)) = Set.univ ∧
      ∀ (i : Fin 1) (y : greatCircle.complement) (t u θ : ℝ),
        (y : S3) = (tube 0) i (((-n : ℤ) : ℝ) * θ + (j : ℝ) * t,
          Complex.exp ((u : ℂ) + ((((p : ℤ) : ℝ) * θ + (m : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
        e y = (π ∘ scaledTube p m) (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) by
    refine ⟨g, ⟨hM, fun i => Knot.SphereTube.preserves_sphereOrientation 0 i,
      fun _ => π ∘ scaledTube p m, fun _ => m, fun _ => j, ?_⟩,
      fun x => (dif_pos (complMap x).2).trans (hes x)⟩
    rw [hge]
    exact ⟨he', hes', ⟨_, Manifold.Orientation.restrictOpens_preserves _ _, heo⟩, hhs, hho,
      hsurg.1, hdet,
      fun i y t u θ hy => (congrFun hge y).trans (hsurg.2 i y t u θ hy), fun i j' t t' w w' hx =>
        Manifold3.SurgeryData.eq_of_apply_eq he'.isEmbedding hhs
          (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x))
          hdet hsurg.2 hx,
      fun i t => Manifold3.SurgeryData.core_notMem_range he'.isInducing
        (fun i => (hhs i).continuous) hsurg.2 i t⟩
  refine ⟨?_, fun i y t u θ hy => ?_⟩
  · refine Set.eq_univ_iff_forall.2 fun z => ?_
    obtain ⟨x, rfl⟩ := hπ.2.1 z
    simp only [comp_apply]
    generalize Manifold3.complexCoordinates x = v
    by_cases hv : v ∈ greatCircle.complement
    · left
      obtain ⟨⟨a, z⟩, hx⟩ := surjective_complMap ⟨v, hv⟩
      have hv' : v = sphereSwap (tubeMap 0 (a, z)) := by
        rw [← coe_complMap, hx]
      refine ⟨complMap (p * a, z * Complex.exp (-((n : ℂ) * a * Complex.I))), ?_⟩
      rw [hes, hF, sideMap, scaledTube_eq, hv']
      congr 2
      apply Subtype.ext
      have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      simp only [coe_tubeMap, mul_div_cancel_left₀ _ hp', tubeFun, rho, twist, Int.cast_zero,
        zero_mul, Complex.exp_zero, one_mul, norm_mul]
      rw [mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one,
        show -((n : ℂ) * a * Complex.I) = ((-(n * a) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    · right
      rw [Knot.Link.mem_complement] at hv
      push Not at hv
      obtain ⟨i, a, rfl⟩ := hv
      have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      refine Set.mem_iUnion.2 ⟨0, (p * a, 0), ?_⟩
      rw [comp_apply, scaledTube_eq, mul_div_cancel_left₀ _ hp', tubeMap_zero]
      rfl
  · -- the gluing rule, an equality on the sphere
    obtain rfl := Subsingleton.elim i 0
    simp only [comp_apply]
    set τ : ℝ := ((-n : ℤ) : ℝ) * θ + (j : ℝ) * t with hτ
    set φ : ℝ := ((p : ℤ) : ℝ) * θ + (m : ℝ) * t with hφ
    set z : ℂ := Complex.exp (((-u : ℝ) : ℂ) + (τ : ℂ) * Complex.I) with hz
    have hw : ‖Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I)‖ = Real.exp u := by
      simp [Complex.norm_exp]
    have hρ : ∀ s s', (rho (s, z))⁻¹ * Real.exp (-u) =
        (rho (s', Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I)))⁻¹ := fun s s' => by
      have hn : ‖z‖ = Real.exp (-u) := by simp [hz, Complex.norm_exp]
      simp only [rho, hn, hw]
      rw [← Real.sqrt_sq (Real.exp_pos u).le, Real.exp_neg, Real.sqrt_sq (Real.exp_pos u).le,
        show 1 + ((Real.exp u)⁻¹) ^ 2 = (1 + Real.exp u ^ 2) / Real.exp u ^ 2 by
          field_simp; ring,
        Real.sqrt_div' _ (by positivity), Real.sqrt_sq (Real.exp_pos u).le]
      field_simp
    have hy' : y = complMap (φ, z) := by
      apply Subtype.ext
      rw [hy, coe_complMap]
      apply Subtype.ext
      apply ext_coords
      · rw [zCoord_sphereSwap, coe_tubeMap, wCoord_tubeFun, twist_zero]
        rw [show ((tube 0) 0 (τ, Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I)) : S3).1 =
          tubeFun 0 (τ, Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I)) from rfl, zCoord_tubeFun,
          ← hρ φ τ, hz, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_exp]
        ring
      · rw [wCoord_sphereSwap, coe_tubeMap, zCoord_tubeFun]
        rw [show ((tube 0) 0 (τ, Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I)) : S3).1 =
          tubeFun 0 (τ, Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I)) from rfl, wCoord_tubeFun,
          twist_zero, ← hρ φ τ, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_exp,
          mul_assoc, ← mul_assoc (Complex.exp _), ← Complex.exp_add]
        simp
    rw [hy', hes, hF, sideMap]
    congr 1
    apply Subtype.ext
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    have hj' : ((j : ℝ) * p) = 1 - m * n := by
      exact_mod_cast (by linarith : j * (p : ℤ) = 1 - m * n)
    have hρ' : rho (φ, z) = rho ((φ / p : ℝ), z) := rfl
    apply ext_coords
    · rw [zCoord_sphereSwap, (coords_scaledTube p n _).2, (coords_scaledTube p m _).1]
      rw [show rho (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
        rho (t, Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I)) by simp [rho, Complex.norm_exp],
        ← hρ φ t, hz, Complex.ofReal_mul, Complex.ofReal_exp,
        mul_assoc _ (Complex.exp ((-u : ℝ) : ℂ)),
        ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      have hj'' : ((j : ℂ) * p) = 1 - m * n := by exact_mod_cast hj'
      have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      simp only [hτ, hφ]
      push_cast
      field_simp
      linear_combination (t : ℂ) * Complex.I * hj''
    · rw [wCoord_sphereSwap, (coords_scaledTube p n _).1, (coords_scaledTube p m _).2]
      rw [show rho (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
        rho (t, Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I)) by simp [rho, Complex.norm_exp],
        ← hρ φ t, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 2
      have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      simp only [hφ]
      push_cast
      field_simp
      ring

/-- **The oriented lens space `L(p, q)` is the surgery with coefficient `p / (-q)` on the great
circle.** -/
theorem isOrientedDehnSurgery_tube_zero {q : ℤ} {o : Manifold.Orientation (𝓡 3) M}
    (h : Manifold3.IsOrientedLensSpace p q o) :
    Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (tube 0)
      ![(p : ℤ)] ![-q] o := by
  obtain ⟨a, b, hab⟩ := h.2.choose_spec.1.isCoprime h.1
  have hq : q * b ≡ 1 [ZMOD p] := Int.modEq_iff_dvd.2 ⟨a, by linarith⟩
  obtain ⟨hp, π, hπ, ho⟩ := isOrientedLensSpace_of_mul_modEq_one h hq
  have e : ∀ x : ℤ, (![x] : Fin 1 → ℤ) = fun _ => x := fun x => funext fun i => by fin_cases i; rfl
  rw [e, e]
  obtain ⟨_, hg, -⟩ := exists_isSurgeryMap_of_projection hp hπ ho
    (show b * q ≡ 1 [ZMOD p] by rwa [mul_comm])
  exact hg.isOrientedDehnSurgery

end FarFloer.LensSpace

end
