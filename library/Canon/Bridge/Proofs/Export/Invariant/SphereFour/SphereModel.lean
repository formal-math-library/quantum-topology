/-
The round sphere with its four marked points, and a half turn exchanging them in pairs.
-/
import Canon.Bridge.Proofs.Export.Invariant.SphereFour.PlaneReading
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.Assembly

/-!
# A half turn of the sphere read in the stereographic plane

The inverse of the stereographic projection is a chart of the sphere about the north pole. The
half turn about the second axis is read in it as `z ↦ -1 / z`, which exchanges `0` with infinity
and `1` with `-1`.

## Main results

* `Export.SphereFour.exists_model_chart`: the chart and the half turn on a surface diffeomorphic
  to the sphere.
-/

noncomputable section

open Set Function Metric Complex Canon Canon.FourPuncturedSphere
open scoped Manifold ContDiff

namespace Export.SphereFour

/-- The unit sphere of space. -/
abbrev RoundSphere : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The stereographic coordinates of a point of space. -/
def projection (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((x 0 : ℂ) + (x 1 : ℂ) * I) / ((1 - x 2 : ℝ) : ℂ)

/-- The point of space of a point of the plane under the inverse projection. -/
def liftPoint (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * z.re / (1 + normSq z), 2 * z.im / (1 + normSq z), (normSq z - 1) / (normSq z + 1)]

/-- The inverse projection lands on the sphere. -/
theorem liftPoint_mem (z : ℂ) : liftPoint z ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
  have : 0 < 1 + normSq z := by linarith [normSq_nonneg z]
  have : 0 < normSq z + 1 := by linarith
  simp only [Real.norm_eq_abs, sq_abs]
  simp [liftPoint]
  field_simp
  rw [normSq_apply]
  ring

/-- The inverse of the stereographic projection. -/
def planeToSphere (z : ℂ) : RoundSphere := ⟨liftPoint z, liftPoint_mem z⟩

/-- The north pole. -/
def north : RoundSphere :=
  ⟨!₂[0, 0, 1], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩

/-- The inverse projection is smooth. -/
theorem contMDiff_planeToSphere : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ planeToSphere := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ContMDiff.codRestrict_sphere (ContDiff.contMDiff ?_) _
  have hs : ContDiff ℝ ∞ (fun z : ℂ => normSq z) := by
    simp only [normSq_apply]
    exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)
  refine contDiff_euclidean.2 fun i => ?_
  have hre : ContDiff ℝ ∞ (fun z : ℂ => z.re) := reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun z : ℂ => z.im) := imCLM.contDiff
  fin_cases i <;> simp only [liftPoint] <;> simp
  · exact (contDiff_const.mul hre).div (contDiff_const.add hs) fun z => by
      linarith [normSq_nonneg z]
  · exact (contDiff_const.mul him).div (contDiff_const.add hs) fun z => by
      linarith [normSq_nonneg z]
  · exact (hs.sub contDiff_const).div (hs.add contDiff_const) fun z => by
      linarith [normSq_nonneg z]

/-- The projection undoes the inverse projection, away from the pole. -/
theorem projection_planeToSphere (z : ℂ) :
    projection (planeToSphere z : EuclideanSpace ℝ (Fin 3)) = z ∧
      (planeToSphere z : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := by
  have hpos : 0 < 1 + normSq z := by linarith [normSq_nonneg z]
  have h2 : (planeToSphere z : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := by
    simp [planeToSphere, liftPoint]
    intro h
    rw [div_eq_one_iff_eq (by linarith)] at h
    linarith
  refine ⟨?_, h2⟩
  rw [projection, div_eq_iff (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (Ne.symm h2)))]
  have key : ∀ a b c : ℝ, a = z.re * c → b = z.im * c → (a : ℂ) + b * I = z * (c : ℂ) :=
    fun a b c ha hb => by apply Complex.ext <;> simp [ha, hb]
  have hpos' : 0 < normSq z + 1 := by linarith
  refine key _ _ _ ?_ ?_ <;> simp [planeToSphere, liftPoint] <;> field_simp <;> ring

/-- The inverse projection misses the north pole alone. -/
theorem range_planeToSphere : range planeToSphere = {north}ᶜ := by
  ext x
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨z, rfl⟩ h
    exact (projection_planeToSphere z).2 (by rw [mem_singleton_iff.1 h]; simp [north])
  have hsum : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have h := x.2
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three,
      Real.sqrt_eq_one] at h
    simpa using h
  have h2 : 1 - x.1 2 ≠ 0 := by
    intro h
    refine hx (mem_singleton_iff.2 (Subtype.ext ?_))
    have h0 : x.1 0 = 0 := by nlinarith
    have h1 : x.1 1 = 0 := by nlinarith
    ext i
    fin_cases i <;> simp [north, h0, h1]
    linarith
  refine ⟨projection x.1, Subtype.ext ?_⟩
  have hn : normSq (projection x.1) = (1 + x.1 2) / (1 - x.1 2) := by
    rw [projection, normSq_div, normSq_ofReal, normSq_add_mul_I]
    field_simp
    linear_combination hsum
  have hre : (projection x.1).re = x.1 0 / (1 - x.1 2) := by
    rw [projection, div_ofReal_re]; simp
  have him : (projection x.1).im = x.1 1 / (1 - x.1 2) := by
    rw [projection, div_ofReal_im]; simp
  ext i
  fin_cases i <;> simp [planeToSphere, liftPoint, hn, hre, him] <;> field_simp <;> ring

/-- The matrix of the turn by `π t` about the second axis, applied to a point. -/
def turnPoint (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (Real.pi * t) * x 0 + Real.sin (Real.pi * t) * x 2, x 1,
    -Real.sin (Real.pi * t) * x 0 + Real.cos (Real.pi * t) * x 2]

/-- Turns keep the sphere. -/
theorem turnPoint_mem (t : ℝ) (x : RoundSphere) :
    turnPoint t x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have h := x.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three,
    Real.sqrt_eq_one] at h ⊢
  simp only [Real.norm_eq_abs, sq_abs] at h ⊢
  simp [turnPoint] at h ⊢
  linear_combination h + (x.1 0 ^ 2 + x.1 2 ^ 2) * Real.sin_sq_add_cos_sq (Real.pi * t)

/-- The turn by `π t` about the second axis. -/
def sphereTurn (t : ℝ) (x : RoundSphere) : RoundSphere := ⟨_, turnPoint_mem t x⟩

/-- Opposite turns undo each other. -/
theorem sphereTurn_neg (t : ℝ) (x : RoundSphere) : sphereTurn (-t) (sphereTurn t x) = x := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [sphereTurn, turnPoint]
  · linear_combination x.1 0 * Real.sin_sq_add_cos_sq (Real.pi * t)
  · linear_combination x.1 2 * Real.sin_sq_add_cos_sq (Real.pi * t)

/-- The turns form a smooth family. -/
theorem contMDiff_sphereTurn :
    ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × RoundSphere => sphereTurn q.1 q.2 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ContMDiff.codRestrict_sphere ?_ _
  have hx : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 i := fun i => by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      (contDiff_snd (𝕜 := ℝ) (n := ∞) (E := ℝ) (F := EuclideanSpace ℝ (Fin 3)))
    exact h
  have ha : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => Real.pi * q.1 :=
    contDiff_const.mul contDiff_fst
  have hc := ha.cos
  have hs := ha.sin
  have h : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => turnPoint q.1 q.2 := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [turnPoint]
    · exact (hc.mul (hx 0)).add (hs.mul (hx 2))
    · exact hx 1
    · exact (hs.mul (hx 0)).neg.add (hc.mul (hx 2))
  have hp : ContMDiff (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
      fun q : ℝ × RoundSphere => (q.1, (q.2 : EuclideanSpace ℝ (Fin 3))) :=
    contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)
  have hcomp := h.contMDiff.comp hp
  exact hcomp

/-- The turn by `π` is read in the plane as `z ↦ -1 / z`. -/
theorem sphereTurn_one_planeToSphere {z : ℂ} (hz : z ≠ 0) :
    sphereTurn 1 (planeToSphere z) = planeToSphere (-1 / z) := by
  have h0 : normSq z ≠ 0 := normSq_eq_zero.not.2 hz
  have h1 : 1 + normSq z ≠ 0 := by linarith [normSq_nonneg z]
  have hn : normSq (-1 / z) = 1 / normSq z := by simp
  have hr : (-1 / z).re = -z.re / normSq z := by simp [Complex.div_re]
  have hi : (-1 / z).im = z.im / normSq z := by simp [neg_div]
  have e0 : ∀ w, liftPoint w 0 = 2 * w.re / (1 + normSq w) := fun w => by simp [liftPoint]
  have e1 : ∀ w, liftPoint w 1 = 2 * w.im / (1 + normSq w) := fun w => by simp [liftPoint]
  have e2 : ∀ w, liftPoint w 2 = (normSq w - 1) / (1 + normSq w) := fun w => by
    simp [liftPoint, add_comm]
  have hd : 1 + 1 / normSq z = (1 + normSq z) / normSq z := by
    field_simp
    ring
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;>
    simp [sphereTurn, turnPoint, planeToSphere] <;>
    (simp only [e0, e1, e2, hn, hr, hi, hd]; field_simp; try ring)

/-- The turn by `π` exchanges the origin with infinity. -/
theorem sphereTurn_one_zero :
    sphereTurn 1 (planeToSphere 0) = north ∧ sphereTurn 1 north = planeToSphere 0 := by
  constructor <;> refine Subtype.ext (PiLp.ext fun i => ?_) <;> fin_cases i <;>
    simp [sphereTurn, turnPoint, planeToSphere, liftPoint, north]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

/-- A surface diffeomorphic to the sphere has a chart about a point in which a diffeomorphism
isotopic to the identity is read as `z ↦ -1 / z` and exchanges the origin with the point. -/
theorem exists_model_chart (o : ManifoldOrientation (𝓡 2) M) (Φ : M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ RoundSphere) :
    ∃ (η : ℂ → M) (q : M) (k : markedDiffeomorphismGroup o (∅ : Set M)),
      ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ η ∧ Topology.IsOpenEmbedding η ∧
      (∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) η z)) ∧ range η = {q}ᶜ ∧
      (∀ z ≠ 0, (k : M ≃ₜ M) (η z) = η (-1 / z)) ∧
      (k : M ≃ₜ M) (η 0) = q ∧ (k : M ≃ₜ M) q = η 0 := by
  set η : ℂ → M := fun z => Φ.symm (planeToSphere z) with hη
  have hs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ η := Φ.symm.contMDiff.comp contMDiff_planeToSphere
  have hleft : ∀ z, projection (Φ (η z) : EuclideanSpace ℝ (Fin 3)) = z := fun z => by
    simp only [hη, Φ.apply_symm_apply]
    exact (projection_planeToSphere z).1
  have hinj : Injective η := LeftInverse.injective (g := fun x => projection (Φ x).1) hleft
  have hbij : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) η z) := fun z => by
    have hπ : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ)
        (fun x => projection (Φ x : EuclideanSpace ℝ (Fin 3))) (η z) := by
      have hne : 1 - (Φ (η z) : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 := by
        simp only [hη, Φ.apply_symm_apply]
        exact sub_ne_zero.2 (Ne.symm (projection_planeToSphere z).2)
      have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
      have hR : ∀ g : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ g →
          ContDiff ℝ ∞ fun x => (g x : ℂ) := fun g hg => ofRealCLM.contDiff.comp hg
      have hnum : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => (x 0 : ℂ) + (x 1 : ℂ) * I :=
        (hR _ (hc 0)).add ((hR _ (hc 1)).mul contDiff_const)
      have hden := hR _ ((contDiff_const (c := (1 : ℝ))).sub (hc 2))
      have hp : ContDiffAt ℝ ∞ projection (Φ (η z) : EuclideanSpace ℝ (Fin 3)) := by
        have hi : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => (((1 - x 2 : ℝ) : ℂ))⁻¹)
            (Φ (η z) : EuclideanSpace ℝ (Fin 3)) :=
          hden.contDiffAt.inv (Complex.ofReal_ne_zero.2 hne)
        have h := hnum.contDiffAt.mul hi
        refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
        rw [projection, div_eq_mul_inv]
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      have hv : ContMDiff (𝓡 2) (𝓡 3) ∞ fun x => (Φ x : EuclideanSpace ℝ (Fin 3)) :=
        contMDiff_coe_sphere.comp Φ.contMDiff
      exact (hp.contMDiffAt.comp (η z) (hv _)).mdifferentiableAt (by simp)
    have hc := mfderiv_comp z hπ (hs.mdifferentiableAt (by simp))
    rw [show (fun x => projection (Φ x : EuclideanSpace ℝ (Fin 3))) ∘ η = id from funext hleft,
      mfderiv_id] at hc
    have hi : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) η z) := fun a b h => by
      have ha := DFunLike.congr_fun hc a
      have hb := DFunLike.congr_fun hc b
      exact ha.trans ((congrArg _ h).trans hb.symm)
    let L : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) η z).toLinearMap
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
      (by simp [Complex.finrank_real_complex])).1 hi⟩
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ η := fun z =>
    isLocalDiffeomorphAt_of_injOn isOpen_univ hs.contMDiffOn hinj.injOn (fun q _ => hbij q)
      (mem_univ z)
  have hfam : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun z : ℝ × M => Φ.symm (sphereTurn z.1 (Φ z.2)) := by
    have hp : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) ∞
        fun z : ℝ × M => (z.1, Φ z.2) :=
      contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)
    have h := Φ.symm.contMDiff.comp (contMDiff_sphereTurn.comp hp)
    exact h
  have hslice : ∀ t, ContMDiff (𝓡 2) (𝓡 2) ∞ fun x => Φ.symm (sphereTurn t (Φ x)) := fun t => by
    have hp : ContMDiff (𝓡 2) (𝓘(ℝ).prod (𝓡 2)) ∞ fun x : M => (t, x) :=
      contMDiff_const.prodMk contMDiff_id
    have h := hfam.comp hp
    exact h
  let R : ℝ → (M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M) := fun t =>
    { toFun := fun x => Φ.symm (sphereTurn t (Φ x))
      invFun := fun x => Φ.symm (sphereTurn (-t) (Φ x))
      left_inv := fun x => by simp [sphereTurn_neg]
      right_inv := fun x => by
        have := sphereTurn_neg (-t) (Φ x)
        rw [neg_neg] at this
        simp [this]
      contMDiff_toFun := hslice t
      contMDiff_invFun := hslice (-t) }
  obtain ⟨k, -, hk⟩ := exists_trivial_of_family o (P := (∅ : Set M)) R hfam
    (fun x => by
      show Φ.symm (sphereTurn 0 (Φ x)) = x
      rw [show sphereTurn 0 (Φ x) = Φ x from Subtype.ext (PiLp.ext fun i => by
        fin_cases i <;> simp [sphereTurn, turnPoint]), Φ.symm_apply_apply])
    fun _ _ h => h.elim
  have hkval : ∀ x, (k : M ≃ₜ M) x = Φ.symm (sphereTurn 1 (Φ x)) := fun x => hk x
  refine ⟨η, Φ.symm north, k, hs, Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    hs.continuous hinj hloc.isOpenMap, hbij, ?_, fun z hz => ?_, ?_, ?_⟩
  · rw [hη, range_comp' Φ.symm planeToSphere, range_planeToSphere]
    exact (image_compl_eq Φ.symm.bijective).trans (congrArg compl image_singleton)
  · simp [hkval, hη, sphereTurn_one_planeToSphere hz]
  · simp [hkval, hη, sphereTurn_one_zero.1]
  · simp [hkval, hη, sphereTurn_one_zero.2]

end Export.SphereFour

end
