import Canon.Other.Proofs.Lemmas.Manifold.BallEmbedding
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# A smooth disc in space made flat

A smooth embedded closed disc in space, thickened along the cross product of its two velocities,
is an embedded neighbourhood of the ball, so a diffeomorphism of space carries it into a plane.

## Main results

* `WaldhausenSphere.Sweep.exists_diffeomorph_disc_flat`
-/

open Set Filter Topology Function Metric Canon
open scoped Manifold ContDiff Matrix

noncomputable section

namespace WaldhausenSphere.Sweep

/-- The plane coordinates of a point of space, as a complex number. -/
def planeNumber : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight Complex.I

/-- The plane coordinates, written out. -/
theorem planeNumber_apply (x : EuclideanSpace ℝ (Fin 3)) : planeNumber x = ⟨x 0, x 1⟩ := by
  apply Complex.ext <;> simp [planeNumber]

/-- The cross product of the two velocities of a map of the plane. -/
def discNormal (D : ℂ → (EuclideanSpace ℝ (Fin 3))) (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp (fderiv ℝ D z 1)) (WithLp.ofLp (fderiv ℝ D z Complex.I)))

/-- The cross product of the velocities is smooth. -/
theorem contDiffOn_discNormal {D : ℂ → (EuclideanSpace ℝ (Fin 3))} {U : Set ℂ} (hU : IsOpen U) (hD
    : ContDiffOn ℝ ∞ D U) :
    ContDiffOn ℝ ∞ (discNormal D) U := by
  have h : ∀ v i, ContDiffOn ℝ ∞ (fun z => WithLp.ofLp (fderiv ℝ D z v) i) U := fun v i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
      ((hD.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)
  refine contDiffOn_euclidean.2 fun i => ?_
  fin_cases i <;> simp [discNormal, cross_apply] <;>
    exact ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))

/-- The velocities and their cross product are independent. -/
theorem eq_zero_of_add_smul_discNormal {D : ℂ → (EuclideanSpace ℝ (Fin 3))} {z : ℂ} (hd :
    Injective (fderiv ℝ D z)) {c : ℂ}
    {t : ℝ} (h : fderiv ℝ D z c + t • discNormal D z = 0) : c = 0 ∧ t = 0 := by
  set A := WithLp.ofLp (fderiv ℝ D z 1)
  set B := WithLp.ofLp (fderiv ℝ D z Complex.I)
  have hlin : LinearIndependent ℝ ![A, B] := by
    refine LinearIndependent.pair_iff.2 fun s r hsr => ?_
    have h0 : fderiv ℝ D z (s • (1 : ℂ) + r • Complex.I) = fderiv ℝ D z 0 := by
      rw [map_zero, map_add, map_smul, map_smul]
      exact WithLp.ofLp_injective 2 (by simpa [A, B] using hsr)
    simpa [Complex.ext_iff] using hd h0
  have hn : crossProduct A B ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.2 hlin
  have hc : fderiv ℝ D z c = c.re • fderiv ℝ D z 1 + c.im • fderiv ℝ D z Complex.I := by
    conv_lhs => rw [show c = c.re • (1 : ℂ) + c.im • Complex.I by simp]
    rw [map_add, map_smul, map_smul]
  have hdot := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => WithLp.ofLp v ⬝ᵥ crossProduct A B) h
  simp only [hc, discNormal, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero,
    add_dotProduct, smul_dotProduct, zero_dotProduct] at hdot
  rw [dot_self_cross, dot_cross_self, smul_zero, smul_zero, zero_add, zero_add,
    smul_eq_mul] at hdot
  have ht : t = 0 := (mul_eq_zero.1 hdot).resolve_right fun h0 => hn
    (dotProduct_self_eq_zero.1 h0)
  refine ⟨hd ?_, ht⟩
  simpa [ht] using h

/-- A smooth embedded disc is carried into a plane by a diffeomorphism of space. -/
theorem exists_diffeomorph_disc_flat {D : ℂ → (EuclideanSpace ℝ (Fin 3))} {U : Set ℂ} (hU : IsOpen
    U)
    (hBU : closedBall 0 1 ⊆ U) (hD : ContDiffOn ℝ ∞ D U) (hinj : InjOn D (closedBall 0 1))
    (hd : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ D z)) :
    ∃ H : (EuclideanSpace ℝ (Fin 3)) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 3)), ∀ z ∈ closedBall (0 : ℂ) 1,
      H (D z) 2 = 0 := by
  set h : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) := fun x => D (planeNumber x) +
      x 2 • discNormal D (planeNumber x)
  set W : Set (EuclideanSpace ℝ (Fin 3)) := planeNumber ⁻¹' U
  have hW : IsOpen W := hU.preimage planeNumber.continuous
  have hh : ContDiffOn ℝ ∞ h W :=
    (hD.comp planeNumber.contDiff.contDiffOn fun _ hx => hx).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn).smul
        ((contDiffOn_discNormal hU hD).comp planeNumber.contDiff.contDiffOn fun _ hx => hx))
  set K : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 2 = 0 ∧ planeNumber x ∈ closedBall (0 : ℂ) 1}
  have hKW : K ⊆ W := fun x hx => hBU hx.2
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin 3), ‖planeNumber x‖ ≤ ‖x‖ := fun x => by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← Complex.normSq_eq_norm_sq, planeNumber_apply, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Complex.normSq_mk]
    nlinarith [sq_nonneg (x 2)]
  have hKc : IsCompact K := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).of_isClosed_subset
      ((isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const).inter
        (isClosed_closedBall.preimage planeNumber.continuous)) fun x hx => ?_
    have h1 := mem_closedBall_zero_iff.1 hx.2
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, hx.1]
    have h2 := (sq_le_one_iff₀ (norm_nonneg _)).2 h1
    rw [← Complex.normSq_eq_norm_sq, planeNumber_apply, Complex.normSq_mk] at h2
    nlinarith
  have hKinj : InjOn h K := fun x hx y hy e => by
    simp only [h, hx.1, hy.1, zero_smul, add_zero] at e
    have := hinj hx.2 hy.2 e
    rw [planeNumber_apply, planeNumber_apply, Complex.mk.injEq] at this
    exact PiLp.ext fun i => by
      fin_cases i
      exacts [this.1, this.2, hx.1.trans hy.1.symm]
  have hKd : ∀ x ∈ K, Injective (fderiv ℝ h x) := by
    intro x hx
    have hDx := ((hD.contDiffAt (hU.mem_nhds (hKW hx))).differentiableAt (by simp)).hasFDerivAt.comp
      x planeNumber.hasFDerivAt
    have hnx := (((contDiffOn_discNormal hU hD).contDiffAt
      (hU.mem_nhds (hKW hx))).differentiableAt (by simp)).hasFDerivAt.comp x planeNumber.hasFDerivAt
    have hd' : HasFDerivAt h ((fderiv ℝ D (planeNumber x)).comp planeNumber +
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (discNormal D (planeNumber x))) x := by
      refine (hDx.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.smul hnx)
        ).congr_fderiv ?_
      have h2 : EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) x = 0 := hx.1
      rw [h2, zero_smul, zero_add]
      rfl
    rw [hd'.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨hc, ht⟩ := eq_zero_of_add_smul_discNormal (hd _ hx.2) (c := planeNumber v) (t := v 2)
      (by simpa using hv)
    rw [planeNumber_apply, Complex.ext_iff] at hc
    exact PiLp.ext fun i => by
      fin_cases i
      exacts [hc.1, hc.2, ht]
  -- an open neighbourhood of the flat disc on which the thickening embeds
  set O := {x ∈ W | Injective (fderiv ℝ h x)}
  have hO : IsOpen O := (hh.continuousOn_fderiv_of_isOpen hW (by simp)).isOpen_inter_preimage hW
    ContinuousLinearMap.isOpen_injective
  have hKO : K ⊆ O := fun x hx => ⟨hKW hx, hKd x hx⟩
  obtain ⟨V, hV, hKV, hVinj⟩ := hKinj.exists_isOpen_superset hKc
    (fun x hx => hh.continuousOn.continuousAt (hW.mem_nhds (hKW hx)))
    fun x hx => by
      let A := (LinearEquiv.ofInjectiveEndo (fderiv ℝ h x).toLinearMap (hKd x hx)
        ).toContinuousLinearEquiv
      have hA : HasStrictFDerivAt h (A : (EuclideanSpace ℝ (Fin 3)) →L[ℝ]
          (EuclideanSpace ℝ (Fin 3))) x :=
        ((hh.contDiffAt (hW.mem_nhds (hKW hx))).hasStrictFDerivAt (by simp)).congr_fderiv
          (ContinuousLinearMap.ext fun _ => rfl)
      refine ⟨(hA.toOpenPartialHomeomorph h).source,
        (hA.toOpenPartialHomeomorph h).open_source.mem_nhds
          hA.mem_toOpenPartialHomeomorph_source, ?_⟩
      exact (hA.toOpenPartialHomeomorph h).injOn
  -- squeeze the ball onto the flat disc
  let sq : ℝ → (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) := fun ε x => x + ((ε - 1)
      * x 2) • EuclideanSpace.single 2 1
  have hsq : ∀ ε x, sq ε x 2 = ε * x 2 ∧ planeNumber (sq ε x) = planeNumber x := fun ε x => by
    constructor
    · simp [sq]; ring
    · simp [planeNumber_apply, sq]
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, sq ε x ∈ V ∩ O
      := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
        1).eventually_forall_of_forall_eventually fun x hx => ?_
    have hc : Continuous fun q : ℝ × (EuclideanSpace ℝ (Fin 3)) => sq q.1 q.2 := by
      simp only [sq]
      fun_prop
    refine hc.continuousAt.preimage_mem_nhds ((hV.inter hO).mem_nhds ?_)
    have hxK : sq 0 x ∈ K := ⟨by rw [(hsq 0 x).1, zero_mul], by
      rw [(hsq 0 x).2, mem_closedBall_zero_iff]
      exact (hnorm x).trans (mem_closedBall_zero_iff.1 hx)⟩
    exact ⟨hKV hxK, hKO hxK⟩
  obtain ⟨ε, hball, hε⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)))).exists
  have hsqc : ContDiff ℝ ∞ (sq ε) := contDiff_id.add
    (((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)).smul contDiff_const)
  have hsqi : Injective (sq ε) := fun x y e => by
    have h2 : x 2 = y 2 := mul_left_cancel₀ hε (by rw [← (hsq ε x).1, e, (hsq ε y).1])
    have h01 : planeNumber x = planeNumber y := by rw [← (hsq ε x).2, e, (hsq ε y).2]
    rw [planeNumber_apply, planeNumber_apply, Complex.mk.injEq] at h01
    exact PiLp.ext fun i => by
      fin_cases i
      exacts [h01.1, h01.2, h2]
  set U' := sq ε ⁻¹' (V ∩ O)
  obtain ⟨Γ, hΓ⟩ := exists_diffeomorph_eqOn_closedBall (h := h ∘ sq ε) (U := U')
    ((hV.inter hO).preimage hsqc.continuous) hball
    (hh.comp hsqc.contDiffOn fun x hx => hx.2.1)
    (fun x hx y hy e => hsqi (hVinj hx.1 hy.1 e)) fun x hx => by
      have h1 : HasFDerivAt (sq ε) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
          ((ε - 1) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
            (EuclideanSpace.single 2 1)) x := by
        refine ((hasFDerivAt_id x).add (((EuclideanSpace.proj (𝕜 := ℝ)
          (2 : Fin 3)).hasFDerivAt.const_mul
          (ε - 1)).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))).congr_fderiv rfl
      have h2 := ((hh.contDiffAt (hW.mem_nhds hx.2.1)).differentiableAt (by simp)).hasFDerivAt.comp
        x h1
      rw [h2.fderiv]
      refine hx.2.2.comp fun a b e => hsqi ?_
      simpa [sq] using e
  refine ⟨Γ.symm, fun z hz => ?_⟩
  set x : EuclideanSpace ℝ (Fin 3) := !₂[z.re, z.im, 0]
  have hxn : planeNumber x = z := by rw [planeNumber_apply]; simp [x]
  have hxB : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    have h2 := (sq_le_one_iff₀ (norm_nonneg _)).2 (mem_closedBall_zero_iff.1 hz)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
    simp [x]
    nlinarith
  have hx : Γ x = D z := by
    rw [hΓ.self_of_nhdsSet x hxB, comp_apply]
    show D (planeNumber (sq ε x)) + sq ε x 2 • _ = _
    rw [(hsq ε x).2, (hsq ε x).1, hxn]
    simp [x]
  rw [← hx, Γ.symm_apply_apply]
  simp [x]

end WaldhausenSphere.Sweep
