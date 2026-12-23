/-
An isotopy of the sphere keeps the signs of the crossings of plane diagrams.
-/
import Canon.Diagram.SphereIsotopy
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Manifold.SphereCone
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# Signs of crossings under isotopies of the sphere

An isotopy of the unit sphere of `ℝ³` that starts at the identity preserves its orientation: its
radial extension has a differential with positive determinant.  Hence diagrams that are isotopic
on the sphere turn the same way at corresponding crossings.

* `Diagram.SphereSigns.spatialDet`: the determinant of three vectors of `ℝ³`.
* `Diagram.SphereSigns.planeDet_pos_iff`: the signs at corresponding crossings agree.
-/

noncomputable section

namespace Diagram

namespace SphereSigns

open scoped Manifold ContDiff

open Metric Set

/-- The determinant of three vectors of `ℝ³`, the volume with sign of the box they span. -/
def spatialDet (u v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
    u 2 * (v 0 * w 1 - v 1 * w 0)

/-- The determinant is continuous in the three vectors together. -/
theorem continuous_spatialDet :
    Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ×
      EuclideanSpace ℝ (Fin 3) => spatialDet p.1 p.2.1 p.2.2 := by
  unfold spatialDet
  fun_prop

/-- A linear map multiplies the determinant by the determinant of the images of the axes. -/
theorem spatialDet_map (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (u v w : EuclideanSpace ℝ (Fin 3)) :
    spatialDet (A u) (A v) (A w) =
      spatialDet (A (EuclideanSpace.single 0 1)) (A (EuclideanSpace.single 1 1))
        (A (EuclideanSpace.single 2 1)) * spatialDet u v w := by
  have hA : ∀ x : EuclideanSpace ℝ (Fin 3), A x = x 0 • A (EuclideanSpace.single 0 1) +
      x 1 • A (EuclideanSpace.single 1 1) + x 2 • A (EuclideanSpace.single 2 1) := by
    intro x
    have hx : x = x 0 • EuclideanSpace.single 0 (1 : ℝ) + x 1 • EuclideanSpace.single 1 (1 : ℝ) +
        x 2 • EuclideanSpace.single 2 (1 : ℝ) := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hx]
    rw [map_add, map_add, map_smul, map_smul, map_smul]
  rw [hA u, hA v, hA w]
  simp only [spatialDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- An injective linear map of `ℝ³` has nonzero determinant on the axes. -/
theorem spatialDet_ne_zero_of_injective
    {A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hA : Function.Injective A) :
    spatialDet (A (EuclideanSpace.single 0 1)) (A (EuclideanSpace.single 1 1))
      (A (EuclideanSpace.single 2 1)) ≠ 0 := by
  intro h
  have hsur := LinearMap.surjective_of_injective (f := A.toLinearMap) hA
  obtain ⟨u, hu⟩ := hsur (EuclideanSpace.single 0 1)
  obtain ⟨v, hv⟩ := hsur (EuclideanSpace.single 1 1)
  obtain ⟨w, hw⟩ := hsur (EuclideanSpace.single 2 1)
  change A u = _ at hu
  change A v = _ at hv
  change A w = _ at hw
  have h1 := spatialDet_map A u v w
  rw [hu, hv, hw, h, zero_mul] at h1
  simp [spatialDet] at h1

variable (ψ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯
  sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- A point of the sphere, to which the radial projection sends the origin. -/
def basePoint : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The radial extension of a family of maps of the sphere: the point at distance `r` in the
direction `x` goes to the point at distance `r` in the direction `ψ t x`. -/
def coneMap (q : ℝ × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖q.2‖ • (ψ q.1 (Manifold.SphereCone.radial basePoint q.2) : EuclideanSpace ℝ (Fin 3))

/-- The radial extension of a smooth family is smooth away from the origin. -/
theorem contDiffOn_coneMap
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => ψ p.1 p.2) :
    ContDiffOn ℝ ∞ (coneMap ψ) {q | q.2 ≠ 0} := by
  have := Manifold.fact_finrank_euclideanSpace_succ 2
  have h1 : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.1) := contDiff_fst.contMDiff
  have h2 : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2) := contDiff_snd.contMDiff
  have h3 : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 2) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => Manifold.SphereCone.radial basePoint q.2)
      {q | q.2 ≠ 0} :=
    (Manifold.SphereCone.contMDiffOn_radial (n := 2) basePoint).comp h2.contMDiffOn
      fun _ hq => hq
  have h4 := hψ.comp_contMDiffOn (h1.contMDiffOn.prodMk h3)
  have h5 : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (ψ q.1 (Manifold.SphereCone.radial basePoint q.2) : EuclideanSpace ℝ (Fin 3)))
      {q | q.2 ≠ 0} :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_coe_sphere.comp_contMDiffOn h4)
  intro q hq
  exact ((contDiffAt_norm ℝ hq).comp q contDiffAt_snd).contDiffWithinAt.smul (h5 q hq)

/-- The radial extension of a member of the family and of its inverse undo each other. -/
theorem coneMap_symm_coneMap (t : ℝ) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    coneMap (fun u => (ψ u).symm) (t, coneMap ψ (t, z)) = z := by
  simp only [coneMap]
  rw [Manifold.SphereCone.radial_smul _ (norm_pos_iff.2 hz), norm_smul, norm_norm,
    norm_eq_of_mem_sphere, mul_one, (ψ t).symm_apply_apply,
    Manifold.SphereCone.norm_smul_radial _ hz]

/-- The radial extension of a member of the family at a point of the sphere. -/
theorem coneMap_coe (t r : ℝ) (hr : 0 < r) (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    coneMap ψ (t, r • (x : EuclideanSpace ℝ (Fin 3))) =
      r • (ψ t x : EuclideanSpace ℝ (Fin 3)) := by
  simp only [coneMap]
  rw [Manifold.SphereCone.radial_smul _ hr, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg hr.le]

/-- The radial extension of the end of an isotopy that starts at the identity has a differential
with positive determinant at every point of the sphere. -/
theorem spatialDet_coneMap_pos
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => ψ p.1 p.2)
    (h0 : ψ 0 = Diffeomorph.refl (𝓡 2) _ ∞) (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (t : ℝ) :
    0 < spatialDet (fderiv ℝ (fun z => coneMap ψ (t, z)) x (EuclideanSpace.single 0 1))
      (fderiv ℝ (fun z => coneMap ψ (t, z)) x (EuclideanSpace.single 1 1))
      (fderiv ℝ (fun z => coneMap ψ (t, z)) x (EuclideanSpace.single 2 1)) := by
  have := Manifold.fact_finrank_euclideanSpace_succ 2
  set U : Set (ℝ × EuclideanSpace ℝ (Fin 3)) := {q | q.2 ≠ 0} with hU
  have hUo : IsOpen U := isOpen_ne.preimage continuous_snd
  have hx : (x : EuclideanSpace ℝ (Fin 3)) ≠ 0 := ne_zero_of_mem_unit_sphere x
  have hmem : ∀ u : ℝ, (u, (x : EuclideanSpace ℝ (Fin 3))) ∈ U := fun _ => hx
  have hF := contDiffOn_coneMap ψ hψ
  set A : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun u => (fderiv ℝ (coneMap ψ) (u, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))) with hA
  have hfd : ∀ u, HasFDerivAt (fun z => coneMap ψ (u, z)) (A u) x := fun u =>
    (((hF.contDiffAt (hUo.mem_nhds (hmem u))).differentiableAt (by simp)).hasFDerivAt).comp
      (x : EuclideanSpace ℝ (Fin 3))
      (hasFDerivAt_prodMk_right u (x : EuclideanSpace ℝ (Fin 3)))
  set J : ℝ → ℝ := fun u => spatialDet (A u (EuclideanSpace.single 0 1))
    (A u (EuclideanSpace.single 1 1)) (A u (EuclideanSpace.single 2 1)) with hJ
  have hJc : Continuous J := by
    have hc : Continuous fun u : ℝ => fderiv ℝ (coneMap ψ) (u, x) :=
      (hF.continuousOn_fderiv_of_isOpen hUo (by simp)).comp_continuous
        (continuous_id.prodMk continuous_const) hmem
    have hc' : ∀ w : EuclideanSpace ℝ (Fin 3), Continuous fun u : ℝ => A u w := fun w =>
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
        ((0 : ℝ), w)).continuous.comp hc
    exact continuous_spatialDet.comp ((hc' _).prodMk ((hc' _).prodMk (hc' _)))
  have hne : ∀ u, J u ≠ 0 := by
    intro u
    refine spatialDet_ne_zero_of_injective ?_
    have hsym : ContMDiff (𝓡 2) (𝓡 2) ∞ (ψ u).symm := (ψ u).symm.contMDiff
    have hG : ContDiffOn ℝ ∞ (coneMap fun _ => (ψ u).symm) U :=
      contDiffOn_coneMap _ (hsym.comp contMDiff_snd)
    have hy : coneMap ψ (u, x) ≠ 0 := by
      have h := coneMap_coe ψ u 1 one_pos x
      rw [one_smul, one_smul] at h
      rw [h]
      exact ne_zero_of_mem_unit_sphere _
    have hG1 : HasFDerivAt (fun z => coneMap (fun _ => (ψ u).symm) (u, z))
        ((fderiv ℝ (coneMap fun _ => (ψ u).symm) (u, coneMap ψ (u, x))).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) (coneMap ψ (u, x)) :=
      ((hG.contDiffAt (hUo.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.comp
        (coneMap ψ (u, x)) (hasFDerivAt_prodMk_right u _)
    have hid : HasFDerivAt (fun z => coneMap (fun _ => (ψ u).symm) (u, coneMap ψ (u, z)))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
      (hasFDerivAt_id (x : EuclideanSpace ℝ (Fin 3))).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hx)
          fun z hz => coneMap_symm_coneMap ψ u hz)
    have hcomp := hG1.comp (x : EuclideanSpace ℝ (Fin 3)) (hfd u)
    rw [Function.comp_def] at hcomp
    have he := hcomp.unique hid
    intro v w hvw
    have e1 := DFunLike.congr_fun he v
    have e2 := DFunLike.congr_fun he w
    simp only [ContinuousLinearMap.comp_apply] at e1 e2
    rw [hvw, e2] at e1
    simpa using e1.symm
  have hJ0 : J 0 = 1 := by
    have hid : HasFDerivAt (fun z => coneMap ψ (0, z))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x := by
      refine (hasFDerivAt_id (x : EuclideanSpace ℝ (Fin 3))).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hx) fun z hz => ?_)
      simp only [coneMap, h0]
      exact Manifold.SphereCone.norm_smul_radial _ hz
    simp [hJ, (hfd 0).unique hid, spatialDet]
  rw [(hfd t).fderiv]
  have hclopen : IsClopen {u | 0 < J u} := by
    refine ⟨?_, isOpen_lt continuous_const hJc⟩
    have : {u | 0 < J u} = {u | 0 ≤ J u} := by
      ext u
      exact ⟨fun (h : 0 < J u) => le_of_lt h,
        fun (h : 0 ≤ J u) => lt_of_le_of_ne h (hne u).symm⟩
    rw [this]
    exact isClosed_le continuous_const hJc
  have huniv : {u | 0 < J u} = univ := hclopen.eq_univ ⟨0, by simp [hJ0]⟩
  exact huniv.ge (mem_univ t)

/-- The velocity on the sphere of a moving point of the plane, in coordinates. -/
theorem hasDerivAt_toTwoSphere {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {u : EuclideanSpace ℝ (Fin 2)}
    {s : ℝ} (h : HasDerivAt γ u s) :
    ∃ c : ℝ, HasDerivAt (fun x => (toTwoSphere (γ x) : EuclideanSpace ℝ (Fin 3)))
      (c • twoSphereVec (γ s) + (γ s 0 ^ 2 + γ s 1 ^ 2 + 1)⁻¹ •
        !₂[2 * u 0, 2 * u 1, 2 * (γ s 0 * u 0 + γ s 1 * u 1)]) s := by
  have hn : ∀ x, ‖twoSphereVec x‖ = x 0 ^ 2 + x 1 ^ 2 + 1 := by
    intro x
    have e : ‖twoSphereVec x‖ ^ 2 = (x 0 ^ 2 + x 1 ^ 2 + 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [twoSphereVec]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 e
  have h0 : HasDerivAt (fun x => γ x 0) (u 0) s := (Knot.hasDerivAt_euclidean_iff.1 h) 0
  have h1 : HasDerivAt (fun x => γ x 1) (u 1) s := (Knot.hasDerivAt_euclidean_iff.1 h) 1
  have hN : HasDerivAt (fun x => γ x 0 ^ 2 + γ x 1 ^ 2)
      (2 * (γ s 0 * u 0 + γ s 1 * u 1)) s := by
    have e := (h0.pow 2).add (h1.pow 2)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at e
    exact e.congr_deriv (by ring)
  have hvec : HasDerivAt (fun x => twoSphereVec (γ x))
      (!₂[2 * u 0, 2 * u 1, 2 * (γ s 0 * u 0 + γ s 1 * u 1)] : EuclideanSpace ℝ (Fin 3)) s := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro k
    fin_cases k
    · exact h0.const_mul 2
    · exact h1.const_mul 2
    · exact hN.sub_const 1
  have hf : HasDerivAt (fun x => (γ x 0 ^ 2 + γ x 1 ^ 2 + 1)⁻¹)
      (-(2 * (γ s 0 * u 0 + γ s 1 * u 1)) / (γ s 0 ^ 2 + γ s 1 ^ 2 + 1) ^ 2) s :=
    (hN.add_const 1).inv (by positivity)
  refine ⟨-(2 * (γ s 0 * u 0 + γ s 1 * u 1)) / (γ s 0 ^ 2 + γ s 1 ^ 2 + 1) ^ 2,
    ((hf.smul hvec).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_))
    |>.congr_deriv ?_⟩
  · simp [toTwoSphere, hn]
  · exact add_comm _ _

/-- Two branches through a point of the plane turn on the sphere, seen from outside, opposite to
the way they turn in the plane. -/
theorem spatialDet_velocities (x u v : EuclideanSpace ℝ (Fin 2)) (c d : ℝ) :
    spatialDet (toTwoSphere x : EuclideanSpace ℝ (Fin 3))
      (c • twoSphereVec x + (x 0 ^ 2 + x 1 ^ 2 + 1)⁻¹ •
        !₂[2 * u 0, 2 * u 1, 2 * (x 0 * u 0 + x 1 * u 1)])
      (d • twoSphereVec x + (x 0 ^ 2 + x 1 ^ 2 + 1)⁻¹ •
        !₂[2 * v 0, 2 * v 1, 2 * (x 0 * v 0 + x 1 * v 1)]) =
      -(4 * (‖twoSphereVec x‖⁻¹ * (x 0 ^ 2 + x 1 ^ 2 + 1)⁻¹)) * planeDet u v := by
  have hA : (x 0 ^ 2 + x 1 ^ 2 + 1) ≠ 0 := by positivity
  simp only [spatialDet, toTwoSphere, planeDet, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  simp [twoSphereVec]
  field_simp
  ring

/-- An isotopy of the sphere that carries two plane branches with a common point to two others
keeps the side to which the second branch crosses the first. -/
theorem planeDet_pos_iff
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => ψ p.1 p.2)
    (h0 : ψ 0 = Diffeomorph.refl (𝓡 2) _ ∞) {γ₁ γ₂ δ₁ δ₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin 2)} {s t : ℝ}
    (hγ₁ : HasDerivAt γ₁ u₁ s) (hγ₂ : HasDerivAt γ₂ u₂ t) (hδ₁ : HasDerivAt δ₁ v₁ s)
    (hδ₂ : HasDerivAt δ₂ v₂ t) (hmeet : γ₁ s = γ₂ t)
    (h₁ : ∀ x, ψ 1 (toTwoSphere (γ₁ x)) = toTwoSphere (δ₁ x))
    (h₂ : ∀ x, ψ 1 (toTwoSphere (γ₂ x)) = toTwoSphere (δ₂ x)) (hmeet' : δ₁ s = δ₂ t) :
    0 < planeDet v₁ v₂ ↔ 0 < planeDet u₁ u₂ := by
  have := Manifold.fact_finrank_euclideanSpace_succ 2
  obtain ⟨a₁, e₁⟩ := hasDerivAt_toTwoSphere hγ₁
  obtain ⟨a₂, e₂⟩ := hasDerivAt_toTwoSphere hγ₂
  obtain ⟨b₁, f₁⟩ := hasDerivAt_toTwoSphere hδ₁
  obtain ⟨b₂, f₂⟩ := hasDerivAt_toTwoSphere hδ₂
  rw [← hmeet] at e₂
  rw [← hmeet'] at f₂
  set P := toTwoSphere (γ₁ s) with hP
  have hpos := spatialDet_coneMap_pos ψ hψ h0 P 1
  set L := fderiv ℝ (fun z => coneMap ψ (1, z)) (P : EuclideanSpace ℝ (Fin 3)) with hL
  have hG : HasFDerivAt (fun z => coneMap ψ (1, z)) L (P : EuclideanSpace ℝ (Fin 3)) := by
    have hUo : IsOpen {q : ℝ × EuclideanSpace ℝ (Fin 3) | q.2 ≠ 0} :=
      isOpen_ne.preimage continuous_snd
    exact ((((contDiffOn_coneMap ψ hψ).contDiffAt
      (hUo.mem_nhds (ne_zero_of_mem_unit_sphere P))).differentiableAt (by simp)).comp
        (P : EuclideanSpace ℝ (Fin 3))
        (hasFDerivAt_prodMk_right (1 : ℝ) _).differentiableAt).hasFDerivAt
  have hline : HasDerivAt (fun r : ℝ => r • (P : EuclideanSpace ℝ (Fin 3)))
      ((1 : ℝ) • (P : EuclideanSpace ℝ (Fin 3))) 1 := (hasDerivAt_id (1 : ℝ)).smul_const _
  have hP1 : L P = (toTwoSphere (δ₁ s) : EuclideanSpace ℝ (Fin 3)) := by
    rw [one_smul] at hline
    have hleft := hG.comp_hasDerivAt_of_eq 1 hline (one_smul ℝ _).symm
    have hright : HasDerivAt (fun r : ℝ => r • (ψ 1 P : EuclideanSpace ℝ (Fin 3)))
        ((1 : ℝ) • (ψ 1 P : EuclideanSpace ℝ (Fin 3))) 1 := (hasDerivAt_id (1 : ℝ)).smul_const _
    rw [one_smul] at hright
    rw [← h₁ s, ← hP]
    exact hleft.unique (hright.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds one_pos) fun r hr => coneMap_coe ψ 1 r hr P))
  have hcurve : ∀ (γ δ : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ x, ψ 1 (toTwoSphere (γ x)) = toTwoSphere (δ x)) → ∀ x,
      coneMap ψ (1, (toTwoSphere (γ x) : EuclideanSpace ℝ (Fin 3))) =
        (toTwoSphere (δ x) : EuclideanSpace ℝ (Fin 3)) := by
    intro γ δ h x
    have h3 := coneMap_coe ψ 1 1 one_pos (toTwoSphere (γ x))
    rw [one_smul, one_smul, h x] at h3
    exact h3
  have hPt : (P : EuclideanSpace ℝ (Fin 3)) = (toTwoSphere (γ₂ t) : EuclideanSpace ℝ (Fin 3)) := by
    rw [hP, hmeet]
  have d₁ := (hG.comp_hasDerivAt s e₁).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => (hcurve γ₁ δ₁ h₁ x).symm)
  have d₂ := (hG.comp_hasDerivAt_of_eq t e₂ hPt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => (hcurve γ₂ δ₂ h₂ x).symm)
  have g₁ := d₁.unique f₁
  have g₂ := d₂.unique f₂
  have key := spatialDet_map L (P : EuclideanSpace ℝ (Fin 3))
    (a₁ • twoSphereVec (γ₁ s) + (γ₁ s 0 ^ 2 + γ₁ s 1 ^ 2 + 1)⁻¹ •
      !₂[2 * u₁ 0, 2 * u₁ 1, 2 * (γ₁ s 0 * u₁ 0 + γ₁ s 1 * u₁ 1)])
    (a₂ • twoSphereVec (γ₁ s) + (γ₁ s 0 ^ 2 + γ₁ s 1 ^ 2 + 1)⁻¹ •
      !₂[2 * u₂ 0, 2 * u₂ 1, 2 * (γ₁ s 0 * u₂ 0 + γ₁ s 1 * u₂ 1)])
  rw [hP1, g₁, g₂, hP, spatialDet_velocities, spatialDet_velocities] at key
  have hk : ∀ x : EuclideanSpace ℝ (Fin 2),
      0 < 4 * (‖twoSphereVec x‖⁻¹ * (x 0 ^ 2 + x 1 ^ 2 + 1)⁻¹) := fun x => by
    have := norm_pos_iff.2 (twoSphereVec_ne_zero x)
    positivity
  have hk1 := hk (γ₁ s)
  have hk2 := hk (δ₁ s)
  set k₁ := 4 * (‖twoSphereVec (γ₁ s)‖⁻¹ * (γ₁ s 0 ^ 2 + γ₁ s 1 ^ 2 + 1)⁻¹)
  set k₂ := 4 * (‖twoSphereVec (δ₁ s)‖⁻¹ * (δ₁ s 0 ^ 2 + δ₁ s 1 ^ 2 + 1)⁻¹)
  set J := spatialDet (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1))
    (L (EuclideanSpace.single 2 1))
  constructor
  · intro hv
    by_contra hcon
    nlinarith [mul_pos hk2 hv, mul_nonneg (mul_pos hpos hk1).le (neg_nonneg.2 (not_lt.1 hcon))]
  · intro hu
    by_contra hcon
    nlinarith [mul_pos (mul_pos hpos hk1) hu, mul_nonneg hk2.le (neg_nonneg.2 (not_lt.1 hcon))]

end SphereSigns

end Diagram

end
