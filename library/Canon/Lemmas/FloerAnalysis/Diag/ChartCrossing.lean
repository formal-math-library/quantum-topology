/-
Crossings in a three-manifold from crossing charts of a collared surface.
-/
import Canon.Manifold3.HeegaardCode
import Canon.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Pullback
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Crossings from charts on a collared surface

Let a surface `X` with a product neighbourhood be the Heegaard surface of a splitting of an
oriented three-manifold.  Where two circles of the surface are, near a common point, the two
axes of a chart of the surface, they cross in the three-manifold with some sign: the chart,
shrunk, times the product neighbourhood straightens space at the point, and reflections of the
two axes fix the orientation and the direction of the first circle.

## Main results

* `FloerAnalysis.Diag.exists_isHeegaardCrossing_of_chart`.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Diag

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An injective path through a point of an embedded circle, on the circle and off the opposite
point, has angles of one sign on each side of the point. -/
theorem exists_sign_angle {X : Type*} [TopologicalSpace X] {f : Circle → X}
    (hf : IsEmbedding f) {s : Circle} {κ : ℝ → X} (hκ : Continuous κ) (hκi : Injective κ)
    (h0 : κ 0 = f s) (hr : ∀ x, κ x ∈ range f) (hne : ∀ x, κ x ≠ f (s * Circle.exp π)) :
    ∃ σ : ℤˣ, ∀ x : ℝ, ∃ θ : ℝ, |θ| < π ∧ 0 ≤ ((σ : ℤ) : ℝ) * x * θ ∧
      κ x = f (s * Circle.exp θ) := by
  choose u hu using hr
  have huc : Continuous u := hf.continuous_iff.2 (by simpa [comp_def, hu] using hκ)
  let θ : ℝ → ℝ := fun x => Complex.arg ((s⁻¹ * u x : Circle) : ℂ)
  have hexp : ∀ x, Circle.exp (θ x) = s⁻¹ * u x := fun x => Circle.exp_arg _
  have heq : ∀ x, κ x = f (s * Circle.exp (θ x)) := fun x => by
    rw [hexp, mul_inv_cancel_left, hu]
  have hπ : ∀ x, θ x ≠ π := fun x h => hne x (by rw [heq, h])
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp' (Complex.continuousAt_arg
      (Complex.mem_slitPlane_iff_arg.2 ⟨hπ x, Circle.coe_ne_zero _⟩))
      (continuous_subtype_val.comp (continuous_const.mul huc)).continuousAt
  have hθi : Injective θ := fun x y h => hκi (by rw [heq, heq, h])
  have hθ0 : θ 0 = 0 := by
    have : u 0 = s := hf.injective ((hu 0).trans h0)
    simp [θ, this]
  have habs : ∀ x, |θ x| < π := fun x => abs_lt.2
    ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne (hπ x)⟩
  rcases hθc.strictMono_of_inj hθi with h | h
  · refine ⟨1, fun x => ⟨θ x, habs x, ?_, heq x⟩⟩
    rcases le_total 0 x with hx | hx
    · have := h.monotone hx
      simp only [Units.val_one, Int.cast_one, one_mul]
      exact mul_nonneg hx (hθ0 ▸ this)
    · have := h.monotone hx
      simp only [Units.val_one, Int.cast_one, one_mul]
      exact mul_nonneg_of_nonpos_of_nonpos hx (hθ0 ▸ this)
  · refine ⟨-1, fun x => ⟨θ x, habs x, ?_, heq x⟩⟩
    rcases le_total 0 x with hx | hx
    · have := h.antitone hx
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hx (hθ0 ▸ this))
    · have := h.antitone hx
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg hx (hθ0 ▸ this))

/-- The linear map `(x, y, z) ↦ (a x, b y, z)` for signs `a`, `b`. -/
private def axisFlip (a b : ℤˣ) : E3 ≃L[ℝ] E3 :=
  (LinearEquiv.ofInvolutive
    (Matrix.toEuclideanLin (Matrix.diagonal ![((a : ℤ) : ℝ), ((b : ℤ) : ℝ), 1])) (fun v => by
      ext i
      rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
        fin_cases i <;> simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal])).toContinuousLinearEquiv

private theorem axisFlip_apply (a b : ℤˣ) (v : E3) :
    axisFlip a b v = !₂[((a : ℤ) : ℝ) * v 0, ((b : ℤ) : ℝ) * v 1, v 2] := by
  change Matrix.toEuclideanLin (Matrix.diagonal ![((a : ℤ) : ℝ), ((b : ℤ) : ℝ), 1]) v = _
  ext i
  fin_cases i <;> simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

private theorem det_axisFlip (a b : ℤˣ) :
    LinearMap.det ((axisFlip a b).toLinearEquiv : E3 →ₗ[ℝ] E3) =
      ((a : ℤ) : ℝ) * ((b : ℤ) : ℝ) := by
  have h : ((axisFlip a b).toLinearEquiv : E3 →ₗ[ℝ] E3) =
      Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (Matrix.diagonal ![((a : ℤ) : ℝ), ((b : ℤ) : ℝ), 1]) := rfl
  rw [h, LinearMap.det_toLin, Matrix.det_diagonal]
  simp [Fin.prod_univ_three]

/-- The plane shrunk into a small square about a point. -/
private def shrink (r : ℝ) (v : E3) : E2 := !₂[r * Real.arctan (v 0), r * Real.arctan (v 1)]

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace E2 X]
  [IsManifold (𝓡 2) ∞ X]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 2) ∞ X] in
/-- Two circles of a collared Heegaard surface which, near a common point, are the axes of a
chart of the surface cross there in the three-manifold with some sign. -/
theorem exists_isHeegaardCrossing_of_chart (o : Manifold.Orientation (𝓡 3) M)
    {C : X × ℝ → M} (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C) (hinj : Injective C)
    {g : ℕ} {H₁ H₂ : Set M} (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (h₁ : ∀ p t, C (p, t) ∈ H₁ ↔ t ≤ 0) (h₂ : ∀ p t, C (p, t) ∈ H₂ ↔ 0 ≤ t)
    {f f' : Circle → X} (hf : IsEmbedding f) (hf' : IsEmbedding f') {s t : Circle}
    (heq : f' t = f s) {c : OpenPartialHomeomorph X E2}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X) (hp : f s ∈ c.source) (hc0 : c (f s) = 0)
    (hA : ∀ᶠ z in 𝓝 (f s), z ∈ range f ↔ c z 1 = 0)
    (hB : ∀ᶠ z in 𝓝 (f s), z ∈ range f' ↔ c z 0 = 0) :
    ∃ ε : ℤˣ, Manifold3.IsHeegaardCrossing o H₁ H₂ (fun u => C (f u, 0))
      (fun u => C (f' u, 0)) s t ε := by
  -- a small square of the chart
  have hant : ∀ {φ : Circle → X}, IsEmbedding φ → ∀ (w : Circle) (p : X), p = φ w →
      ∀ᶠ z in 𝓝 p, z ≠ φ (w * Circle.exp π) := by
    intro φ hφ w p hpw
    refine isOpen_ne.mem_nhds (hpw ▸ fun h => ?_)
    have := congrArg (fun z : Circle => (z : ℂ)) (hφ.injective h)
    simp [Complex.exp_pi_mul_I] at this
    exact Circle.coe_ne_zero w (by linear_combination this / 2)
  have hev : ∀ᶠ z in 𝓝 (f s), (z ∈ range f ↔ c z 1 = 0) ∧ (z ∈ range f' ↔ c z 0 = 0) ∧
      z ≠ f (s * Circle.exp π) ∧ z ≠ f' (t * Circle.exp π) :=
    hA.and (hB.and ((hant hf s _ rfl).and (hant hf' t _ heq.symm)))
  have hsymm : ∀ᶠ q in 𝓝 (0 : E2), q ∈ c.target ∧ ((c.symm q ∈ range f ↔ c (c.symm q) 1 = 0) ∧
      (c.symm q ∈ range f' ↔ c (c.symm q) 0 = 0) ∧
      c.symm q ≠ f (s * Circle.exp π) ∧ c.symm q ≠ f' (t * Circle.exp π)) := by
    have h0 : (0 : E2) ∈ c.target := hc0 ▸ c.map_source hp
    refine Filter.Eventually.and (c.open_target.mem_nhds h0) ?_
    have hcs : c.symm 0 = f s := by rw [← hc0, c.left_inv hp]
    exact (c.continuousAt_symm h0).eventually (hcs ▸ hev)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hsymm
  set r : ℝ := δ / (2 * π) with hrdef
  have hr : 0 < r := by positivity
  have hq : ∀ v, shrink r v ∈ Metric.ball (0 : E2) δ := fun v => by
    have hb : ∀ y : ℝ, |r * Real.arctan y| < δ / 4 := fun y => by
      rw [abs_mul, abs_of_pos hr]
      calc r * |Real.arctan y| < r * (π / 2) := mul_lt_mul_of_pos_left (abs_lt.2
            ⟨Real.neg_pi_div_two_lt_arctan y, Real.arctan_lt_pi_div_two y⟩) hr
        _ = δ / 4 := by rw [hrdef]; field_simp; ring
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) hδ.le, EuclideanSpace.real_norm_sq_eq]
    have h0 := sq_lt_sq' (abs_lt.1 (hb (v 0))).1 (abs_lt.1 (hb (v 0))).2
    have h1 := sq_lt_sq' (abs_lt.1 (hb (v 1))).1 (abs_lt.1 (hb (v 1))).2
    simp only [shrink, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  let κ : E3 → X := fun v => c.symm (shrink r v)
  let ψ : E3 → M := fun v => C (κ v, v 2)
  -- the derivative of the parametrisation
  have hqd : ∀ v, HasFDerivAt (shrink r)
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![(r * (1 / (1 + v 0 ^ 2))) • EuclideanSpace.proj (0 : Fin 3),
          (r * (1 / (1 + v 1 ^ 2))) • EuclideanSpace.proj (1 : Fin 3)])) v := fun v => by
    have hi : ∀ i : Fin 3, HasFDerivAt (fun w : E3 => r * Real.arctan (w i))
        ((r * (1 / (1 + v i ^ 2))) • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)) v := fun i =>
      HasDerivAt.comp_hasFDerivAt (h₂ := fun y => r * Real.arctan y) (f := fun w : E3 => w i) v
        ((Real.hasDerivAt_arctan (v i)).const_mul r)
        (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp v ?_
    refine hasFDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact hi 0
    · exact hi 1
  have hcm : c.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hc).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hc).mdifferentiableOn (by simp)⟩
  have hqs : ContDiff ℝ ∞ (shrink r) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact contDiff_const.mul (Real.contDiff_arctan.comp
        (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff)
    · exact contDiff_const.mul (Real.contDiff_arctan.comp
        (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff)
  have hκs : ContMDiff (𝓡 3) (𝓡 2) ∞ κ := fun v =>
    ((contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt
      (c.open_target.mem_nhds (hball _ (hq v)).1)).comp v hqs.contMDiff.contMDiffAt
  have hJs : ContMDiff (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ fun v : E3 => (κ v, v 2) :=
    hκs.prodMk (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contMDiff
  have hψs : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ := hC.contMDiff.comp hJs
  have hκi : ∀ v w, κ v = κ w → v 0 = w 0 ∧ v 1 = w 1 := fun v w h => by
    have h' := congrArg c h
    simp only [κ, c.right_inv (hball _ (hq v)).1, c.right_inv (hball _ (hq w)).1] at h'
    have h0 := congrArg (fun q : E2 => q 0) h'
    have h1 := congrArg (fun q : E2 => q 1) h'
    simp only [shrink, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact ⟨Real.arctan_injective (mul_left_cancel₀ hr.ne' h0),
      Real.arctan_injective (mul_left_cancel₀ hr.ne' h1)⟩
  have hψi : Injective ψ := fun v w h => by
    obtain ⟨h01, h2⟩ := Prod.ext_iff.1 (hinj h)
    obtain ⟨h0, h1⟩ := hκi v w h01
    ext i
    fin_cases i
    exacts [h0, h1, h2]
  have hψd : ∀ v, Bijective (mfderiv (𝓡 3) (𝓡 3) ψ v) := fun v => by
    have hin : HasMFDerivAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) (fun w : E3 => (κ w, w 2)) v
        (((mfderiv (𝓡 2) (𝓡 2) c.symm (shrink r v)).comp _).prod
          (EuclideanSpace.proj (2 : Fin 3))) :=
      ((hcm.symm.mdifferentiableAt (hball _ (hq v)).1).hasMFDerivAt.comp v
        (hqd v).hasMFDerivAt).prodMk
        (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt
    rw [show ψ = C ∘ fun w => (κ w, w 2) from rfl,
      ((hC.mdifferentiable (by simp) (κ v, v 2)).hasMFDerivAt.comp v hin).mfderiv]
    refine Bijective.comp (g := mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (κ v, v 2)) ?_ ?_
    · rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hC (κ v, v 2)) (by simp)]
      exact ((hC (κ v, v 2)).mfderivToContinuousLinearEquiv (by simp)).bijective
    set L : E3 →L[ℝ] E2 × ℝ := ((mfderiv (𝓡 2) (𝓡 2) c.symm (shrink r v)).comp
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![(r * (1 / (1 + v 0 ^ 2))) • EuclideanSpace.proj (0 : Fin 3),
          (r * (1 / (1 + v 1 ^ 2))) • EuclideanSpace.proj (1 : Fin 3)]))).prod
      (EuclideanSpace.proj (2 : Fin 3))
    have hLi : Injective L := (injective_iff_map_eq_zero L).2 fun w hw => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hw
      have hb := (hcm.symm.mfderiv_bijective (hball _ (hq v)).1).1
      have h3 := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.injective
        ((hb (h1.trans (map_zero _).symm)).trans (map_zero _).symm)
      have hd : ∀ y : ℝ, r * (1 / (1 + y ^ 2)) ≠ 0 := fun y => by positivity
      ext i
      fin_cases i
      · exact (mul_eq_zero.1 (congrFun h3 0)).resolve_left (hd _)
      · exact (mul_eq_zero.1 (congrFun h3 1)).resolve_left (hd _)
      · exact h2
    exact ⟨hLi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp)).1 hLi⟩
  -- the two axes
  have hκ0 : κ 0 = f s := by
    have : shrink r 0 = 0 := by ext i; fin_cases i <;> simp [shrink]
    simp only [κ, this]
    rw [← hc0, c.left_inv hp]
  have hax : ∀ (v : E3) (i : Fin 2), c (κ v) i = r * Real.arctan (v (Fin.castSucc i)) :=
    fun v i => by
      simp only [κ, c.right_inv (hball _ (hq v)).1]
      fin_cases i <;> rfl
  obtain ⟨σa, hσa⟩ := exists_sign_angle hf (κ := fun x : ℝ => κ !₂[x, 0, 0])
    (hκs.continuous.comp (by fun_prop)) (fun x y h => by simpa using (hκi _ _ h).1)
    (by rw [show (!₂[0, 0, 0] : E3) = 0 by ext i; fin_cases i <;> simp, hκ0])
    (fun x => (hball _ (hq _)).2.1.2 ((hax _ 1).trans (by simp)))
    fun x => (hball _ (hq _)).2.2.2.1
  obtain ⟨σb, hσb⟩ := exists_sign_angle hf' (κ := fun y : ℝ => κ !₂[0, y, 0])
    (hκs.continuous.comp (by fun_prop)) (fun x y h => by simpa using (hκi _ _ h).2)
    (by rw [show (!₂[0, 0, 0] : E3) = 0 by ext i; fin_cases i <;> simp, hκ0, heq])
    (fun x => (hball _ (hq _)).2.2.1.2 ((hax _ 0).trans (by simp)))
    fun x => (hball _ (hq _)).2.2.2.2
  -- the flip that keeps the orientation
  obtain ⟨b, hb⟩ : ∃ b : ℤˣ, (Manifold.Orientation.euclidean 3).Preserves o
      (ψ ∘ axisFlip σa b) := by
    have hdet : ∀ b, LinearMap.det ((axisFlip σa b).toLinearEquiv : E3 →ₗ[ℝ] E3) =
        ((σa : ℤ) : ℝ) * ((b : ℤ) : ℝ) := det_axisFlip σa
    have hψo := Manifold.Orientation.preserves_comap o ψ (hψs.of_le (by simp)) hψd
    have key : ∀ b : ℤˣ, (Manifold.Orientation.euclidean 3).Preserves
        (o.comap ψ (hψs.of_le (by simp)) hψd) (axisFlip σa b) →
        (Manifold.Orientation.euclidean 3).Preserves o (ψ ∘ axisFlip σa b) := fun b hb v =>
      Manifold.Orientation.PreservesAt.comp (hψo _) (hb v)
        (hψs.mdifferentiable (by simp) _)
        ((axisFlip σa b).toContinuousLinearMap.contMDiff.mdifferentiable
          (n := 1) one_ne_zero v)
    rcases Manifold.Orientation.eq_euclidean_or_eq_neg (o.comap ψ (hψs.of_le (by simp)) hψd) with h | h
    · refine ⟨σa, key _ ?_⟩
      rw [h, Manifold.Orientation.euclidean_preserves_continuousLinearEquiv_iff, hdet]
      rcases Int.units_eq_one_or σa with rfl | rfl <;> norm_num
    · refine ⟨-σa, key _ ?_⟩
      rw [h]
      refine (Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff _).2 ?_
      rw [hdet]
      rcases Int.units_eq_one_or σa with rfl | rfl <;> norm_num
  have hC0 : ∀ {φ : Circle → X}, IsEmbedding φ → IsEmbedding (fun u => C (φ u, 0)) ∧
      range (fun u => C (φ u, 0)) ⊆ H₁ ∩ H₂ := fun {φ} hφ => by
    refine ⟨(Continuous.isClosedEmbedding (hC.contMDiff.continuous.comp
      (hφ.continuous.prodMk continuous_const)) fun u v h => ?_).isEmbedding, ?_⟩
    · exact hφ.injective (Prod.ext_iff.1 (hinj h)).1
    · rintro _ ⟨u, rfl⟩
      exact ⟨(h₁ _ _).2 le_rfl, (h₂ _ _).2 le_rfl⟩
  refine ⟨σb * b, ⟨inferInstance, g, hs⟩, (hC0 hf).1, (hC0 hf').1, (hC0 hf).2, (hC0 hf').2,
    ψ ∘ axisFlip σa b, hψs.comp (axisFlip σa b).toContinuousLinearMap.contMDiff,
    hψi.comp (axisFlip σa b).injective, hb, ?_, ?_, fun v => ?_, fun v => ?_,
    fun x => ?_, fun y => ?_⟩
  · simp [ψ, hκ0]
  · simp [ψ, hκ0, heq]
  · simp [ψ, h₁, axisFlip_apply]
  · simp [ψ, h₂, axisFlip_apply]
  · obtain ⟨θ, hθ, hsgn, hκθ⟩ := hσa (((σa : ℤ) : ℝ) * x)
    refine ⟨θ, hθ, ?_, ?_⟩
    · rcases Int.units_eq_one_or σa with rfl | rfl <;> simpa using hsgn
    · have hv : axisFlip σa b !₂[x, 0, 0] = !₂[((σa : ℤ) : ℝ) * x, 0, 0] := by
        simp [axisFlip_apply]
      simp only [comp_apply, hv, ψ]
      rw [hκθ]
      simp
  · obtain ⟨θ, hθ, hsgn, hκθ⟩ := hσb (((b : ℤ) : ℝ) * y)
    refine ⟨θ, hθ, ?_, ?_⟩
    · rcases Int.units_eq_one_or σb with rfl | rfl <;>
        rcases Int.units_eq_one_or b with rfl | rfl <;> simpa using hsgn
    · have hv : axisFlip σa b !₂[0, y, 0] = !₂[0, ((b : ℤ) : ℝ) * y, 0] := by
        simp [axisFlip_apply]
      simp only [comp_apply, hv, ψ]
      rw [hκθ]
      simp

end FloerAnalysis.Diag

end
