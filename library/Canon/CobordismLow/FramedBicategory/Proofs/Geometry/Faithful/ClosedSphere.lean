import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.PlanarChart
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.Coframe
import Canon.Lemmas.CobordismLow.Winding

/-!
# A sphere has no coframing

In genus zero a closed surface has two plane charts that differ by the inversion in the unit
circle. Along that circle the constant vector of one chart makes two turns in the other, whereas
a coframing makes a loop of vectors that extends over a disc turn no times.

## Main results

* `CobordismLow.not_isCoframing_of_inversion`: no coframing carries two such charts.
* `CobordismLow.EndCapping.nonempty_or_not_hasEulerChar_two`: a connected coframed surface has an
  end or is no sphere.
-/

noncomputable section

open Set Function Filter Bundle Topology
open scoped Manifold ContDiff Real InnerProductSpace

namespace CobordismLow

open Canon

/-- The curve `cos θ + w sin θ` turns with `θ` when `w` is not real. -/
theorem winding_cos_add_sin_ne_zero {w : ℂ} (hw : w.im ≠ 0) {θ : ℝ → ℝ} (hθ : Continuous θ)
    {n : ℤ} (hn : n ≠ 0) (h0 : θ 0 = 0) (h1 : θ 1 = n * (2 * π)) :
    winding (fun t ↦ (Real.cos (θ t) : ℂ) + w * Real.sin (θ t)) 0 1 ≠ 0 := by
  set s : ℝ := if 0 < w.im then 1 else -1
  have hseg : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) * w.im + r * s ≠ 0 := fun r ⟨hr0, hr1⟩ ↦ by
    rcases hw.lt_or_gt with h | h
    · simp only [s, if_neg h.not_gt]
      exact ne_of_lt (by rcases eq_or_lt_of_le hr0 with rfl | h0 <;> nlinarith)
    · simp only [s, if_pos h]
      exact ne_of_gt (by rcases eq_or_lt_of_le hr0 with rfl | h0 <;> nlinarith)
  set c : ℝ → ℝ := fun τ ↦ max 0 (min 1 τ)
  set H : ℝ → ℝ → ℂ := fun τ t ↦ (Real.cos (θ t) : ℂ) +
    ((1 - c τ : ℝ) * w + (c τ : ℝ) * (s * Complex.I)) * Real.sin (θ t)
  have hc : Continuous fun x : ℝ × ℝ ↦ H x.1 x.2 := by
    simp only [H, c]
    fun_prop
  have hne : ∀ τ t, H τ t ≠ 0 := fun τ t h ↦ by
    have him := congrArg Complex.im h
    simp only [H, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.zero_im, mul_zero,
      zero_mul, add_zero, zero_add, mul_one] at him
    have hsin : Real.sin (θ t) = 0 := (mul_eq_zero.1 him).resolve_left
      (hseg _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
    have hre := congrArg Complex.re h
    simp only [H, hsin, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_re,
      Complex.zero_re] at hre
    simpa [hsin, hre] using Real.sin_sq_add_cos_sq (θ t)
  have hloop : ∀ τ, H τ 0 = H τ 1 := fun τ ↦ by
    simp only [H, h0, h1, Real.cos_zero, Real.sin_zero, Real.cos_int_mul_two_pi,
      show Real.sin (n * (2 * π)) = 0 by simpa using Real.sin_int_mul_two_pi_sub 0 n]
  have e0 : (fun t ↦ (Real.cos (θ t) : ℂ) + w * Real.sin (θ t)) = H 0 := funext fun t ↦ by
    simp [H, c]
  rw [e0, ← winding_eq_of_homotopy_loop hc hne hloop 1,
    winding_polar (r := fun _ ↦ 1) (θ := fun t ↦ s * θ t) continuous_const (fun _ ↦ one_pos)
      (by fun_prop) fun t ↦ ?_]
  · simp only [s, h0, h1]
    split_ifs <;> simp [Real.pi_ne_zero, hn]
  · rw [Complex.exp_mul_I]
    simp only [H, c, s]
    split_ifs <;> simp [Complex.ofReal_cos, Complex.ofReal_sin] <;> ring

/-- An injective real-linear image of a circle run twice does not turn zero times. -/
theorem winding_linear_exp_two_ne_zero (L : ℂ →ₗ[ℝ] ℂ) (hL : Injective L) :
    winding (fun t : ℝ ↦ L (-Complex.exp ((2 * π * (2 : ℤ) * t : ℝ) * Complex.I))) 0 1 ≠ 0 := by
  have hp : L 1 ≠ 0 := fun h ↦ one_ne_zero (hL (h.trans L.map_zero.symm))
  set w := L Complex.I / L 1
  have hw : w.im ≠ 0 := fun h ↦ by
    have h1 : L Complex.I = w.re • L 1 := by
      rw [Complex.real_smul, show (w.re : ℂ) = w from (Complex.ext rfl (by simp [h])),
        div_mul_cancel₀ _ hp]
    have h2 : Complex.I = w.re • (1 : ℂ) := hL (by rw [map_smul]; exact h1)
    simpa using congrArg Complex.im h2
  set θ : ℝ → ℝ := fun t ↦ 2 * π * (2 : ℤ) * t
  have e : ∀ t, L (-Complex.exp ((θ t : ℝ) * Complex.I)) =
      -L 1 * ((Real.cos (θ t) : ℂ) + w * Real.sin (θ t)) := fun t ↦ by
    rw [map_neg, show Complex.exp ((θ t : ℝ) * Complex.I) =
      Real.cos (θ t) • (1 : ℂ) + Real.sin (θ t) • Complex.I by
        rw [Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin],
      map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul,
      show L Complex.I = w * L 1 from (div_mul_cancel₀ _ hp).symm]
    ring
  change winding (fun t ↦ L (-Complex.exp ((θ t : ℝ) * Complex.I))) 0 1 ≠ 0
  rw [funext e, winding_const_mul (neg_ne_zero.2 hp) (by fun_prop) fun t h ↦ ?_]
  · exact winding_cos_add_sin_ne_zero hw (by fun_prop) two_ne_zero (by simp [θ])
      (by simp [θ]; ring)
  · have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, mul_zero, zero_add] at him
    have hsin := (mul_eq_zero.1 him).resolve_left hw
    have hre := congrArg Complex.re h
    simp only [hsin, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_re,
      Complex.zero_re] at hre
    simpa [hsin, hre] using Real.sin_sq_add_cos_sq (θ t)

/-- The derivative of the inversion in the unit circle at a point of the circle. -/
theorem hasFDerivAt_unit_inversion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : ‖v‖ = 1) : ∃ D : E →L[ℝ] E,
      HasFDerivAt (fun w : E ↦ (‖w‖ ^ 2)⁻¹ • w) D v ∧ ∀ u, D u = u - (2 * ⟪v, u⟫_ℝ) • v := by
  have h1 : HasFDerivAt (fun w : E ↦ (‖w‖ ^ 2)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((‖v‖ ^ 2) ^ 2)⁻¹)).comp (2 • innerSL ℝ v)) v :=
    (hasFDerivAt_inv (by simp [hv])).comp v (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  refine ⟨_, h1.smul (hasFDerivAt_id v), fun u ↦ ?_⟩
  simp [hv, sub_eq_add_neg, mul_comm]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsManifold (𝓡 2) ∞ Y]

omit [IsManifold (𝓡 2) ∞ Y] in
/-- At the unit circle the differentials of two charts that differ by the inversion differ by the
reflection in the tangent of the circle. -/
theorem tangentMap_eq_of_inversion {ψ d : EuclideanSpace ℝ (Fin 2) → Y}
    (hψ : ContMDiff (𝓡 2) (𝓡 2) ∞ ψ) (hψd : ∀ v, v ≠ 0 → ψ ((‖v‖ ^ 2)⁻¹ • v) = d v)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) (u : EuclideanSpace ℝ (Fin 2)) :
    tangentMap (𝓡 2) (𝓡 2) d ⟨v, u⟩ =
      tangentMap (𝓡 2) (𝓡 2) ψ ⟨v, u - (2 * ⟪v, u⟫_ℝ) • v⟩ := by
  obtain ⟨A, hA, hAu⟩ := hasFDerivAt_unit_inversion hv
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv
  have hev : d =ᶠ[𝓝 v] ψ ∘ fun w ↦ (‖w‖ ^ 2)⁻¹ • w :=
    (eventually_ne_nhds hv0).mono fun w hw ↦ (hψd w hw).symm
  have hfix : (‖v‖ ^ 2)⁻¹ • v = v := by simp [hv]
  have hm : HasMFDerivAt (𝓡 2) (𝓡 2) ψ ((‖v‖ ^ 2)⁻¹ • v) (mfderiv (𝓡 2) (𝓡 2) ψ v) := by
    rw [hfix]
    exact ((hψ v).mdifferentiableAt (by simp)).hasMFDerivAt
  have hd := ((hm.comp (f := fun w : EuclideanSpace ℝ (Fin 2) ↦ (‖w‖ ^ 2)⁻¹ • w) v
    hA.hasMFDerivAt).congr_of_eventuallyEq hev).mfderiv
  have hdv : d v = ψ v := (hev.eq_of_nhds).trans (congrArg ψ hfix)
  refine TotalSpace.ext hdv ?_
  refine heq_of_eq ?_
  change mfderiv (𝓡 2) (𝓡 2) d v u = mfderiv (𝓡 2) (𝓡 2) ψ v (u - (2 * ⟪v, u⟫_ℝ) • v)
  rw [hd, ← hAu]
  rfl

/-- A coframed surface has no two plane charts differing by the inversion in the unit circle. -/
theorem not_isCoframing_of_inversion {ψ d : EuclideanSpace ℝ (Fin 2) → Y}
    (hψ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ψ) (hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d)
    (hψd : ∀ v, v ≠ 0 → ψ ((‖v‖ ^ 2)⁻¹ • v) = d v) (Θ : TangentBundle (𝓡 2) Y → ℂ) :
    ¬IsCoframing Θ := by
  intro hΘ
  have hinj : ∀ {f : EuclideanSpace ℝ (Fin 2) → Y}, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f →
      ∀ p, Injective (mfderiv (𝓡 2) (𝓡 2) f p) := fun hf p ↦
    (bijective_differential (hf p) (by simp)).1
  set P := Θ ∘ tangentMap (𝓡 2) (𝓡 2) ψ
  set D := Θ ∘ tangentMap (𝓡 2) (𝓡 2) d
  have hP : IsCoframing P := hΘ.comp_tangentMap hψ.contMDiff (hinj hψ)
  have hD : IsCoframing D := hΘ.comp_tangentMap hd.contMDiff (hinj hd)
  set z : ℝ → ℂ := fun t ↦ Complex.exp ((2 * π * t : ℝ) * Complex.I)
  set v : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ planeIso (z t)
  set a : EuclideanSpace ℝ (Fin 2) := planeIso 1
  set b : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    planeIso (-Complex.exp ((2 * π * (2 : ℤ) * t : ℝ) * Complex.I))
  have hz : ∀ t, ‖z t‖ = 1 := fun t ↦ Complex.norm_exp_ofReal_mul_I _
  have hv1 : ∀ t, ‖v t‖ = 1 := fun t ↦ by simp [v, hz]
  have hv : Continuous v := planeIso.continuous.comp (by fun_prop)
  have hb : Continuous b := planeIso.continuous.comp (by fun_prop)
  have hcl : v 0 = v 1 := by simp [v, z, Complex.exp_two_pi_mul_I]
  have hbcl : b 0 = b 1 := by
    simp only [b, mul_zero, mul_one, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    congr 2
    rw [show ((2 * π * (2 : ℤ) : ℝ) : ℂ) * Complex.I = (2 : ℤ) * (2 * π * Complex.I) by
      push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  -- the constant vector of the second chart read in the first
  have hab : ∀ t, a - (2 * ⟪v t, a⟫_ℝ) • v t = b t := fun t ↦ by
    have h := Complex.normSq_eq_norm_sq (z t)
    rw [hz, one_pow, Complex.normSq_apply] at h
    simp only [a, b, v, LinearIsometryEquiv.inner_map_map, Complex.inner, ← map_smul, ← map_sub]
    congr 1
    rw [show ((2 * π * (2 : ℤ) * t : ℝ) : ℂ) * Complex.I =
      (2 * π * t : ℝ) * Complex.I + (2 * π * t : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_add]
    change (1 : ℂ) - _ = -(z t * z t)
    generalize z t = x at h ⊢
    apply Complex.ext <;> simp <;> nlinarith
  have key : ∀ t, D ⟨v t, a⟩ = P ⟨v t, b t⟩ := fun t ↦ by
    rw [← hab t]
    exact congrArg Θ (tangentMap_eq_of_inversion hψ.contMDiff hψd (hv1 t) a)
  have hmk : ∀ {X : Type} [TopologicalSpace X] {f g : X → EuclideanSpace ℝ (Fin 2)},
      Continuous f → Continuous g →
      Continuous fun x ↦ (⟨f x, g x⟩ : TangentBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :=
    fun hf hg ↦
    (tangentBundleModelSpaceHomeomorph (𝓡 2)).symm.continuous.comp (hf.prodMk hg)
  have ha : a ≠ 0 := by simp [a]
  have hb0 : ∀ t, b t ≠ 0 := fun t ↦ by simp [b]
  let mk : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      TangentBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2)) := fun x u ↦ ⟨x, u⟩
  -- the loop in the second chart extends over the disc
  have h0 : winding (fun t ↦ D (mk (v t) a)) 0 1 = 0 := by
    have h := winding_eq_of_homotopy_loop (a := (0 : ℝ)) (b := 1)
      (H := fun τ t ↦ D (mk (τ • v t) a))
      (hD.continuous.comp (hmk (continuous_fst.smul (hv.comp continuous_snd)) continuous_const))
      (fun _ _ ↦ hD.ne_zero ha) (fun τ ↦ by rw [hcl]) 1
    simp only [one_smul, zero_smul] at h
    rw [h, winding_const (hD.ne_zero (w := mk 0 a) ha)]
  -- in the first chart it turns twice
  have h1 := winding_eq_of_homotopy_loop (a := (0 : ℝ)) (b := 1)
    (H := fun τ t ↦ P (mk (τ • v t) (b t)))
    (hP.continuous.comp
      (hmk (continuous_fst.smul (hv.comp continuous_snd)) (hb.comp continuous_snd)))
    (fun _ t ↦ hP.ne_zero (hb0 t)) (fun τ ↦ by rw [hcl, hbcl]) 1
  simp only [one_smul, zero_smul] at h1
  rw [show (fun t ↦ P (mk (v t) (b t))) = fun t ↦ D (mk (v t) a) from funext fun t ↦ (key t).symm,
    h0] at h1
  let L : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun x ↦ P ⟨0, planeIso x⟩
      map_add' := fun x y ↦ by rw [map_add]; exact hP.map_add _ _ _
      map_smul' := fun r x ↦ by rw [map_smul]; exact hP.map_smul _ _ _ }
  refine winding_linear_exp_two_ne_zero L ((injective_iff_map_eq_zero L).2 fun x hx ↦ ?_) h1.symm
  exact (map_eq_zero_iff planeIso planeIso.injective).1 (hP.eq_zero _ _ hx)

/-- A connected surface with a coframing has an end or caps to no sphere. -/
theorem EndCapping.nonempty_or_not_hasEulerChar_two [ConnectedSpace Y] {ι : Type}
    (C : EndCapping Y ι) {Θ : TangentBundle (𝓡 2) Y → ℂ} (hΘ : IsCoframing Θ) :
    Nonempty ι ∨ ¬HasEulerChar C.surface.carrier 2 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  swap
  · exact .inl hι
  refine .inr fun hχ ↦ ?_
  have hsurj : Surjective C.incl := range_eq_univ.1 (by simp [C.range_incl, range_eq_empty])
  have : ConnectedSpace C.surface.carrier :=
    hsurj.connectedSpace C.isLocalDiffeomorph_incl.contMDiff.continuous
  set e := C.isLocalDiffeomorph_incl.diffeomorphOfBijective ⟨C.injective_incl, hsurj⟩
  obtain ⟨m, D, -⟩ := StandardSurface.exists_diffeomorph_standardSurface C.surface
  obtain rfl : m = 0 := by
    have := hχ.unique ((StandardSurface.hasEulerChar_surface m).of_homeomorph
      D.toHomeomorph.symm)
    omega
  obtain ⟨ψ, d, hψ, -, hd, -, hψd⟩ :=
    ((StandardSurface.isSurfaceOfType 0).of_homeomorph
      D.toHomeomorph.symm).exists_planeChart_inversion
  exact not_isCoframing_of_inversion hψ hd hψd _ (hΘ.comp_tangentMap e.symm.contMDiff
    (injective_mfderiv_of_leftInverse e.symm.contMDiff e.contMDiff e.apply_symm_apply))

end CobordismLow
