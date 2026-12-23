/-
The vector field along the threefold that the almost complex structure and the sheets determine.
-/
import Canon.Lemmas.BareCurves.Brane.Embedding
import Canon.Lemmas.BareCurves.Brane.TubeCovector
import Canon.Lemmas.BareCurves.Brane.TubeRadius
import Canon.Lemmas.BareCurves.Tube.Tori
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLoop

/-!
# The direction of the sheets at both ends of the path

The sheets over the zero section and over the shifted conormal of a knot leave the threefold in the
direction of `J v`, for a vector field `v` along the threefold.  At the start of the path of almost
complex structures `v` is vertical over the ring, and at the end it is the image of the vertical
field of the standard tube.

## Main results

* `BareCurves.slopeStructure_vertical`: the start of the path.
* `BareCurves.exists_structure_tubeMap`: the end of the path.
-/

open KnotContact Manifold Set SkeinCount
open Homfly (shadow vertical)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A point of a thickened surface, moved upwards. -/
theorem exists_vertical_curve {F : Set ℂ} (m : thickening F) : ∃ c : ℝ → thickening F,
    c 0 = m ∧ ∀ s, (c s : R3) = (c 0 : R3) + s • vertical := by
  have h (s : ℝ) : (m : R3) + s • vertical ∈ thickening F := by
    have h1 : shadow ((m : R3) + s • vertical) = shadow (m : R3) := by simp [shadow, vertical]
    exact (show shadow ((m : R3) + s • vertical) ∈ interior F from h1 ▸ m.2)
  exact ⟨fun s => ⟨_, h s⟩, Subtype.ext (by simp), fun s => by simp⟩

/-- The derivative of a map in the vertical direction. -/
theorem hasDerivAt_comp_vertical {F : Set ℂ} {i : thickening F → Phase} {c : ℝ → thickening F}
    (hc : ∀ s, (c s : R3) = (c 0 : R3) + s • vertical)
    (hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Phase) i (c 0)) :
    HasDerivAt (i ∘ c) (mfderiv (𝓡 3) 𝓘(ℝ, Phase) i (c 0) vertical : Phase) 0 := by
  have h1 : HasDerivAt (fun s => (c s : R3)) vertical 0 := by
    rw [funext hc]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (vertical : R3)).const_add (c 0 : R3)
  obtain ⟨A, hA⟩ : ∃ A : R3 →L[ℝ] Phase, A = mfderiv (𝓡 3) 𝓘(ℝ, Phase) i (c 0) := ⟨_, rfl⟩
  have h2 : HasFDerivAt (i ∘ c) (A.comp (ContinuousLinearMap.toSpanSingleton ℝ vertical)) 0 :=
    hA ▸ (hi.hasMFDerivAt.comp 0 (hasMFDerivAt_opens h1)).hasFDerivAt
  have h3 := h2.hasDerivAt
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul, hA] at h3
  exact h3

private theorem single_eq_vertical : EuclideanSpace.single 2 (1 : ℝ) = (vertical : R3) :=
  PiLp.ext fun k => by fin_cases k <;> simp [vertical]

variable {K K₁ : SpaceKnot} {b g φ : ℝ → ℝ} {N N' : ℝ → Space} {β s δ : ℝ}

/-- The threefold over the ring is the shifted conormal. -/
theorem phaseBrane_mem_knotConormal (h : IsConormalFrame K b g N N') {m : thickening phaseRegion}
    (hm : phasePart m ≠ 0) : phaseBrane K b g N N' m ∈ knotConormal K b := by
  rw [phaseBrane, if_neg hm]
  exact ⟨_, by simp [conormalPoint], (inner_conormalPoint_zero h _).2.2⟩

/-- The vertical field of the ring, turned by a flat structure, is the direction of the sheets. -/
theorem slopeStructure_vertical (hK : IsConormalFrame K b g N N') (f : ℝ)
    {m : thickening phaseRegion} (hm : phasePart m ≠ 0)
    (hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Phase) (phaseBrane K b g N N') m) :
    slopeStructure f (mfderiv (𝓡 3) 𝓘(ℝ, Phase) (phaseBrane K b g N N') m vertical) =
      (g (torusCoord 0 m).1 / f) •
        deriv (fun x => conormalPoint K b g N N' x 0 0 (torusCoord 0 m)) 0 := by
  obtain ⟨x, hx⟩ : ∃ x, x = torusCoord 0 (m : R3) := ⟨_, rfl⟩
  have hxm : ringPoint x = m := hx ▸ ringPoint_torusCoord 0 hm
  have h1 : HasDerivAt (fun s : ℝ => phaseBrane K b g N N' (ringPoint (x + s • (0, 1))))
      (mfderiv (𝓡 3) 𝓘(ℝ, Phase) (phaseBrane K b g N N') m vertical : Phase) 0 := by
    have h2 : ringPoint (x + (0 : ℝ) • (0, 1)) = m := by rw [zero_smul, add_zero, hxm]
    have h3 := hasDerivAt_comp_vertical (c := fun s : ℝ => ringPoint (x + s • (0, 1)))
      (i := phaseBrane K b g N N') (fun s => by
        rw [h2, ← hxm]
        refine (coe_torusPoint_add x s).trans ?_
        rw [single_eq_vertical]
        rfl) (by rw [h2]; exact hi)
    rw [h2] at h3
    exact h3
  have h2 : HasDerivAt (fun s : ℝ => phaseBrane K b g N N' (ringPoint (x + s • (0, 1))))
      (0, g x.1 • N x.1) 0 := by
    have h3 : HasDerivAt (fun s : ℝ => (g x.1 * (x.2.re + s)) • N x.1) (g x.1 • N x.1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add x.2.re).const_mul (g x.1)).smul_const (N x.1)
    have h4 := (hasDerivAt_const (0 : ℝ) (K 0 x.1)).prodMk ((h3.add_const
      ((g x.1 * x.2.im) • N' x.1)).add_const ((b x.1 / ‖deriv (K 0) x.1‖ ^ 2) • deriv (K 0) x.1))
    refine h4.congr_of_eventuallyEq (.of_forall fun s => ?_)
    simp [phaseBrane_ringPoint hK, conormalPoint_zero hK]
  have h3 : HasDerivAt (fun c => conormalPoint K b g N N' c 0 0 x) (N x.1, 0) 0 := by
    have h4 : HasDerivAt (fun c : ℝ => K 0 x.1 + c • N x.1) (N x.1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (N x.1)).const_add (K 0 x.1)
    have h5 := h4.prodMk (hasDerivAt_const 0 (conormalPoint K b g N N' 0 0 0 x).2)
    exact h5.congr_of_eventuallyEq (.of_forall fun s => by simp [conormalPoint])
  rw [h1.unique h2, ← hx, h3.deriv]
  simp [slopeStructure, div_eq_inv_mul, smul_smul]

/-- At the end of the path the structure is multiplication by `i` in the coordinates of the tube. -/
theorem IsTubeStructure.apply_fderiv {J : EndoField Phase Phase} {V : Set Phase}
    (hJ : IsTubeStructure K N N' s δ J V) (hδ : IsTubeRadius K N N' δ) (hs : 0 < s) {z : Fin 3 → ℂ}
    (hz : z ∈ tubeDomain δ) (hzV : scaledTube K N N' s z ∈ V) (v : Fin 3 → ℂ) :
    (J (scaledTube K N N' s z) (fderiv ℝ (scaledTube K N N' s) z v) : Phase) =
      fderiv ℝ (scaledTube K N N' s) z (Complex.I • v) := by
  obtain ⟨z', hz', h1, h2⟩ := hJ _ hzV
  have h3 := Prod.ext_iff.1 h1
  have h4 : z' = z := hδ.injOn hz' hz
    (Prod.ext h3.1 (smul_right_injective _ (inv_ne_zero hs.ne') h3.2))
  exact h4 ▸ h2 v

/-- A covector of the zero section, turned upwards in the first coordinate of the fibres. -/
private theorem hasDerivAt_scaledTube_I (hφ : IsParameter K b φ K₁ β) (hN : IsSpaceFrame K N N')
    {z : Fin 3 → ℂ} (h0 : ‖z 0‖ = 1) (h1 : (z 1).im = 0) (h2 : (z 2).im = 0) :
    HasDerivAt (fun x : ℝ => scaledTube K₁ (N ∘ φ) (N' ∘ φ) s (z + x • ![0, Complex.I, 0]))
      (0, s⁻¹ • tubeCovector K N N' (φ (z 0).arg, fun j => (z j.succ).re) 0 ![-1, 0]) 0 := by
  have h3 (x : ℝ) : scaledTube K₁ (N ∘ φ) (N' ∘ φ) s (z + x • ![0, Complex.I, 0]) =
      (tubeBase K N N' (φ (z 0).arg, fun j => (z j.succ).re),
        x • s⁻¹ • tubeCovector K N N' (φ (z 0).arg, fun j => (z j.succ).re) 0 ![-1, 0]) := by
    have h4 : (fun j : Fin 2 => ((z + x • ![0, Complex.I, 0] : Fin 3 → ℂ) j.succ).re) =
        fun j => (z j.succ).re := funext fun j => by fin_cases j <;> simp
    have h5 : (fun j : Fin 2 => -(s⁻¹ * ((z + x • ![0, Complex.I, 0] : Fin 3 → ℂ) j.succ).im)) =
        x • s⁻¹ • ![-1, 0] := funext fun j => by fin_cases j <;> simp [h1, h2, mul_comm]
    rw [hφ.scaledTube_eq hN, h4, h5, smul_tubeCovector, smul_tubeCovector]
    simp [h0]
  rw [funext h3]
  simpa using (hasDerivAt_const (0 : ℝ) _).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const _)

/-- Near the shifted conormal the coordinates of a tube are those of the sheets. -/
private theorem scaledTube_add_single (h : IsConormalFrame K b g N N') (hφ : IsParameter K b φ K₁ β)
    (hs : 0 < s) {z : Fin 3 → ℂ} (h0 : Real.log ‖z 0‖ = s * β) (h1 : (z 1).re = 0)
    (h2 : (z 2).re = 0) {x : ℝ × ℂ}
    (hx : conormalPoint K b g N N' 0 0 0 x = scaledTube K₁ (N ∘ φ) (N' ∘ φ) s z) (c : ℝ) :
    scaledTube K₁ (N ∘ φ) (N' ∘ φ) s (z + c • ![0, 1, 0]) = conormalPoint K b g N N' c 1 0 x := by
  have hN := h.toIsSpaceFrame
  have h3 (c : ℝ) : conormalPoint K b g N N' c 1 0 x = (tubeBase K N N' (x.1, ![c, 0]),
      tubeCovector K N N' (x.1, ![c, 0]) (b x.1) ![g x.1 * x.2.re, g x.1 * x.2.im]) := by
    rw [conormalPoint_one, add_zero]
  have h4 (c : ℝ) : scaledTube K₁ (N ∘ φ) (N' ∘ φ) s (z + c • ![0, 1, 0]) =
      (tubeBase K N N' (φ (z 0).arg, ![c, 0]), tubeCovector K N N' (φ (z 0).arg, ![c, 0])
        (b (φ (z 0).arg)) fun j => -(s⁻¹ * (z j.succ).im)) := by
    have h5 : (fun j : Fin 2 => ((z + c • ![0, 1, 0] : Fin 3 → ℂ) j.succ).re) = ![c, 0] :=
      funext fun j => by fin_cases j <;> simp [h1, h2]
    have h6 : (fun j : Fin 2 => -(s⁻¹ * ((z + c • ![0, 1, 0] : Fin 3 → ℂ) j.succ).im)) =
        fun j => -(s⁻¹ * (z j.succ).im) := funext fun j => by fin_cases j <;> simp
    have h7 : (z + c • ![0, 1, 0] : Fin 3 → ℂ) 0 = z 0 := by simp
    rw [hφ.scaledTube_eq hN, h5, h6, h7, h0, inv_mul_cancel_left₀ hs.ne', ← hφ.mul_deriv,
      mul_div_cancel_right₀ _ (hφ.deriv_pos _).ne']
  have h5 := h4 0
  rw [zero_smul, add_zero, ← hx, show conormalPoint K b g N N' 0 0 0 x =
    conormalPoint K b g N N' 0 1 0 x by simp [conormalPoint], h3 0] at h5
  obtain ⟨h6, h7⟩ := Prod.ext_iff.1 h5
  obtain ⟨k, hk⟩ := (K.injective (i := 0) (j := 0) (by simpa [tubeBase] using h6)).2
  have h8 : x.1 = φ (z 0).arg + k * (2 * Real.pi) := by linarith
  dsimp only at h7
  rw [h8, (tube_add_int_mul hN _ _ _).2.2] at h7
  obtain ⟨h9, h10⟩ := tubeCovector_inj hN (by
    simpa [tubeSpeed] using K.deriv_ne_zero 0 (φ (z 0).arg)) h7
  rw [h4, h3, h8, (tube_add_int_mul hN _ _ _).1, (tube_add_int_mul hN _ _ _).2.2, h9, h10]

/-- The structure at the end of the path, along a curve in the coordinates of the tube. -/
private theorem IsTubeStructure.apply_of_hasDerivAt {J : EndoField Phase Phase} {V : Set Phase}
    (hJ : IsTubeStructure K N N' s δ J V) (hδ : IsTubeRadius K N N' δ) (hs : 0 < s)
    {Z : ℝ → Fin 3 → ℂ} {d : ℝ} {v : Fin 3 → ℂ} (hZ : HasDerivAt Z (d • v) 0)
    (hz : Z 0 ∈ tubeDomain δ) (hzV : scaledTube K N N' s (Z 0) ∈ V) {D D' : Phase}
    (hD : HasDerivAt (fun x => scaledTube K N N' s (Z x)) D 0)
    (hD' : HasDerivAt (fun x : ℝ => scaledTube K N N' s (Z 0 + x • Complex.I • v)) D' 0) :
    (J (scaledTube K N N' s (Z 0)) D : Phase) = d • D' := by
  have h1 := ((hδ.hasFDerivAt_scaledTube s hz).1.differentiableAt (by simp)).hasFDerivAt
  have h2 : D = fderiv ℝ (scaledTube K N N' s) (Z 0) (d • v) :=
    hD.unique (h1.comp_hasDerivAt 0 hZ)
  have h3 : HasDerivAt (fun x : ℝ => Z 0 + x • Complex.I • v) (Complex.I • v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Complex.I • v)).const_add (Z 0)
  have h4 : D' = fderiv ℝ (scaledTube K N N' s) (Z 0) (Complex.I • v) :=
    hD'.unique (HasFDerivAt.comp_hasDerivAt_of_eq 0 h1 h3 (by simp))
  rw [h2, h4, hJ.apply_fderiv hδ hs hz hzV, smul_comm, map_smul]

/-- The heights of the points of the tube grow. -/
private theorem hasDerivAt_height (y : ℝ) : ∃ d > 0,
    HasDerivAt (fun x => (OpenPartialHomeomorph.univUnitBall (y + x) : ℝ)) d 0 := by
  have h1 : 0 < 1 + y ^ 2 := by positivity
  have h2 := Real.sqrt_pos.2 h1
  have h3 : HasDerivAt (fun x : ℝ => x / √(1 + x ^ 2)) (1 / (√(1 + y ^ 2) * (1 + y ^ 2)))
      (y + 0) := by
    rw [add_zero]
    refine ((hasDerivAt_id y).div (((hasDerivAt_pow 2 y).const_add 1).sqrt h1.ne')
      h2.ne').congr_deriv ?_
    simp only [id, one_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    rw [Real.sq_sqrt h1.le]
    ring
  refine ⟨1 / (√(1 + y ^ 2) * (1 + y ^ 2)), by positivity, ?_⟩
  simp only [← div_sqrt_eq]
  exact (h3.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add y)).congr_deriv (mul_one _)

/-- **The direction of the chains at the end of the path** is that of the tube. -/
theorem exists_structure_tubeMap (h : IsConormalFrame K b g N N') (hφ : IsParameter K b φ K₁ β)
    (hs : 0 < s) (hδ : IsTubeRadius K₁ (N ∘ φ) (N' ∘ φ) δ) {J : EndoField Phase Phase}
    {V : Set Phase} (hJ : IsTubeStructure K₁ (N ∘ φ) (N' ∘ φ) s δ J V) {ξ : Space → Space} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hξN : ∀ t c c', |c| < δ₀ → |c'| < δ₀ →
      let η := ξ (K 0 t + c • N t + c' • N' t)
      ⟪η, deriv (K 0) t + c • deriv N t + c' • deriv N' t⟫ = 0 ∧ ⟪η, N t⟫ = -1 ∧ ⟪η, N' t⟫ = 0) :
    ∃ δ₁ > 0, ∀ δ' ∈ Ioo 0 δ₁, range (tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ') ⊆ V →
      ∀ {c : ℝ → thickening tubeRegion}, (∀ x, (c x : R3) = (c 0 : R3) + x • vertical) →
      ∀ m : thickening phaseRegion, phaseBrane K b g N N' m =
        tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ' (tubeBrane (c 0)) → ∀ D : Phase,
      HasDerivAt (fun x => tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ' (tubeBrane (c x))) D 0 → ∃ r : ℝ,
        0 < r ∧ (J (phaseBrane K b g N N' m) D : Phase) =
          r • if phasePart m = 0 then (0, ξ (discPoint m)) else
            deriv (fun x => conormalPoint K b g N N' x 1 0 (torusCoord 0 m)) 0 := by
  obtain ⟨δ₁, hδ₁, hpos, -⟩ := exists_tube_radius h.toIsSpaceFrame
  refine ⟨min δ (min δ₀ δ₁), lt_min hδ.pos (lt_min hδ₀ hδ₁), fun δ' hδ' hV c hc m hm D hD => ?_⟩
  obtain ⟨h1, h2, h3⟩ : δ' < δ ∧ δ' < δ₀ ∧ δ' < δ₁ := by simpa using hδ'.2
  have hs0 (x : ℝ) : shadow (c x : R3) = shadow (c 0 : R3) := by
    rw [hc x]
    simp [shadow, vertical]
  have hs2 (x : ℝ) : (c x : R3) 2 = (c 0 : R3) 2 + x := by
    rw [hc x]
    simp [vertical]
  obtain ⟨d, hd, hdh⟩ := hasDerivAt_height ((c 0 : R3) 2)
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun x =>
    OpenPartialHomeomorph.univUnitBall ((c 0 : R3) 2 + x) := ⟨_, rfl⟩
  rw [← hf] at hdh
  have hV0 := hV (mem_range_self (tubeBrane (c 0)))
  -- The curve in the coordinates of the tube.
  have key {a v : Fin 3 → ℂ} (hZ : ∀ x, tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ' (tubeBrane (c x)) =
      scaledTube K₁ (N ∘ φ) (N' ∘ φ) s (a + (δ' * (f x - f 0)) • v)) (hz : a ∈ tubeDomain δ)
      {D' : Phase} (hD' : HasDerivAt (fun x : ℝ => scaledTube K₁ (N ∘ φ) (N' ∘ φ) s
        (a + x • Complex.I • v)) D' 0) :
      (J (phaseBrane K b g N N' m) D : Phase) = (δ' * d) • D' := by
    have h1 : a + (δ' * (f 0 - f 0)) • v = a := by simp
    have h2 := hJ.apply_of_hasDerivAt hδ hs (Z := fun x => a + (δ' * (f x - f 0)) • v)
      ((((hdh.sub_const (f 0)).const_mul δ').smul_const v).const_add a) (by rwa [h1])
      (by rw [← hZ]; exact hV0) (funext hZ ▸ hD) (by rwa [h1])
    rwa [← hZ, ← hm] at h2
  have hbox (x : thickening tubeRegion) (k : Fin 3) (hk : k ≠ 0) : ‖(tubeBrane x).1 k‖ < 1 := by
    fin_cases k
    exacts [(hk rfl).elim, (tubeBrane x).2.2.1, (tubeBrane x).2.2.2]
  have hpart (hm0 : phasePart m ≠ 0) : (phaseBrane K b g N N' m).2 ≠ 0 := fun h0 => by
    obtain ⟨t, -, h1⟩ := phaseBrane_mem_knotConormal h hm0
    rw [h0, inner_zero_left] at h1
    exact (h.shift_pos t).1.ne h1
  obtain ⟨w, hw⟩ : ∃ w, w = shadow (c 0 : R3) := ⟨_, rfl⟩
  rw [← hw] at hs0
  rcases tubeBrane_apply (c 0) with ⟨h4, -⟩ | ⟨h4, -⟩
  · rw [← hw] at h4
    have h5 (x : ℝ) : (tubeBrane (c x)).1 =
        ![starRingEnd ℂ w / ‖w‖, (f x : ℝ), (8 * ‖w‖ - 3 : ℝ)] := by
      have h6 := ((tubeBrane_apply (c x)).resolve_right fun h => by
        rw [hs0] at h
        linarith [h.1.1, h4.2]).2
      rwa [hs0, hs2, ← congrFun hf x] at h6
    have hn : ‖starRingEnd ℂ w / ‖w‖‖ = 1 := by
      have h6 : ‖w‖ ≠ 0 := by linarith [h4.1]
      simp [h6]
    generalize starRingEnd ℂ w / ‖w‖ = e at h5 hn
    obtain ⟨y, hy⟩ : ∃ y, y = 8 * ‖w‖ - 3 := ⟨_, rfl⟩
    rw [← hy] at h5
    obtain ⟨a, ha⟩ : ∃ a : Fin 3 → ℂ, a = ![e, (δ' * f 0 : ℝ), (δ' * y : ℝ)] := ⟨_, rfl⟩
    have h6 : |δ' * f 0| < δ' ∧ |δ' * y| < δ' := by
      have h6 := hbox (c 0) 1 (by decide)
      have h7 := hbox (c 0) 2 (by decide)
      rw [h5] at h6 h7
      rw [abs_mul, abs_mul, abs_of_pos hδ'.1]
      exact ⟨mul_lt_of_lt_one_right hδ'.1 (by simpa using h6),
        mul_lt_of_lt_one_right hδ'.1 (by simpa using h7)⟩
    have hZ (x : ℝ) : tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ' (tubeBrane (c x)) =
        scaledTube K₁ (N ∘ φ) (N' ∘ φ) s (a + (δ' * (f x - f 0)) • ![0, 1, 0]) := by
      refine congrArg (scaledTube K₁ (N ∘ φ) (N' ∘ φ) s) (funext fun k => ?_)
      rw [h5, ha]
      fin_cases k
      · simp [hn]
      · simp
        ring
      · simp
    have hI : Complex.I • ![0, 1, 0] = (![0, Complex.I, 0] : Fin 3 → ℂ) := by simp
    have h7 := key hZ (by
      rw [ha]
      exact ⟨norm_ne_zero_iff.1 (by simp [hn]), by simpa using h6.1.trans h1,
        by simpa using h6.2.trans h1⟩) (hI ▸ hasDerivAt_scaledTube_I (s := s) hφ h.toIsSpaceFrame
          (by simp [ha, hn]) (by simp [ha]) (by simp [ha]))
    have h8 := hm.trans (hZ 0)
    rw [sub_self, mul_zero, zero_smul, add_zero, hφ.scaledTube_eq h.toIsSpaceFrame] at h8
    obtain ⟨q, hq⟩ : ∃ q : ℝ × (Fin 2 → ℝ), q = (φ (a 0).arg, fun j => (a j.succ).re) := ⟨_, rfl⟩
    have hq' : q.2 = ![δ' * f 0, δ' * y] := by
      rw [hq, ha]
      ext j
      fin_cases j <;> simp
    have h9 : (phaseBrane K b g N N' m).2 = 0 := by
      rw [h8, ha]
      simp [hn, tubeCovector]
    have h10 : phasePart m = 0 := by_contra fun h => hpart h h9
    have h11 : discPoint m = tubeBase K N N' q := by
      have h12 := congrArg Prod.fst h8
      rwa [phaseBrane, if_pos h10, ← hq] at h12
    have h12 : ξ (discPoint m) = tubeCovector K N N' q 0 ![-1, 0] := by
      have h13 (j : Fin 2) : |q.2 j| < δ' := by
        rw [hq']
        fin_cases j
        exacts [h6.1, h6.2]
      obtain ⟨h14, h15, h16⟩ := hξN q.1 (q.2 0) (q.2 1) ((h13 0).trans h2) ((h13 1).trans h2)
      refine (eq_tubeCovector h.toIsSpaceFrame (hpos q ((pi_norm_lt_iff hδ₁).2 fun j =>
        (h13 j).trans h3)).ne' (ξ (discPoint m))).trans ?_
      rw [h11]
      exact congr (congrArg (tubeCovector K N N' q) h14) (by rw [← h15, ← h16]; rfl)
    rw [if_pos h10, h12]
    rw [← hq] at h7
    exact ⟨δ' * d * s⁻¹, mul_pos (mul_pos hδ'.1 hd) (inv_pos.2 hs),
      h7.trans (Prod.ext (by simp) (smul_smul _ _ _))⟩
  · rw [← hw] at h4
    have h5 (x : ℝ) : (tubeBrane (c x)).1 =
        ![2 * w / ‖w‖, -Complex.I * (f x : ℝ), -Complex.I * (2 * ‖w‖ - 3 : ℝ)] := by
      have h6 := ((tubeBrane_apply (c x)).resolve_left fun h => by
        rw [hs0] at h
        linarith [h.1.2, h4.1]).2
      rwa [hs0, hs2, ← congrFun hf x] at h6
    have hn : ‖2 * w / ‖w‖‖ = 2 := by
      have h6 : ‖w‖ ≠ 0 := by linarith [h4.1]
      simp [h6]
    generalize 2 * w / ‖w‖ = e at h5 hn
    obtain ⟨y, hy⟩ : ∃ y, y = 2 * ‖w‖ - 3 := ⟨_, rfl⟩
    rw [← hy] at h5
    obtain ⟨a, ha⟩ : ∃ a : Fin 3 → ℂ, a = ![(2 ^ (s * β / Real.log 2 - 1) : ℝ) * e,
      -Complex.I * (δ' * f 0 : ℝ), -Complex.I * (δ' * y : ℝ)] := ⟨_, rfl⟩
    have hZ (x : ℝ) : tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ' (tubeBrane (c x)) =
        scaledTube K₁ (N ∘ φ) (N' ∘ φ) s (a + (δ' * (f x - f 0)) • ![0, -Complex.I, 0]) := by
      refine congrArg (scaledTube K₁ (N ∘ φ) (N' ∘ φ) s) (funext fun k => ?_)
      rw [h5, ha]
      fin_cases k
      · simp [hn]
      · simp
        ring
      · simp
        ring
    have hI : Complex.I • ![0, -Complex.I, 0] = (![0, 1, 0] : Fin 3 → ℂ) := by simp
    have h0 : Real.log ‖a 0‖ = s * β := by
      have h6 : ‖a 0‖ = 2 ^ (s * β / Real.log 2) := by
        rw [ha, Matrix.cons_val_zero, norm_mul, hn, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Real.rpow_sub_one two_ne_zero,
          div_mul_cancel₀ _ two_ne_zero]
      rw [h6, Real.log_rpow two_pos, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
    have hz : a ∈ tubeDomain δ := by
      refine ⟨fun h6 => ?_, by simpa [ha] using hδ.pos, by simpa [ha] using hδ.pos⟩
      rw [h6, norm_zero, Real.log_zero] at h0
      exact (mul_pos hs hφ.pos).ne h0
    have h8 := hm.trans (hZ 0)
    rw [sub_self, mul_zero, zero_smul, add_zero] at h8
    have h9 : phasePart m ≠ 0 := fun h9 => by
      have h10 := congrArg Prod.snd h8
      rw [phaseBrane, if_pos h9] at h10
      have h11 := ((hδ.snd_eq_zero_iff a hz).1
        ((smul_eq_zero.1 h10.symm).resolve_left (inv_ne_zero hs.ne'))).1
      rw [h11, Real.log_one] at h0
      exact (mul_pos hs hφ.pos).ne h0
    have h10 : conormalPoint K b g N N' 0 0 0 (torusCoord 0 m) =
        scaledTube K₁ (N ∘ φ) (N' ∘ φ) s a := by
      rw [← h8, phaseBrane, if_neg h9]
    have h11 := scaledTube_add_single h hφ hs h0 (by simp [ha]) (by simp [ha]) h10
    refine ⟨δ' * d, mul_pos hδ'.1 hd, ?_⟩
    rw [if_neg h9]
    refine key hZ hz ?_
    rw [hI, ← funext h11]
    refine DifferentiableAt.hasDerivAt ?_
    have h12 := (hδ.hasFDerivAt_scaledTube s hz).1.differentiableAt (by simp)
    exact DifferentiableAt.comp (0 : ℝ) (g := scaledTube K₁ (N ∘ φ) (N' ∘ φ) s)
      (f := fun x : ℝ => a + x • ![0, 1, 0]) (by simpa using h12) (by fun_prop)

end BareCurves
