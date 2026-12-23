/-
Heights lowered by one about the legs of a finger.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.WindowMaps

/-!
# Lowering the legs

About the two vertical lines through the legs space is moved down by `1` near the heights from
`0` to `1`, fixing everything outside a compact set below height `5`.  Through the window of an
outgoing collar this acts on a cobordism, away from the points which it would push out at the
end.

## Main results

* `DGGPR.Finger.exists_legShift`: the shift of space, `DGGPR.Finger.legShift`.
* `DGGPR.Finger.Site.isLocalDiffeomorphAt_outWindow`: the window is a parametrisation at positive
  heights, reversing the orientation.
* `DGGPR.Finger.Site.exists_windowShift`: the shift acting on a cobordism.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB Set Filter Function Manifold

noncomputable section

universe u

namespace DGGPR.Finger

/-- An increasing change of height which fixes the heights up to `-6` and from `3` on, and raises
those between `-3` and `1` by `1`. -/
theorem exists_raise :
    ∃ G : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, StrictMono G ∧ (∀ t, 0 < deriv G t) ∧
      (∀ t, t ≤ -6 → G t = t) ∧ (∀ t ∈ Icc (-3 : ℝ) 1, G t = t + 1) ∧
      ∀ t, 3 ≤ t → G t = t := by
  obtain ⟨G₁, hm₁, hd₁, hl₁, hr₁, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := -6) (b := -3) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := 1) (by norm_num) one_pos one_pos
    (by norm_num)
  obtain ⟨G₂, hm₂, hd₂, hl₂, hr₂, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := 2) (b := 4) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := -1) (by norm_num) one_pos one_pos
    (by norm_num)
  refine ⟨G₁.trans G₂, fun a b h => hm₂ (hm₁ h), fun t => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · have h : ∀ (f : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (s : ℝ), HasDerivAt f (deriv f s) s := fun f s =>
      (f.contMDiff.contDiff.differentiable (by simp) s).hasDerivAt
    rw [show deriv (G₁.trans G₂) t = deriv G₂ (G₁ t) * deriv G₁ t from
      ((h G₂ _).comp t (h G₁ t)).deriv]
    exact mul_pos (hd₂ _) (hd₁ _)
  · show G₂ (G₁ t) = t
    rw [hl₁ t ht, hl₂ _ (by linarith)]
    ring
  · show G₂ (G₁ t) = t + 1
    rw [hr₁ t ht.1, hl₂ _ (by linarith [ht.2])]
    ring
  · show G₂ (G₁ t) = t
    rw [hr₁ t (by linarith), hr₂ _ (by linarith)]
    ring

/-- The neighbourhood of a leg on which the shift is a shift of the heights alone. -/
def nearLeg (top : Bool) : Set E3 :=
  {p | |p 0| < 1 / 4 ∧ |p 1 - outward top| < 1 / 10}

theorem isOpen_nearLeg (top : Bool) : IsOpen (nearLeg top) :=
  (isOpen_Iio.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.abs).inter
    (isOpen_Iio.preimage (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.sub
      continuous_const).abs))

theorem leg_mem_nearLeg (top : Bool) (u : ℝ) : !₂[0, outward top, u] ∈ nearLeg top := by
  simp [nearLeg]

/-- **The shift of space.**  It keeps the plane coordinates, fixes the points outside a compact
set below height `4` and near the legs changes the height alone, lowering `1` to `0`. -/
theorem exists_legShift :
    ∃ (S : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (K : Set E3) (g : ℝ → ℝ), IsCompact K ∧
      (∀ p ∈ K, p 2 ≤ 3) ∧ (∀ p ∉ K, S p = p) ∧ (∀ p, 0 < (fderiv ℝ S p).det) ∧
      StrictMono g ∧ g 1 = 0 ∧ (∀ u, 3 ≤ u → g u = u) ∧ (∀ u, 0 < deriv g u) ∧
      ContDiff ℝ ∞ g ∧ Surjective g ∧
      (∀ top, ∀ p ∈ nearLeg top, S p = !₂[p 0, p 1, g (p 2)]) ∧
      ∀ top, ∀ p ∈ nearLeg top, fderiv ℝ S p acrossDir = acrossDir := by
  obtain ⟨G, hGm, hGd, hGl, hG1, hGr⟩ := exists_raise
  obtain ⟨χ, hχs, hχ, hχ1, hχ0, -⟩ := Canon.exists_plateau (a' := -1 / 2) (a := -1 / 4)
    (b := 1 / 4) (b' := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨ψ, hψs, hψ, hψ1, hψ0, -⟩ := Canon.exists_plateau (a' := 1 / 4) (a := 3 / 4)
    (b := 5 / 4) (b' := 2) (by norm_num) (by norm_num)
  have hGs : ContDiff ℝ ∞ G := G.contMDiff.contDiff
  set w : E3 → ℝ := fun q => χ (q 0) * ψ (q 1 * q 1) * (G (q 2) - q 2) with hw
  have hws : ContDiff ℝ ∞ w := by fun_prop
  set K : Set E3 := {q | |q 0| ≤ 1 / 2 ∧ |q 1| ≤ 2 ∧ q 2 ∈ Icc (-6 : ℝ) 3} with hKdef
  have hK : IsCompact K := by
    convert (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.2
      (isCompact_univ_pi (s := ![Icc (-(1 / 2)) (1 / 2), Icc (-2) 2, Icc (-6 : ℝ) 3])
        (Fin.forall_fin_succ.2 ⟨isCompact_Icc, Fin.forall_fin_two.2 ⟨isCompact_Icc, isCompact_Icc⟩⟩))
    ext p
    simp [K, Fin.forall_fin_succ, abs_le]
  have hoff : ∀ q ∉ K, w q = 0 := fun q hq => by
    simp only [K, mem_ofPred_eq, not_and_or, not_le, lt_abs] at hq
    rcases hq with h | h | h
    · simp [hw, hχ0 (q 0) (by rcases h with h | h <;> [right; left] <;> linarith)]
    · simp [hw, hψ0 (q 1 * q 1) (Or.inr (by rcases h with h | h <;> nlinarith))]
    · rcases not_and_or.1 h with h | h
      · simp [hw, hGl (q 2) (by linarith)]
      · simp [hw, hGr (q 2) (by linarith)]
  have hwc : HasCompactSupport w := HasCompactSupport.intro hK hoff
  have hwK : tsupport w ⊆ K := closure_minimal (fun q hq => by_contra fun h => hq (hoff q h))
    hK.isClosed
  have hline : ∀ q, HasDerivAt (fun s : ℝ => w (q + s • EuclideanSpace.single 2 1))
      (fderiv ℝ w q (EuclideanSpace.single 2 1)) 0 := fun q => by
    have h1 : HasDerivAt (fun s : ℝ => q + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 := by
      simpa using
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add q
    exact (hws.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
  obtain ⟨E, hE, hEd, hEfix⟩ := exists_axisDiffeomorph 2 hws hwc fun q => by
    have h : fderiv ℝ w q (EuclideanSpace.single 2 1) =
        χ (q 0) * ψ (q 1 * q 1) * (deriv G (q 2) - 1) := by
      refine (hline q).unique ?_
      have e : (fun s : ℝ => w (q + s • EuclideanSpace.single 2 1)) =
          fun s => χ (q 0) * ψ (q 1 * q 1) * (G (q 2 + s) - (q 2 + s)) := by
        funext s
        simp [hw]
      rw [e]
      simpa using ((((hGs.differentiable (by simp) (q 2 + 0)).hasDerivAt.comp_const_add (q 2) 0)).sub
        ((hasDerivAt_id' (0 : ℝ)).const_add (q 2))).const_mul (χ (q 0) * ψ (q 1 * q 1))
    rw [h]
    have h01 : χ (q 0) * ψ (q 1 * q 1) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (hχ _).1 (hψ _).1, mul_le_one₀ (hχ _).2 (hψ _).1 (hψ _).2⟩
    rcases h01.2.eq_or_lt with h1 | h1
    · rw [h1]; linarith [hGd (q 2)]
    · nlinarith [mul_nonneg h01.1 (hGd (q 2)).le]
  have hdetS : ∀ p, 0 < (fderiv ℝ E.symm p).det := fun p => by
    have h := fderiv_comp p (E.contDiff.differentiable (by simp) (E.symm p))
      (E.symm.contDiff.differentiable (by simp) p)
    rw [show (⇑E ∘ ⇑E.symm) = id from funext E.apply_symm_apply, fderiv_id] at h
    have h' : (fderiv ℝ E (E.symm p)).det * (fderiv ℝ E.symm p).det = 1 :=
      (LinearMap.det_comp _ _).symm.trans
        ((congrArg (fun L : E3 →L[ℝ] E3 => L.det) h).symm.trans LinearMap.det_id)
    exact (pos_iff_pos_of_mul_pos (h'.symm ▸ one_pos)).1 (hEd _)
  have hplateau : ∀ top, ∀ p ∈ nearLeg top, E.symm p = !₂[p 0, p 1, G.symm (p 2)] := by
    intro top p hp
    have hχp : χ (p 0) = 1 := hχ1 _ ⟨by linarith [(abs_lt.1 hp.1).1], (abs_lt.1 hp.1).2.le⟩
    have hψp : ψ (p 1 * p 1) = 1 := hψ1 _ (by
      obtain ⟨a1, a2⟩ := abs_lt.1 hp.2
      cases top <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at a1 a2 <;>
        exact ⟨by nlinarith, by nlinarith⟩)
    have he : E !₂[p 0, p 1, G.symm (p 2)] = p := by
      rw [hE]
      ext i
      fin_cases i <;> simp [hw, hχp, hψp, G.apply_symm_apply]
    calc E.symm p = E.symm (E !₂[p 0, p 1, G.symm (p 2)]) := by rw [he]
      _ = _ := E.symm_apply_apply _
  refine ⟨E.symm, K, G.symm, hK, fun p hp => hp.2.2.2, fun p hp => ?_, hdetS,
    fun a b h => hGm.lt_iff_lt.1 (by simpa using h), ?_, fun u hu => ?_, fun u => ?_,
    G.symm.contMDiff.contDiff, G.symm.surjective, hplateau, fun top p hp => ?_⟩
  · conv_lhs => rw [← hEfix p fun h => hp (hwK h)]
    exact E.symm_apply_apply p
  · refine hGm.injective ?_
    rw [G.apply_symm_apply, hG1 0 ⟨by norm_num, by norm_num⟩, zero_add]
  · refine hGm.injective ?_
    rw [G.apply_symm_apply, hGr u hu]
  · have h := (hGs.differentiable (by simp) (G.symm u)).hasDerivAt.comp u
      (G.symm.contMDiff.contDiff.differentiable (by simp) u).hasDerivAt
    rw [show (⇑G ∘ ⇑G.symm) = id from funext G.apply_symm_apply] at h
    exact (pos_iff_pos_of_mul_pos ((h.unique (hasDerivAt_id u)).symm ▸ one_pos)).1 (hGd _)
  · have hev : (fun s : ℝ => E.symm (p + s • acrossDir)) =ᶠ[𝓝 0]
        fun s => E.symm p + s • acrossDir := by
      have hc : Continuous fun s : ℝ => p + s • acrossDir := by fun_prop
      filter_upwards [hc.continuousAt.preimage_mem_nhds
        ((isOpen_nearLeg top).mem_nhds (by simpa using hp))] with s hs
      rw [hplateau top _ hs, hplateau top p hp]
      ext i
      fin_cases i <;> simp [acrossDir]
    have h1 : HasDerivAt (fun s : ℝ => p + s • acrossDir) acrossDir 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const acrossDir).const_add p
    exact ((E.symm.contDiff.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1
      (by simp)).unique ((((hasDerivAt_id (0 : ℝ)).smul_const acrossDir).const_add
        (E.symm p)).congr_of_eventuallyEq hev |>.congr_deriv (one_smul ℝ _))

/-- The shift of space which lowers the legs. -/
def legShift : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3 :=
  exists_legShift.choose

/-- A compact set outside which the shift is the identity. -/
def legSupport : Set E3 :=
  exists_legShift.choose_spec.choose

/-- The change of height along the legs. -/
def lower : ℝ → ℝ :=
  exists_legShift.choose_spec.choose_spec.choose

theorem isCompact_legSupport : IsCompact legSupport :=
  exists_legShift.choose_spec.choose_spec.choose_spec.1

theorem height_le_of_mem_legSupport {p : E3} (hp : p ∈ legSupport) : p 2 ≤ 3 :=
  exists_legShift.choose_spec.choose_spec.choose_spec.2.1 p hp

theorem legShift_of_notMem {p : E3} (hp : p ∉ legSupport) : legShift p = p :=
  exists_legShift.choose_spec.choose_spec.choose_spec.2.2.1 p hp

theorem det_fderiv_legShift_pos (p : E3) : 0 < (fderiv ℝ legShift p).det :=
  exists_legShift.choose_spec.choose_spec.choose_spec.2.2.2.1 p

theorem strictMono_lower : StrictMono lower :=
  exists_legShift.choose_spec.choose_spec.choose_spec.2.2.2.2.1

theorem lower_one : lower 1 = 0 :=
  exists_legShift.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1

theorem lower_of_le {u : ℝ} (hu : 3 ≤ u) : lower u = u :=
  exists_legShift.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1 u hu

theorem deriv_lower_pos (u : ℝ) : 0 < deriv lower u :=
  exists_legShift.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1 u

theorem contDiff_lower : ContDiff ℝ ∞ lower :=
  exists_legShift.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.1

theorem surjective_lower : Surjective lower :=
  exists_legShift.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.1

theorem legShift_of_mem_nearLeg {top : Bool} {p : E3} (hp : p ∈ nearLeg top) :
    legShift p = !₂[p 0, p 1, lower (p 2)] :=
  exists_legShift.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.1 top p hp

theorem fderiv_legShift_acrossDir {top : Bool} {p : E3} (hp : p ∈ nearLeg top) :
    fderiv ℝ legShift p acrossDir = acrossDir :=
  exists_legShift.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2 top p hp

/-- The shift along a leg. -/
theorem legShift_leg (top : Bool) (u : ℝ) :
    legShift !₂[0, outward top, u] = !₂[0, outward top, lower u] := by
  rw [legShift_of_mem_nearLeg (leg_mem_nearLeg top u)]
  simp

/-- The first coordinates of space. -/
def planeIncl : E2 →L[ℝ] E3 :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 1 1)

theorem smul_add_planeIncl_planePart (p : E3) :
    p 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) + planeIncl (planePart p) = p := by
  ext i
  fin_cases i <;> simp [planeIncl]

variable {C : Type u} {R S : DecoratedSurface C} (σ : Site S) (W : BordismB R.surface S.surface)

namespace Site

/-- **The window of the collar at positive heights**: a parametrisation, reversing the
orientation. -/
theorem isLocalDiffeomorphAt_outWindow {p : E3} (hp : 0 < p 2) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ (σ.outWindow W) p ∧
      (Manifold.Orientation.euclidean 3).PreservesAt (-W.orientation) (σ.outWindow W) p := by
  have hloc : ∀ p : E3, 0 < p 2 →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ (σ.outWindow W) p := by
    intro p hp
    have hsmooth : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ (σ.outWindow W) q := by
      filter_upwards [(isOpen_Ioi.preimage
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mem_nhds hp] with q hq
      refine (W.isLocalDiffeomorph_outCollar.contMDiff.contMDiffAt).comp q
        (ContMDiffAt.prodMk ?_ (σ.contMDiff_plane.comp planePart.contDiff.contMDiff).contMDiffAt)
      rw [contMDiffAt_iff_halfLineCoord_comp]
      refine (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contMDiff.contMDiffAt
        |>.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioi.preimage
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mem_nhds hq] with r hr
      exact halfLineCoord_mk_of_nonneg (le_of_lt hr)
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint hsmooth ?_
    -- a left inverse near the point
    have hpl := σ.isLocalDiffeomorph_plane (planePart p)
    set x : EuclideanHalfSpace 1 × S.surface.carrier :=
      (halfLineMk (p 2), σ.plane (planePart p))
    have hc := W.isLocalDiffeomorph_outCollar x
    set r : EuclideanHalfSpace 1 × S.surface.carrier → E3 := fun q =>
      halfLineCoord q.1 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
        planeIncl (hpl.localInverse q.2)
    have hr : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡 3) r x := by
      have h1 : ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ) ∞ (fun q => halfLineCoord q.1) x :=
        (contMDiff_halfLineCoord.comp contMDiff_fst).contMDiffAt
      have h2 : ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡 2) ∞ (fun q => hpl.localInverse q.2) x :=
        (hpl.contmdiffOn_localInverse.contMDiffAt
          (hpl.localInverse.open_source.mem_nhds hpl.localInverse_mem_source)).comp x
            contMDiffAt_snd
      exact ((h1.smul contMDiffAt_const).add
        (planeIncl.contDiff.contMDiff.contMDiffAt.comp x h2)).mdifferentiableAt (by simp)
    have hback : hc.localInverse (σ.outWindow W p) = x :=
      hc.localInverse_left_inv hc.localInverse_mem_target
    have hg : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡 3) (r ∘ hc.localInverse) (σ.outWindow W p) :=
      MDifferentiableAt.comp _ (by rwa [hback]) ((hc.contmdiffOn_localInverse.contMDiffAt
        (hc.localInverse.open_source.mem_nhds hc.localInverse_mem_source)).mdifferentiableAt
          (by simp))
    have hcont : Continuous fun q : E3 => (halfLineMk (q 2), σ.plane (planePart q)) :=
      (continuous_halfLineMk.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).prodMk
        (σ.contMDiff_plane.continuous.comp planePart.continuous)
    have he : (r ∘ hc.localInverse) ∘ σ.outWindow W =ᶠ[𝓝 p] id := by
      filter_upwards [(isOpen_Ioi.preimage
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mem_nhds hp,
        hcont.continuousAt.preimage_mem_nhds
          (hc.localInverse.open_target.mem_nhds hc.localInverse_mem_target),
        planePart.continuous.continuousAt.preimage_mem_nhds
          (hpl.localInverse.open_target.mem_nhds hpl.localInverse_mem_target)] with q hq hq1 hq2
      show r (hc.localInverse (W.outCollar _)) = q
      rw [hc.localInverse_left_inv hq1]
      show halfLineCoord (halfLineMk (q 2)) • _ + planeIncl (hpl.localInverse (σ.plane _)) = q
      rw [halfLineCoord_mk_of_nonneg (show (0 : ℝ) ≤ q 2 from le_of_lt hq),
        hpl.localInverse_left_inv hq2]
      exact smul_add_planeIncl_planePart q
    set A : E3 →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (σ.outWindow W) p
    set B : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] E3 :=
      mfderiv (𝓡∂ (2 + 1)) (𝓡 3) (r ∘ hc.localInverse) (σ.outWindow W p)
    have hBA : ∀ v, B (A v) = v := fun v => by
      have h := he.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
      rw [mfderiv_comp p hg (hsmooth.self_of_nhds.mdifferentiableAt (by simp)), mfderiv_id] at h
      exact congrArg (fun L : E3 →L[ℝ] E3 => L v) h
    have hinj : Injective A := fun v v' h => by rw [← hBA v, h, hBA v']
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (A : E3 →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 + 1)))) rfl).1 hinj⟩
  refine ⟨hloc p hp, ?_⟩
  have hU : IsPreconnected {q : E3 | 0 < q 2} :=
    (convex_halfSpace_gt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap.isLinear)
      0).isPreconnected
  have h0 : (!₂[0, 0, 1 / 2] : E3) ∈ slab := by simp [slab]; norm_num
  exact Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) hU hloc (x₀ := !₂[0, 0, 1 / 2]) h0.1
    (σ.isLocalDiffeomorphAt_and_preservesAt_outWindow W h0).2 hp

/-- **The shift on a cobordism.**  Through the window the shift `T` of space moves the cobordism
away from a closed set `Z` of points which it would push out at the end. -/
theorem exists_windowShift (T : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) {K : Set E3} (hK : IsCompact K)
    (hT : ∀ p ∉ K, T p = p) (hdet : ∀ p, 0 < (fderiv ℝ T p).det) :
    ∃ (Ψ : W.carrier → W.carrier) (Z : Set W.carrier), IsClosed Z ∧
      Z = σ.outWindow W '' (K ∩ {p | 0 ≤ p 2} ∩ {p | p 2 ≤ 0 ∨ T p 2 ≤ 0}) ∧
      (∀ p : E3, 0 ≤ p 2 → Ψ (σ.outWindow W p) = σ.outWindow W (T p)) ∧
      (∀ w ∉ σ.outWindow W '' (K ∩ {p | 0 ≤ p 2}), Ψ =ᶠ[𝓝 w] id) ∧ InjOn Ψ Zᶜ ∧
      ∀ w ∉ Z, ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ Ψ w ∧
        W.orientation.PreservesAt W.orientation Ψ w := by
  classical
  set proj : E3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hproj : ∀ p : E3, proj p = p 2 := fun p => rfl
  have hKc : IsCompact (K ∩ {p : E3 | 0 ≤ p 2}) :=
    hK.inter_right (isClosed_Ici.preimage proj.continuous)
  set Ψ : W.carrier → W.carrier := fun w =>
    if h : ∃ p : E3, 0 ≤ p 2 ∧ σ.outWindow W p = w then σ.outWindow W (T h.choose) else w
  have hΨ : ∀ p : E3, 0 ≤ p 2 → Ψ (σ.outWindow W p) = σ.outWindow W (T p) := fun p hp => by
    have h : ∃ q : E3, 0 ≤ q 2 ∧ σ.outWindow W q = σ.outWindow W p := ⟨p, hp, rfl⟩
    simp only [Ψ, dif_pos h]
    rw [σ.injOn_outWindow W h.choose_spec.1 hp h.choose_spec.2]
  have hfix : ∀ w ∉ σ.outWindow W '' (K ∩ {p | 0 ≤ p 2}), Ψ w = w := fun w hw => by
    by_cases h : ∃ p : E3, 0 ≤ p 2 ∧ σ.outWindow W p = w
    · obtain ⟨p, hp, rfl⟩ := h
      rw [hΨ p hp, hT p fun hK => hw ⟨p, ⟨hK, hp⟩, rfl⟩]
    · simp [Ψ, dif_neg h]
  have hfix' : ∀ w ∉ σ.outWindow W '' (K ∩ {p | 0 ≤ p 2}), Ψ =ᶠ[𝓝 w] id := fun w hw => by
    filter_upwards [(hKc.image (σ.continuous_outWindow W)).isClosed.isOpen_compl.mem_nhds hw]
      with z hz
    exact hfix z hz
  set Z := σ.outWindow W '' (K ∩ {p | 0 ≤ p 2} ∩ {p | p 2 ≤ 0 ∨ T p 2 ≤ 0})
  have hZ : IsClosed Z := ((hKc.inter_right ((isClosed_Iic.preimage proj.continuous).union
    (isClosed_Iic.preimage (proj.continuous.comp T.continuous)))).image
      (σ.continuous_outWindow W)).isClosed
  -- the moved points stay at nonnegative heights
  have hin : ∀ p : E3, 0 ≤ p 2 → σ.outWindow W p ∉ Z →
      0 ≤ T p 2 ∧ (p ∈ K → 0 < p 2 ∧ 0 < T p 2) := by
    intro p hp hpZ
    refine ⟨?_, fun hpK => ?_⟩
    · by_cases hpK : p ∈ K
      · exact le_of_lt (not_le.1 fun h => hpZ ⟨p, ⟨⟨hpK, hp⟩, Or.inr h⟩, rfl⟩)
      · rwa [hT p hpK]
    · exact ⟨not_le.1 fun h => hpZ ⟨p, ⟨⟨hpK, hp⟩, Or.inl h⟩, rfl⟩,
        not_le.1 fun h => hpZ ⟨p, ⟨⟨hpK, hp⟩, Or.inr h⟩, rfl⟩⟩
  refine ⟨Ψ, Z, hZ, rfl, hΨ, hfix', ?_, fun w hw => ?_⟩
  · intro w hw w' hw' e
    by_cases h : ∃ p : E3, 0 ≤ p 2 ∧ σ.outWindow W p = w <;>
      by_cases h' : ∃ p : E3, 0 ≤ p 2 ∧ σ.outWindow W p = w'
    · obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨q, hq, rfl⟩ := h'
      rw [hΨ p hp, hΨ q hq] at e
      rw [T.injective (σ.injOn_outWindow W (hin p hp hw).1 (hin q hq hw').1 e)]
    · obtain ⟨p, hp, rfl⟩ := h
      rw [hΨ p hp] at e
      simp only [Ψ, dif_neg h'] at e
      exact absurd ⟨T p, (hin p hp hw).1, e⟩ h'
    · obtain ⟨p, hp, rfl⟩ := h'
      rw [hΨ p hp] at e
      simp only [Ψ, dif_neg h] at e
      exact absurd ⟨T p, (hin p hp hw').1, e.symm⟩ h
    · simpa [Ψ, dif_neg h, dif_neg h'] using e
  · by_cases hwK : w ∈ σ.outWindow W '' (K ∩ {p | 0 ≤ p 2})
    · obtain ⟨p, ⟨hpK, hp⟩, rfl⟩ := hwK
      obtain ⟨hp0, hTp⟩ := (hin p hp hw).2 hpK
      obtain ⟨hd, hor⟩ := σ.isLocalDiffeomorphAt_outWindow W hp0
      obtain ⟨hd', hor'⟩ := σ.isLocalDiffeomorphAt_outWindow W hTp
      have hTd : MDifferentiableAt (𝓡 3) (𝓡 3) T p := T.mdifferentiable (by simp) p
      have he : Ψ ∘ σ.outWindow W =ᶠ[𝓝 p] σ.outWindow W ∘ T := by
        filter_upwards [(isOpen_Ioi.preimage proj.continuous).mem_nhds hp0] with q hq
        exact hΨ q (le_of_lt hq)
      have hback : hd.localInverse (σ.outWindow W p) = p :=
        hd.localInverse_left_inv hd.localInverse_mem_target
      have hsm : ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ Ψ (σ.outWindow W p) := by
        have hi := hd.contmdiffOn_localInverse.contMDiffAt
          (hd.localInverse.open_source.mem_nhds hd.localInverse_mem_source)
        have h1 : ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞
            (σ.outWindow W ∘ T ∘ hd.localInverse) (σ.outWindow W p) := by
          refine ContMDiffAt.comp _ ?_ ((T.contMDiff.contMDiffAt).comp _ hi)
          rw [Function.comp_apply, hback]
          exact hd'.contMDiffAt
        refine h1.congr_of_eventuallyEq ?_
        have hi' : Tendsto hd.localInverse (𝓝 (σ.outWindow W p)) (𝓝 p) := by
          simpa only [hback] using hi.continuousAt.tendsto
        filter_upwards [hd.localInverse.open_source.mem_nhds hd.localInverse_mem_source,
          hi'.eventually he] with z hz hz'
        exact (congrArg Ψ (hd.localInverse_right_inv hz)).symm.trans hz'
      refine ⟨hsm, ?_⟩
      have hcomp : (Manifold.Orientation.euclidean 3).PreservesAt (-W.orientation)
          (Ψ ∘ σ.outWindow W) p :=
        (Manifold.Orientation.PreservesAt.comp hor'
          (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hdet p))
          (hd'.mdifferentiableAt (by simp)) hTd).congr_of_eventuallyEq he.symm
      exact Manifold.Orientation.preservesAt_neg_neg_iff.1
        (Manifold.Orientation.PreservesAt.of_comp_right hor hcomp (hsm.mdifferentiableAt (by simp))
          (hd.mdifferentiableAt (by simp)))
    · exact ⟨contMDiffAt_id.congr_of_eventuallyEq (hfix' w hwK),
        (W.orientation.preservesAt_id w).congr_of_eventuallyEq (hfix' w hwK).symm⟩

end Site

end DGGPR.Finger

end
