/-
Homotopic framings of a link are carried to one another by isotopies.
-/
import Canon.Lasagna.FramedLink
import Canon.Lemmas.Export.CGP.SphereGluing.TubeIsotopy
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Knot.TubeExistenceCompact
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Homotopies of framings

A framing of a link in a three-manifold is a smooth field along it that is nowhere tangent to it.
If two such fields are joined by a smooth family of them, then an isotopy of the manifold that
keeps every point of the link carries the first field to the second.

In the coordinates of a tube around the link the fields are directions `(a, b)` off the core, and
the isotopy turns the discs by `b` and shears them along the core.

## Main results

* `Checks.FramingHomotopy.exists_diffeomorph`: the isotopy, for a link with a tube.
* `Checks.FramingHomotopy.exists_isMappedTo`: oriented framed links of a closed oriented
  three-manifold with homotopic framings are isotopic.
-/

open Real Knot Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.FramingHomotopy

/-! ### Core families -/

/-- One core family after another. -/
theorem isCoreFamily_comp {Γ Δ : ℝ → ℝ × ℂ → ℝ × ℂ} (hΓ : IsCoreFamily Γ) (hΔ : IsCoreFamily Δ) :
    IsCoreFamily fun u => Γ u ∘ Δ u where
  contDiff := hΓ.contDiff.comp (contDiff_fst.prodMk hΔ.contDiff)
  map_add u t w := by simp only [Function.comp_apply, hΔ.map_add, hΓ.map_add]
  core u t := by simp only [Function.comp_apply, hΔ.core, hΓ.core]
  inj u p q h₂ h₁ := by
    obtain ⟨h₂', h₁'⟩ := hΓ.inj u _ _ h₂ h₁
    exact hΔ.inj u p q h₂' h₁'
  fderiv_inj u p := by
    have hd : ∀ {Θ : ℝ → ℝ × ℂ → ℝ × ℂ}, IsCoreFamily Θ → Differentiable ℝ (Θ u) := fun hΘ =>
      (hΘ.contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    rw [fderiv_comp p (hd hΓ _) (hd hΔ _)]
    exact (hΓ.fderiv_inj u _).comp (hΔ.fderiv_inj u p)

/-- A bounded map of the plane that is the identity to first order at zero. -/
def flatten (C : ℝ) (z : ℂ) : ℂ :=
  ((1 + C ^ 2 * Complex.normSq z)⁻¹ : ℝ) * z

/-- It fixes zero. -/
theorem flatten_zero (C : ℝ) : flatten C 0 = 0 := by simp [flatten]

/-- Its bound. -/
theorem norm_flatten_le (C : ℝ) (z : ℂ) : C * ‖flatten C z‖ ≤ 1 / 2 := by
  have h : 0 < 1 + C ^ 2 * Complex.normSq z := by
    have := Complex.normSq_nonneg z
    positivity
  rw [flatten, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inv_mul_eq_div, mul_div_assoc', div_le_iff₀ h, Complex.normSq_eq_norm_sq]
  nlinarith [sq_nonneg (C * ‖z‖ - 1)]

/-- It is smooth. -/
theorem contDiff_flatten (C : ℝ) : ContDiff ℝ ∞ (flatten C) := by
  have h : ∀ z : ℂ, 1 + C ^ 2 * Complex.normSq z ≠ 0 := fun z => by
    have := Complex.normSq_nonneg z
    positivity
  have h1 : ContDiff ℝ ∞ fun z : ℂ => 1 + C ^ 2 * (z.re * z.re + z.im * z.im) :=
    contDiff_const.add (contDiff_const.mul ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)))
  exact (Complex.ofRealCLM.contDiff.comp (h1.inv h)).mul contDiff_id

/-- Along a line through zero the derivative at zero is the direction of the line. -/
theorem hasDerivAt_flatten (C : ℝ) (z : ℂ) :
    HasDerivAt (fun r : ℝ => flatten C (r * z)) z 0 := by
  have h : (fun r : ℝ => flatten C (r * z)) =
      fun r : ℝ => ((1 + C ^ 2 * (r ^ 2 * Complex.normSq z))⁻¹ * r) • z := by
    funext r
    simp [flatten, Complex.normSq_mul, Complex.normSq_ofReal, pow_two]
    ring
  rw [h]
  have h1 : HasDerivAt (fun r : ℝ => 1 + C ^ 2 * (r ^ 2 * Complex.normSq z)) 0 0 := by
    simpa using (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (Complex.normSq z)).const_mul
      (C ^ 2)).const_add 1
  have h2 := ((h1.inv (by simp)).mul (hasDerivAt_id (0 : ℝ))).smul_const z
  simpa using h2

/-- **Shears along the core.** -/
theorem isCoreFamily_shear {q : ℝ → ℝ → ℂ} (hq : ContDiff ℝ ∞ fun x : ℝ × ℝ => q x.1 x.2)
    (hper : ∀ u t, q u (t + 2 * π) = q u t) {C : ℝ} (hC : ∀ u t, ‖deriv (q u) t‖ ≤ C) :
    IsCoreFamily fun u p => (p.1 + (q u p.1 * flatten C p.2).re, p.2) := by
  have hsm : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ =>
      (x.2.1 + (q x.1 x.2.1 * flatten C x.2.2).re, x.2.2) :=
    ((contDiff_fst.comp contDiff_snd).add (Complex.reCLM.contDiff.comp
      ((hq.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).mul
        ((contDiff_flatten C).comp (contDiff_snd.comp contDiff_snd))))).prodMk
      (contDiff_snd.comp contDiff_snd)
  have hd : ∀ u t (z : ℂ), HasDerivAt (fun s => s + (q u s * flatten C z).re)
      (1 + (deriv (q u) t * flatten C z).re) t := fun u t z => by
    have h1 : HasDerivAt (q u) (deriv (q u) t) t :=
      ((hq.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ ∞ (q u)).differentiable
        (by simp) t).hasDerivAt
    exact (hasDerivAt_id t).add
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h1.mul_const (flatten C z)))
  have hpos : ∀ u t (z : ℂ), 0 < 1 + (deriv (q u) t * flatten C z).re := fun u t z => by
    have h1 : ‖deriv (q u) t * flatten C z‖ ≤ 1 / 2 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hC u t) (norm_nonneg _)).trans (norm_flatten_le C z)
    linarith [neg_abs_le (deriv (q u) t * flatten C z).re, Complex.abs_re_le_norm
      (deriv (q u) t * flatten C z)]
  refine ⟨hsm, fun u t w => ?_, fun u t => ?_, fun u p p' h₂ h₁ => ?_, fun u p => ?_⟩
  · simp only [hper]
    exact Prod.ext (by ring) rfl
  · simp [flatten_zero]
  · obtain ⟨s, z⟩ := p
    obtain ⟨t, z'⟩ := p'
    obtain rfl : z = z' := h₂
    obtain ⟨k, hk⟩ := h₁
    simp only at hk
    have hmono : StrictMono fun s => s + (q u s * flatten C z).re :=
      strictMono_of_deriv_pos fun t => by rw [(hd u t z).deriv]; exact hpos u t z
    have h1 : q u (t + k * (2 * π)) = q u t := (show Function.Periodic (q u) (2 * π) from
      hper u).int_mul k t
    refine ⟨rfl, k, ?_⟩
    have := hmono.injective (a₁ := s) (a₂ := t + k * (2 * π)) (by simp only [h1]; linarith)
    linarith
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    set f : ℝ × ℂ → ℝ × ℂ := fun p => (p.1 + (q u p.1 * flatten C p.2).re, p.2)
    have hf : HasFDerivAt f (fderiv ℝ f p) p :=
      ((hsm.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ ∞ f).differentiable
        (by simp) p).hasFDerivAt
    have h2 : v.2 = 0 := by
      have e := congrArg (fun A : ℝ × ℂ →L[ℝ] ℂ => A v) (hf.snd.unique hasFDerivAt_snd)
      exact e.symm.trans (congrArg Prod.snd hv)
    have h1 : HasDerivAt (fun r : ℝ => p + r • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    have h3 := (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hf.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp))
    have h4 : HasDerivAt (fun r : ℝ => p.1 + r * v.1) v.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
    have h5 := (hd u p.1 p.2).scomp_of_eq (0 : ℝ) h4 (by simp)
    have h6 := h3.unique (h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by
      simp [f, h2]))
    rw [hv] at h6
    refine Prod.ext ?_ h2
    exact (mul_eq_zero.1 h6.symm).resolve_right (hpos u p.1 p.2).ne'

/-- The derivatives of a smooth family of periodic functions that is constant outside the unit
interval of the parameter are bounded. -/
theorem exists_norm_deriv_le {q : ℝ → ℝ → ℂ} (hq : ContDiff ℝ ∞ fun x : ℝ × ℝ => q x.1 x.2)
    (hper : ∀ u t, q u (t + 2 * π) = q u t)
    (hproj : ∀ u, q (projIcc (0 : ℝ) 1 zero_le_one u) = q u) : ∃ C, ∀ u t, ‖deriv (q u) t‖ ≤ C := by
  have hd : ∀ u t, deriv (q u) t = fderiv ℝ (fun x : ℝ × ℝ => q x.1 x.2) (u, t) (0, 1) :=
    fun u t => ((hq.differentiable (by simp) (u, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))).deriv
  have hc : Continuous fun x : ℝ × ℝ => deriv (q x.1) x.2 := by
    simp only [hd]
    exact (hq.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun u t => ?_⟩
  have hpd : Function.Periodic (deriv (q u)) (2 * π) := fun s => by
    rw [← deriv_comp_add_const, funext (hper u)]
  obtain ⟨s, hs, hst⟩ := hpd.exists_mem_Ico₀ (by positivity) t
  rw [hst, ← hproj u]
  exact hC (_, s) ⟨(projIcc (0 : ℝ) 1 zero_le_one u).2, hs.1, hs.2.le⟩

/-- **A path of directions off the core** is followed by a core family. -/
theorem exists_isCoreFamily_of_coordinates {c : ℝ × ℝ → ℝ × ℂ} (hc : ContDiff ℝ ∞ c)
    (hper : ∀ u t, c (u, t + 2 * π) = c (u, t))
    (h0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, (c (u, t)).2 ≠ 0) :
    ∃ Γ : ℝ → ℝ × ℂ → ℝ × ℂ, IsCoreFamily Γ ∧
      (∀ t, HasDerivAt (fun r : ℝ => Γ 0 (t, (r : ℂ))) (c (0, t)) 0) ∧
        ∀ t, HasDerivAt (fun r : ℝ => Γ 1 (t, (r : ℂ))) (c (1, t)) 0 := by
  let φ := Real.smoothTransition
  have hφ : ∀ u, φ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let b : ℝ → ℝ → ℂ := fun u t => (c (φ u, t)).2
  let q : ℝ → ℝ → ℂ := fun u t => ((c (φ u, t)).1 : ℂ) / b u t
  have hcφ : ContDiff ℝ ∞ fun x : ℝ × ℝ => c (φ x.1, x.2) :=
    hc.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hb : ContDiff ℝ ∞ fun x : ℝ × ℝ => b x.1 x.2 := contDiff_snd.comp hcφ
  have hb0 : ∀ u t, b u t ≠ 0 := fun u t => h0 _ (hφ u) t
  have hq : ContDiff ℝ ∞ fun x : ℝ × ℝ => q x.1 x.2 := by
    simp only [q, div_eq_mul_inv]
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp hcφ)).mul
      (hb.inv fun x => hb0 x.1 x.2)
  have hbp : ∀ u t, b u (t + 2 * π) = b u t := fun u t => by simp only [b, hper]
  have hqp : ∀ u t, q u (t + 2 * π) = q u t := fun u t => by simp only [q, b, hper]
  obtain ⟨C, hC⟩ := exists_norm_deriv_le hq hqp fun u => by
    simp only [q, b, φ, Real.smoothTransition.projIcc]
  have key : ∀ u t, HasDerivAt (fun r : ℝ => ((t + (q u t * flatten C (r * b u t)).re,
      r * b u t) : ℝ × ℂ)) (c (φ u, t)) 0 := fun u t => by
    have h1 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_flatten C (b u t)).const_mul (q u t))).const_add t
    have h2 : HasDerivAt (fun r : ℝ => (r : ℂ) * b u t) (b u t) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (b u t)
    have h3 := h1.prodMk h2
    have e : (Complex.reCLM (q u t * b u t), b u t) = c (φ u, t) := by
      refine Prod.ext ?_ rfl
      simp [q, div_mul_cancel₀ _ (hb0 u t)]
    rw [e] at h3
    exact h3
  refine ⟨_, isCoreFamily_comp (isCoreFamily_shear hq hqp hC)
    (isCoreFamily_of_frame hb (contDiff_const.mul hb) hbp
      (b := fun u t => Complex.I * b u t) (fun u t => by simp only [hbp]) fun u t => ?_),
    fun t => ?_, fun t => ?_⟩
  · have h1 : (starRingEnd ℂ) (b u t) * (Complex.I * b u t) =
        Complex.I * (Complex.normSq (b u t) : ℂ) := by
      rw [← Complex.mul_conj]
      ring
    rw [h1]
    simpa using hb0 u t
  · have := key 0 t
    simp only [φ, Real.smoothTransition.zero] at this
    simpa using this
  · have := key 1 t
    simp only [φ, Real.smoothTransition.one] at this
    simpa using this

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The vectors over a link in the coordinates of a tube. -/
theorem exists_tangentMap_eq (T : Tube L) (i : Fin n) {t : ℝ} {v : TangentBundle (𝓡 3) M}
    (hv : v.proj = L i t) : ∃ c : ℝ × ℂ,
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) ⟨((t, (0 : ℂ)) : ℝ × ℂ), c⟩ = v := by
  obtain ⟨x, v⟩ := v
  obtain rfl : x = T i (t, 0) := hv.trans (T.core i t).symm
  obtain ⟨c, hc⟩ := (T.mfderiv_self_bijective i (t, 0)).2 v
  exact ⟨c, congrArg (Bundle.TotalSpace.mk _) hc⟩

/-- **Coordinates of a field along the core of a tube.** -/
theorem exists_coordinates (T : Tube L) (i : Fin n) {ν : ℝ × ℝ → TangentBundle (𝓡 3) M}
    (hν : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ ν) (hp : ∀ x, (ν x).proj = L i x.2) :
    ∃ c : ℝ × ℝ → ℝ × ℂ, ContDiff ℝ ∞ c ∧
      ∀ x, tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) ⟨((x.2, (0 : ℂ)) : ℝ × ℂ), c x⟩ = ν x := by
  choose c hc using fun x : ℝ × ℝ => exists_tangentMap_eq T i (hp x)
  refine ⟨c, contMDiff_iff_contDiff.1 fun x₀ => ?_, hc⟩
  obtain ⟨Φ, hx₀, hΦ⟩ := T.isLocalDiffeomorphAt_self i (x₀.2, 0)
  have hu : UniqueMDiffOn (𝓡 3) Φ.target := Φ.open_target.uniqueMDiffOn
  have hs := Φ.contMDiffOn_invFun.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hu
  have hmem : ∀ x : ℝ × ℝ, ((x.2, (0 : ℂ)) : ℝ × ℂ) ∈ Φ.source → (ν x).proj ∈ Φ.target :=
    fun x hx => by
      rw [hp, ← T.core, hΦ hx]
      exact Φ.map_source hx
  have hcont : Continuous fun x : ℝ × ℝ => ((x.2, (0 : ℂ)) : ℝ × ℂ) := by fun_prop
  have hev : ∀ᶠ x : ℝ × ℝ in 𝓝 x₀, ((x.2, (0 : ℂ)) : ℝ × ℂ) ∈ Φ.source :=
    hcont.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hx₀)
  have h0 : ContMDiffAt (𝓡 3).tangent 𝓘(ℝ, ℝ × ℂ).tangent ∞
      (tangentMapWithin (𝓡 3) 𝓘(ℝ, ℝ × ℂ) Φ.invFun Φ.target) (ν x₀) :=
    hs.contMDiffAt ((Φ.open_target.preimage (FiberBundle.continuous_proj _ _)).mem_nhds
      (hmem x₀ hx₀))
  have h1 := (contMDiff_snd_tangentBundle_modelSpace (ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (n := ∞)).contMDiffAt.comp
    x₀ (h0.comp x₀ (hν x₀))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hev] with x hx
  have hT : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (x.2, 0) :=
    (T.contMDiff_self i).mdifferentiable (by simp) _
  have hm : T i (x.2, 0) ∈ Φ.target := by
    rw [hΦ hx]
    exact Φ.map_source hx
  have hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) Φ.invFun (T i (x.2, 0)) :=
    (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hm)).mdifferentiableAt (by simp)
  have hid : Φ.invFun ∘ T i =ᶠ[𝓝 (x.2, 0)] id := by
    filter_upwards [Φ.open_source.mem_nhds hx] with y hy
    rw [Function.comp_apply, hΦ hy]
    exact Φ.left_inv hy
  have hd := mfderiv_comp (x.2, (0 : ℂ)) hg hT
  rw [hid.mfderiv_eq, mfderiv_id] at hd
  change c x = (tangentMapWithin (𝓡 3) 𝓘(ℝ, ℝ × ℂ) Φ.invFun Φ.target (ν x)).snd
  rw [← hc x]
  change c x = mfderivWithin (𝓡 3) 𝓘(ℝ, ℝ × ℂ) Φ.invFun Φ.target (T i (x.2, 0))
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (x.2, 0) (c x))
  rw [mfderivWithin_of_isOpen Φ.open_target hm]
  exact congrArg (fun A : ℝ × ℂ →L[ℝ] ℝ × ℂ => A (c x)) hd

/-- The velocity of a curve as the image of the unit vector. -/
theorem tangentMap_curve {γ : ℝ → ℝ × ℂ} {v : ℝ × ℂ} {r : ℝ} (h : HasDerivAt γ v r) :
    tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) γ ⟨r, (1 : ℝ)⟩ = ⟨γ r, v⟩ := by
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) γ r (1 : ℝ) = v := by
    rw [mfderiv_eq_fderiv]
    exact h.deriv
  exact congrArg (Bundle.TotalSpace.mk _) h1

omit [IsManifold (𝓡 3) ∞ M] in
/-- A direction of the solid torus at the core is determined by its image. -/
theorem eq_of_tangentMap_eq (T : Tube L) (i : Fin n) {p c c' : ℝ × ℂ}
    (h : tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) ⟨p, c⟩ = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) ⟨p, c'⟩) :
    c = c' :=
  (T.mfderiv_self_bijective i p).1 (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The images of the directions do not change over a period. -/
theorem tangentMap_add_period (T : Tube L) (i : Fin n) (t : ℝ) (c : ℝ × ℂ) :
    tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) ⟨((t + 2 * π, (0 : ℂ)) : ℝ × ℂ), c⟩ =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) ⟨((t, (0 : ℂ)) : ℝ × ℂ), c⟩ := by
  have e : T i ∘ (fun p => p + (2 * π, 0)) = T i := funext fun ⟨s, w⟩ => by
    simpa using T.periodic i s w
  have hs : HasFDerivAt (fun p : ℝ × ℂ => p + (2 * π, 0)) (ContinuousLinearMap.id ℝ (ℝ × ℂ))
      (t, 0) := (hasFDerivAt_id _).add_const _
  have h := tangentMap_comp_at (I := 𝓘(ℝ, ℝ × ℂ)) (f := fun p : ℝ × ℂ => p + (2 * π, 0))
    (⟨((t, (0 : ℂ)) : ℝ × ℂ), c⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ))
    ((T.contMDiff_self i).mdifferentiable (by simp) _) hs.differentiableAt.mdifferentiableAt
  have h2 : tangentMap 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun p : ℝ × ℂ => p + (2 * π, 0))
      ⟨((t, (0 : ℂ)) : ℝ × ℂ), c⟩ = ⟨((t + 2 * π, (0 : ℂ)) : ℝ × ℂ), c⟩ := by
    have h3 : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun p : ℝ × ℂ => p + (2 * π, 0)) (t, 0) c = c := by
      rw [mfderiv_eq_fderiv, hs.fderiv]
      rfl
    have h4 : ((t, 0) : ℝ × ℂ) + (2 * π, 0) = (t + 2 * π, 0) := by simp
    rw [tangentMap]
    exact (congrArg (Bundle.TotalSpace.mk _) h3).trans (by rw [h4])
  rw [e, h2] at h
  exact h.symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- The directions of the core go to the tangent vectors of the link. -/
theorem tangentMap_core (T : Tube L) (i : Fin n) (t a : ℝ) :
    tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) ⟨((t, (0 : ℂ)) : ℝ × ℂ), ((a, (0 : ℂ)) : ℝ × ℂ)⟩ =
      ⟨L i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ)⟩ := by
  have hγ : HasDerivAt (fun s : ℝ => ((s, (0 : ℂ)) : ℝ × ℂ)) ((1 : ℝ), (0 : ℂ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t 0)
  have e : T i ∘ (fun s : ℝ => ((s, (0 : ℂ)) : ℝ × ℂ)) = L i := funext fun s => T.core i s
  have h := tangentMap_comp_at (I := 𝓘(ℝ, ℝ)) (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)
    ((T.contMDiff_self i).mdifferentiable (by simp) _) hγ.differentiableAt.mdifferentiableAt
  rw [e, tangentMap_curve hγ] at h
  have h1 := eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2
  refine Bundle.TotalSpace.ext (T.core i t) (heq_of_eq ?_)
  have h2 : ((a, 0) : ℝ × ℂ) = a • ((1, 0) : ℝ × ℂ) := by simp
  change mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0) ((a, 0) : ℝ × ℂ) = a • _
  rw [h2]
  exact (map_smul _ a _).trans (congrArg (a • ·) h1.symm)

/-- **Homotopic framings of a link with a tube** are carried to one another by an isotopy that
keeps the points of the link. -/
theorem exists_diffeomorph [T2Space M] (T : Tube L) {ν : ℝ → Fin n → ℝ → TangentBundle (𝓡 3) M}
    (hν : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ fun x : ℝ × ℝ => ν x.1 i x.2)
    (hper : ∀ u i, Function.Periodic (ν u i) (2 * π)) (hproj : ∀ u i t, (ν u i t).proj = L i t)
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t (a : ℝ),
      ν u i t ≠ ⟨L i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ)⟩) :
    ∃ Ξ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsSmoothlyIsotopicRefl Ξ ∧ (∀ i t, Ξ (L i t) = L i t) ∧
      ∀ i t, tangentMap (𝓡 3) (𝓡 3) Ξ (ν 0 i t) = ν 1 i t := by
  choose c hc hcν using fun i => exists_coordinates T i (hν i) fun x => hproj x.1 i x.2
  choose Γ hΓ h0 h1 using fun i => exists_isCoreFamily_of_coordinates (hc i)
    (fun u t => eq_of_tangentMap_eq T i (p := (t, 0)) (by
      rw [← tangentMap_add_period, hcν i (u, t + 2 * π), hcν i (u, t)]
      exact hper u i t))
    fun u hu t hz => hne u hu i t (c i (u, t)).1 (by
      rw [← hcν i (u, t), ← tangentMap_core, ← hz])
  obtain ⟨Ξ, hΞ, hΞΓ⟩ := Export.SphereGluing.exists_isotopicRefl_of_isCoreFamily T hΓ
  refine ⟨Ξ, hΞ, fun i t => ?_, fun i t => ?_⟩
  · have := hΞΓ i (t, 0) (by simp)
    rwa [(hΓ i).core, (hΓ i).core, T.core] at this
  · have hT : MDifferentiable 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) :=
      (T.contMDiff_self i).mdifferentiable (by simp)
    have key : ∀ {γ : ℝ → ℝ × ℂ} {v p : ℝ × ℂ}, HasDerivAt γ v 0 → γ 0 = p →
        tangentMap 𝓘(ℝ, ℝ) (𝓡 3) (T i ∘ γ) ⟨0, (1 : ℝ)⟩ =
          tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) ⟨p, v⟩ := by
      rintro γ v - h rfl
      have h2 := tangentMap_comp_at (I := 𝓘(ℝ, ℝ)) (⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)
        (hT _) h.differentiableAt.mdifferentiableAt
      rwa [tangentMap_curve h] at h2
    have e0 := (key (h0 i t) (by simpa using (hΓ i).core 0 t)).trans (hcν i (0, t))
    have e1 := (key (h1 i t) (by simpa using (hΓ i).core 1 t)).trans (hcν i (1, t))
    have h2 := tangentMap_comp_at (I := 𝓘(ℝ, ℝ)) (g := Ξ) (f := T i ∘ fun r : ℝ => Γ i 0 (t, r))
      (⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) (Ξ.mdifferentiable (by simp) _)
      ((hT _).comp _ (h0 i t).differentiableAt.mdifferentiableAt)
    have hev : Ξ ∘ T i ∘ (fun r : ℝ => Γ i 0 (t, r)) =ᶠ[𝓝 0] T i ∘ fun r : ℝ => Γ i 1 (t, r) := by
      filter_upwards [Icc_mem_nhds (neg_lt_zero.2 one_pos) one_pos] with r hr
      exact hΞΓ i (t, r) (by simpa [abs_le] using hr)
    have h3 : tangentMap 𝓘(ℝ, ℝ) (𝓡 3) (Ξ ∘ T i ∘ fun r : ℝ => Γ i 0 (t, r)) ⟨0, (1 : ℝ)⟩ =
        tangentMap 𝓘(ℝ, ℝ) (𝓡 3) (T i ∘ fun r : ℝ => Γ i 1 (t, r)) ⟨0, (1 : ℝ)⟩ :=
      Bundle.TotalSpace.ext hev.self_of_nhds (heq_of_eq
        (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1) hev.mfderiv_eq))
    exact (congrArg _ e0.symm).trans (h2.symm.trans (h3.trans e1))

/-- **Homotopic fields give isotopic links**: two oriented framed links of a closed oriented
three-manifold that run along one link in the same directions, and whose framings are joined by a
smooth family of nowhere tangent fields, are carried to one another by a diffeomorphism isotopic to
the identity. -/
theorem exists_isMappedTo {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
    (o : Manifold.Orientation (𝓡 3) M)
    (L : Link (𝓡 3) M n) {ν : ℝ → Fin n → ℝ → TangentBundle (𝓡 3) M}
    (hν : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ fun x : ℝ × ℝ => ν x.1 i x.2)
    (hper : ∀ u i, Function.Periodic (ν u i) (2 * π)) (hproj : ∀ u i t, (ν u i t).proj = L i t)
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t (a : ℝ),
      ν u i t ≠ ⟨L i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ)⟩)
    {K K' : Lasagna.OrientedFramedLink (𝓡 3) M}
    (hK : K.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧
      v = ⟨L i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ)⟩})
    (hK' : K'.tangents = K.tangents) (h0 : K.framing = {v | ∃ i t, v = ν 0 i t})
    (h1 : K'.framing = {v | ∃ i t, v = ν 1 i t}) :
    ∃ Ξ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsSmoothlyIsotopicRefl Ξ ∧ K.IsMappedTo Ξ K' := by
  obtain ⟨T⟩ := L.nonempty_tube_of_compactSpace o
  obtain ⟨Ξ, hΞ, hL, hΞν⟩ := exists_diffeomorph T hν hper hproj hne
  have hd : ∀ i t (a : ℝ), tangentMap (𝓡 3) (𝓡 3) Ξ
      ⟨L i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ)⟩ =
        ⟨L i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ)⟩ := fun i t a => by
    have h := tangentMap_comp_at (I := 𝓘(ℝ, ℝ)) (g := Ξ) (f := L i)
      (⟨t, a⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) (Ξ.mdifferentiable (by simp) _)
      ((L.contMDiff i).mdifferentiable (by simp) _)
    have e : tangentMap 𝓘(ℝ, ℝ) (𝓡 3) (L i) ⟨t, a⟩ =
        ⟨L i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ)⟩ := by
      refine congrArg (Bundle.TotalSpace.mk _) ?_
      have h2 : a = a • (1 : ℝ) := by simp
      exact (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t) h2).trans (map_smul _ a _)
    rw [show Ξ ∘ L i = L i from funext (hL i), e] at h
    exact h.symm
  refine ⟨Ξ, hΞ, ?_, ?_⟩
  · rw [hK', hK]
    ext v
    constructor
    · rintro ⟨-, ⟨i, t, a, ha, rfl⟩, rfl⟩
      exact ⟨i, t, a, ha, hd i t a⟩
    · rintro ⟨i, t, a, ha, rfl⟩
      exact ⟨_, ⟨i, t, a, ha, rfl⟩, hd i t a⟩
  · rw [h0, h1]
    ext v
    constructor
    · rintro ⟨-, ⟨i, t, rfl⟩, rfl⟩
      exact ⟨i, t, hΞν i t⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, ⟨i, t, rfl⟩, hΞν i t⟩

end Checks.FramingHomotopy
