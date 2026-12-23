/-
Bands narrowed, moved and read as open pieces of the surface.
-/
import Canon.Bridge.Proofs.Waldhausen.Diagonal
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.LevelSurface
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Moving bands

A band whose core lies in an open set on which the zeros of `h` are zeros of `h'` can be narrowed
into a band of `h'` with the same core curve; a diffeomorphism that keeps the zeros carries bands
to bands.  Both keep crossings and null curves.  A band is an open piece of the surface.

## Main results

* `WaldhausenSphere.Band.exists_of_nhds`: a band from a map that embeds a neighbourhood of the
  circle.
* `WaldhausenSphere.Band.exists_of_isOpen`: the narrowed band.
* `WaldhausenSphere.Band.map`: the image of a band.
* `WaldhausenSphere.Band.CrossesOnce.congr`, `WaldhausenSphere.Band.CrossesOnce.map`.
* `WaldhausenSphere.Band.isOpenEmbedding_restrict`: the annulus is open in the surface.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

namespace Band

variable {h h' : N → ℝ}

/-- The parametrisation is smooth at the points of the annulus. -/
theorem contMDiffAt (a : Band h) {z : ℂ} (hz : ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ a.toFun z :=
  a.contMDiffOn.contMDiffAt ((isOpen_Ioo.preimage continuous_norm).mem_nhds hz)

/-- The core of a band is compact. -/
theorem isCompact_core (a : Band h) : IsCompact a.core :=
  (isCompact_sphere (0 : ℂ) 1).image_of_continuousOn
    (a.contMDiffOn.continuousOn.mono fun _ hz => norm_mem (mem_sphere_zero_iff_norm.1 hz))

/-- The velocity is the derivative along the core. -/
theorem hasMFDerivAt_curve (a : Band h) {z : ℂ} (hz : ‖z‖ = 1) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => a.toFun (z * Complex.exp (t * Complex.I))) 0 (1 : ℝ) =
      a.velocity z := by
  have hc : HasDerivAt (fun t : ℝ => z * Complex.exp (t * Complex.I)) (Complex.I * z) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).ofReal_comp).mul_const Complex.I
    have h2 := (h1.cexp).const_mul z
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h2
    rwa [mul_comm Complex.I z]
  have h0 : z * Complex.exp ((0 : ℝ) * Complex.I) = z := by simp
  have ha : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) a.toFun z :=
    (a.contMDiffAt (norm_mem hz)).mdifferentiableAt (by simp)
  have h3 := (h0.symm ▸ ha.hasMFDerivAt).comp (0 : ℝ) hc.hasFDerivAt.hasMFDerivAt
  have h4 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => a.toFun (z * Complex.exp (t * Complex.I))) 0
      (1 : ℝ) = _ := DFunLike.congr_fun h3.mfderiv (1 : ℝ)
  rw [h4]
  have key : ∀ y : ℂ, y = z → mfderiv 𝓘(ℝ, ℂ) (𝓡 3) a.toFun y
      (ContinuousLinearMap.toSpanSingleton ℝ (Complex.I * z) 1) = a.velocity z := by
    rintro _ rfl
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rfl
  exact key _ h0

/-- Bands with one core curve have one velocity. -/
theorem velocity_congr (a : Band h) (b : Band h') (hab : EqOn a.toFun b.toFun (sphere 0 1))
    {z : ℂ} (hz : ‖z‖ = 1) : a.velocity z = b.velocity z := by
  rw [← a.hasMFDerivAt_curve hz, ← b.hasMFDerivAt_curve hz]
  have he : (fun t : ℝ => a.toFun (z * Complex.exp (t * Complex.I))) =
      fun t : ℝ => b.toFun (z * Complex.exp (t * Complex.I)) := funext fun t =>
    hab (mem_sphere_zero_iff_norm.2 (by rw [norm_mul, hz, Complex.norm_exp_ofReal_mul_I, one_mul]))
  rw [he]
  rfl

/-- Bands with one core curve have one core. -/
theorem core_congr (a : Band h) (b : Band h') (hab : EqOn a.toFun b.toFun (sphere 0 1)) :
    a.core = b.core :=
  hab.image_eq

/-- Bands with one core curve are null in the same sets. -/
theorem IsNullIn.congr {a : Band h} {b : Band h'} {A : Set N} (ha : a.IsNullIn A)
    (hab : EqOn a.toFun b.toFun (sphere 0 1)) : b.IsNullIn A :=
  let ⟨F, hF, hFA, hFa⟩ := ha
  ⟨F, hF, hFA, hFa.trans hab⟩

/-- Crossing once depends only on the core curves. -/
theorem CrossesOnce.congr {a b : Band h} {a' b' : Band h'} (hab : a.CrossesOnce b)
    (ha : EqOn a.toFun a'.toFun (sphere 0 1)) (hb : EqOn b.toFun b'.toFun (sphere 0 1)) :
    a'.CrossesOnce b' := by
  obtain ⟨z, w, hz, hw, heq, hint, hli⟩ := hab
  refine ⟨z, w, hz, hw, ?_, ?_, ?_⟩
  · rw [← ha (mem_sphere_zero_iff_norm.2 hz), ← hb (mem_sphere_zero_iff_norm.2 hw), heq]
  · rw [← core_congr a a' ha, ← core_congr b b' hb, ← ha (mem_sphere_zero_iff_norm.2 hz), hint]
  · rwa [← velocity_congr a a' ha hz, ← velocity_congr b b' hb hw]

/-- Radial scaling of the punctured plane in logarithmic radius. -/
private def radial (r : ℝ) (z : ℂ) : ℂ := Real.exp ((r - 1) * Real.log ‖z‖) • z

private theorem norm_radial (r : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ‖radial r z‖ = Real.exp (r * Real.log ‖z‖) := by
  rw [radial, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  nth_rewrite 2 [← Real.exp_log (norm_pos_iff.2 hz)]
  rw [← Real.exp_add]
  congr 1
  ring

private theorem contDiffAt_radial (r : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (radial r) z :=
  ((contDiffAt_const.mul ((contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.2 hz))).exp).smul
    contDiffAt_id

private theorem radial_radial {r s : ℝ} (hrs : s * r = 1) {z : ℂ} (hz : z ≠ 0) :
    radial s (radial r z) = z := by
  have h1 := norm_radial r hz
  rw [radial, h1, Real.log_exp, radial, smul_smul, ← Real.exp_add]
  have h2 : (s - 1) * (r * Real.log ‖z‖) + (r - 1) * Real.log ‖z‖ = 0 := by
    linear_combination Real.log ‖z‖ * hrs
  rw [h2, Real.exp_zero, one_smul]

/-- A map that embeds a neighbourhood of the unit circle in the zeros gives, after narrowing,
a band with the same core curve. -/
theorem exists_of_nhds {f : ℂ → N} {W : Set ℂ} (hW : IsOpen W) (hsph : sphere (0 : ℂ) 1 ⊆ W)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f W) (hinj : InjOn f W)
    (hleft : ∀ z ∈ W, ∃ P : N → ℂ,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (f z) ∧ ∀ᶠ v in 𝓝 z, P (f v) = v)
    (h0 : ∀ z ∈ W, h (f z) = 0) :
    ∃ b : Band h, EqOn b.toFun f (sphere 0 1) ∧
      MapsTo b.toFun {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2} (f '' W) := by
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hW hsph
  -- the exponent
  have ht : Tendsto (fun r : ℝ => Real.exp (r * Real.log 2)) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun r : ℝ => Real.exp (r * Real.log 2) := by fun_prop
    exact (this.tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), Real.exp (r * Real.log 2) < 1 + δ / 2 ∧ r < 1 :=
    (ht.eventually_lt_const (by linarith)).and
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const one_pos)
  obtain ⟨r, ⟨hr2, hr1⟩, hr0⟩ := (hev.and self_mem_nhdsWithin).exists
  replace hr0 : (0 : ℝ) < r := hr0
  have hne : ∀ {z : ℂ}, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 → z ≠ 0 := fun {z} hz h0 => by
    rw [h0, norm_zero] at hz
    linarith [hz.1]
  have hmem : ∀ z : ℂ, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 → radial r z ∈ W := fun z hz => by
    refine hthick (mem_thickening_iff.2 ⟨‖z‖⁻¹ • z, ?_, ?_⟩)
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne hz))]
    · set L := r * Real.log ‖z‖ with hL
      have he : radial r z - ‖z‖⁻¹ • z = (Real.exp L - 1) • (‖z‖⁻¹ • z) := by
        rw [radial, sub_smul, one_smul, smul_smul]
        congr 2
        rw [← Real.exp_log (norm_pos_iff.2 (hne hz)), ← Real.exp_neg, ← Real.exp_add,
          Real.log_exp, hL]
        congr 1
        ring
      rw [dist_eq_norm, he, norm_smul, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne hz)), mul_one, Real.norm_eq_abs]
      have hl2 : |Real.log ‖z‖| < Real.log 2 := by
        rw [abs_lt, ← Real.log_inv]
        exact ⟨Real.log_lt_log (by norm_num) (by linarith [hz.1]),
          Real.log_lt_log (norm_pos_iff.2 (hne hz)) hz.2⟩
      have hL2 : |L| < r * Real.log 2 := by
        rw [hL, abs_mul, abs_of_pos hr0]
        exact mul_lt_mul_of_pos_left hl2 hr0
      obtain ⟨hL3, hL4⟩ := abs_lt.1 hL2
      have hup := Real.exp_lt_exp.2 hL4
      have hdown := Real.exp_lt_exp.2 hL3
      rw [Real.exp_neg] at hdown
      have hpos := Real.exp_pos (r * Real.log 2)
      have h6 : 1 - δ / 2 ≤ (Real.exp (r * Real.log 2))⁻¹ := by
        rw [← one_div, le_div_iff₀ hpos]
        rcases le_total (δ / 2) 1 with hd | hd
        · nlinarith [mul_le_mul_of_nonneg_left hr2.le (sub_nonneg.2 hd), sq_nonneg δ]
        · linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hd) hpos.le]
      rw [abs_lt]
      constructor <;> linarith
  have hne' : ∀ {z : ℂ}, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 → radial r z ≠ 0 := fun {z} hz => by
    rw [← norm_pos_iff, norm_radial r (hne hz)]
    exact Real.exp_pos _
  refine ⟨{ toFun := fun z => f (radial r z)
            contMDiffOn := hf.comp (fun z hz =>
              (contDiffAt_radial r (hne hz)).contMDiffAt.contMDiffWithinAt) hmem
            injOn := fun z hz w hw hzw => by
              have h1 := hinj (hmem z hz) (hmem w hw) hzw
              rw [← radial_radial (r := r) (s := r⁻¹) (inv_mul_cancel₀ hr0.ne') (hne hz), h1,
                radial_radial (inv_mul_cancel₀ hr0.ne') (hne hw)]
            exists_leftInverse := fun z hz => ?_
            map_eq_zero := fun z hz => h0 _ (hmem z hz) },
    fun z hz => ?_, fun z hz => ⟨_, hmem z hz, rfl⟩⟩
  · obtain ⟨P, hP, hPa⟩ := hleft _ (hmem z hz)
    have hPz : P (f (radial r z)) = radial r z := hPa.self_of_nhds
    refine ⟨fun x => radial r⁻¹ (P x), ?_, ?_⟩
    · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (radial r⁻¹) (P (f (radial r z))) := by
        rw [hPz]
        exact (contDiffAt_radial r⁻¹ (hne' hz)).contMDiffAt
      exact h1.comp _ hP
    · filter_upwards [(contDiffAt_radial r (hne hz)).continuousAt.eventually hPa,
        ((isOpen_Ioo (a := (1 / 2 : ℝ)) (b := 2)).preimage continuous_norm).mem_nhds hz]
        with v hv hv'
      rw [hv, radial_radial (inv_mul_cancel₀ hr0.ne') (hne hv')]
  · show f (radial r z) = f z
    rw [radial, mem_sphere_zero_iff_norm.1 hz, Real.log_one, mul_zero, Real.exp_zero, one_smul]

/-- A band whose core lies in an open set where zeros of `h` are zeros of `h'` gives a band of
`h'` with the same core curve and image inside the set. -/
theorem exists_of_isOpen (a : Band h) {O : Set N} (hO : IsOpen O) (haO : a.core ⊆ O)
    (h0 : ∀ x ∈ O, h x = 0 → h' x = 0) :
    ∃ b : Band h', EqOn b.toFun a.toFun (sphere 0 1) ∧
      MapsTo b.toFun {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2} O := by
  obtain ⟨b, hb, hbW⟩ := exists_of_nhds (h := h')
    (W := {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2} ∩ a.toFun ⁻¹' O)
    (a.contMDiffOn.continuousOn.isOpen_inter_preimage (isOpen_Ioo.preimage continuous_norm) hO)
    (fun z hz => ⟨norm_mem (mem_sphere_zero_iff_norm.1 hz), haO (mem_image_of_mem _ hz)⟩)
    (a.contMDiffOn.mono inter_subset_left) (a.injOn.mono inter_subset_left)
    (fun z hz => a.exists_leftInverse z hz.1) fun z hz => h0 _ hz.2 (a.map_eq_zero z hz.1)
  exact ⟨b, hb, hbW.mono_right fun _ ⟨_, hw, e⟩ => e ▸ hw.2⟩

/-- The image of a band under a diffeomorphism that keeps the zeros. -/
def map (a : Band h) (G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hG : ∀ x, h x = 0 → h' (G x) = 0) : Band h' where
  toFun z := G (a.toFun z)
  contMDiffOn := G.contMDiff.comp_contMDiffOn a.contMDiffOn
  injOn := G.injective.comp_injOn a.injOn
  exists_leftInverse z hz := by
    obtain ⟨P, hP, hPa⟩ := a.exists_leftInverse z hz
    refine ⟨P ∘ G.symm, ?_, hPa.mono fun v hv => by simp [hv]⟩
    have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (G.symm (G (a.toFun z))) := by
      rw [G.symm_apply_apply]
      exact hP
    exact h1.comp _ G.symm.contMDiff.contMDiffAt
  map_eq_zero z hz := hG _ (a.map_eq_zero z hz)

/-- The core of the image is the image of the core. -/
theorem core_map (a : Band h) (G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hG : ∀ x, h x = 0 → h' (G x) = 0) :
    (a.map G hG).core = G '' a.core :=
  image_comp G a.toFun _

/-- The image of a null band is null in the image set. -/
theorem IsNullIn.map {a : Band h} {A : Set N} (ha : a.IsNullIn A) (G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
    (hG : ∀ x, h x = 0 → h' (G x) = 0) {B : Set N} (hAB : MapsTo G A B) :
    (a.map G hG).IsNullIn B :=
  let ⟨F, hF, hFA, hFa⟩ := ha
  ⟨G ∘ F, G.continuous.comp_continuousOn hF, hAB.comp hFA, fun _ hz => congrArg G (hFa hz)⟩

/-- Diffeomorphisms keep independent velocities at a common point. -/
theorem linearIndependent_velocity_map (a b : Band h) (G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
    (hG : ∀ x, h x = 0 → h' (G x) = 0) {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (heq : a.toFun z = b.toFun w) (hli : LinearIndependent ℝ ![a.velocity z, b.velocity w]) :
    LinearIndependent ℝ ![(a.map G hG).velocity z, (b.map G hG).velocity w] := by
  have hd : ∀ (c : Band h) (u : ℂ), ‖u‖ = 1 → (c.map G hG).velocity u =
      mfderiv (𝓡 3) (𝓡 3) G (c.toFun u) (c.velocity u) := fun c u hu => by
    show mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (G ∘ c.toFun) u (Complex.I * u) = _
    rw [mfderiv_comp u ((G.contMDiff _).mdifferentiableAt (by simp))
      ((c.contMDiffAt (norm_mem hu)).mdifferentiableAt (by simp))]
    rfl
  rw [hd a z hz, hd b w hw, ← heq]
  have hinj : Injective (mfderiv (𝓡 3) (𝓡 3) G (a.toFun z)) :=
    ((G.mfderivToContinuousLinearEquiv (by simp) (a.toFun z)).injective : _)
  have h2 := hli.map' (mfderiv (𝓡 3) (𝓡 3) G (a.toFun z)).toLinearMap
    (LinearMap.ker_eq_bot.2 hinj)
  have he : ![mfderiv (𝓡 3) (𝓡 3) G (a.toFun z) (a.velocity z),
      mfderiv (𝓡 3) (𝓡 3) G (a.toFun z) (b.velocity w)] =
      (mfderiv (𝓡 3) (𝓡 3) G (a.toFun z)).toLinearMap ∘ ![a.velocity z, b.velocity w] :=
    funext fun i => by fin_cases i <;> rfl
  exact he ▸ h2

/-- Crossing once is kept by diffeomorphisms. -/
theorem CrossesOnce.map {a b : Band h} (hab : a.CrossesOnce b) (G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
    (hG : ∀ x, h x = 0 → h' (G x) = 0) : (a.map G hG).CrossesOnce (b.map G hG) := by
  obtain ⟨z, w, hz, hw, heq, hint, hli⟩ := hab
  refine ⟨z, w, hz, hw, congrArg G heq, ?_, linearIndependent_velocity_map a b G hG hz hw heq hli⟩
  rw [core_map, core_map]
  exact ((image_inter G.injective).symm.trans (congrArg _ hint)).trans image_singleton

/-- The annulus of a band is an open piece of the surface. -/
theorem isOpenEmbedding_restrict [IsManifold (𝓡 3) ∞ N] [T2Space N]
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hS : IsCompact {x | h x = 0})
    (a : Band h) :
    IsOpenEmbedding fun z : {z : ℂ // ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2} =>
      (⟨a.toFun z, a.map_eq_zero z z.2⟩ : {x // h x = 0}) := by
  classical
  refine .of_continuous_injective_isOpenMap
    ((a.contMDiffOn.continuousOn.comp_continuous continuous_subtype_val fun z => z.2).subtype_mk _)
    (fun z w hzw => Subtype.ext (a.injOn z.2 w.2 (congrArg Subtype.val hzw))) fun U hU => ?_
  obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
  set A : Set ℂ := {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2}
  have hA : IsOpen A := isOpen_Ioo.preimage continuous_norm
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let p : {x // h x = 0} := ⟨a.toFun 1, a.map_eq_zero 1 (norm_mem norm_one)⟩
  let f : EuclideanSpace ℝ (Fin 2) → {x // h x = 0} := fun v =>
    if hv : L v ∈ A then ⟨a.toFun (L v), a.map_eq_zero _ hv⟩ else p
  have hf : ∀ v (hv : L v ∈ A), (f v : N) = a.toFun (L v) := fun v hv => by simp [f, hv]
  have hfc : ContinuousOn f (L ⁻¹' (A ∩ U')) := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 ((a.contMDiffOn.continuousOn.comp
      L.continuous.continuousOn fun v hv => hv.1).congr fun v hv => hf v hv.1)
  have hfi : InjOn f (L ⁻¹' (A ∩ U')) := fun v hv w hw hvw => by
    have h1 := congrArg Subtype.val hvw
    rw [hf v hv.1, hf w hw.1] at h1
    exact L.injective (a.injOn hv.1 hw.1 h1)
  have key := (Canon.isOpen_image_and_subset_manifoldInterior
    (Canon.Chartwise.isTopologicalManifoldWithBoundary_zeros hh hreg hS)
    ((hA.inter hU').preimage L.continuous) hfc hfi).1
  refine (congrArg IsOpen (show f '' (L ⁻¹' (A ∩ U')) = _ from ?_)).mp key
  refine Set.ext fun x => ?_
  constructor
  · rintro ⟨v, ⟨hv, hvU⟩, rfl⟩
    exact ⟨⟨L v, hv⟩, hvU, Subtype.ext (hf v hv).symm⟩
  · rintro ⟨⟨z, hz⟩, hzU, rfl⟩
    refine ⟨L.symm z, ⟨by simpa [A] using hz, by simpa using hzU⟩, Subtype.ext ?_⟩
    rw [hf _ (by simpa [A] using hz)]
    simp

end Band

end WaldhausenSphere
