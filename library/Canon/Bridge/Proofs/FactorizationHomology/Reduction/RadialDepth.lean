/-
Maps of the plane without its origin that move points along their rays.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.LocalHom
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PolarCover

/-!
# Moving points along rays

A depth is a smooth function on the plane without its origin which falls along every ray and is
minus the logarithm of the norm outside the unit disc.  It gives the embedding of the plane without
its origin in itself which keeps the rays and takes a point to the distance `exp (-depth)`.  Depths
form a convex set, so these embeddings are joined by straight isotopies.  Every embedding that keeps
the rays and fixes the points outside the unit disc is given by a depth.

* `FactorizationHomology.Bridge.puncturedMap`: the map of coordinates of an embedding.
* `FactorizationHomology.Bridge.exists_puncturedHom`: an embedding with given map of coordinates.
* `FactorizationHomology.Bridge.RadialDepth`: the depths; `RadialDepth.hom`: their embeddings.
* `RadialDepth.ofRadial`, `RadialDepth.ofHom`, `RadialDepth.postcomp`, `RadialDepth.mix`.
-/

universe u

open CategoryTheory Set Topology
open scoped unitInterval ContDiff Real

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface

/-! ### Coordinates -/

/-- The point of the plane without its origin with a given coordinate. -/
def puncturedPoint (z : ℂ) (hz : z ≠ 0) : puncturedPlane.{u} :=
  ⟨ModelDisk.ofPlane (planeCoords z), fun h => hz (planeCoords.map_eq_zero_iff.1 h)⟩

@[simp]
theorem puncturedCoord_puncturedPoint (z : ℂ) (hz : z ≠ 0) :
    puncturedCoord (puncturedPoint.{u} z hz) = z :=
  planeCoords.symm_apply_apply z

@[simp]
theorem puncturedPoint_puncturedCoord (x : puncturedPlane.{u}) :
    puncturedPoint (puncturedCoord x) (puncturedCoord_ne_zero x) = x :=
  puncturedCoord_injective (puncturedCoord_puncturedPoint _ _)

theorem continuous_puncturedPoint {T : Type*} [TopologicalSpace T] (g : T → ℂ)
    (hg : Continuous g) (h : ∀ t, g t ≠ 0) :
    Continuous fun t => puncturedPoint.{u} (g t) (h t) :=
  (ModelDisk.continuous_ofPlane.comp (planeCoords.continuous.comp hg)).subtype_mk _

/-- Embeddings of the plane without its origin with the same coordinates are equal. -/
theorem punctured_hom_ext {D : Surface.{u} false} {f₀ g₀ : D ⟶ puncturedPlane}
    (h : ∀ x, puncturedCoord (Hom.toContinuousMap f₀ x) =
      puncturedCoord (Hom.toContinuousMap g₀ x)) : f₀ = g₀ :=
  Subtype.ext (ContinuousMap.ext fun x => puncturedCoord_injective (h x))

open Classical in
/-- The map of coordinates of an embedding of the plane without its origin in itself. -/
def puncturedMap (f₀ : puncturedPlane.{u} ⟶ puncturedPlane) (z : ℂ) : ℂ :=
  if hz : z ≠ 0 then puncturedCoord (Hom.toContinuousMap f₀ (puncturedPoint z hz)) else 0

theorem puncturedMap_puncturedCoord (f₀ : puncturedPlane.{u} ⟶ puncturedPlane)
    (x : puncturedPlane.{u}) :
    puncturedMap f₀ (puncturedCoord x) = puncturedCoord (Hom.toContinuousMap f₀ x) := by
  rw [puncturedMap, dif_pos (puncturedCoord_ne_zero x), puncturedPoint_puncturedCoord]

theorem puncturedMap_ne_zero (f₀ : puncturedPlane.{u} ⟶ puncturedPlane) {z : ℂ} (hz : z ≠ 0) :
    puncturedMap f₀ z ≠ 0 := by
  rw [puncturedMap, dif_pos hz]
  exact puncturedCoord_ne_zero _

/-- Near every point a slit has smooth coordinates. -/
theorem exists_slit_coords {z : ℂ} (hz : z ≠ 0) :
    ∃ (d : SectorData) (ψ : ℂ → ℂ), ContDiffAt ℝ ∞ ψ z ∧ ∀ᶠ w in 𝓝 z, d.map (ψ w) = w := by
  let θ := z.arg
  let d := sectorData (θ - π) (θ + π) (by linarith [Real.pi_pos]) (by linarith)
  let g : ℂ → ℂ := fun w => Complex.log (w * Complex.exp (-(θ * Complex.I)))
  let ψ : ℂ → ℂ := fun w => ((g w).re : ℂ) + (Real.tan ((g w).im / 2) : ℂ) * Complex.I
  have hz' : z * Complex.exp (-(θ * Complex.I)) = (‖z‖ : ℂ) := by
    conv_lhs => enter [1]; rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hs : z * Complex.exp (-(θ * Complex.I)) ∈ Complex.slitPlane := by
    rw [hz']
    exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 hz)
  have hgc : ContDiffAt ℝ ∞ g z := by
    refine ContDiffAt.comp (g := Complex.log) z ((Complex.contDiffAt_log hs).restrict_scalars ℝ) ?_
    exact (contDiff_id.mul contDiff_const).contDiffAt
  have him : |(g z).im / 2| < π / 2 := by
    simp [g, hz', Complex.log_im, Complex.arg_ofReal_of_nonneg, Real.pi_pos]
  have htan : ContDiffAt ℝ ∞ Real.tan ((g z).im / 2) :=
    Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo (abs_lt.1 him)).ne'
  refine ⟨d, ψ, ?_, ?_⟩
  · have hre : ContDiffAt ℝ ∞ (fun w => (g w).re) z := Complex.reCLM.contDiff.contDiffAt.comp z hgc
    have hi : ContDiffAt ℝ ∞ (fun w => (g w).im / 2) z :=
      (Complex.imCLM.contDiff.contDiffAt.comp z hgc).div_const 2
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z hre).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp z
        (ContDiffAt.comp (g := Real.tan) z htan hi)).mul contDiffAt_const)
  · filter_upwards [(continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds hs)] with w hw
    have hw0 : w * Complex.exp (-(θ * Complex.I)) ≠ 0 := Complex.slitPlane_ne_zero hw
    have h1 := Complex.neg_pi_lt_log_im (w * Complex.exp (-(θ * Complex.I)))
    have h2 : (g w).im < π := by
      simp only [g, Complex.log_im]
      exact lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hw)
    have ha : Real.arctan (Real.tan ((g w).im / 2)) = (g w).im / 2 :=
      Real.arctan_tan (by simp only [g] at h1 ⊢; linarith) (by linarith)
    have hp : d.polar (ψ w) = g w + θ * Complex.I := by
      apply Complex.ext
      · simp [SectorData.polar, d, sectorData, ψ, -Complex.ofReal_tan]
      · have e : d.angle (ψ w).im = θ + (g w).im := by
          change (θ - π + (θ + π)) / 2 + (θ + π - (θ - π)) / π * Real.arctan (ψ w).im = _
          have hi : (ψ w).im = Real.tan ((g w).im / 2) := by
            simp [ψ, -Complex.ofReal_tan]
          rw [hi, ha]
          field_simp
          ring
        simp [SectorData.polar, e]
        ring
    rw [SectorData.map, hp, Complex.exp_add, Complex.exp_log hw0, mul_assoc, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero, mul_one]

theorem puncturedCoord_hom_ofPlane (d : SectorData) (v : ℂ) :
    puncturedCoord (Hom.toContinuousMap d.hom (ModelDisk.ofPlane.{u} (planeCoords v))) = d.map v :=
  (d.puncturedCoord_hom _).trans (congrArg d.map (planeCoords.symm_apply_apply v))

/-- The map of coordinates after a slit is the map of a morphism of the plane. -/
theorem puncturedMap_comp_map (f₀ : puncturedPlane.{u} ⟶ puncturedPlane) (d : SectorData) :
    puncturedMap f₀ ∘ d.map = planeComplexMap ((d.hom ≫ f₀) ≫ puncturedIncl) := by
  funext v
  have h := puncturedMap_puncturedCoord f₀
    (Hom.toContinuousMap d.hom (ModelDisk.ofPlane.{u} (planeCoords v)))
  exact (congrArg (puncturedMap f₀) (puncturedCoord_hom_ofPlane d v)).symm.trans h

theorem contDiffAt_puncturedMap (f₀ : puncturedPlane.{u} ⟶ puncturedPlane) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (puncturedMap f₀) z := by
  obtain ⟨d, ψ, hψ, h⟩ := exists_slit_coords hz
  refine (ContDiffAt.comp (g := puncturedMap f₀ ∘ d.map) z ?_ hψ).congr_of_eventuallyEq ?_
  · rw [puncturedMap_comp_map]
    exact (isPlaneEmbedding_planeComplexMap _).contDiff.contDiffAt
  · filter_upwards [h] with w hw
    exact (congrArg (puncturedMap f₀) hw).symm

theorem det_fderiv_puncturedMap_pos (f₀ : puncturedPlane.{u} ⟶ puncturedPlane) {z : ℂ}
    (hz : z ≠ 0) : 0 < LinearMap.det (fderiv ℝ (puncturedMap f₀) z : ℂ →ₗ[ℝ] ℂ) := by
  obtain ⟨d, ψ, -, h⟩ := exists_slit_coords hz
  have e := h.self_of_nhds
  have hd : DifferentiableAt ℝ (puncturedMap f₀) (d.map (ψ z)) := by
    rw [e]
    exact (contDiffAt_puncturedMap f₀ hz).differentiableAt (by simp)
  have h1 := (isPlaneEmbedding_planeComplexMap ((d.hom ≫ f₀) ≫ puncturedIncl)).det_pos (ψ z)
  rw [← puncturedMap_comp_map, fderiv_comp (ψ z) hd
    ((d.isPlaneEmbedding_map.contDiff.differentiable (by simp)) _), e] at h1
  change 0 < LinearMap.det ((fderiv ℝ (puncturedMap f₀) z : ℂ →ₗ[ℝ] ℂ).comp
    (fderiv ℝ d.map (ψ z) : ℂ →ₗ[ℝ] ℂ)) at h1
  rw [LinearMap.det_comp] at h1
  exact (mul_pos_iff_of_pos_right (d.isPlaneEmbedding_map.det_pos _)).1 h1

/-- An embedding of the plane without its origin with a given map of coordinates. -/
theorem exists_puncturedHom (G : ℂ → ℂ) (hs : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ G z)
    (h0 : ∀ z, z ≠ 0 → G z ≠ 0) (hi : InjOn G {0}ᶜ)
    (hdet : ∀ z, z ≠ 0 → 0 < LinearMap.det (fderiv ℝ G z : ℂ →ₗ[ℝ] ℂ)) :
    ∃ f₀ : puncturedPlane.{u} ⟶ puncturedPlane,
      ∀ x, puncturedCoord (Hom.toContinuousMap f₀ x) = G (puncturedCoord x) := by
  obtain ⟨f₀, hf₀⟩ := exists_hom_of_local (M := puncturedPlane.{u}) (N := puncturedPlane)
    (fun x => puncturedPoint (G (puncturedCoord x)) (h0 _ (puncturedCoord_ne_zero x)))
    (fun x y h => puncturedCoord_injective (hi (puncturedCoord_ne_zero x)
      (puncturedCoord_ne_zero y) (by simpa using congrArg puncturedCoord h))) fun x => by
    obtain ⟨d, ψ, -, hd⟩ := exists_slit_coords (puncturedCoord_ne_zero x)
    have hg : IsPlaneEmbedding (G ∘ d.map) :=
      { contDiff := contDiff_iff_contDiffAt.2 fun v =>
          (hs _ (d.map_ne_zero v)).comp v d.isPlaneEmbedding_map.contDiff.contDiffAt
        injective := fun v w h => d.isPlaneEmbedding_map.injective
          (hi (d.map_ne_zero v) (d.map_ne_zero w) h)
        det_pos := fun v => by
          rw [fderiv_comp v ((hs _ (d.map_ne_zero v)).differentiableAt (by simp))
            ((d.isPlaneEmbedding_map.contDiff.differentiable (by simp)) _)]
          change 0 < LinearMap.det ((fderiv ℝ G (d.map v) : ℂ →ₗ[ℝ] ℂ).comp
            (fderiv ℝ d.map v : ℂ →ₗ[ℝ] ℂ))
          rw [LinearMap.det_comp]
          exact mul_pos (hdet _ (d.map_ne_zero v)) (d.isPlaneEmbedding_map.det_pos v) }
    have hne : ∀ v, Hom.toContinuousMap (complexPlaneHom.{u} (G ∘ d.map) hg) v ≠
        ModelDisk.ofPlane 0 := fun v h => by
      have e := congrArg (fun y => planeCoords.symm (ModelDisk.toPlane y)) h
      refine h0 _ (d.map_ne_zero (planeCoords.symm (ModelDisk.toPlane v))) ?_
      exact (planeCoords.symm_apply_apply _).symm.trans
        (e.trans ((congrArg planeCoords.symm (ModelDisk.toPlane_ofPlane.{u} 0)).trans (map_zero _)))
    refine ⟨_, d.hom, liftPunctured _ hne,
      ⟨ModelDisk.ofPlane (planeCoords (ψ (puncturedCoord x))), puncturedCoord_injective ?_⟩,
      funext fun v => puncturedCoord_injective ?_⟩
    · exact (puncturedCoord_hom_ofPlane d _).trans hd.self_of_nhds
    · rw [Function.comp_apply, puncturedCoord_puncturedPoint, SectorData.puncturedCoord_hom,
        puncturedCoord_comp, liftPunctured_incl, planeComplexMap_complexPlaneHom]
      rfl
  exact ⟨f₀, fun x => by rw [hf₀]; exact puncturedCoord_puncturedPoint _ _⟩

/-! ### Depths -/

/-- The derivative along the ray of the logarithm of the norm is one. -/
theorem hasDerivAt_log_norm_smul {z : ℂ} (hz : z ≠ 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => Real.log ‖s • z‖) t⁻¹ t := by
  refine ((Real.hasDerivAt_log ht.ne').add_const (Real.log ‖z‖)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs,
    Real.log_mul (ne_of_gt hs) (norm_ne_zero_iff.2 hz)]

/-- The derivative of a multiple of the argument by a factor. -/
theorem det_fderiv_smul_self {s : ℂ → ℝ} {z : ℂ} (hs : DifferentiableAt ℝ s z) :
    LinearMap.det (fderiv ℝ (fun w => s w • w) z : ℂ →ₗ[ℝ] ℂ) =
      s z * (s z + fderiv ℝ s z z) := by
  have hz : fderiv ℝ s z z = z.re * fderiv ℝ s z 1 + z.im * fderiv ℝ s z Complex.I := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have h : HasFDerivAt (fun w => s w • w)
      (s z • ContinuousLinearMap.id ℝ ℂ + (fderiv ℝ s z).smulRight z) z :=
    hs.hasFDerivAt.fun_smul (hasFDerivAt_id z)
  rw [h.fderiv, hz,
    ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  ring

/-- A depth on the plane without its origin. -/
structure RadialDepth where
  /-- The depth. -/
  depth : ℂ → ℝ
  contDiffAt : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ depth z
  eq_of_one_le : ∀ z, 1 ≤ ‖z‖ → depth z = -Real.log ‖z‖
  radial_neg : ∀ z, z ≠ 0 → fderiv ℝ depth z z < 0

namespace RadialDepth

variable (d : RadialDepth)

/-- The factor of a depth. -/
def factor (z : ℂ) : ℝ :=
  Real.exp (-(d.depth z + Real.log ‖z‖))

/-- The map of a depth. -/
def map (z : ℂ) : ℂ :=
  d.factor z • z

theorem factor_pos (z : ℂ) : 0 < d.factor z :=
  Real.exp_pos _

theorem norm_map {z : ℂ} (hz : z ≠ 0) : ‖d.map z‖ = Real.exp (-d.depth z) := by
  rw [map, norm_smul, Real.norm_eq_abs, abs_of_pos (d.factor_pos z), factor, neg_add,
    Real.exp_add, mul_assoc, Real.exp_neg (Real.log ‖z‖), Real.exp_log (norm_pos_iff.2 hz),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hz), mul_one]

theorem map_ne_zero {z : ℂ} (hz : z ≠ 0) : d.map z ≠ 0 :=
  smul_ne_zero (d.factor_pos z).ne' hz

theorem map_of_one_le {z : ℂ} (hz : 1 ≤ ‖z‖) : d.map z = z := by
  rw [map, factor, d.eq_of_one_le z hz, neg_add_cancel, neg_zero, Real.exp_zero, one_smul]

theorem contDiffAt_factor {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ d.factor z :=
  Real.contDiff_exp.contDiffAt.comp z
    (((d.contDiffAt z hz).add ((contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.2 hz))).neg)

theorem contDiffAt_map {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ d.map z :=
  (d.contDiffAt_factor hz).smul contDiffAt_id

theorem hasDerivAt_depth_smul {z : ℂ} (hz : z ≠ 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => d.depth (s • z)) (t⁻¹ * fderiv ℝ d.depth (t • z) (t • z)) t := by
  have h := ((d.contDiffAt _ (smul_ne_zero ht.ne' hz)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const z)
  rw [one_smul] at h
  rw [map_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  exact h

theorem factor_add_fderiv_pos {z : ℂ} (hz : z ≠ 0) :
    0 < d.factor z + fderiv ℝ d.factor z z := by
  have h1 := ((d.hasDerivAt_depth_smul hz one_pos).add
    (hasDerivAt_log_norm_smul hz one_pos)).neg.exp
  have hd : DifferentiableAt ℝ d.factor ((1 : ℝ) • z) := by
    rw [one_smul]
    exact (d.contDiffAt_factor hz).differentiableAt (by simp)
  have h2 := hd.hasFDerivAt.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const z)
  rw [one_smul] at h2
  have e := h2.unique h1
  simp only [one_smul, Pi.add_apply, Pi.neg_apply, inv_one, one_mul] at e
  rw [e, factor]
  nlinarith [d.radial_neg z hz, Real.exp_pos (-(d.depth z + Real.log ‖z‖))]

theorem det_fderiv_map_pos {z : ℂ} (hz : z ≠ 0) :
    0 < LinearMap.det (fderiv ℝ d.map z : ℂ →ₗ[ℝ] ℂ) := by
  rw [show d.map = fun w => d.factor w • w from rfl,
    det_fderiv_smul_self ((d.contDiffAt_factor hz).differentiableAt (by simp))]
  exact mul_pos (d.factor_pos z) (d.factor_add_fderiv_pos hz)

/-- Along a ray the depth falls. -/
theorem strictAntiOn_depth_smul {z : ℂ} (hz : z ≠ 0) :
    StrictAntiOn (fun s : ℝ => d.depth (s • z)) (Ioi 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
    (fun t ht => (d.hasDerivAt_depth_smul hz ht).continuousAt.continuousWithinAt) ?_ ?_
    (f' := fun t => t⁻¹ * fderiv ℝ d.depth (t • z) (t • z))
  · intro t ht
    rw [interior_Ioi] at ht
    exact (d.hasDerivAt_depth_smul hz ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    exact mul_neg_of_pos_of_neg (inv_pos.2 ht) (d.radial_neg _ (smul_ne_zero (ne_of_gt ht) hz))

theorem injOn_map : InjOn d.map {0}ᶜ := by
  intro z hz w hw h
  have hzw : w = (d.factor z / d.factor w) • z := by
    rw [div_eq_inv_mul, mul_smul, show d.factor z • z = d.factor w • w from h,
      inv_smul_smul₀ (d.factor_pos w).ne']
  set t := d.factor z / d.factor w
  have hd : d.depth z = d.depth (t • z) := by
    have := congrArg (fun v : ℂ => ‖v‖) h
    simp only [d.norm_map hz, d.norm_map hw, Real.exp_eq_exp, neg_inj] at this
    rw [← hzw]
    exact this
  have ht : (1 : ℝ) = t := (d.strictAntiOn_depth_smul hz).injOn
    (mem_Ioi.2 one_pos) (mem_Ioi.2 (div_pos (d.factor_pos _) (d.factor_pos _)))
    (by simpa using hd)
  rw [hzw, ← ht, one_smul]

/-- The embedding of the plane without its origin given by a depth. -/
def hom : puncturedPlane.{u} ⟶ puncturedPlane :=
  (exists_puncturedHom d.map (fun _ hz => d.contDiffAt_map hz) (fun _ hz => d.map_ne_zero hz)
    d.injOn_map fun _ hz => d.det_fderiv_map_pos hz).choose

@[simp]
theorem puncturedCoord_hom (x : puncturedPlane.{u}) :
    puncturedCoord (Hom.toContinuousMap d.hom x) = d.map (puncturedCoord x) :=
  (exists_puncturedHom d.map (fun _ hz => d.contDiffAt_map hz) (fun _ hz => d.map_ne_zero hz)
    d.injOn_map fun _ hz => d.det_fderiv_map_pos hz).choose_spec x

theorem hom_apply_of_one_le {x : puncturedPlane.{u}} (hx : 1 ≤ ‖puncturedCoord x‖) :
    Hom.toContinuousMap d.hom x = x :=
  puncturedCoord_injective ((d.puncturedCoord_hom x).trans (d.map_of_one_le hx))

/-- Depths with continuous values give a continuous family of embeddings. -/
theorem continuous_hom {T : Type*} [TopologicalSpace T] (d : T → RadialDepth)
    (hd : ContinuousOn (fun q : T × ℂ => (d q.1).depth q.2) (univ ×ˢ {0}ᶜ)) :
    Continuous fun t => (d t).hom.{u} := by
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  have h : Continuous fun q : T × puncturedPlane.{u} => puncturedCoord q.2 :=
    continuous_puncturedCoord.comp continuous_snd
  have hn : ∀ q : T × puncturedPlane.{u}, ‖puncturedCoord q.2‖ ≠ 0 := fun q =>
    norm_ne_zero_iff.2 (puncturedCoord_ne_zero _)
  have hc : Continuous fun q : T × puncturedPlane.{u} => (d q.1).map (puncturedCoord q.2) :=
    (Real.continuous_exp.comp ((hd.comp_continuous (continuous_fst.prodMk h) fun q =>
      ⟨mem_univ _, puncturedCoord_ne_zero _⟩).add (h.norm.log hn)).neg).smul h
  refine (continuous_puncturedPoint _ hc fun q =>
    (d q.1).map_ne_zero (puncturedCoord_ne_zero _)).congr fun q => ?_
  exact puncturedCoord_injective ((puncturedCoord_puncturedPoint _ _).trans
    ((d q.1).puncturedCoord_hom q.2).symm)

/-- The depth given by an increasing map which fixes the nonpositive numbers. -/
def ofRadial (β : IncreasingMap) (hβ : β.FixesNonpos) : RadialDepth where
  depth z := β (-Real.log ‖z‖)
  contDiffAt z hz := β.contDiff.contDiffAt.comp z
    ((contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.2 hz)).neg
  eq_of_one_le z hz := hβ _ (neg_nonpos.2 (Real.log_nonneg hz))
  radial_neg z hz := by
    have hd : DifferentiableAt ℝ (fun w : ℂ => β (-Real.log ‖w‖)) ((1 : ℝ) • z) := by
      rw [one_smul]
      exact (β.contDiff.contDiffAt.comp z
        ((contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.2 hz)).neg).differentiableAt (by simp)
    have h1 := hd.hasFDerivAt.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const z)
    have h2 := (β.hasDerivAt (-Real.log ‖(1 : ℝ) • z‖)).comp (1 : ℝ)
      (hasDerivAt_log_norm_smul hz one_pos).neg
    rw [one_smul] at h1 h2
    rw [h1.unique h2, inv_one, mul_neg, mul_one]
    exact neg_neg_of_pos (β.deriv_pos _)

/-- A depth followed by an increasing map which fixes the nonpositive numbers. -/
def postcomp (β : IncreasingMap) (hβ : β.FixesNonpos) : RadialDepth where
  depth z := β (d.depth z)
  contDiffAt z hz := β.contDiff.contDiffAt.comp z (d.contDiffAt z hz)
  eq_of_one_le z hz := by
    rw [d.eq_of_one_le z hz, hβ _ (neg_nonpos.2 (Real.log_nonneg hz))]
  radial_neg z hz := by
    have h : HasFDerivAt (fun w => β (d.depth w)) (deriv β (d.depth z) • fderiv ℝ d.depth z) z :=
      (β.hasDerivAt (d.depth z)).comp_hasFDerivAt z
        ((d.contDiffAt z hz).differentiableAt (by simp)).hasFDerivAt
    rw [h.fderiv, smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (β.deriv_pos _) (d.radial_neg z hz)

theorem hom_postcomp (β : IncreasingMap) (hβ : β.FixesNonpos) :
    (d.postcomp β hβ).hom.{u} = d.hom ≫ (ofRadial β hβ).hom := by
  refine punctured_hom_ext fun x => ?_
  rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply, puncturedCoord_hom, puncturedCoord_hom,
    puncturedCoord_hom]
  have hz := puncturedCoord_ne_zero x
  set z := puncturedCoord x
  have hl : Real.log ‖d.map z‖ = -d.depth z := by rw [d.norm_map hz, Real.log_exp]
  simp only [map, factor] at hl ⊢
  simp only [postcomp, ofRadial, hl, neg_neg, smul_smul]
  rw [← Real.exp_add]
  congr 2
  ring

/-- The depth on the segment between two. -/
def mix (t : I) (d d' : RadialDepth) : RadialDepth where
  depth z := (1 - (t : ℝ)) * d.depth z + (t : ℝ) * d'.depth z
  contDiffAt z hz :=
    (contDiffAt_const.mul (d.contDiffAt z hz)).add (contDiffAt_const.mul (d'.contDiffAt z hz))
  eq_of_one_le z hz := by
    rw [d.eq_of_one_le z hz, d'.eq_of_one_le z hz]
    ring
  radial_neg z hz := by
    have h := (d.contDiffAt z hz).differentiableAt (by simp)
    have h' := (d'.contDiffAt z hz).differentiableAt (by simp)
    rw [((h.hasFDerivAt.const_mul (1 - (t : ℝ))).fun_add
      (h'.hasFDerivAt.const_mul (t : ℝ))).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have a := d.radial_neg z hz
    have a' := d'.radial_neg z hz
    rcases t.2.1.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using a
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (by linarith [t.2.2]) a.le)
        (mul_neg_of_pos_of_neg h0 a')

@[simp]
theorem mix_depth (t : I) (d d' : RadialDepth) (z : ℂ) :
    (mix t d d').depth z = (1 - (t : ℝ)) * d.depth z + (t : ℝ) * d'.depth z :=
  rfl

/-- The depth of an embedding which keeps the rays and fixes the points outside the unit disc. -/
def ofHom (f₀ : puncturedPlane.{u} ⟶ puncturedPlane)
    (hray : ∀ z, z ≠ 0 → ∃ s : ℝ, 0 < s ∧ puncturedMap f₀ z = s • z)
    (hfix : ∀ z, 1 ≤ ‖z‖ → puncturedMap f₀ z = z) : RadialDepth where
  depth z := -Real.log ‖puncturedMap f₀ z‖
  contDiffAt z hz := (((contDiffAt_norm ℝ (puncturedMap_ne_zero f₀ hz)).comp z
    (contDiffAt_puncturedMap f₀ hz)).log
      (norm_ne_zero_iff.2 (puncturedMap_ne_zero f₀ hz))).neg
  eq_of_one_le z hz := by rw [hfix z hz]
  radial_neg z hz := by
    let s : ℂ → ℝ := fun w => ‖puncturedMap f₀ w‖ * ‖w‖⁻¹
    have hs : ∀ w, w ≠ 0 → puncturedMap f₀ w = s w • w := fun w hw => by
      obtain ⟨r, hr, e⟩ := hray w hw
      rw [e, show s w = r by
        simp only [s, e, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        rw [mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), mul_one]]
    have hn : DifferentiableAt ℝ (fun w => ‖puncturedMap f₀ w‖) z :=
      ((contDiffAt_puncturedMap f₀ hz).differentiableAt (by simp)).norm ℝ
        (puncturedMap_ne_zero f₀ hz)
    have hn' : DifferentiableAt ℝ (fun w : ℂ => ‖w‖) z := differentiableAt_id.norm ℝ hz
    have hsd : DifferentiableAt ℝ s z :=
      hn.fun_mul (hn'.fun_inv (norm_ne_zero_iff.2 hz))
    have hpos : 0 < s z :=
      mul_pos (norm_pos_iff.2 (puncturedMap_ne_zero f₀ hz)) (inv_pos.2 (norm_pos_iff.2 hz))
    have hdet := det_fderiv_puncturedMap_pos f₀ hz
    have heq : puncturedMap f₀ =ᶠ[𝓝 z] fun w => s w • w := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw using hs w hw
    rw [heq.fderiv_eq, det_fderiv_smul_self hsd] at hdet
    have hsum := pos_of_mul_pos_right hdet hpos.le
    have hd1 : DifferentiableAt ℝ (fun w => -Real.log ‖puncturedMap f₀ w‖) ((1 : ℝ) • z) := by
      rw [one_smul]
      exact ((((contDiffAt_norm ℝ (puncturedMap_ne_zero f₀ hz)).comp z
        (contDiffAt_puncturedMap f₀ hz)).log
          (norm_ne_zero_iff.2 (puncturedMap_ne_zero f₀ hz))).neg).differentiableAt
            (n := ∞) (by simp)
    have h1 := hd1.hasFDerivAt.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const z)
    have hsd' : DifferentiableAt ℝ s ((1 : ℝ) • z) := by rwa [one_smul]
    have h2 := hsd'.hasFDerivAt.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const z)
    have hne : (s ∘ fun t : ℝ => t • z) 1 ≠ 0 := by simpa using hpos.ne'
    have h3 := ((h2.log hne).add (hasDerivAt_log_norm_smul hz one_pos)).neg
    have h4 : (fun t : ℝ => -Real.log ‖puncturedMap f₀ (t • z)‖) =ᶠ[𝓝 1]
        -((fun t => Real.log ((s ∘ fun t : ℝ => t • z) t)) +
          fun t => Real.log ‖t • z‖) := by
      filter_upwards [Ioi_mem_nhds (one_pos : (0 : ℝ) < 1)] with t ht
      have hne' : t • z ≠ 0 := smul_ne_zero (ne_of_gt ht) hz
      simp only [Pi.neg_apply, Pi.add_apply, Function.comp_apply, s]
      rw [← div_eq_mul_inv, Real.log_div (norm_ne_zero_iff.2 (puncturedMap_ne_zero f₀ hne'))
        (norm_ne_zero_iff.2 hne'), sub_add_cancel]
    have e := h1.unique (h3.congr_of_eventuallyEq h4)
    simp only [one_smul, Function.comp_apply, id_eq, inv_one] at e
    rw [e]
    have : 0 < fderiv ℝ s z z / s z + 1 := by
      rw [div_add_one hpos.ne']
      exact div_pos (by linarith) hpos
    linarith

theorem hom_ofHom (f₀ : puncturedPlane.{u} ⟶ puncturedPlane)
    (hray : ∀ z, z ≠ 0 → ∃ s : ℝ, 0 < s ∧ puncturedMap f₀ z = s • z)
    (hfix : ∀ z, 1 ≤ ‖z‖ → puncturedMap f₀ z = z) : (ofHom f₀ hray hfix).hom = f₀ := by
  refine punctured_hom_ext fun x => ?_
  rw [puncturedCoord_hom, ← puncturedMap_puncturedCoord f₀ x]
  have hz := puncturedCoord_ne_zero x
  set z := puncturedCoord x
  obtain ⟨s, hs, e⟩ := hray z hz
  have hl : Real.log ‖puncturedMap f₀ z‖ = Real.log s + Real.log ‖z‖ := by
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
      Real.log_mul hs.ne' (norm_ne_zero_iff.2 hz)]
  rw [map, factor, show (ofHom f₀ hray hfix).depth z = -Real.log ‖puncturedMap f₀ z‖ from rfl, hl,
    e, neg_add, neg_neg, add_neg_cancel_right, Real.exp_log hs]

end RadialDepth

end FactorizationHomology.Bridge

end
