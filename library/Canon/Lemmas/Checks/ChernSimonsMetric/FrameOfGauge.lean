/-
The orthonormal frame that a gauge of a hyperbolic 3-manifold gives.
-/
import Canon.Lemmas.Checks.ChernSimonsMetric.InvariantField
import Canon.Lemmas.Checks.ChernSimonsMetric.PulledFrame
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# The frame of a gauge

A smooth map of hyperbolic 3-space to `SL(2, ℂ)`, equivariant up to sign, becomes a lift of an
orthonormal frame after multiplication by upper triangular matrices on the right.

## Main results

* `Checks.ChernSimonsMetric.exists_frame_of_equivariant`
-/

open Set Filter Topology ComplexConjugate Hyperbolic Hyperbolic.GaugeVolumeForm
open Hyperbolic.CoordinateModels
open scoped Manifold MatrixGroups ContDiff

noncomputable section

namespace Checks.ChernSimonsMetric

open UpperHalfSpace

variable {g : UpperHalfSpace → SL(2, ℂ)}

/-- The matrix `g p`, corrected by an upper triangular one so that it carries the base point to
`p`. -/
def overMatrix (g : UpperHalfSpace → SL(2, ℂ)) (p : UpperHalfSpace) : SL(2, ℂ) :=
  g p * toPointMatrix ((moebius (g p))⁻¹ p)

/-- The corrected matrix carries the base point to `p`. -/
theorem moebius_overMatrix_basePoint (p : UpperHalfSpace) :
    moebius (overMatrix g p) basePoint = p := by
  rw [overMatrix, map_mul, IsometryEquiv.mul_apply, moebius_toPointMatrix,
    IsometryEquiv.apply_inv_self]

/-- The corrected matrices are equivariant where the given ones are. -/
theorem moebius_overMatrix_apply {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {p : UpperHalfSpace}
    (h : moebius (g (γ p)) = γ * moebius (g p)) :
    moebius (overMatrix g (γ p)) = γ * moebius (overMatrix g p) := by
  have h1 : (moebius (g (γ p)))⁻¹ (γ p) = (moebius (g p))⁻¹ p := by
    rw [h, mul_inv_rev, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]
  rw [overMatrix, overMatrix, h1, map_mul, map_mul, h, mul_assoc]

/-- The image at `p` of a vector `v` at the base point under the corrected matrix. -/
def gaugeVector (g : UpperHalfSpace → SL(2, ℂ)) (v : ℂ × ℝ) (p : UpperHalfSpace) : ℂ × ℝ :=
  fderiv ℝ (coordinateMap (moebius (overMatrix g p))) (coords basePoint) v

/-- The image of a vector from the first column of the map. -/
theorem gaugeVector_eq (v : ℂ × ℝ) (p : UpperHalfSpace) :
    let μ : ℂ := g p 0 0 - p.z * g p 1 0
    let ν : ℂ := p.t * g p 1 0
    Complex.normSq μ + Complex.normSq ν ≠ 0 ∧ gaugeVector g v p =
      (p.t / (Complex.normSq μ + Complex.normSq ν)) •
        (μ ^ 2 * v.1 - conj ν ^ 2 * conj v.1 + 2 * conj ν * μ * v.2,
          (Complex.normSq μ - Complex.normSq ν) * v.2 - 2 * (ν * μ * v.1).re) := by
  intro μ ν
  set q := (moebius (g p))⁻¹ p with hq
  set s : ℝ := Real.sqrt q.t with hs
  have hpt' : p.t ≠ 0 := p.t_pos.ne'
  have hpt : (p.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpt'
  obtain ⟨h1, h2, -⟩ := apply_zero_of_moebius_basePoint (moebius_overMatrix_basePoint (g := g) p)
  have hi : ∀ i, overMatrix g p i 0 = g p i 0 * s := fun i => by
    rw [overMatrix, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [toPointMatrix, ← hq, ← hs]
  have hc := hi 1
  have ha := hi 0
  have hd : conj (overMatrix g p 1 1) = s * μ / p.t := by
    rw [eq_div_iff hpt]
    rw [ha, hc] at h2
    linear_combination -h2
  have hcν : overMatrix g p 1 0 = s * ν / p.t := by
    rw [hc]
    field_simp
    ring
  have hd' : overMatrix g p 1 1 = s * conj μ / p.t := by
    have := congrArg conj hd
    simpa using this
  have hN : s ^ 2 * (Complex.normSq μ + Complex.normSq ν) = p.t := by
    rw [hcν, hd'] at h1
    simp only [map_div₀, map_mul, Complex.normSq_ofReal, Complex.normSq_conj] at h1
    field_simp at h1
    linear_combination h1
  have hN0 : Complex.normSq μ + Complex.normSq ν ≠ 0 := fun h => by
    rw [h, mul_zero] at hN
    exact p.t_pos.ne hN
  refine ⟨hN0, ?_⟩
  rw [div_eq_of_eq_mul hN0 hN.symm]
  refine Prod.ext ?_ ?_
  · refine (fderiv_moebius_basePoint_fst _ _).trans ?_
    rw [moebius_overMatrix_basePoint, hcν, hd']
    simp [imageHoriz]
    field_simp
  · refine (fderiv_moebius_basePoint_snd _ _).trans ?_
    rw [moebius_overMatrix_basePoint, hcν, hd']
    simp [imageVert]
    field_simp
    ring

/-- The image of a vector is a smooth function of the point. -/
theorem contDiff_gaugeVector (hg : ContDiffOn ℝ ∞ (gaugeEntries g) {x | 0 < x.2}) (v : ℂ × ℝ) :
    ContDiff ℝ ∞ fun y => gaugeVector g v (logChart y) := by
  let μ : EuclideanSpace ℝ (Fin 3) → ℂ := fun y =>
    logEntry g 0 0 y - (logChart y).z * logEntry g 1 0 y
  let ν : EuclideanSpace ℝ (Fin 3) → ℂ := fun y => (logChart y).t * logEntry g 1 0 y
  have hz : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => (logChart y).z :=
    contDiff_fst.comp contDiff_fromLog
  have ht : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => (logChart y).t :=
    contDiff_snd.comp contDiff_fromLog
  have hμ : ContDiff ℝ ∞ μ := (contDiff_logEntry hg 0 0).sub (hz.mul (contDiff_logEntry hg 1 0))
  have hν : ContDiff ℝ ∞ ν :=
    (Complex.ofRealCLM.contDiff.comp ht).mul (contDiff_logEntry hg 1 0)
  have hn : ∀ {f : EuclideanSpace ℝ (Fin 3) → ℂ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun y => Complex.normSq (f y) := fun hf => by
    simp only [Complex.normSq_apply]
    have h1 := Complex.reCLM.contDiff.comp hf
    have h2 := Complex.imCLM.contDiff.comp hf
    exact (h1.mul h1).add (h2.mul h2)
  have h : (fun y => gaugeVector g v (logChart y)) = fun y =>
      ((logChart y).t / (Complex.normSq (μ y) + Complex.normSq (ν y))) •
        (μ y ^ 2 * v.1 - conj (ν y) ^ 2 * conj v.1 + 2 * conj (ν y) * μ y * v.2,
          (Complex.normSq (μ y) - Complex.normSq (ν y)) * v.2 - 2 * (ν y * μ y * v.1).re) :=
    funext fun y => (gaugeVector_eq v (logChart y)).2
  have hc := Complex.conjCLE.contDiff.comp hν
  rw [h]
  refine ContDiff.smul (ht.div ((hn hμ).add (hn hν)) fun y => (gaugeVector_eq v (logChart y)).1)
    (ContDiff.prodMk ?_ ?_)
  · exact (((hμ.pow 2).mul contDiff_const).sub ((hc.pow 2).mul contDiff_const)).add
      (((contDiff_const.mul hc).mul hμ).mul contDiff_const)
  · exact (((hn hμ).sub (hn hν)).mul contDiff_const).sub
      (contDiff_const.mul (Complex.reCLM.contDiff.comp ((hν.mul hμ).mul contDiff_const)))

/-- The images of a vector are equivariant where the map is. -/
theorem fderiv_gaugeVector {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {p : UpperHalfSpace}
    (h : moebius (g (γ p)) = γ * moebius (g p)) (v : ℂ × ℝ) :
    fderiv ℝ (coordinateMap γ) (coords p) (gaugeVector g v p) = gaugeVector g v (γ p) := by
  rw [gaugeVector, gaugeVector, moebius_overMatrix_apply h, fderiv_coordinateMap_mul,
    ContinuousLinearMap.comp_apply, moebius_overMatrix_basePoint]

/-- The images of the standard frame are orthonormal. -/
theorem isHyperbolicOrthonormal_gaugeVector (p : UpperHalfSpace) :
    IsHyperbolicOrthonormal p fun k => gaugeVector g (verticalTuple 1 k) p := by
  intro i j
  have h := inner_fderiv_coordinateMap (moebius (overMatrix g p)) basePoint (verticalTuple 1 i)
    (verticalTuple 1 j)
  rw [basePoint_t, one_pow, mul_one, moebius_overMatrix_basePoint] at h
  refine h.trans ?_
  fin_cases i <;> fin_cases j <;> simp [verticalTuple]

/-- The image of a vector in the coordinates `(x, y, log t)`. -/
def logVector (g : UpperHalfSpace → SL(2, ℂ)) (v : ℂ × ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(gaugeVector g v (logChart y)).1.re, (gaugeVector g v (logChart y)).1.im,
    (gaugeVector g v (logChart y)).2 / Real.exp (y 2)]

/-- The image of a vector in the two coordinate systems. -/
theorem fderiv_fromLog_logVector (v : ℂ × ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ fromLog y (logVector g v y) = gaugeVector g v (logChart y) := by
  rw [fderiv_fromLog]
  refine Prod.ext (Complex.re_add_im _) ?_
  show Real.exp (y 2) * ((gaugeVector g v (logChart y)).2 / Real.exp (y 2)) = _
  field_simp

/-- The image of a vector is smooth in the coordinates `(x, y, log t)`. -/
theorem contDiff_logVector (hg : ContDiffOn ℝ ∞ (gaugeEntries g) {x | 0 < x.2}) (v : ℂ × ℝ) :
    ContDiff ℝ ∞ (logVector g v) := by
  have h := contDiff_gaugeVector hg v
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact Complex.reCLM.contDiff.comp (contDiff_fst.comp h)
  · exact Complex.imCLM.contDiff.comp (contDiff_fst.comp h)
  · exact (contDiff_snd.comp h).div (contDiff_euclidean.1 contDiff_id 2).exp fun y =>
      (Real.exp_pos _).ne'

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {h : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {S : CompleteStructure M}
  (hΦ : IsDevelopingCover isModel_upperHalfSpaceCoord h (S.proj ∘ upperHalfSpacePoint))
include hΦ

/-- **The frame of a map.** -/
theorem exists_frame_of_equivariant (hg : ContDiffOn ℝ ∞ (gaugeEntries g) {x | 0 < x.2})
    (heq : ∀ γ ∈ S.Γ, ∀ p, moebius (g (γ p)) = γ * moebius (g p)) :
    ∃ e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ ∧
      (∀ x i j, h.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
      ∀ k p, halfFrame S e k (coords p) = gaugeVector g (verticalTuple 1 k) p := by
  let P : EuclideanSpace ℝ (Fin 3) → M := fun y => S.proj (logChart y)
  have hsurj : Function.Surjective P := S.proj_surj.comp logChartHomeomorph.surjective
  have hP : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ P := fun y =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall (contMDiff_proj_logChart hΦ))
      (bijective_mfderiv_proj_logChart hΦ y)
  have hfield : ∀ k : Fin 3, ∃ f : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, f x⟩ : TangentBundle (𝓡 3) M)) ∧
        ∀ y, mfderiv (𝓡 3) (𝓡 3) P y (logVector g (verticalTuple 1 k) y) = f (P y) := fun k => by
    refine exists_contMDiff_of_isLocalDiffeomorph hP hsurj
      (contMDiff_vectorSpace_iff_contDiff.2 (contDiff_logVector hg (verticalTuple 1 k)))
      fun y z hyz => ?_
    obtain ⟨γ, hγ, hγy⟩ := S.proj_eq_iff_exists_mem.1 hyz
    obtain ⟨L, hL⟩ := exists_deck_fderiv hΦ hγ y
    have hz : toLog (coords (γ (logChart y))) = z := by
      rw [hγy]
      exact toLog_fromLog z
    rw [hz] at hL
    have h1 : L (logVector g (verticalTuple 1 k) y) = logVector g (verticalTuple 1 k) z := by
      refine injective_fderiv_fromLog z ((hL _).2.trans ?_)
      rw [fderiv_fromLog_logVector, fderiv_fromLog_logVector, ← hγy]
      exact fderiv_gaugeVector (heq γ hγ _) _
    rw [← h1]
    exact (hL _).1.symm
  choose e he heP using hfield
  have horth : ∀ x i j, h.inner x (e i x) (e j x) = if i = j then 1 else 0 := fun x i j => by
    obtain ⟨y, rfl⟩ := hsurj x
    rw [← heP, ← heP]
    refine (inner_mfderiv_proj_logChart hΦ y _ _).trans ?_
    have h1 := isHyperbolicOrthonormal_gaugeVector (g := g) (logChart y) i j
    have h2 : (logChart y).t = Real.exp (y 2) := rfl
    rw [h2] at h1
    have h3 : (if i = j then (1 : ℝ) else 0) =
        (if i = j then Real.exp (y 2) ^ 2 else 0) / Real.exp (y 2) ^ 2 := by
      split_ifs
      · field_simp
      · simp
    rw [h3, ← h1]
    simp [logVector]
    field_simp
    ring
  have hli : ∀ x, LinearIndependent ℝ fun i => (e i x : EuclideanSpace ℝ (Fin 3)) := fun x =>
    Fintype.linearIndependent_iff.2 fun c hc j => by
      have h1 : h.inner x (∑ i, c i • e i x) (e j x) = 0 := by
        rw [show ∑ i, c i • e i x = 0 from hc]
        simp
      simpa [horth] using h1
  refine ⟨e, ⟨fun {x} _ => hli x, fun {x} _ => ?_, fun k => (he k).contMDiffOn⟩, horth,
    fun k p => ?_⟩
  · exact ((hli x).span_eq_top_of_card_eq_finrank
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin 3)).symm).ge
  · have h1 : logFrame S e k (toLog (coords p)) =
        logVector g (verticalTuple 1 k) (toLog (coords p)) :=
      (bijective_mfderiv_proj_logChart hΦ _).1 ((mfderiv_logFrame hΦ k _).trans (heP k _).symm)
    rw [halfFrame, h1, fderiv_fromLog_logVector, logChart_toLog]

end Checks.ChernSimonsMetric

end
