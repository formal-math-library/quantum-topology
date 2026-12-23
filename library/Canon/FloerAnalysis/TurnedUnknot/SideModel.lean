/-
The outgoing end of the trace of the zero-framed unknot as the standard product `S² × S¹`.
-/
import Canon.Lemmas.FloerAnalysis.SphereCircle.WaveDiagram
import Canon.Lemmas.FloerAnalysis.UnknotTrace.Orientation
import Canon.Lemmas.Manifold.Orientation.SphereRetraction
import Canon.Lemmas.Manifold.SphereConnected

/-!
# The outgoing end as the standard product

The standard product `S² × S¹`, in which the equator over the circle is a Heegaard torus, is carried
to the outgoing end of the trace of the zero-framed unknot so that this torus goes to the torus of
radius `1/2` about the circle over the north pole.  The map of the sphere that does this is
`(x, y, h) ↦ (4x, 4y, 5h + 3) / (5 + 3h)`.

## Main definitions

* `FloerAnalysis.UnknotTrace.ofModel`: the diffeomorphism.

## Main results

* `FloerAnalysis.UnknotTrace.preserves_ofModel`: it preserves the orientation.
* `FloerAnalysis.UnknotTrace.ofModel_equator`: the torus.
-/

open scoped Manifold ContDiff Topology
open Metric Module Set Filter
open HeegaardFloer Manifold3.SphereCircle
open Knot.SphereTube (zCoord wCoord)

noncomputable section

namespace FloerAnalysis.UnknotTrace

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The map `(x, y, h) ↦ (4x, 4y, 5h + 3σ) / (5 + 3σh)`. -/
def boostVec (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (5 + 3 * σ * x 2)⁻¹ • !₂[4 * x 0, 4 * x 1, 5 * x 2 + 3 * σ]

/-- On the sphere the denominator is positive. -/
theorem boost_den_pos {σ : ℝ} (hσ : σ ^ 2 = 1) (x : S2) :
    0 < 5 + 3 * σ * (x : EuclideanSpace ℝ (Fin 3)) 2 := by
  have h := Manifold3.sphere_fin_three_sq x
  nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0),
    sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 1),
    sq_nonneg (σ * (x : EuclideanSpace ℝ (Fin 3)) 2 + 1)]

/-- It maps the sphere to itself. -/
theorem boostVec_mem {σ : ℝ} (hσ : σ ^ 2 = 1) (x : S2) :
    boostVec σ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hc := boost_den_pos hσ x
  have h := Manifold3.sphere_fin_three_sq x
  have hn : ‖boostVec σ x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [boostVec, PiLp.smul_apply, Real.norm_eq_abs, sq_abs, smul_eq_mul, mul_pow, inv_pow]
    simp
    field_simp
    linear_combination 16 * h + (9 - 9 * (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2) * hσ
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (boostVec σ x)]

/-- The maps for the two signs are inverse to each other. -/
theorem boostVec_neg_boostVec {σ : ℝ} (hσ : σ ^ 2 = 1) (x : S2) :
    boostVec (-σ) (boostVec σ x) = x := by
  have hc := (boost_den_pos hσ x).ne'
  have h2 : boostVec σ x 2 = (5 + 3 * σ * (x : EuclideanSpace ℝ (Fin 3)) 2)⁻¹ *
      (5 * (x : EuclideanSpace ℝ (Fin 3)) 2 + 3 * σ) := by simp [boostVec]
  have hd : 5 + 3 * -σ * boostVec σ x 2 = 16 / (5 + 3 * σ * (x : EuclideanSpace ℝ (Fin 3)) 2) := by
    rw [h2]
    field_simp
    linear_combination -9 * hσ
  rw [boostVec, hd]
  ext i
  fin_cases i
  · simp [boostVec]
    field_simp
    norm_num
  · simp [boostVec]
    field_simp
    norm_num
  · simp [h2]
    field_simp
    linear_combination -9 * (x : EuclideanSpace ℝ (Fin 3)) 2 * hσ

/-- The map is smooth on the sphere. -/
theorem contMDiff_boost {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ fun x : S2 => (⟨boostVec σ x, boostVec_mem hσ x⟩ : S2) := by
  refine ContMDiff.codRestrict_sphere (fun x => ?_) _
  have h : ContDiffAt ℝ ∞ (boostVec σ) (x : EuclideanSpace ℝ (Fin 3)) := by
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => y i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    refine ((contDiff_const.add (contDiff_const.mul (hc 2))).contDiffAt.inv
      (boost_den_pos hσ x).ne').smul (contDiff_euclidean.2 fun i => ?_).contDiffAt
    fin_cases i
    · exact contDiff_const.mul (hc 0)
    · exact contDiff_const.mul (hc 1)
    · exact (contDiff_const.mul (hc 2)).add contDiff_const
  exact h.contMDiffAt.comp x (contMDiff_coe_sphere x)

/-- The map that takes the equator to the circle at height `3/5`. -/
def boost : S2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S2 where
  toFun x := ⟨boostVec 1 x, boostVec_mem (one_pow 2) x⟩
  invFun x := ⟨boostVec (-1) x, boostVec_mem (by norm_num) x⟩
  left_inv x := Subtype.ext (boostVec_neg_boostVec (one_pow 2) x)
  right_inv x := Subtype.ext (by simpa using boostVec_neg_boostVec (σ := -1) (by norm_num) x)
  contMDiff_toFun := contMDiff_boost (one_pow 2)
  contMDiff_invFun := contMDiff_boost (by norm_num)

/-- The standard product as the outgoing end. -/
def ofModel : SphereCircleModel.Space ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N3 where
  toFun p := factors.symm (boost p.1, p.2)
  invFun y := (boost.symm (factors y).1, (factors y).2)
  left_inv p := by simp
  right_inv y := by simp
  contMDiff_toFun := factors.symm.contMDiff.comp
    (((boost.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).comp
      SphereCircleModel.contMDiff_toProd)
  contMDiff_invFun := SphereCircleModel.contMDiff_ofProd.comp
    (((boost.symm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).comp factors.contMDiff)

/-- The equator goes to the circle of radius `1/2`. -/
theorem ofModel_equator (a u : Circle) : ofModel (equator a u) = ofCoords ((u : ℂ) / 2, a) := by
  refine congrArg factors.symm (Prod.ext (Subtype.ext ?_) rfl)
  show boostVec 1 !₂[(u : ℂ).re, (u : ℂ).im, 0] = sphereVec 1 ((u : ℂ) / 2)
  have hn : ‖(u : ℂ) / 2‖ ^ 2 = 1 / 4 := by rw [norm_div, Circle.norm_coe]; norm_num
  rw [boostVec, sphereVec, hn]
  ext i
  fin_cases i <;> simp <;> ring

/-- The height of a point that comes from the standard product. -/
theorem height_ofModel (p : SphereCircleModel.Space) : height (sidePoint (ofModel p)) =
    (5 * (p.1 : EuclideanSpace ℝ (Fin 3)) 2 + 3) /
      (5 + 3 * (p.1 : EuclideanSpace ℝ (Fin 3)) 2) := by
  have h : factors (ofModel p) = (boost p.1, p.2) := factors.apply_symm_apply _
  rw [height, sidePoint, ambientDiffeo.symm_apply_apply, h]
  show boostVec 1 p.1 2 = _
  simp [boostVec, div_eq_inv_mul]

/-- The solid torus over the upper hemisphere goes to the one about the north pole. -/
theorem image_ofModel_upper : ofModel '' upper = {y | y ∉ belt ∧ ‖zCoord (topVec y)‖ ≤ 1 / 2} := by
  have key : ∀ p, ofModel p ∉ belt ∧ ‖zCoord (topVec (ofModel p))‖ ≤ 1 / 2 ↔
      p ∈ upper := fun p => by
    have hc : 0 < 5 + 3 * (p.1 : EuclideanSpace ℝ (Fin 3)) 2 := by
      simpa using boost_den_pos (one_pow 2) p.1
    have hb : ∀ h : ofModel p ∉ belt, 1 + height (sidePoint (ofModel p)) =
        2 / (1 + ‖zCoord (topVec (ofModel p))‖ ^ 2) := fun h => by
      rw [← chart_topVec h]
      simpa [pos] using one_add_mul_height pos (topVec (ofModel p))
    constructor
    · rintro ⟨h, ha⟩
      have h1 := hb h
      have h2 : (8 : ℝ) / 5 ≤ 2 / (1 + ‖zCoord (topVec (ofModel p))‖ ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [norm_nonneg (zCoord (topVec (ofModel p)))]
      rw [← h1, height_ofModel] at h2
      have h3 : (3 : ℝ) / 5 ≤ (5 * (p.1 : EuclideanSpace ℝ (Fin 3)) 2 + 3) /
        (5 + 3 * (p.1 : EuclideanSpace ℝ (Fin 3)) 2) := by linarith
      rw [div_le_div_iff₀ (by norm_num) hc] at h3
      show 0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2
      linarith
    · intro (h : 0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2)
      have h3 : (3 : ℝ) / 5 ≤ height (sidePoint (ofModel p)) := by
        rw [height_ofModel, div_le_div_iff₀ (by norm_num) hc]
        linarith
      have hnb : ofModel p ∉ belt := fun h' => by
        have h'' : height (sidePoint (ofModel p)) = -1 := h'
        linarith
      have h1 := hb hnb
      have h2 : (8 : ℝ) / 5 ≤ 2 / (1 + ‖zCoord (topVec (ofModel p))‖ ^ 2) := by linarith
      rw [div_le_div_iff₀ (by norm_num) (by positivity)] at h2
      refine ⟨hnb, ?_⟩
      nlinarith [norm_nonneg (zCoord (topVec (ofModel p)))]
  exact Subset.antisymm (image_subset_iff.2 fun p hp => (key p).2 hp) fun y hy =>
    ⟨ofModel.symm y, (key _).1 (by rwa [ofModel.apply_symm_apply]), ofModel.apply_symm_apply y⟩

/-- The coordinates of a point that comes from the standard product. -/
theorem topVec_ofModel (p : SphereCircleModel.Space) : topVec (ofModel p) =
    pair ((2 * (1 + (p.1 : EuclideanSpace ℝ (Fin 3)) 2))⁻¹ •
      (⟨(p.1 : EuclideanSpace ℝ (Fin 3)) 0, (p.1 : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ)) p.2 := by
  have hc : 0 < 5 + 3 * (p.1 : EuclideanSpace ℝ (Fin 3)) 2 := by
    simpa using boost_den_pos (one_pow 2) p.1
  have hc' := hc.ne'
  have h : factors (ofModel p) = (boost p.1, p.2) := factors.apply_symm_apply _
  have hp : plane (sidePoint (ofModel p)) = (4 / (5 + 3 * (p.1 : EuclideanSpace ℝ (Fin 3)) 2) : ℝ) •
      (⟨(p.1 : EuclideanSpace ℝ (Fin 3)) 0, (p.1 : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ) := by
    rw [plane, sidePoint, ambientDiffeo.symm_apply_apply, h]
    show (⟨boostVec 1 p.1 0, boostVec 1 p.1 1⟩ : ℂ) = _
    refine Complex.ext ?_ ?_
    · rw [Complex.smul_re]
      simp [boostVec]
      ring
    · rw [Complex.smul_im]
      simp [boostVec]
      ring
  have hf : fib (sidePoint (ofModel p)) = p.2 := by rw [fib_sidePoint, h]
  have hs : 1 + (5 * (p.1 : EuclideanSpace ℝ (Fin 3)) 2 + 3) /
      (5 + 3 * (p.1 : EuclideanSpace ℝ (Fin 3)) 2) =
      8 * (1 + (p.1 : EuclideanSpace ℝ (Fin 3)) 2) /
        (5 + 3 * (p.1 : EuclideanSpace ℝ (Fin 3)) 2) := by
    rw [eq_div_iff hc', add_mul, div_mul_cancel₀ _ hc']
    ring
  rw [topVec, chartInv, hp, hf, smul_smul]
  congr 2
  simp only [pos, one_mul]
  rw [height_ofModel, hs, inv_div, mul_inv, mul_comm (8 : ℝ)]
  by_cases h0 : 1 + (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0
  · simp [h0]
  · field_simp
    norm_num

/-- The pairing of two complex coordinates, as a linear map. -/
def pairLinear : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => pair q.1 q.2
      map_add' := fun q q' => by ext i; fin_cases i <;> simp [pair]
      map_smul' := fun r q => by ext i; fin_cases i <;> simp [pair] }

/-- The point of the standard product over the north pole and `1`. -/
abbrev topPoint : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

/-- The map `(x, y, h) ↦ ((x + i y) / 4, i h)`. -/
def topLinear : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  pairLinear.comp (((1 / 4 : ℝ) • (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod (EuclideanSpace.proj 1)))).prod
      ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight Complex.I))

/-- It is the derivative of the coordinates over punctured space. -/
theorem hasFDerivAt_topVec : HasFDerivAt (fun y => topVec (ofModel (SpinAdmissible.shellMap y)))
    topLinear topPoint := by
  have hne : topPoint ≠ 0 := by simp [topPoint]
  have hn1 : ‖topPoint‖ = 1 := by simp [topPoint]
  have hN : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖)
      (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) topPoint := by
    have h := (hasStrictFDerivAt_norm_sq topPoint).hasFDerivAt.sqrt (by rw [hn1]; norm_num)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [hn1, topPoint, EuclideanSpace.inner_single_left]
  have hz : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => (⟨y 0, y 1⟩ : ℂ))
      (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
        ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod (EuclideanSpace.proj 1)))
      topPoint :=
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod
        (EuclideanSpace.proj 1))).hasFDerivAt
  have hr : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) =>
      (2 * (1 + ‖y‖⁻¹ * y 2))⁻¹ * ‖y‖⁻¹) topPoint := by
    have hi := hN.differentiableAt.inv (by rw [hn1]; exact one_ne_zero)
    refine DifferentiableAt.mul (DifferentiableAt.inv ((((hi.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt).const_add 1).const_mul 2)) ?_) hi
    simp [hn1, topPoint]
  have hw : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => (Circle.exp (Real.log ‖y‖) : ℂ))
      ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight Complex.I)
      topPoint := by
    have h := ((hN.log (by rw [hn1]; exact one_ne_zero)).smul_const Complex.I).cexp
    simp only [Circle.coe_exp]
    refine (h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_))
    simp [hn1]
  have h := pairLinear.hasFDerivAt.comp topPoint ((hr.hasFDerivAt.smul hz).prodMk hw)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq ?_
  · have hz0 : (⟨topPoint 0, topPoint 1⟩ : ℂ) = 0 := by apply Complex.ext <;> simp [topPoint]
    refine congrArg (fun L => pairLinear.comp (ContinuousLinearMap.prod L _))
      (ContinuousLinearMap.ext fun v => ?_)
    rw [hz0]
    simp [hn1, topPoint]
    norm_num
  · filter_upwards [isOpen_ne.mem_nhds hne] with y hy
    rw [topVec_ofModel, SphereCircleWaves.coe_shellMap_fst hy, SphereCircleWaves.shellMap_snd hy]
    refine congrArg (fun z => pair z _) (Complex.ext ?_ ?_) <;> simp <;> ring

/-- The standard product is carried to the outgoing end with its orientation. -/
theorem preserves_ofModel : SphereCircleModel.orientation.Preserves endOrientation ofModel := by
  have : ConnectedSpace S2 := Manifold.connectedSpace_sphere 2
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hne : topPoint ≠ 0 := by simp [topPoint]
  set p := SpinAdmissible.shellMap topPoint with hp
  have hb : ofModel p ∉ belt := by
    have h : ofModel p ∈ ofModel '' upper := mem_image_of_mem _ (by
      show 0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2
      rw [hp, SphereCircleWaves.coe_shellMap_fst hne]
      simp [topPoint])
    rw [image_ofModel_upper] at h
    exact h.1
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) ofModel p :=
    (ofModel.contMDiff p).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt (𝓡 3) (𝓡 4) (fun q => topVec (ofModel q)) p :=
    ((contMDiffAt_topVec hb).mdifferentiableAt (by simp)).comp p hd
  have h₂ : SphereCircleModel.orientation.PreservesAt (Manifold.sphereOrientation 3)
      (surgeryMap ∘ ofModel) p := by
    refine (Manifold.Orientation.preservesAt_sphereRetraction_iff finrank_euclideanSpace_fin hF
      (topVec_ne_zero _) ((SphereCircleModel.isLocalFrameOn_frame.toBasisAt (mem_univ p)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)) rfl).2 ?_
    have hc := hF.hasMFDerivAt.comp topPoint
      ((SpinAdmissible.contMDiffAt_shellMap hne).mdifferentiableAt (by simp)).hasMFDerivAt
    have hu := hasMFDerivAt_unique hc hasFDerivAt_topVec.hasMFDerivAt
    have hL : ∀ j : Fin 3, topLinear ((‖topPoint‖ / 2) • EuclideanSpace.single j (1 : ℝ)) =
        (1 / 2 : ℝ) • ![pair (1 / 4) 0, pair (Complex.I / 4) 0, pair 0 Complex.I] j := fun j => by
      rw [show ‖topPoint‖ = 1 by simp [topPoint], map_smul]
      congr 1
      ext i
      fin_cases j <;> fin_cases i <;> simp [topLinear, pairLinear, pair]
    have hcol : ∀ j : Fin 3, (mfderiv (𝓡 3) (𝓡 4) (fun q => topVec (ofModel q)) p
        (SphereCircleModel.frame j p) : EuclideanSpace ℝ (Fin 4)) =
        (1 / 2 : ℝ) • ![pair (1 / 4) 0, pair (Complex.I / 4) 0, pair 0 Complex.I] j := fun j => by
      rw [hp, (SpinAdmissible.mfderiv_shellMap hne).2 j]
      exact (congrArg (fun L => L ((‖topPoint‖ / 2) • EuclideanSpace.single j (1 : ℝ))) hu).trans
        (hL j)
    have h0 : topVec (ofModel p) = pair 0 1 := by
      rw [topVec_ofModel, hp, SphereCircleWaves.coe_shellMap_fst hne,
        SphereCircleWaves.shellMap_snd hne]
      ext i
      fin_cases i <;> simp [pair, topPoint]
    have hB : ∀ j : Fin 3, ((SphereCircleModel.isLocalFrameOn_frame.toBasisAt (mem_univ p)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)) (Fin.cast
          (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm j) = SphereCircleModel.frame j p := fun j => by
      simp [IsLocalFrameOn.toBasisAt_coe]
    let C : Fin 4 → EuclideanSpace ℝ (Fin 4) := Fin.cons (pair 0 1) fun j : Fin 3 =>
      (1 / 2 : ℝ) • ![pair (1 / 4) 0, pair (Complex.I / 4) 0, pair 0 Complex.I] j
    refine lt_of_lt_of_eq (b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det C) ?_
      (congrArg _ (funext fun i => Fin.cases h0.symm (fun j =>
      (hcol j).symm.trans (congrArg (mfderiv (𝓡 3) (𝓡 4) (fun q => topVec (ofModel q)) p)
        (hB j).symm)) i))
    rw [show C = ![pair 0 1, (1 / 2 : ℝ) • pair (1 / 4) 0, (1 / 2 : ℝ) • pair (Complex.I / 4) 0,
      (1 / 2 : ℝ) • pair 0 Complex.I] from funext fun i => by fin_cases i <;> rfl, Basis.det_apply,
      Matrix.det_succ_row_zero]
    simp [ Fin.sum_univ_succ, Matrix.det_fin_three, Basis.toMatrix_apply, pair, Fin.succAbove]
  have h₁ : SphereCircleModel.orientation.PreservesAt endOrientation ofModel p :=
    Manifold.Orientation.PreservesAt.of_comp_left (preservesAt_surgeryMap hb) h₂
      ((contMDiffAt_surgeryMap hb).mdifferentiableAt (by simp)) hd
  exact fun x => h₁.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
    (fun y _ => ofModel.isLocalDiffeomorph y) (mem_univ p) (mem_univ x)

end FloerAnalysis.UnknotTrace
