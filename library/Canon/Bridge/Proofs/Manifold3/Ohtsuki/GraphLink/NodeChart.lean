/-
The map of a node and the halves of its bands among stacked circles.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.SlotFrame
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.NodePoint
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.NodeEnds
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.BandPlane
import Canon.Lemmas.Clasper.GraphTransport

/-!
# The chart of a node among stacked circles

Around a node the map is that of the node among the three planes of a slot, carried into space
with the mirror image that makes it preserve the orientation.  Along each slot it is handed over,
where both are polar, to the half of the band in the disc spanned by the circle of the strand,
turned to the time of the line and with the height growing evenly across the disc.

## Main definitions

* `GraphLink.lineSign`, `GraphLink.lineAngle`, `GraphLink.bandRate`: the place and the speed of a
  band in its disc.
* `GraphLink.slotPart`, `GraphLink.bandPart`, `GraphLink.nodeSpace`: the map into space.
* `GraphLink.nodeChart`: the map into the model space of a star chart.

## Main results

* `GraphLink.nodeSpace_eq_slotPart`, `GraphLink.nodeSpace_eq_bandPart`,
  `GraphLink.nodeSpace_surface`: the map on the core, on the bands and on the surface.
* `GraphLink.det_fderiv_nodeChart_pos`: it preserves the orientation.
-/

noncomputable section

open Set Function Filter Module
open scoped ContDiff Topology Real

namespace Manifold3.GraphLink

open Canon.UnknotTube (V contDiff_coord)
open Clasper (slotDir slotRot)
open Clasper.GraphLink (mirrorMap mirrorSign breadth_pos)
open Clasper.ModelBridge (step step_nonneg step_le_one step_eq_zero step_eq_one contDiff_step
  breadth planeChart)
open Canon.StrandSystem (sweep spread spread_base)

/-! ### Definitions -/

/-- The sign with which a band runs about the axis, and with which its height grows downwards. -/
def lineSign : Fin 3 → ℝ := ![1, -1, 1]

variable {N d : ℕ}

/-- The angle about the axis of the line `j` of the slot `v`. -/
def lineAngle (v : Fin d) (fw : Bool) (c : ℝ) (j : Fin 3) : ℝ :=
  2 * π * slotClock d v fw c (slotTime j)

/-- The turn about the axis per unit across the band `j`. -/
def bandRate (d : ℕ) (fw : Bool) (k c : ℝ) (j : Fin 3) : ℝ :=
  2 * π * (dirSign fw * c * (lineSign j * k)) / (5 * breadth * d)

/-- The node, mirrored for time running backwards, in the slot `v`. -/
def slotPart (t : Fin 3 → Fin N) (v : Fin d) (fw : Bool) (k c : ℝ) (p : ℝ × ℂ) : V :=
  frameSpace t d v fw c (nodePoint k (mirrorMap (!fw) p))

/-- Half the band at the slot `j`, in the disc of its strand. -/
def bandPart (t : Fin 3 → Fin N) (v : Fin d) (fw : Bool) (k c β : ℝ) (j : Fin 3) (p : ℝ × ℂ) :
    V :=
  !₂[(Complex.exp (lineAngle v fw c j * Complex.I) *
      bandPlane β (bandRate d fw k c j) (slotX j p.2) (slotY j p.2)).re,
    (Complex.exp (lineAngle v fw c j * Complex.I) *
      bandPlane β (bandRate d fw k c j) (slotX j p.2) (slotY j p.2)).im,
    -((t (lineOfRank j) : ℕ) + 1 : ℝ) - dirSign fw * lineSign j * p.1]

/-- Where the band takes over from the node. -/
def bandSwitch (x : ℝ) : ℝ := step (2552 / 1000) (2555 / 1000) x

/-- The node with the halves of its bands, in space. -/
def nodeSpace (t : Fin 3 → Fin N) (v : Fin d) (fw : Bool) (k c : ℝ) (β : Fin 3 → ℝ) (p : ℝ × ℂ) :
    V :=
  slotPart t v fw k c p +
    ∑ j, bandSwitch (slotX j p.2) • (bandPart t v fw k c (β j) j p - slotPart t v fw k c p)

/-- The node with the halves of its bands, in the model space of a star chart. -/
def nodeChart (t : Fin 3 → Fin N) (v : Fin d) (fw : Bool) (k c : ℝ) (β : Fin 3 → ℝ) (p : ℝ × ℂ) :
    ℝ × ℂ :=
  Clasper.modelToEuclidean.symm (nodeSpace t v fw k c β p)

variable (t : Fin 3 → Fin N) (v : Fin d) (fw : Bool) (k c : ℝ)

/-- The mirror map is smooth. -/
theorem contDiff_mirrorMap (b : Bool) : ContDiff ℝ ∞ (mirrorMap b) :=
  (contDiff_const.mul contDiff_fst).prodMk contDiff_snd

/-- The part of the map along the slots is smooth. -/
theorem contDiff_slotPart : ContDiff ℝ ∞ (slotPart t v fw k c) :=
  (contDiff_frameSpace t v fw c).comp ((contDiff_nodePoint k).comp (contDiff_mirrorMap _))

/-- The part of the map along each band is smooth. -/
theorem contDiff_bandPart {β : ℝ} (hβ : |β| < 1) (j : Fin 3) :
    ContDiff ℝ ∞ (bandPart t v fw k c β j) := by
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℂ => Complex.exp (lineAngle v fw c j * Complex.I) *
      bandPlane β (bandRate d fw k c j) (slotX j p.2) (slotY j p.2) :=
    contDiff_const.mul ((contDiff_bandPlane hβ _).comp
      (((contDiff_slotX j).comp contDiff_snd).prodMk ((contDiff_slotY j).comp contDiff_snd)))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [bandPart, Function.comp_def] using Complex.reCLM.contDiff.comp hz
  · simpa [bandPart, Function.comp_def] using Complex.imCLM.contDiff.comp hz
  · simpa [bandPart, Function.comp_def] using (contDiff_const
      (c := -((t (lineOfRank j) : ℕ) + 1 : ℝ))).sub
      ((contDiff_const (c := dirSign fw * lineSign j)).mul (contDiff_fst (E := ℝ) (F := ℂ)))

/-- The map of the node into space is smooth. -/
theorem contDiff_nodeSpace {β : Fin 3 → ℝ} (hβ : ∀ j, |β j| < 1) :
    ContDiff ℝ ∞ (nodeSpace t v fw k c β) :=
  (contDiff_slotPart t v fw k c).add (ContDiff.sum fun j _ =>
    ((contDiff_step.comp ((contDiff_slotX j).comp contDiff_snd))).smul
      ((contDiff_bandPart t v fw k c (hβ j) j).sub (contDiff_slotPart t v fw k c)))

/-! ### The values -/

/-- The switch to the band is off up to 2552/1000. -/
theorem bandSwitch_eq_zero {x : ℝ} (h : x ≤ 2552 / 1000) : bandSwitch x = 0 :=
  step_eq_zero (by norm_num) h

/-- The switch to the band is on from 2555/1000. -/
theorem bandSwitch_eq_one {x : ℝ} (h : 2555 / 1000 ≤ x) : bandSwitch x = 1 :=
  step_eq_one (by norm_num) h

/-- Short of the bands only the node counts. -/
theorem nodeSpace_eq_slotPart (β : Fin 3 → ℝ) {p : ℝ × ℂ}
    (h : ∀ j, slotX j p.2 ≤ 2552 / 1000) :
    nodeSpace t v fw k c β p = slotPart t v fw k c p := by
  simp [nodeSpace, bandSwitch_eq_zero (h _)]

/-- Over the strip of one slot only that slot counts. -/
theorem nodeSpace_eq_mix (β : Fin 3 → ℝ) {j : Fin 3} {p : ℝ × ℂ} (hx : 0 ≤ slotX j p.2)
    (hy : |slotY j p.2| ≤ 12 / 5) :
    nodeSpace t v fw k c β p = slotPart t v fw k c p +
      bandSwitch (slotX j p.2) • (bandPart t v fw k c (β j) j p - slotPart t v fw k c p) := by
  rw [nodeSpace, Finset.sum_eq_single j (fun i _ hij => by
    rw [bandSwitch_eq_zero (by linarith [slotX_le_of_ne hij hy]), zero_smul]) (by simp)]

/-- Beyond the transition only the band counts. -/
theorem nodeSpace_eq_bandPart (β : Fin 3 → ℝ) {j : Fin 3} {p : ℝ × ℂ}
    (hx : 2555 / 1000 ≤ slotX j p.2) (hy : |slotY j p.2| ≤ 12 / 5) :
    nodeSpace t v fw k c β p = bandPart t v fw k c (β j) j p := by
  rw [nodeSpace_eq_mix t v fw k c β (by linarith) hy, bandSwitch_eq_one hx, one_smul,
    add_sub_cancel]

/-- Polar form of the complex number of modulus `exp (-R)` and argument `a`. -/
theorem exp_neg_mul_cos_sin (R a : ℝ) :
    ((Real.exp (-R) : ℝ) : ℂ) * Complex.exp (a * Complex.I) =
      ⟨Real.exp (-R) * Real.cos a, Real.exp (-R) * Real.sin a⟩ :=
  Complex.ext (by simp [Complex.exp_re, Complex.exp_im])
    (by simp [Complex.exp_re, Complex.exp_im])

/-- For small scale the coordinate across a band stays within one fifth. -/
theorem abs_band_across_le {k y : ℝ} (hk : 0 < k) (hk' : k ≤ 1 / 10) (hy : |y| ≤ 12 / 5) :
    |k * (y / breadth)| ≤ 1 / 5 := by
  rw [abs_mul, abs_of_pos hk, abs_div, abs_of_pos breadth_pos, ← mul_div_assoc,
    div_le_iff₀ breadth_pos]
  calc k * |y| ≤ 1 / 10 * (12 / 5) := mul_le_mul hk' hy (abs_nonneg y) (by norm_num)
    _ ≤ 1 / 5 * breadth := by norm_num [breadth]

/-- Over the first stretch of a band the node and the band are polar and agree on the surface. -/
theorem slotPart_eq_bandPart {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1 / 10) (β : ℝ) {j : Fin 3}
    {p : ℝ × ℂ} (h0 : p.1 = 0) (hx : 51 / 20 ≤ slotX j p.2) (hx' : slotX j p.2 ≤ 639 / 250)
    (hy : |slotY j p.2| ≤ 12 / 5) :
    slotPart t v fw k c p = bandPart t v fw k c β j p := by
  set x := slotX j p.2
  set y := slotY j p.2
  have e : mirrorMap (!fw) p = slotRot j (0, ⟨x, y⟩) :=
    Prod.ext (by simp [mirrorMap, h0, slotRot]) (slotDir_mul_slot j p.2).symm
  have hσ : (0 : ℝ) < ![1, 2, 2] j := by fin_cases j <;> norm_num
  have hσ' : ![1, 2, 2] j ≤ (2 : ℝ) := by fin_cases j <;> norm_num
  have ha : 7 / 3 ≤ bandAlong j x := by
    rw [bandAlong]
    have : (0 : ℝ) ≤ 10 * (x - 51 / 20) / ![1, 2, 2] j := div_nonneg (by linarith) hσ.le
    linarith
  have hm : slotMap (nodePoint k (mirrorMap (!fw) p)) =
      slotTarget j (bandAlong j x) (k * (y / breadth)) 0 := by
    rw [e, nodePoint_eq_slotPoint k j hx hy]
    simp only [mul_zero, add_zero]
    exact slotMap_slotPoint (by norm_num) (by linarith)
      (fun h => by subst h; simp [bandAlong]; linarith)
      fun _ => (le_abs_self _).trans ((abs_band_across_le hk hk' hy).trans (by norm_num))
  have hY : (Canon.ClaspModel.clamp 2 (5 / 2) (10 * (x - 51 / 20))) = 10 * (x - 51 / 20) :=
    (Canon.ClaspModel.clamp_props zero_le_two (by norm_num) _).1
      (by rw [abs_le]; constructor <;> linarith)
  have h1 : ![1, 2, 2] j * (bandAlong j x - 7 / 3) = 10 * (x - 51 / 20) := by
    rw [bandAlong]; field_simp; ring
  rw [slotPart, frameSpace, hm, bandPart, bandPlane_of_le hx']
  simp only [slotTarget, squeezePoint, mul_zero, add_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, turnPlane, h1, hY, rankMap_slotPos, spread_base, sweep]
  rw [mul_left_comm (Complex.exp _), ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    show -10 * (x - 51 / 20) = -(10 * (x - 51 / 20)) by ring, exp_neg_mul_cos_sin]
  have hang : 2 * π * slotClock d v fw c (slotTime j + ![1, -1, 1] j * (k * (y / breadth)) / 5) =
      lineAngle v fw c j + bandRate d fw k c j * y := by
    have hd : (0 : ℝ) < d := by exact_mod_cast v.pos
    have hb := breadth_pos
    simp only [lineAngle, bandRate, slotClock, lineSign]
    field_simp
    ring
  simp [hang, h0, y]

/-- On the surface, from the line on, the map is that of the band. -/
theorem nodeSpace_surface {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1 / 10) (β : Fin 3 → ℝ) {j : Fin 3}
    {p : ℝ × ℂ} (h0 : p.1 = 0) (hx : 51 / 20 ≤ slotX j p.2) (hy : |slotY j p.2| ≤ 12 / 5) :
    nodeSpace t v fw k c β p = bandPart t v fw k c (β j) j p := by
  rcases le_or_gt (slotX j p.2) (639 / 250) with h | h
  · rw [nodeSpace_eq_mix t v fw k c β (by linarith) hy,
      slotPart_eq_bandPart t v fw c hk hk' (β j) h0 hx h hy]
    simp
  · exact nodeSpace_eq_bandPart t v fw k c β (by linarith) hy

/-! ### The orientation -/

/-- The map into a star chart has the determinant of the map into space, seen in the coordinates
of the plane and the height. -/
theorem det_fderiv_modelToEuclidean_symm (Ψ : ℝ × ℂ → V) (p : ℝ × ℂ) :
    (fderiv ℝ (fun x => Clasper.modelToEuclidean.symm (Ψ x)) p).det =
      (fderiv ℝ (Ψ ∘ planeChart) (planeChart.symm p)).toLinearMap.det := by
  set K : V →ₗ[ℝ] V := (planeChart.symm : ℝ × ℂ →L[ℝ] V).toLinearMap ∘ₗ
    (Clasper.modelToEuclidean.symm : V →L[ℝ] ℝ × ℂ).toLinearMap
  have hK : K.det = 1 := by
    have hb : ∀ i, Clasper.modelToEuclidean.symm (EuclideanSpace.single i (1 : ℝ)) =
        Manifold3.realComplexBasis i := fun i => by
      rw [ContinuousLinearEquiv.symm_apply_eq, Clasper.modelToEuclidean_basis]
      simp
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    have hpc : ∀ z : ℝ × ℂ, planeChart.symm z = !₂[z.2.re, z.2.im, z.1] := fun z => rfl
    simp [K, LinearMap.toMatrix_apply, hb, hpc, Manifold3.realComplexBasis_zero,
      Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two]
  rw [show (fun x => Clasper.modelToEuclidean.symm (Ψ x)) = Clasper.modelToEuclidean.symm ∘ Ψ
    from rfl, Clasper.modelToEuclidean.symm.comp_fderiv, planeChart.comp_right_fderiv,
    planeChart.apply_symm_apply]
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp]
  set D := (fderiv ℝ Ψ p).toLinearMap
  set pc := planeChart.toLinearEquiv
  rw [← LinearMap.det_conj _ pc.symm]
  have e : (pc.symm : ℝ × ℂ →ₗ[ℝ] V) ∘ₗ
      ((Clasper.modelToEuclidean.symm : V →L[ℝ] ℝ × ℂ).toLinearMap ∘ₗ D) ∘ₗ
        (pc.symm.symm : V →ₗ[ℝ] ℝ × ℂ) =
      K ∘ₗ (D ∘ₗ (planeChart : V →L[ℝ] ℝ × ℂ).toLinearMap) :=
    LinearMap.ext fun u => rfl
  rw [e, LinearMap.det_comp, hK, one_mul]

/-- The mirror image of the plane and the height. -/
def mirrorLinear (b : Bool) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => !₂[q 0, q 1, mirrorSign b * q 2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a v => by ext i; fin_cases i <;> simp <;> ring }

/-- In a slot the map of the node preserves the orientation. -/
theorem det_fderiv_slotPart_pos {t : Fin 3 → Fin N} (ht : StrictMono t) {k c : ℝ} (hk : 0 < k)
    (hk' : k ≤ 1 / 10) (hc : 0 < c) {q : V} (hq : (planeChart q).2 ∈ starDomain) :
    0 < (fderiv ℝ (slotPart t v fw k c ∘ planeChart) q).toLinearMap.det := by
  set M := mirrorLinear (!fw)
  have e : slotPart t v fw k c ∘ planeChart = frameSpace t d v fw c ∘
      ((nodePoint k ∘ planeChart) ∘ M) := funext fun r => by
    simp [slotPart, M, mirrorLinear, mirrorMap]
  have hM : M.toLinearMap.det = dirSign fw := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    cases fw <;> simp [M, mirrorLinear, LinearMap.toMatrix_apply, dirSign, mirrorSign]
  have hd := ((contDiff_nodePoint k).comp planeChart.contDiff).differentiable (by simp) (M q)
  rw [e, fderiv_comp q ((contDiff_frameSpace t v fw c).differentiable (by simp) _)
      (hd.comp q M.differentiableAt), fderiv_comp q hd M.differentiableAt, M.fderiv,
    ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, LinearMap.det_comp, hM]
  have h1 := det_fderiv_frameSpace ht v fw hc (((nodePoint k ∘ planeChart) ∘ M) q)
  have h2 := det_fderiv_nodePoint_pos hk hk' (q := M q) (by
    simpa [M, mirrorLinear] using hq)
  nlinarith

/-- The frame of each slot has determinant one. -/
theorem det_slotFrameMap (j : Fin 3) : (slotFrameMap j).toLinearMap.det = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [slotFrameMap, LinearMap.toMatrix_apply]
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
    show ‖slotDir j‖ = 1 from Complex.norm_exp_ofReal_mul_I _]
  norm_num

/-- The half band in its disc preserves the orientation. -/
theorem det_fderiv_bandPart_pos {k c β : ℝ} (hk : 0 < k) (hc : 0 < c) (hβ : |β| < 1) (j : Fin 3)
    (hω : |bandSpeed β (bandRate d fw k c j)| * (11 / 5) < π / 2) {q : V}
    (hy : |slotY j (planeChart q).2| ≤ 11 / 5) :
    0 < (fderiv ℝ (bandPart t v fw k c β j ∘ planeChart) q).toLinearMap.det := by
  set l := bandRate d fw k c j
  set ψ := lineAngle v fw c j
  let Q : V → ℂ := fun r => Complex.exp (ψ * Complex.I) * bandPlane β l (r 0) (r 1)
  let G : V → V := fun r => !₂[(Q r).re, (Q r).im,
    -((t (lineOfRank j) : ℕ) + 1 : ℝ) - dirSign fw * lineSign j * r 2]
  set r₀ := slotFrameMap j q
  have hR : ∀ r, slotFrameMap j r 0 = slotX j (planeChart r).2 ∧
      slotFrameMap j r 1 = slotY j (planeChart r).2 := fun r => by
    constructor <;> simp [slotFrameMap, slotX, slotY, Complex.mul_re, Complex.mul_im] <;> ring
  have e : bandPart t v fw k c β j ∘ planeChart = G ∘ slotFrameMap j := funext fun r => by
    simp only [comp_apply, G, Q, (hR r).1, (hR r).2, bandPart]
    simp [slotFrameMap, ψ, l]
  set P := fderiv ℝ (fun s : ℝ × ℝ => bandPlane β l s.1 s.2) (r₀ 0, r₀ 1)
  have hP : HasFDerivAt (fun s : ℝ × ℝ => bandPlane β l s.1 s.2) P (r₀ 0, r₀ 1) :=
    ((contDiff_bandPlane hβ l).differentiable (by simp) _).hasFDerivAt
  let π₂ : V →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))
  have hQ : HasFDerivAt Q (Complex.exp (ψ * Complex.I) • P.comp π₂) r₀ :=
    (hP.comp r₀ π₂.hasFDerivAt).const_mul (Complex.exp (ψ * Complex.I))
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := fun u => !₂[(Complex.exp (ψ * Complex.I) * P (u 0, u 1)).re,
        (Complex.exp (ψ * Complex.I) * P (u 0, u 1)).im, -(dirSign fw * lineSign j * u 2)]
      map_add' := fun a b => by
        have : P (a 0 + b 0, a 1 + b 1) = P (a 0, a 1) + P (b 0, b 1) := by
          rw [← map_add]; rfl
        ext i; fin_cases i <;> simp [this, mul_add] <;> ring
      map_smul' := fun s a => by
        have : P (s * a 0, s * a 1) = s • P (a 0, a 1) := by rw [← map_smul]; rfl
        ext i; fin_cases i <;> simp [this] <;> ring }
  have hL : HasFDerivAt G L r₀ := by
    refine hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun i => ?_)
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · refine ((Complex.reCLM.hasFDerivAt.comp r₀ hQ).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [G])).congr_fderiv ?_
      ext u
      simp [L, π₂]
    · refine ((Complex.imCLM.hasFDerivAt.comp r₀ hQ).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [G])).congr_fderiv ?_
      ext u
      simp [L, π₂]
    · refine ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := r₀)).const_mul
        (dirSign fw * lineSign j)).const_sub (-((t (lineOfRank j) : ℕ) + 1 : ℝ))
          |>.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [G])).congr_fderiv ?_
      ext u
      simp [L]
  rw [e, fderiv_comp q hL.differentiableAt (slotFrameMap j).differentiableAt,
    (slotFrameMap j).fderiv, hL.fderiv, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    det_slotFrameMap, mul_one, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  have hz : P (0, 0) = 0 := map_zero P
  simp [L, LinearMap.toMatrix_apply, hz, Complex.mul_re, Complex.mul_im, Complex.exp_re,
    Complex.exp_im]
  have hl : l = dirSign fw * lineSign j * (2 * π * c * k / (5 * breadth * d)) := by
    simp only [l, bandRate]; ring
  have hd : (0 : ℝ) < d := by exact_mod_cast v.pos
  have hb := breadth_pos
  have hC : 0 < 2 * π * c * k / (5 * breadth * d) := by positivity
  have hl0 : l ≠ 0 := by
    rw [hl]
    refine mul_ne_zero (mul_ne_zero (dirSign_ne_zero fw) ?_) hC.ne'
    fin_cases j <;> simp [lineSign]
  have hJ := bandJacobian_mul_neg hβ hl0 hω (x := r₀ 0) (y := r₀ 1) (by rwa [(hR q).2])
  simp only [bandJacobian, cross] at hJ
  have h1 : ((P (1, 0)).re * (P (0, 1)).im - (P (1, 0)).im * (P (0, 1)).re) *
      (dirSign fw * lineSign j) < 0 := by
    have hJ' : ((P (1, 0)).re * (P (0, 1)).im - (P (1, 0)).im * (P (0, 1)).re) *
        (dirSign fw * lineSign j) * (2 * π * c * k / (5 * breadth * d)) < 0 := by
      rw [mul_assoc, ← hl]; exact hJ
    exact (mul_neg_iff.1 hJ').elim (fun h => absurd h.2 (not_lt.2 hC.le)) And.left
  have hsc := Real.sin_sq_add_cos_sq ψ
  nlinarith

/-- **The chart of a node preserves the orientation** on the surface and on the thickened core. -/
theorem det_fderiv_nodeChart_pos {t : Fin 3 → Fin N} (ht : StrictMono t) {k c : ℝ} (hk : 0 < k)
    (hk' : k ≤ 1 / 10) (hc : 0 < c) {β : Fin 3 → ℝ} (hβ : ∀ j, |β j| < 1)
    (hω : ∀ j, |bandSpeed (β j) (bandRate d fw k c j)| * (11 / 5) < π / 2) {p : ℝ × ℂ}
    (hp : p.2 ∈ starDomain) (h : p.1 = 0 ∨ ∀ j, slotX j p.2 < 2552 / 1000) :
    0 < (fderiv ℝ (nodeChart t v fw k c β) p).det := by
  unfold nodeChart
  rw [det_fderiv_modelToEuclidean_symm]
  set q := planeChart.symm p with hqdef
  have hpq : planeChart q = p := planeChart.apply_symm_apply p
  set S := slotPart t v fw k c ∘ planeChart
  have hS : 0 < (fderiv ℝ S q).toLinearMap.det :=
    det_fderiv_slotPart_pos v fw ht hk hk' hc (by rwa [hpq])
  have hX : ∀ i, Continuous fun r : V => slotX i (planeChart r).2 := fun i =>
    (contDiff_slotX i).continuous.comp (continuous_snd.comp planeChart.continuous)
  by_cases hcore : ∀ j, slotX j p.2 < 2552 / 1000
  · have hev : nodeSpace t v fw k c β ∘ planeChart =ᶠ[𝓝 q] S := by
      filter_upwards [eventually_all.2 fun i => (hX i).continuousAt.eventually
        (gt_mem_nhds (show slotX i (planeChart q).2 < 2552 / 1000 by rw [hpq]; exact hcore i))]
        with r hr
      exact nodeSpace_eq_slotPart t v fw k c β fun i => (hr i).le
    rwa [hev.fderiv_eq]
  have h0 := h.resolve_right hcore
  push Not at hcore
  obtain ⟨j, hj⟩ := hcore
  have hy : |slotY j p.2| ≤ 11 / 5 := hp j (by linarith)
  set B := bandPart t v fw k c (β j) j ∘ planeChart
  have hB : 0 < (fderiv ℝ B q).toLinearMap.det :=
    det_fderiv_bandPart_pos t v fw hk hc (hβ j) j (hω j) (by rwa [hpq])
  set w : V → ℝ := fun r => bandSwitch (slotX j (planeChart r).2)
  have hev : nodeSpace t v fw k c β ∘ planeChart =ᶠ[𝓝 q] fun r => S r + w r • (B r - S r) := by
    have hYc : Continuous fun r : V => |slotY j (planeChart r).2| :=
      ((contDiff_slotY j).continuous.comp (continuous_snd.comp planeChart.continuous)).abs
    filter_upwards [(hX j).continuousAt.eventually (lt_mem_nhds
        (show 0 < slotX j (planeChart q).2 by rw [hpq]; linarith)),
      hYc.continuousAt.eventually (gt_mem_nhds
        (show |slotY j (planeChart q).2| < 12 / 5 by rw [hpq]; linarith))] with r hr hr'
    exact nodeSpace_eq_mix t v fw k c β hr.le hr'.le
  by_cases hfar : 2555 / 1000 < slotX j p.2
  · have hev' : (fun r => S r + w r • (B r - S r)) =ᶠ[𝓝 q] B := by
      filter_upwards [(hX j).continuousAt.eventually (lt_mem_nhds
        (show 2555 / 1000 < slotX j (planeChart q).2 by rwa [hpq]))] with r hr
      have hw : w r = 1 := bandSwitch_eq_one hr.le
      simp [hw]
    rwa [hev.fderiv_eq, hev'.fderiv_eq]
  rw [not_lt] at hfar
  rw [hev.fderiv_eq]
  -- the two parts agree on the surface around `q`
  have hplane : ∀ r : V, r 2 = 0 → 51 / 20 < slotX j (planeChart r).2 →
      slotX j (planeChart r).2 < 639 / 250 → |slotY j (planeChart r).2| < 12 / 5 → S r = B r :=
    fun r h2 hl hu hy => slotPart_eq_bandPart t v fw c hk hk' (β j) (by simp [h2]) hl.le hu.le hy.le
  have hq2 : q 2 = 0 := by
    have := congrArg Prod.fst hpq
    simpa [h0] using this
  have hSB : S q = B q := hplane q hq2 (by rw [hpq]; linarith) (by rw [hpq]; linarith)
    (by rw [hpq]; linarith)
  have hSd : DifferentiableAt ℝ S q :=
    ((contDiff_slotPart t v fw k c).comp planeChart.contDiff).differentiable (by simp) q
  have hBd : DifferentiableAt ℝ B q :=
    ((contDiff_bandPart t v fw k c (hβ j) j).comp planeChart.contDiff).differentiable (by simp) q
  have hwd : DifferentiableAt ℝ w q :=
    (contDiff_step.comp ((contDiff_slotX j).comp
      (contDiff_snd.comp planeChart.contDiff))).differentiable (by simp) q
  have hflat : ∀ u : V, u 2 = 0 → fderiv ℝ S q u = fderiv ℝ B q u := by
    intro u hu
    have line : ∀ F : V → V, DifferentiableAt ℝ F q →
        HasDerivAt (fun s : ℝ => F (q + s • u)) (fderiv ℝ F q u) 0 := fun F hF =>
      HasFDerivAt.comp_hasDerivAt_of_eq 0 hF.hasFDerivAt
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add q) (by simp)
    refine ((line S hSd).congr_of_eventuallyEq ?_).unique (line B hBd)
    have hcl : Continuous fun s : ℝ => q + s • u := by fun_prop
    have hXl := (hX j).comp hcl
    have hYl : Continuous fun s : ℝ => |slotY j (planeChart (q + s • u)).2| :=
      ((contDiff_slotY j).continuous.comp
        (continuous_snd.comp (planeChart.continuous.comp hcl))).abs
    filter_upwards [hXl.continuousAt.eventually (lt_mem_nhds
        (show 51 / 20 < slotX j (planeChart (q + (0 : ℝ) • u)).2 by
          rw [zero_smul, add_zero, hpq]; linarith)),
      hXl.continuousAt.eventually (gt_mem_nhds
        (show slotX j (planeChart (q + (0 : ℝ) • u)).2 < 639 / 250 by
          rw [zero_smul, add_zero, hpq]; linarith)),
      hYl.continuousAt.eventually (gt_mem_nhds
        (show |slotY j (planeChart (q + (0 : ℝ) • u)).2| < 12 / 5 by
          rw [zero_smul, add_zero, hpq]; linarith))] with s h1 h2 h3
    exact (hplane _ (by simp [hq2, hu]) h1 h2 h3).symm
  have hF : HasFDerivAt (fun r => S r + w r • (B r - S r))
      (fderiv ℝ S q + w q • (fderiv ℝ B q - fderiv ℝ S q)) q := by
    refine (hSd.hasFDerivAt.add (hwd.hasFDerivAt.smul (hBd.hasFDerivAt.sub hSd.hasFDerivAt))
      ).congr_fderiv ?_
    ext1 u
    simp [hSB]
  have hw0 : 0 ≤ w q := step_nonneg
  have hw1 : w q ≤ 1 := step_le_one
  rw [hF.fderiv, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three] at hS hB
  have e₀ := hflat (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (by simp)
  have e₁ := hflat (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) (by simp)
  simp [LinearMap.toMatrix_apply, e₀, e₁, -sub_pos, -sub_neg, -lt_add_iff_pos_left] at hS hB ⊢
  rcases eq_or_lt_of_le hw1 with h1 | h1
  · rw [h1]; linarith
  · linarith [mul_pos (sub_pos.2 h1) hS, mul_nonneg hw0 hB.le]

end Manifold3.GraphLink
