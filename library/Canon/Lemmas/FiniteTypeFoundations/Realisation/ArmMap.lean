/-
Diffeomorphisms of the model space which carry an arm of a Y-clasper.
-/
import Canon.Lemmas.Clasper.ThetaRealisation
import Canon.Lemmas.FiniteTypeFoundations.Realisation.Unfolding
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Arms

An arm map acts on the coordinates along one slot of the flat Y-clasper, the node at the origin
and the centre of the leaf at `26/5`.  It squeezes the leaf towards its core and turns it, tilts
it about the axis of the band, lifts it to a height by a short riser in the band, and then places
the level of height `z` by an affine map of the plane which depends on `z`.  So the riser can be
led anywhere while the node stays where it is.

## Main results

* `FiniteTypeFoundations.Unfolding.Arm.contDiff_map`, `Arm.injective_map`, `Arm.preserves_map`.
* `FiniteTypeFoundations.Unfolding.Arm.map_surface`: where the band and the leaf go.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FiniteTypeFoundations.Unfolding

open Clasper.LeafSqueeze

open Clasper (stdOr)

/-- A smooth map of the model space with a smooth left inverse has positive Jacobian everywhere
if it has at one point. -/
theorem det_fderiv_pos_of_leftInverse {F G : ℝ × ℂ → ℝ × ℂ} (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) (h : Function.LeftInverse G F) {p₀ : ℝ × ℂ}
    (h₀ : 0 < (fderiv ℝ F p₀).det) (p : ℝ × ℂ) : 0 < (fderiv ℝ F p).det := by
  have hne : ∀ q, (fderiv ℝ F q).det ≠ 0 := fun q h0 => by
    have hc : (fderiv ℝ G (F q)).comp (fderiv ℝ F q) = ContinuousLinearMap.id ℝ (ℝ × ℂ) := by
      rw [← fderiv_comp q (hG.differentiable (by simp) _) (hF.differentiable (by simp) _),
        h.comp_eq_id, fderiv_id]
    have := congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ × ℂ => LinearMap.det (L : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ)) hc
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.coe_id, LinearMap.det_id] at this
    rw [ContinuousLinearMap.det] at h0
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have hcont : Continuous fun q => (fderiv ℝ F q).det :=
    ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv (by simp))
  by_contra hp
  obtain ⟨q, hq⟩ := intermediate_value_univ p p₀ hcont ⟨not_lt.1 hp, h₀.le⟩
  exact hne q hq

/-- The plane squeezed about the centre of the leaf, with a turn. -/
def squeezeLeaf (α : ℝ) (q : ℂ) : ℂ :=
  (26 / 5 : ℝ) + radialTurn α (q - (26 / 5 : ℝ))

theorem squeezeLeaf_eq_self (α : ℝ) {q : ℂ} (h : 16 / 5 ≤ ‖q - (26 / 5 : ℝ)‖) :
    squeezeLeaf α q = q := by
  rw [squeezeLeaf, radialTurn_eq_self α h, add_sub_cancel]

/-- The angle of the tilt over the abscissa `x`. -/
def tiltAngle (θ x : ℝ) : ℝ :=
  θ * Real.smoothTransition ((x - 11 / 5) * 4)

/-- The turn about the axis of the band by the angle of the tilt, in planes across the band that
are flattened by the factor `k`. -/
def tiltBand (θ k : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 * Real.cos (tiltAngle θ p.2.re) + k * p.2.im * Real.sin (tiltAngle θ p.2.re),
    (p.2.re : ℂ) +
      ((-(p.1 / k) * Real.sin (tiltAngle θ p.2.re) + p.2.im * Real.cos (tiltAngle θ p.2.re) : ℝ) :
        ℂ) * Complex.I)

theorem tiltBand_re (θ k : ℝ) (p : ℝ × ℂ) : (tiltBand θ k p).2.re = p.2.re := by
  simp [tiltBand, -Complex.ofReal_sin, -Complex.ofReal_cos]

theorem tiltBand_im (θ k : ℝ) (p : ℝ × ℂ) : (tiltBand θ k p).2.im =
    -(p.1 / k) * Real.sin (tiltAngle θ p.2.re) + p.2.im * Real.cos (tiltAngle θ p.2.re) := by
  simp [tiltBand, -Complex.ofReal_sin, -Complex.ofReal_cos]

theorem tiltBand_neg_tiltBand (θ : ℝ) {k : ℝ} (hk : k ≠ 0) (p : ℝ × ℂ) :
    tiltBand (-θ) k (tiltBand θ k p) = p := by
  have hs : tiltAngle (-θ) p.2.re = -tiltAngle θ p.2.re := neg_mul _ _
  have hsq := Real.sin_sq_add_cos_sq (tiltAngle θ p.2.re)
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · show (tiltBand θ k p).1 * _ + k * (tiltBand θ k p).2.im * _ = _
    rw [tiltBand_re, tiltBand_im, hs, Real.sin_neg, Real.cos_neg, tiltBand]
    field_simp
    linear_combination p.1 * hsq
  · rw [tiltBand_re, tiltBand_re]
  · rw [tiltBand_im, tiltBand_re, tiltBand_im, hs, Real.sin_neg, Real.cos_neg]
    show -((p.1 * Real.cos (tiltAngle θ p.2.re) +
      k * p.2.im * Real.sin (tiltAngle θ p.2.re)) / k) * _ + _ = _
    field_simp
    linear_combination k * p.2.im * hsq

theorem contDiff_tiltAngle (θ : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℂ => tiltAngle θ p.2.re :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (((Complex.reCLM.contDiff.comp contDiff_snd).sub contDiff_const).mul contDiff_const))

theorem contDiff_tiltBand (θ k : ℝ) : ContDiff ℝ ∞ (tiltBand θ k) := by
  have hs := Real.contDiff_sin.comp (contDiff_tiltAngle θ)
  have hc := Real.contDiff_cos.comp (contDiff_tiltAngle θ)
  have hy : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  exact ((contDiff_fst.mul hc).add ((contDiff_const.mul hy).mul hs)).prodMk
    ((Complex.ofRealCLM.contDiff.comp hx).add ((Complex.ofRealCLM.contDiff.comp
      ((((contDiff_fst.div_const k).neg).mul hs).add (hy.mul hc))).mul contDiff_const))

/-- The height of the riser over the abscissa `x`. -/
def riser (H x : ℝ) : ℝ :=
  H * Real.smoothTransition ((x - 2) * (50 / 3))

/-- An arm: the height and the turn and tilt of its leaf, the flattening across the band, and for
every height the place of the middle of the riser, two scale factors and a direction. -/
structure Arm where
  /-- The height of the leaf. -/
  height : ℝ
  /-- The turn of the leaf about its centre. -/
  turn : ℝ
  /-- The tilt of the leaf about the axis of the band. -/
  tilt : ℝ
  /-- The flattening of the planes across the band. -/
  thick : ℝ
  /-- The middle of the riser at a height. -/
  centre : ℝ → ℂ
  /-- The horizontal scale at a height. -/
  width : ℝ → ℝ
  /-- The vertical scale at a height. -/
  depth : ℝ → ℝ
  /-- The angle of the direction of the band at a height. -/
  heading : ℝ → ℝ

namespace Arm

variable (A : Arm)

/-- The placing of the levels. -/
def place (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, A.centre p.1 + scalePlane (A.width p.1) (A.depth p.1)
    (Complex.exp (A.heading p.1 * Complex.I) * (p.2 - (203 / 100 : ℝ))))

/-- The inverse of the placing. -/
def unplace (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, (203 / 100 : ℝ) + Complex.exp (-(A.heading p.1) * Complex.I) *
    scalePlane (A.width p.1)⁻¹ (A.depth p.1)⁻¹ (p.2 - A.centre p.1))

/-- The placing after the tilt and the lift. -/
def carry (p : ℝ × ℂ) : ℝ × ℂ :=
  A.place ((tiltBand A.tilt A.thick p).1 + riser A.height p.2.re, (tiltBand A.tilt A.thick p).2)

/-- The inverse of `carry`. -/
def uncarry (p : ℝ × ℂ) : ℝ × ℂ :=
  tiltBand (-A.tilt) A.thick
    ((A.unplace p).1 - riser A.height (A.unplace p).2.re, (A.unplace p).2)

/-- The map of the arm. -/
def map (p : ℝ × ℂ) : ℝ × ℂ :=
  A.carry (p.1, squeezeLeaf A.turn p.2)

/-- What an arm needs for its map to be an orientation-preserving diffeomorphism. -/
structure IsRegular (A : Arm) : Prop where
  contDiff_centre : ContDiff ℝ ∞ A.centre
  contDiff_width : ContDiff ℝ ∞ A.width
  contDiff_depth : ContDiff ℝ ∞ A.depth
  contDiff_heading : ContDiff ℝ ∞ A.heading
  width_pos : ∀ z, 0 < A.width z
  depth_pos : ∀ z, 0 < A.depth z
  thick_ne : A.thick ≠ 0
  low : ∀ z < 1, A.centre z = A.centre 0 ∧ A.width z = A.width 0 ∧ A.depth z = A.depth 0 ∧
    A.heading z = A.heading 0

variable {A}

theorem unplace_place (hA : A.IsRegular) (p : ℝ × ℂ) : A.unplace (A.place p) = p := by
  refine Prod.ext rfl ?_
  simp only [unplace, place, add_sub_cancel_left]
  have h : ∀ u, scalePlane (A.width p.1)⁻¹ (A.depth p.1)⁻¹
      (scalePlane (A.width p.1) (A.depth p.1) u) = u := fun u => by
    apply Complex.ext <;> simp [scalePlane, (hA.width_pos p.1).ne', (hA.depth_pos p.1).ne']
  rw [h, ← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, one_mul,
    add_sub_cancel]

theorem uncarry_carry (hA : A.IsRegular) : Function.LeftInverse A.uncarry A.carry := fun p => by
  simp only [uncarry, carry, unplace_place hA, tiltBand_re, add_sub_cancel_right, Prod.mk.eta]
  exact tiltBand_neg_tiltBand _ hA.thick_ne p

theorem contDiff_scalePlane {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a b : X → ℝ} {u : X → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ fun x => scalePlane (a x) (b x) (u x) := by
  have e : (fun x => scalePlane (a x) (b x) (u x)) = fun x =>
      ((a x * (u x).re : ℝ) : ℂ) + ((b x * (u x).im : ℝ) : ℂ) * Complex.I := by
    funext x
    exact Complex.ext (by simp [scalePlane]) (by simp [scalePlane])
  rw [e]
  exact (Complex.ofRealCLM.contDiff.comp (ha.mul (Complex.reCLM.contDiff.comp hu))).add
    ((Complex.ofRealCLM.contDiff.comp (hb.mul (Complex.imCLM.contDiff.comp hu))).mul
      contDiff_const)

theorem contDiff_carry (hA : A.IsRegular) : ContDiff ℝ ∞ A.carry := by
  have hplace : ContDiff ℝ ∞ A.place :=
    contDiff_fst.prodMk ((hA.contDiff_centre.comp contDiff_fst).add
      (contDiff_scalePlane (hA.contDiff_width.comp contDiff_fst)
        (hA.contDiff_depth.comp contDiff_fst)
        ((Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
          (hA.contDiff_heading.comp contDiff_fst)).mul contDiff_const)).mul
            (contDiff_snd.sub contDiff_const))))
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℂ => riser A.height p.2.re :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (((Complex.reCLM.contDiff.comp contDiff_snd).sub contDiff_const).mul contDiff_const))
  exact hplace.comp (((contDiff_fst.comp (contDiff_tiltBand _ _)).add hr).prodMk
    (contDiff_snd.comp (contDiff_tiltBand _ _)))

theorem contDiff_uncarry (hA : A.IsRegular) : ContDiff ℝ ∞ A.uncarry := by
  have hwi : ContDiff ℝ ∞ fun z => (A.width z)⁻¹ :=
    hA.contDiff_width.inv fun z => (hA.width_pos z).ne'
  have hdi : ContDiff ℝ ∞ fun z => (A.depth z)⁻¹ :=
    hA.contDiff_depth.inv fun z => (hA.depth_pos z).ne'
  have hu : ContDiff ℝ ∞ A.unplace :=
    contDiff_fst.prodMk (contDiff_const.add ((Complex.contDiff_exp.comp
      (((Complex.ofRealCLM.contDiff.comp (hA.contDiff_heading.comp contDiff_fst)).neg).mul
        contDiff_const)).mul (contDiff_scalePlane (hwi.comp contDiff_fst)
          (hdi.comp contDiff_fst)
          (contDiff_snd.sub (hA.contDiff_centre.comp contDiff_fst)))))
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℂ => riser A.height (A.unplace p).2.re :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (((Complex.reCLM.contDiff.comp (contDiff_snd.comp hu)).sub contDiff_const).mul
        contDiff_const))
  exact (contDiff_tiltBand _ _).comp
    (((contDiff_fst.comp hu).sub hr).prodMk (contDiff_snd.comp hu))

theorem contDiff_map (hA : A.IsRegular) : ContDiff ℝ ∞ A.map :=
  (contDiff_carry hA).comp (contDiff_fst.prodMk
    (contDiff_const.add ((contDiff_radialTurn _).comp (contDiff_snd.sub contDiff_const))))

theorem injective_map (hA : A.IsRegular) : Function.Injective A.map := fun p q h => by
  have e := (uncarry_carry hA).injective h
  exact Prod.ext (congrArg Prod.fst e :)
    (sub_left_injective (injective_radialTurn _ (add_left_cancel (congrArg Prod.snd e :))))

theorem det_carry_pos (hA : A.IsRegular) (p : ℝ × ℂ) : 0 < (fderiv ℝ A.carry p).det := by
  refine det_fderiv_pos_of_leftInverse (contDiff_carry hA) (contDiff_uncarry hA)
    (uncarry_carry hA) (p₀ := (0, 1)) ?_ p
  -- near the node the map is affine
  set w := A.width 0
  set d := A.depth 0
  set e := Complex.exp (A.heading 0 * Complex.I)
  let D : ℂ →L[ℝ] ℂ := ((w • Complex.reCLM).smulRight (1 : ℂ)) +
    ((d • Complex.imCLM).smulRight Complex.I)
  have hD : ∀ u, D u = scalePlane w d u := fun u => by
    apply Complex.ext <;> simp [D, scalePlane]
  let L : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap (D.comp (ContinuousLinearMap.mul ℝ ℂ e))
  have hev : A.carry =ᶠ[𝓝 ((0 : ℝ), (1 : ℂ))] fun q =>
      L q + ((0 : ℝ), A.centre 0 - D (e * (203 / 100 : ℝ))) := by
    have h1 : ∀ᶠ q : ℝ × ℂ in 𝓝 ((0 : ℝ), (1 : ℂ)), q.1 < 1 ∧ q.2.re < 2 :=
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const)).mem_nhds
          ⟨by norm_num, by norm_num⟩
    filter_upwards [h1] with q hq
    obtain ⟨c0, w0, d0, a0⟩ := hA.low q.1 hq.1
    have ht : tiltAngle A.tilt q.2.re = 0 := by
      rw [tiltAngle, Real.smoothTransition.zero_of_nonpos (by linarith [hq.2]), mul_zero]
    have hr : riser A.height q.2.re = 0 := by
      rw [riser, Real.smoothTransition.zero_of_nonpos (by linarith [hq.2]), mul_zero]
    have hT : tiltBand A.tilt A.thick q = q := by
      refine Prod.ext (by simp [tiltBand, ht]) (Complex.ext (tiltBand_re _ _ _) ?_)
      rw [tiltBand_im, ht]
      simp
    rw [carry, hT, hr, add_zero, place, c0, w0, d0, a0, ← hD, mul_sub, map_sub]
    refine Prod.ext (by simp [L]) ?_
    simp [L, e]
    ring
  rw [hev.fderiv_eq, fderiv_add_const, ContinuousLinearMap.fderiv, ContinuousLinearMap.det]
  show 0 < LinearMap.det ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap
    ((D : ℂ →ₗ[ℝ] ℂ) ∘ₗ (ContinuousLinearMap.mul ℝ ℂ e : ℂ →ₗ[ℝ] ℂ)))
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_comp]
  have he : LinearMap.det (ContinuousLinearMap.mul ℝ ℂ e : ℂ →ₗ[ℝ] ℂ) = 1 := by
    have := det_mul_add_smulRight e 0 0
    rw [ContinuousLinearMap.det] at this
    simpa [e, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I] using this
  rw [he, mul_one, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, D, w, d, hA.width_pos 0, hA.depth_pos 0]

theorem preserves_map (hA : A.IsRegular) : (stdOr).Preserves stdOr A.map := by
  intro p
  let S : ℝ × ℂ → ℝ × ℂ := fun q => (q.1, squeezeLeaf A.turn q.2)
  have hS : ContDiff ℝ ∞ S := contDiff_fst.prodMk
    (contDiff_const.add ((contDiff_radialTurn _).comp (contDiff_snd.sub contDiff_const)))
  refine Manifold.Orientation.PreservesAt.comp (g := A.carry) (f := S)
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_carry_pos hA _))
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
    ((contDiff_carry hA).contMDiff.mdifferentiableAt (n := ∞) (by simp))
    (hS.contMDiff.mdifferentiableAt (n := ∞) (by simp))
  set R := fderiv ℝ (radialTurn A.turn) (p.2 - (26 / 5 : ℝ))
  have hd : HasFDerivAt S ((ContinuousLinearMap.id ℝ ℝ).prodMap R) p := by
    have h1 : HasFDerivAt (fun q : ℝ × ℂ => squeezeLeaf A.turn q.2)
        (R.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
      ((((contDiff_radialTurn A.turn).differentiable (by simp) _).hasFDerivAt).comp p
        (hasFDerivAt_snd.sub_const _)).const_add _
    exact hasFDerivAt_fst.prodMk h1
  rw [hd.fderiv, ContinuousLinearMap.det]
  show 0 < LinearMap.det ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (R : ℂ →ₗ[ℝ] ℂ))
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  exact det_fderiv_radialTurn_pos _ _

/-- Before the riser the arm lies where the node is. -/
theorem map_node (hA : A.IsRegular) {h : ℝ} {q : ℂ} (hh : h < 1) (hq : q.re ≤ 2) :
    A.map (h, q) = (h, A.centre 0 + scalePlane (A.width 0) (A.depth 0)
      (Complex.exp (A.heading 0 * Complex.I) * (q - (203 / 100 : ℝ)))) := by
  have hs : squeezeLeaf A.turn q = q := by
    refine squeezeLeaf_eq_self _ ((Complex.abs_re_le_norm _).trans' ?_)
    refine le_trans ?_ (neg_le_abs _)
    simp
    linarith
  have ht : tiltAngle A.tilt q.re = 0 := by
    rw [tiltAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  have hr : riser A.height q.re = 0 := by
    rw [riser, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  have hT : tiltBand A.tilt A.thick (h, q) = (h, q) := by
    refine Prod.ext (by simp [tiltBand, ht]) (Complex.ext (tiltBand_re _ _ _) ?_)
    rw [tiltBand_im, ht]
    simp
  obtain ⟨c0, w0, d0, a0⟩ := hA.low h hh
  rw [map, carry, hs, hT, hr, add_zero, place, c0, w0, d0, a0]

end Arm

/-- A point of the leaf after the squeeze, measured from its centre. -/
def IsLeafOffset (u : ℂ) : Prop :=
  9 / 10 ≤ ‖u‖ ∧ ‖u‖ ≤ 69 / 50

/-- A point of the band after the squeeze, measured from the centre of the leaf. -/
def IsBandOffset (u : ℂ) : Prop :=
  u.re < 0 ∧ |u.im| ≤ 21 / 20 * -u.re ∧ |u.im| ≤ 21 / 10 ∧ -u.re ≤ 16 / 5 ∧ 119 / 100 ≤ ‖u‖

theorem isLeafOffset_squeeze (α : ℝ) {p : ℝ × ℂ} (hp : p ∈ Clasper.stdAnnulus) :
    IsLeafOffset (squeezeLeaf α ((26 / 5 : ℝ) - p.2) - (26 / 5 : ℝ)) := by
  obtain ⟨⟨-, hn, -⟩, hi⟩ := hp
  rw [squeezeLeaf, add_sub_cancel_left, IsLeafOffset, norm_radialTurn, sub_sub_cancel_left,
    norm_neg]
  have e1 : turnRadius (1 / 2) = 9 / 10 := by
    rw [turnRadius_eq (by norm_num) (by norm_num)]
    norm_num
  have e2 : turnRadius (29 / 10) = 69 / 50 := by
    rw [turnRadius_eq (by norm_num) (by norm_num)]
    norm_num
  exact ⟨e1 ▸ strictMono_turnRadius.monotone hi, e2 ▸ strictMono_turnRadius.monotone hn⟩

theorem isBandOffset_squeeze (α : ℝ) {q : ℂ} (h1 : 2 ≤ q.re) (h2 : q.re ≤ 16 / 5)
    (h3 : |q.im| ≤ 21 / 10) :
    IsBandOffset (squeezeLeaf α q - (26 / 5 : ℝ)) ∧ q.re ≤ (squeezeLeaf α q).re := by
  set z := q - (26 / 5 : ℝ) with hz
  have hzr : z.re = q.re - 26 / 5 := by rw [hz, Complex.sub_re, Complex.ofReal_re]
  have hzi : z.im = q.im := by rw [hz, Complex.sub_im, Complex.ofReal_im, sub_zero]
  have h2z : 2 ≤ ‖z‖ :=
    le_trans (by linarith [neg_le_abs z.re]) (Complex.abs_re_le_norm z)
  obtain ⟨e, -, ha1⟩ := radialTurn_outer α (by linarith : 39 / 20 ≤ ‖z‖)
  have ha0 := turnScale_pos (norm_nonneg z)
  have hnorm : 119 / 100 ≤ ‖radialTurn α z‖ := by
    rw [norm_radialTurn]
    refine le_trans ?_ (strictMono_turnRadius.monotone h2z)
    rw [turnRadius_eq (by norm_num) (by norm_num)]
    norm_num
  rw [squeezeLeaf, add_sub_cancel_left, Complex.add_re, Complex.ofReal_re, e]
  rw [e] at hnorm
  set a := turnScale ‖z‖
  simp only [IsBandOffset, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  rw [abs_mul, abs_of_pos ha0, hzi, hzr]
  refine ⟨⟨mul_neg_of_pos_of_neg ha0 (by linarith), ?_, ?_, ?_, hnorm⟩, ?_⟩
  · nlinarith
  · nlinarith [abs_nonneg q.im]
  · nlinarith
  · nlinarith

/-- The offset from the centre of the leaf after the tilt by the angle `Θ`. -/
def tiltedOffset (Θ : ℝ) (u : ℂ) : ℂ :=
  ⟨u.re, u.im * Real.cos Θ⟩

/-- **The band and the leaf.** A point of the band is on the riser, or the squeezed offset of a
point of the band or of the leaf is tilted and placed at the height of the leaf. -/
theorem Arm.map_surface (A : Arm) {q u : ℂ} (hu : u = squeezeLeaf A.turn q - (26 / 5 : ℝ)) :
    ((u.re + 26 / 5 ≤ 103 / 50) →
      A.map (0, q) = A.place (riser A.height (u.re + 26 / 5), u + (26 / 5 : ℝ))) ∧
    ((103 / 50 ≤ u.re + 26 / 5) →
      A.map (0, q) = A.place
        (A.height + A.thick * u.im * Real.sin (tiltAngle A.tilt (u.re + 26 / 5)),
        tiltedOffset (tiltAngle A.tilt (u.re + 26 / 5)) u + (26 / 5 : ℝ))) := by
  have e : squeezeLeaf A.turn q = u + (26 / 5 : ℝ) := by rw [hu, sub_add_cancel]
  have ere : (u + ((26 / 5 : ℝ) : ℂ)).re = u.re + 26 / 5 := by simp
  constructor <;> intro hx
  · have ht : tiltAngle A.tilt (u.re + 26 / 5) = 0 := by
      rw [tiltAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    have hT : tiltBand A.tilt A.thick (0, u + (26 / 5 : ℝ)) = (0, u + (26 / 5 : ℝ)) := by
      refine Prod.ext ?_ (Complex.ext (tiltBand_re _ _ _) ?_)
      · simp only [tiltBand, ere, ht, Real.sin_zero, mul_zero, zero_mul, add_zero]
      · rw [tiltBand_im, ere, ht]
        simp
    rw [map, carry, e, hT, zero_add, ere]
  · have hr : riser A.height (u.re + 26 / 5) = A.height := by
      rw [riser, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    rw [map, carry, e, ere, hr]
    congr 1
    refine Prod.ext ?_ (Complex.ext ?_ ?_)
    · simp [tiltBand, -Complex.ofReal_sin, -Complex.ofReal_cos]
      ring
    · rw [tiltBand_re]
      simp [tiltedOffset]
    · rw [tiltBand_im]
      simp [tiltedOffset, -Complex.ofReal_sin, -Complex.ofReal_cos]

end FiniteTypeFoundations.Unfolding
