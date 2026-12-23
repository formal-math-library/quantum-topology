/-
The end of a leg as a solid torus times the line.
-/
import Canon.Lemmas.CassonGordon.Gadget.Leg
import Canon.Lemmas.CassonGordon.Gadget.End.Squeeze
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The end of a leg

Where `R < |z₂|` a leg has the height `log (|z₂| - R)`, its shift along the radii of `z₂`, and,
with `c b ≡ 1 (mod N)`, the invariants `z₁ u₂^(-c)` and `u₂ᴺ`, `u₂ = z₂ / |z₂|`.  After a choice
of two signs and the scaling by `1 / √(1 + |z₁|²)` these are coordinates in a solid torus of a
pretzel cover; outside the core they are the squeeze of the radius `1 - 1 / |z₁|`.

## Main definitions and results

* `CassonGordon.Leg.endSet`, `endHeight`, `endShift`, `tubeProj`.
* `CassonGordon.Leg.exists_rot_of_tubeProj_eq`, `exists_tubeProj_eq`.
* `CassonGordon.Leg.tubeProj_eq_squeezedOuter`, `one_lt_norm_fst_of_tubeProj_eq`.
-/

open Set Function Filter Topology Manifold Complex
open Knot.CassonGordon.SquareSurface Knot.PretzelCover
open scoped ContDiff ComplexConjugate

noncomputable section

namespace CassonGordon

/-- The direction of a complex number as a point of the circle, one at the origin. -/
def axisUnit (z : ℂ) : Circle := if h : z ≠ 0 then direction z h else 1

theorem coe_axisUnit {z : ℂ} (hz : z ≠ 0) : (axisUnit z : ℂ) = z / ‖z‖ := by
  rw [axisUnit, dif_pos hz]
  rfl

theorem norm_mul_axisUnit (z : ℂ) : (‖z‖ : ℂ) * axisUnit z = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [coe_axisUnit hz, mul_div_cancel₀ _ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))]

theorem axisUnit_circle_mul (c : Circle) {z : ℂ} (hz : z ≠ 0) :
    axisUnit (c * z) = c * axisUnit z := Circle.ext (by
  rw [Circle.coe_mul, coe_axisUnit hz, coe_axisUnit (mul_ne_zero (Circle.coe_ne_zero c) hz),
    norm_mul, Circle.norm_coe, one_mul, mul_div_assoc])

theorem axisUnit_real_mul {r : ℝ} (hr : 0 < r) (z : ℂ) : axisUnit ((r : ℂ) * z) = axisUnit z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [mul_zero]
  · refine Circle.ext ?_
    rw [coe_axisUnit hz, coe_axisUnit (mul_ne_zero (ofReal_ne_zero.2 hr.ne') hz), norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hr.le, ofReal_mul,
      mul_div_mul_left _ _ (ofReal_ne_zero.2 hr.ne')]

theorem continuousAt_axisUnit {z : ℂ} (hz : z ≠ 0) : ContinuousAt axisUnit z := by
  refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
  refine (continuousAt_id.div (continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
    (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))).congr ?_
  filter_upwards [continuousAt_id.eventually_ne hz] with w hw
  exact (coe_axisUnit hw).symm

/-- A complex number or its conjugate, by a sign. -/
def signedConj (ε : ℤˣ) (z : ℂ) : ℂ := if ε = 1 then z else conj z

theorem norm_signedConj (ε : ℤˣ) (z : ℂ) : ‖signedConj ε z‖ = ‖z‖ := by
  unfold signedConj
  split_ifs <;> simp

theorem signedConj_real_mul (ε : ℤˣ) (r : ℝ) (u : Circle) :
    signedConj ε ((r : ℂ) * u) = (r : ℂ) * ((u ^ (ε : ℤ) : Circle) : ℂ) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp [signedConj]
  · simp [signedConj, Circle.coe_inv_eq_conj, -Circle.coe_inv]

theorem signedConj_injective (ε : ℤˣ) : Injective (signedConj ε) := fun z w h => by
  unfold signedConj at h
  split_ifs at h
  exacts [h, (starRingEnd ℂ).injective h]

theorem signedConj_surjective (ε : ℤˣ) : Surjective (signedConj ε) := fun z => by
  unfold signedConj
  split_ifs
  exacts [⟨z, rfl⟩, ⟨conj z, Complex.conj_conj z⟩]

theorem continuous_signedConj (ε : ℤˣ) : Continuous (signedConj ε) := by
  unfold signedConj
  split_ifs
  exacts [continuous_id, continuous_conj]

namespace Leg

/-- The squares of the coordinates add up to that of the vector. -/
theorem norm_fst_sq_add_norm_snd_sq (v : EuclideanSpace ℝ (Fin 4)) :
    ‖fst v‖ ^ 2 + ‖snd v‖ ^ 2 = ‖v‖ ^ 2 := by
  conv_rhs => rw [← pairEquiv_fst_snd v, pairEquiv_apply, LinearIsometryEquiv.norm_map]
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- The first coordinate is no longer than the vector. -/
theorem norm_fst_le (v : EuclideanSpace ℝ (Fin 4)) : ‖fst v‖ ≤ ‖v‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    (by linarith [norm_fst_sq_add_norm_snd_sq v, sq_nonneg ‖snd v‖])

/-- The second coordinate is no longer than the vector. -/
theorem norm_snd_le (v : EuclideanSpace ℝ (Fin 4)) : ‖snd v‖ ≤ ‖v‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    (by linarith [norm_fst_sq_add_norm_snd_sq v, sq_nonneg ‖fst v‖])

/-- The part of a leg where the second coordinate is long. -/
def endSet (R : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) := {v | R < ‖snd v‖}

/-- Its height. -/
def endHeight (R : ℝ) (v : EuclideanSpace ℝ (Fin 4)) : ℝ := Real.log (‖snd v‖ - R)

/-- Its shift to a height. -/
def endShift (R : ℝ) (v : EuclideanSpace ℝ (Fin 4)) (s : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  pairEquiv (fst v, (((R + Real.exp s) / ‖snd v‖ : ℝ) : ℂ) * snd v)

section End

variable {R : ℝ}

theorem isOpen_endSet : IsOpen (endSet R) :=
  isOpen_lt continuous_const contDiff_snd.continuous.norm

variable (hR : 0 ≤ R) {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ endSet R)
include hR hv

theorem snd_ne_zero_of_mem_endSet : snd v ≠ 0 := norm_pos_iff.1 (hR.trans_lt hv)

theorem norm_snd_endShift (s : ℝ) : ‖snd (endShift R v s)‖ = R + Real.exp s := by
  have h0 := norm_pos_iff.2 (snd_ne_zero_of_mem_endSet hR hv)
  rw [endShift, snd_pairEquiv, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h0.ne']

theorem endShift_mem (s : ℝ) : endShift R v s ∈ endSet R := by
  show R < _
  rw [norm_snd_endShift hR hv]
  linarith [Real.exp_pos s]

theorem endShift_height : endShift R v (endHeight R v) = v := by
  have h0 := norm_ne_zero_iff.2 (snd_ne_zero_of_mem_endSet hR hv)
  rw [endShift, endHeight, Real.exp_log (sub_pos.2 hv), add_sub_cancel, div_self h0, ofReal_one,
    one_mul, pairEquiv_fst_snd]

theorem endHeight_endShift (s : ℝ) : endHeight R (endShift R v s) = s := by
  rw [endHeight, norm_snd_endShift hR hv, add_sub_cancel_left, Real.log_exp]

theorem endShift_endShift (s s' : ℝ) : endShift R (endShift R v s) s' = endShift R v s' := by
  have h1 : (0 : ℝ) < R + Real.exp s := by positivity
  unfold endShift
  rw [show fst (pairEquiv (fst v, (((R + Real.exp s) / ‖snd v‖ : ℝ) : ℂ) * snd v)) = fst v from
    fst_pairEquiv _,
    show ‖snd (pairEquiv (fst v, (((R + Real.exp s) / ‖snd v‖ : ℝ) : ℂ) * snd v))‖ =
      R + Real.exp s from norm_snd_endShift hR hv s, snd_pairEquiv, ← mul_assoc, ← ofReal_mul,
    div_mul_div_cancel₀ h1.ne']

omit hR in
theorem contDiffAt_endHeight (hv0 : snd v ≠ 0) : ContDiffAt ℝ ∞ (endHeight R) v :=
  ((contDiff_snd.contDiffAt.norm ℝ hv0).sub contDiffAt_const).log (sub_pos.2 hv).ne'

theorem contDiffAt_endShift (s : ℝ) :
    ContDiffAt ℝ ∞ (fun a : EuclideanSpace ℝ (Fin 4) × ℝ => endShift R a.1 a.2) (v, s) := by
  have hv0 := snd_ne_zero_of_mem_endSet hR hv
  have h2 : ContDiffAt ℝ ∞ (fun a : EuclideanSpace ℝ (Fin 4) × ℝ => snd a.1) (v, s) :=
    contDiff_snd.contDiffAt.comp (v, s) contDiffAt_fst
  refine pairEquiv.contDiff.contDiffAt.comp (v, s) (ContDiffAt.prodMk
    (contDiff_fst.contDiffAt.comp (v, s) contDiffAt_fst) ((ofRealCLM.contDiff.contDiffAt.comp (v, s)
      ((contDiffAt_const.add ((Real.contDiff_exp.contDiffAt).comp (v, s) contDiffAt_snd)).div
        (h2.norm ℝ hv0) (norm_ne_zero_iff.2 hv0))).mul h2))

end End

variable {G : Type} [CommGroup G] (L : Leg G)

theorem rot_mem_endSet {R : ℝ} (h : Multiplicative (ZMod L.order))
    {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ endSet R) : L.rot h v ∈ endSet R := by
  show R < _
  rwa [snd_rot, norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul]

theorem endHeight_rot (R : ℝ) (h : Multiplicative (ZMod L.order))
    (v : EuclideanSpace ℝ (Fin 4)) : endHeight R (L.rot h v) = endHeight R v := by
  rw [endHeight, endHeight, snd_rot, norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul]

theorem endShift_rot (R : ℝ) (h : Multiplicative (ZMod L.order))
    (v : EuclideanSpace ℝ (Fin 4)) (s : ℝ) :
    endShift R (L.rot h v) s = L.rot h (endShift R v s) := by
  rw [endShift, endShift, rot_pairEquiv, fst_rot, snd_rot, norm_mul, norm_zpow, Circle.norm_coe,
    one_zpow, one_mul]
  congr 2
  ring

theorem endSet_subset {R : ℝ} (hR : 0 ≤ R) :
    endSet R ⊆ (L.points : Set (EuclideanSpace ℝ (Fin 4))) := fun v hv =>
  Or.inl fun e => snd_ne_zero_of_mem_endSet hR hv (by rw [e]; simp [snd])

theorem isClosed_tail {R : ℝ} (t : ℝ) :
    IsClosed {v : L.Plane | (v : EuclideanSpace ℝ (Fin 4)) ∈ endSet R ∧ t ≤ endHeight R v} := by
  convert isClosed_le (continuous_const (y := R + Real.exp t))
    (contDiff_snd.continuous.norm.comp
      (continuous_subtype_val : Continuous (Subtype.val : L.Plane → _))) using 1
  ext v
  refine ⟨fun ⟨(h1 : R < _), h2⟩ => ?_,
    fun (h : R + Real.exp t ≤ ‖snd (v : EuclideanSpace ℝ (Fin 4))‖) => ?_⟩
  · have h3 := (Real.le_log_iff_exp_le (sub_pos.2 h1)).1 h2
    show R + Real.exp t ≤ ‖snd (v : EuclideanSpace ℝ (Fin 4))‖
    linarith
  · have h1 : R < ‖snd (v : EuclideanSpace ℝ (Fin 4))‖ := by
      have := Real.exp_pos t
      linarith
    exact ⟨h1, (Real.le_log_iff_exp_le (sub_pos.2 h1)).2 (by linarith)⟩

/-! ### The coordinates of the solid torus -/

/-- The invariant `z₁ u₂^(-c)`. -/
def meridian (c : ℤ) (v : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  fst v * ((axisUnit (snd v) ^ (-c) : Circle) : ℂ)

/-- The coordinates in the solid torus. -/
def tubeCoord (c : ℤ) (εa εb : ℤˣ) (v : EuclideanSpace ℝ (Fin 4)) : ℂ × Circle :=
  (((√(1 + ‖fst v‖ ^ 2))⁻¹ : ℝ) * signedConj εa (meridian c v),
    (axisUnit (snd v) ^ L.order) ^ (εb : ℤ))

theorem norm_meridian (c : ℤ) (v : EuclideanSpace ℝ (Fin 4)) : ‖meridian c v‖ = ‖fst v‖ := by
  rw [meridian, norm_mul, Circle.norm_coe, mul_one]

theorem norm_tubeCoord (c : ℤ) (εa εb : ℤˣ) (v : EuclideanSpace ℝ (Fin 4)) :
    ‖(L.tubeCoord c εa εb v).1‖ = ‖fst v‖ / √(1 + ‖fst v‖ ^ 2) := by
  rw [tubeCoord, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    norm_signedConj, norm_meridian, div_eq_inv_mul]

theorem tubeCoord_mem (c : ℤ) (εa εb : ℤˣ) (v : EuclideanSpace ℝ (Fin 4)) :
    L.tubeCoord c εa εb v ∈ tubeSet := by
  show ‖_‖ < (1 : ℝ)
  rw [norm_tubeCoord, div_lt_one (by positivity)]
  exact Real.lt_sqrt_of_sq_lt (by linarith)

variable {σ : ℝ} {p : Fin 3 → ℤ}

/-- **The projection of the end of a leg to a solid torus.** -/
def tubeProj (σ : ℝ) (p : Fin 3 → ℤ) (i : Fin 3) (c : ℤ) (εa εb : ℤˣ)
    (v : EuclideanSpace ℝ (Fin 4)) : space σ p :=
  tubeChart σ p i ⟨L.tubeCoord c εa εb v, L.tubeCoord_mem c εa εb v⟩

theorem continuousOn_tubeProj (hσ : 0 < σ) (hσ1 : σ < 1) (i : Fin 3) (c : ℤ) (εa εb : ℤˣ)
    {R : ℝ} (hR : 0 ≤ R) : ContinuousOn (L.tubeProj σ p i c εa εb) (endSet R) := fun v hv => by
  refine ((isOpenEmbedding_tubeChart hσ hσ1 i).continuous.continuousAt.comp ?_).continuousWithinAt
  refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
  have hu : ContinuousAt (fun v => axisUnit (snd v)) v :=
    ContinuousAt.comp' (continuousAt_axisUnit (snd_ne_zero_of_mem_endSet hR hv))
      contDiff_snd.continuous.continuousAt
  have hm : ContinuousAt (fun v => meridian c v) v :=
    contDiff_fst.continuous.continuousAt.mul
      (continuous_subtype_val.continuousAt.comp (hu.zpow (-c)))
  refine ContinuousAt.prodMk ((continuous_ofReal.continuousAt.comp ?_).mul
    ((continuous_signedConj εa).continuousAt.comp hm)) ((hu.pow _).zpow _)
  exact ((continuous_const.add (contDiff_fst.continuous.norm.pow 2)).sqrt.inv₀
    fun w => (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))).ne').continuousAt

section Orbit

variable {c : ℤ} (hc : ((c * L.weight : ℤ) : ZMod L.order) = 1)
include hc

theorem toCircle_zpow_mul (j : ZMod L.order) :
    ZMod.toCircle j ^ (c * L.weight) = ZMod.toCircle j := by
  rw [← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, hc, one_mul]

theorem tubeProj_rot (i : Fin 3) (εa εb : ℤˣ) {R : ℝ} (hR : 0 ≤ R)
    (h : Multiplicative (ZMod L.order)) {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ endSet R) :
    L.tubeProj σ p i c εa εb (L.rot h v) = L.tubeProj σ p i c εa εb v := by
  have hN : ZMod.toCircle h.toAdd ^ L.order = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have hu : axisUnit (snd (L.rot h v)) = ZMod.toCircle h.toAdd ^ L.weight * axisUnit (snd v) := by
    rw [snd_rot, ← Circle.coe_zpow, axisUnit_circle_mul _ (snd_ne_zero_of_mem_endSet hR hv)]
  have hm : meridian c (L.rot h v) = meridian c v := by
    rw [meridian, meridian, hu, mul_zpow, ← zpow_mul, fst_rot, show L.weight * -c = -(c * L.weight)
      by ring, zpow_neg _ (c * L.weight), L.toCircle_zpow_mul hc, Circle.coe_mul, Circle.coe_inv]
    field_simp [Circle.coe_ne_zero]
  refine congrArg (tubeChart σ p i) (Subtype.ext (Prod.ext ?_ ?_))
  · show _ * signedConj εa (meridian c (L.rot h v)) = _
    rw [hm, fst_rot, norm_mul, Circle.norm_coe, one_mul]
    rfl
  · show (axisUnit (snd (L.rot h v)) ^ L.order) ^ (εb : ℤ) = _
    rw [hu, mul_pow, ← zpow_natCast (ZMod.toCircle h.toAdd ^ L.weight), ← zpow_mul,
      mul_comm L.weight, zpow_mul, zpow_natCast, hN, one_zpow, one_mul]
    rfl

/-- **Points of one height over one point of the solid torus form an orbit.** -/
theorem exists_rot_of_tubeProj_eq (hσ : 0 < σ) (hσ1 : σ < 1) (i : Fin 3) (εa εb : ℤˣ) {R : ℝ}
    {v w : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ endSet R) (hw : w ∈ endSet R)
    (ht : endHeight R v = endHeight R w)
    (he : L.tubeProj σ p i c εa εb v = L.tubeProj σ p i c εa εb w) : ∃ h, L.rot h v = w := by
  have hnorm : ‖snd v‖ = ‖snd w‖ := by
    have h1 : (0 : ℝ) < ‖snd v‖ - R := sub_pos.2 (hv : R < _)
    have h2 : (0 : ℝ) < ‖snd w‖ - R := sub_pos.2 (hw : R < _)
    have := Real.log_injOn_pos (mem_Ioi.2 h1) (mem_Ioi.2 h2) ht
    linarith
  obtain ⟨e1, e2⟩ := Prod.mk.inj
    (congrArg Subtype.val ((isOpenEmbedding_tubeChart hσ hσ1 i).injective he))
  have hr : ‖fst v‖ = ‖fst w‖ := by
    have h1 : ‖(L.tubeCoord c εa εb v).1‖ = ‖(L.tubeCoord c εa εb w).1‖ := congrArg (‖·‖) e1
    rw [norm_tubeCoord, norm_tubeCoord, div_eq_div_iff (by positivity) (by positivity)] at h1
    have h2 := congrArg (· ^ 2) h1
    simp only [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ‖fst w‖ ^ 2),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ‖fst v‖ ^ 2)] at h2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  change (((√(1 + ‖fst v‖ ^ 2))⁻¹ : ℝ) : ℂ) * signedConj εa (meridian c v) =
    (((√(1 + ‖fst w‖ ^ 2))⁻¹ : ℝ) : ℂ) * signedConj εa (meridian c w) at e1
  rw [hr] at e1
  have hm : meridian c v = meridian c w :=
    signedConj_injective εa (mul_left_cancel₀ (ofReal_ne_zero.2 (by positivity)) e1)
  set u := axisUnit (snd v)
  set u' := axisUnit (snd w)
  change (u ^ L.order) ^ (εb : ℤ) = (u' ^ L.order) ^ (εb : ℤ) at e2
  have hpow : (u' / u) ^ L.order = 1 := by
    have e3 : u ^ L.order = u' ^ L.order := by
      rcases Int.units_eq_one_or εb with rfl | rfl
      · simpa using e2
      · simpa using e2
    rw [div_pow, e3, div_self']
  obtain ⟨j, -, hj⟩ := (Complex.isPrimitiveRoot_exp L.order (NeZero.ne _)).eq_pow_of_pow_eq_one
    (show ((u' / u : Circle) : ℂ) ^ L.order = 1 by rw [← Circle.coe_pow, hpow, Circle.coe_one])
  have hj' : ZMod.toCircle (j : ZMod L.order) = u' / u := Circle.ext (by
    rw [← hj, ← Complex.exp_nat_mul, ZMod.toCircle_natCast]
    congr 1
    ring)
  set h : ZMod L.order := (c : ZMod L.order) * j with hdef
  have hh : ZMod.toCircle h = (u' / u) ^ c := by
    rw [hdef, ← zsmul_eq_mul, AddChar.map_zsmul_eq_zpow, hj']
  have hcb : (u' / u) ^ (c * L.weight) = u' / u := hj' ▸ L.toCircle_zpow_mul hc _
  refine ⟨Multiplicative.ofAdd h, ?_⟩
  rw [← pairEquiv_fst_snd (L.rot _ v), ← pairEquiv_fst_snd w]
  congr 1
  refine Prod.ext ?_ ?_
  · show fst (L.rot (Multiplicative.ofAdd h) v) = fst w
    rw [fst_rot]
    show (ZMod.toCircle h : ℂ) * fst v = fst w
    simp only [meridian] at hm
    change fst v * ((u ^ (-c) : Circle) : ℂ) = fst w * ((u' ^ (-c) : Circle) : ℂ) at hm
    have h1 : fst w = fst v * ((u ^ (-c) : Circle) : ℂ) * ((u' ^ c : Circle) : ℂ) := by
      rw [hm, mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero, Circle.coe_one,
        mul_one]
    rw [h1, hh, div_zpow, zpow_neg, div_eq_mul_inv, Circle.coe_mul]
    ring
  · show snd (L.rot (Multiplicative.ofAdd h) v) = snd w
    rw [snd_rot]
    show (ZMod.toCircle h : ℂ) ^ L.weight * snd v = snd w
    rw [← norm_mul_axisUnit (snd v), ← norm_mul_axisUnit (snd w), hnorm, ← Circle.coe_zpow, hh,
      ← zpow_mul, hcb, mul_left_comm, ← Circle.coe_mul, div_mul_cancel]

end Orbit

/-- **Every point of the solid torus is reached.** -/
theorem exists_tubeProj_eq (i : Fin 3) (c : ℤ) (εa εb : ℤˣ) {R : ℝ} (hR : 0 ≤ R) (y : tubeSet) :
    ∃ v ∈ endSet R, L.tubeProj σ p i c εa εb v = tubeChart σ p i y := by
  obtain ⟨⟨x, b⟩, hx⟩ := y
  change ‖x‖ < 1 at hx
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (((b ^ (εb : ℤ) : Circle) : ℂ))
    (NeZero.pos L.order)
  have hu1 : ‖u‖ = 1 := by
    have h := congrArg (‖·‖) hu
    simp only [norm_pow, Circle.norm_coe] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) (NeZero.ne _)).1 h
  let ζ : Circle := ⟨u, mem_sphere_zero_iff_norm.2 hu1⟩
  obtain ⟨z, hz⟩ := signedConj_surjective εa ((((√(1 - ‖x‖ ^ 2))⁻¹ : ℝ) : ℂ) * x)
  have hzn : ‖z‖ = ‖x‖ / √(1 - ‖x‖ ^ 2) := by
    rw [← norm_signedConj εa z, hz, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  have hR1 : (0 : ℝ) < R + 1 := by linarith
  let v := pairEquiv (z * ((ζ ^ c : Circle) : ℂ), ((R + 1 : ℝ) : ℂ) * (ζ : ℂ))
  have hs : snd v = ((R + 1 : ℝ) : ℂ) * (ζ : ℂ) := snd_pairEquiv _
  have hv : v ∈ endSet R := by
    show R < ‖snd v‖
    rw [hs, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hR1.le]
    linarith
  have hax : axisUnit (snd v) = ζ := by
    rw [hs, axisUnit_real_mul hR1, show (ζ : ℂ) = ζ * (1 : ℂ) by rw [mul_one],
      axisUnit_circle_mul _ one_ne_zero]
    refine Circle.ext ?_
    rw [Circle.coe_mul, coe_axisUnit one_ne_zero]
    simp
  have hsq : (0 : ℝ) < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  refine ⟨v, hv, congrArg (tubeChart σ p i) (Subtype.ext (Prod.ext ?_ ?_))⟩
  · show (((√(1 + ‖fst v‖ ^ 2))⁻¹ : ℝ) : ℂ) * signedConj εa (meridian c v) = x
    have hf : fst v = z * ((ζ ^ c : Circle) : ℂ) := fst_pairEquiv _
    have hmer : meridian c v = z := by
      rw [meridian, hax, hf, mul_assoc, ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero,
        Circle.coe_one, mul_one]
    rw [hmer, hz, hf, norm_mul, Circle.norm_coe, mul_one, hzn, ← mul_assoc, ← ofReal_mul,
      div_pow, Real.sq_sqrt hsq.le]
    rw [show (1 : ℝ) + ‖x‖ ^ 2 / (1 - ‖x‖ ^ 2) = 1 / (1 - ‖x‖ ^ 2) by field_simp; ring,
      Real.sqrt_div' _ hsq.le, Real.sqrt_one, one_div, inv_inv,
      mul_inv_cancel₀ (Real.sqrt_pos.2 hsq).ne', ofReal_one, one_mul]
  · show (axisUnit (snd v) ^ L.order) ^ (εb : ℤ) = b
    rw [hax, show ζ ^ L.order = b ^ (εb : ℤ) from Circle.ext (by rw [Circle.coe_pow]; exact hu),
      ← zpow_mul,
      show (εb : ℤ) * εb = 1 from by rw [← Units.val_mul, Int.units_mul_self, Units.val_one],
      zpow_one]

/-- **Outside the core the projection is a squeezed point of the outer piece.** -/
theorem tubeProj_eq_squeezedOuter (hσ : 0 < σ) (hσ1 : σ < 1) (i : Fin 3) (c : ℤ) (εa εb : ℤˣ)
    {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ region) {q : ℂ × ℝ}
    (hq : q ∈ sphereTwo ∧ ∀ j, discRadius σ j q ≠ 0) {u : Circle}
    (hu : u = (axisUnit (fst v) * axisUnit (snd v) ^ (-c)) ^ (εa : ℤ))
    (hqd : q = disc σ i (((1 - ‖fst v‖⁻¹ : ℝ) : ℂ) *
      (((axisUnit (snd v) ^ L.order) ^ (εb : ℤ) * u ^ p i : Circle) : ℂ))) :
    L.tubeProj σ p i c εa εb v = squeezedOuter hσ hσ1 p q hq u := by
  have hv1 : 1 < ‖fst v‖ := hv
  have hf := fst_ne_zero hv
  set w := (((axisUnit (snd v) ^ L.order) ^ (εb : ℤ) * u ^ p i : Circle) : ℂ)
  have hr : 0 < 1 - ‖fst v‖⁻¹ ∧ 1 - ‖fst v‖⁻¹ ≤ 1 := by
    have := inv_lt_one_of_one_lt₀ hv1
    have := inv_pos.2 (zero_lt_one.trans hv1)
    constructor <;> linarith
  set x : tubeSet := ⟨L.tubeCoord c εa εb v, L.tubeCoord_mem c εa εb v⟩
  have hn : ‖x.1.1‖ = ‖fst v‖ / √(1 + ‖fst v‖ ^ 2) := L.norm_tubeCoord c εa εb v
  have hn0 : 0 < ‖x.1.1‖ := by
    rw [hn]
    positivity
  have hx : x.1.1 = (‖x.1.1‖ : ℂ) * (u : ℂ) := by
    show (((√(1 + ‖fst v‖ ^ 2))⁻¹ : ℝ) : ℂ) * signedConj εa (meridian c v) = _
    rw [show meridian c v =
        (‖fst v‖ : ℂ) * ((axisUnit (fst v) * axisUnit (snd v) ^ (-c) : Circle) : ℂ)
      by rw [Circle.coe_mul, ← mul_assoc, norm_mul_axisUnit]; rfl,
      signedConj_real_mul, ← hu, hn, ← mul_assoc, ← ofReal_mul, inv_mul_eq_div]
  have hdir : direction x.1.1 (norm_pos_iff.1 hn0) = u := Circle.ext (by
    show x.1.1 / (‖x.1.1‖ : ℂ) = u
    conv_lhs => arg 1; rw [hx]
    exact mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hn0.ne'))
  refine Subtype.ext ?_
  show tubeEmb σ p i x.1 = outerEmb σ p _
  rw [← outerEmb_gluePoint hσ hσ1 x.2 (norm_pos_iff.1 hn0)]
  refine congrArg (outerEmb σ p) (Prod.ext (Subtype.ext ?_) hdir)
  show disc σ i (glueCoord (p i) x.1.1 x.1.2) = squeeze σ q
  have hwn : ‖((1 - ‖fst v‖⁻¹ : ℝ) : ℂ) * w‖ = 1 - ‖fst v‖⁻¹ := by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.1.le]
  rw [hqd, squeeze_disc hσ hσ1 i (hwn.trans_le hr.2), squeezeCoord, hwn,
    squeezeRadius_one_sub_inv (zero_lt_one.trans hv1), ← hn, ← mul_assoc, ← ofReal_mul,
    div_mul_cancel₀ _ hr.1.ne']
  unfold Knot.PretzelCover.glueCoord
  rw [show x.1.1 / (‖x.1.1‖ : ℂ) = u from congrArg Subtype.val hdir]
  congr 1

/-- Only the region is over the squeezed outer piece. -/
theorem one_lt_norm_fst_of_tubeProj_eq (hσ : 0 < σ) (hσ1 : σ < 1) (i : Fin 3) (c : ℤ)
    (εa εb : ℤˣ) {v : EuclideanSpace ℝ (Fin 4)} {q : ℂ × ℝ}
    {hq : q ∈ sphereTwo ∧ ∀ j, discRadius σ j q ≠ 0} {u : Circle}
    (h : L.tubeProj σ p i c εa εb v = squeezedOuter hσ hσ1 p q hq u) : 1 < ‖fst v‖ := by
  set x : tubeSet := ⟨L.tubeCoord c εa εb v, L.tubeCoord_mem c εa εb v⟩
  have hx0 : x.1.1 ≠ 0 := fun h0 => by
    have h' := congrArg (fun e : space σ p => (e : Ambient).1.2.2.2) h
    simp only [tubeProj, tubeChart, squeezedOuter, outerChart, tubeEmb, outerBlock, outerEmb] at h'
    rw [show (L.tubeCoord c εa εb v).1 = 0 from h0, norm_zero, cutoff_zero] at h'
    exact (outerScale_pos (σ := σ) (x := (⟨squeeze σ q, (squeeze_mem hσ hσ1 hq.1 hq.2).1⟩, u))
      (squeeze_mem hσ hσ1 hq.1 hq.2).2).ne h'
  have hchart : tubeChart σ p i x = outerChart σ p
      ⟨gluePoint hσ hσ1 p i x.1 x.2 hx0, gluePoint_mem hσ hσ1 x.2 hx0⟩ :=
    Subtype.ext (outerEmb_gluePoint hσ hσ1 x.2 hx0).symm
  have h' := congrArg (fun y : outerSet σ => (y.1.1 : ℂ × ℝ))
    ((isOpenEmbedding_outerChart hσ hσ1).injective (hchart.symm.trans h))
  have hr : discRadius σ i (squeeze σ q) = ‖x.1.1‖ := by
    rw [← show disc σ i (glueCoord (p i) x.1.1 x.1.2) = squeeze σ q from h',
      discRadius_disc hσ hσ1 i ((norm_glueCoord _ _ _).le.trans x.2.le), norm_glueCoord]
  rw [discRadius_squeeze hσ hσ1 hq.1 i (hq.2 i), L.norm_tubeCoord, squeezeRadius] at hr
  have hd := lt_of_le_of_ne (discRadius_nonneg σ i q) (hq.2 i).symm
  have hd1 := discRadius_le_one σ i q
  rw [div_eq_div_iff (by positivity) (by positivity), one_mul] at hr
  have h2 := congrArg (· ^ 2) hr
  simp only [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (1 - discRadius σ i q) ^ 2),
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ‖fst v‖ ^ 2)] at h2
  have h3 : (1 - discRadius σ i q) ^ 2 < 1 := by nlinarith
  by_contra hle
  nlinarith [norm_nonneg (fst v), not_lt.1 hle, mul_le_mul (not_lt.1 hle) (not_lt.1 hle)
    (norm_nonneg (fst v)) zero_le_one]

/-- Different solid tori are disjoint. -/
theorem eq_of_tubeProj_eq {L' : Leg G} {i j : Fin 3} {c c' : ℤ} {εa εb εa' εb' : ℤˣ}
    {v w : EuclideanSpace ℝ (Fin 4)}
    (h : L.tubeProj σ p i c εa εb v = L'.tubeProj σ p j c' εa' εb' w) : i = j := by
  by_contra hij
  have hx : ‖(L.tubeCoord c εa εb v).1‖ < 1 := L.tubeCoord_mem c εa εb v
  have h' := congrArg (fun e : space σ p => ((e : Ambient).2 i).2.2) h
  simp [tubeProj, tubeChart, tubeEmb, hij] at h'
  exact (cutoff_pos (sub_pos.2 hx)).ne' h'

end Leg

end CassonGordon

end
