/-
The node of a graph link in the model space of a slot.
-/
import Canon.Bridge.Proofs.Clasper.Model.BackNode
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.NodeShape
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.SlotCoords

/-!
# The node among the three planes

Around the centre the star chart of a node is, scaled by `k`, the linear map back from the
projection along the diagonal.  Along each slot it is changed in three steps, none of which
changes the coordinate across: the surface is lifted into the coordinate plane of the slot, the
coordinate along the axis is made independent of the one across, and then it grows steeply up to
the line of the slot, near which it is affine.

## Main definitions

* `GraphLink.slotX`, `GraphLink.slotY`: the coordinates of the plane of the star in a slot.
* `GraphLink.bandShift`: the change along a slot; `GraphLink.nodePoint`: the map.

## Main results

* `GraphLink.nodePoint_slotRot`, `GraphLink.nodePoint_eq_slotPoint`: the map along a slot.
* `GraphLink.injOn_nodePoint`, `GraphLink.det_fderiv_nodePoint_pos`: it is an embedding over the
  star.
-/

noncomputable section

open Set Function Filter Module
open scoped ContDiff Topology

namespace Manifold3.GraphLink

open Canon.UnknotTube (V contDiff_coord)
open Canon.Clasper (nodeTurn nodeTurn_injective)
open Clasper (slotDir slotRot slotDir_eq_cases)
open Clasper.GraphLink (breadth_pos)
open Clasper.ModelBridge (step step_nonneg step_le_one step_eq_zero step_eq_one contDiff_step
  monotone_step exists_hasDerivAt_step breadth reach reach_pos starBack starOf
  contDiff_starBack starOf_starBack starBack_starOf starOf_nodeTurn)

/-! ### The coordinates of the star in a slot -/

/-- The coordinate of the plane of the star along the slot `j`. -/
def slotX (j : Fin 3) (ζ : ℂ) : ℝ := ((starRingEnd ℂ) (slotDir j) * ζ).re

/-- The coordinate of the plane of the star across the slot `j`. -/
def slotY (j : Fin 3) (ζ : ℂ) : ℝ := ((starRingEnd ℂ) (slotDir j) * ζ).im

/-- The direction of a slot has modulus one, so its conjugate undoes multiplication by it. -/
theorem conj_slotDir_mul (j : Fin 3) (ζ : ℂ) :
    (starRingEnd ℂ) (slotDir j) * (slotDir j * ζ) = ζ := by
  rw [← mul_assoc, Complex.conj_mul',
    show ‖slotDir j‖ = 1 from Complex.norm_exp_ofReal_mul_I _]
  simp

/-- The coordinate along a slot reads the real part in the frame of that slot. -/
theorem slotX_slotDir_mul (j : Fin 3) (ζ : ℂ) : slotX j (slotDir j * ζ) = ζ.re := by
  rw [slotX, conj_slotDir_mul]

/-- The coordinate across a slot reads the imaginary part in the frame of that slot. -/
theorem slotY_slotDir_mul (j : Fin 3) (ζ : ℂ) : slotY j (slotDir j * ζ) = ζ.im := by
  rw [slotY, conj_slotDir_mul]

/-- A point in the coordinates of a slot. -/
theorem slotDir_mul_slot (j : Fin 3) (ζ : ℂ) : slotDir j * ⟨slotX j ζ, slotY j ζ⟩ = ζ := by
  rw [slotX, slotY, Complex.eta, ← mul_assoc, Complex.mul_conj',
    show ‖slotDir j‖ = 1 from Complex.norm_exp_ofReal_mul_I _]
  simp

/-- The coordinate along a slot is smooth. -/
theorem contDiff_slotX (j : Fin 3) : ContDiff ℝ ∞ (slotX j) :=
  Complex.reCLM.contDiff.comp (contDiff_const.mul contDiff_id)

/-- The coordinate across a slot is smooth. -/
theorem contDiff_slotY (j : Fin 3) : ContDiff ℝ ∞ (slotY j) :=
  Complex.imCLM.contDiff.comp (contDiff_const.mul contDiff_id)

/-- Over the strip of one slot the other two slots stay back. -/
theorem slotX_le_of_ne {i j : Fin 3} (h : i ≠ j) {ζ : ℂ} (hy : |slotY j ζ| ≤ 12 / 5) :
    slotX i ζ ≤ 11 / 5 - slotX j ζ / 2 := by
  have hs : (√3 : ℝ) ≤ 7 / 4 := by rw [Real.sqrt_le_iff]; norm_num
  have hs0 := Real.sqrt_nonneg (3 : ℝ)
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨a, b⟩ := abs_le.1 hy
  conv_lhs => rw [← slotDir_mul_slot j ζ]
  set x := slotX j ζ
  set y := slotY j ζ
  simp only [slotX, slotDir_eq_cases]
  fin_cases i <;> fin_cases j <;> (first | exact absurd rfl h | skip) <;> simp <;> ring_nf <;>
    (try simp only [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]) <;>
    nlinarith [mul_le_mul_of_nonneg_left a hs0, mul_le_mul_of_nonneg_left b hs0]

/-! ### The change along a slot -/

/-- Where the surface is lifted. -/
def liftStep (x : ℝ) : ℝ := step (251 / 100) (63 / 25) x

/-- Where the coordinate along is freed from the one across. -/
def straightStep (x : ℝ) : ℝ := step (253 / 100) (127 / 50) x

/-- Where the coordinate along grows. -/
def growStep (x : ℝ) : ℝ := step (127 / 50) (51 / 20) x

/-- The coordinate along the axis near the line of the slot `j`. -/
def bandAlong (j : Fin 3) (x : ℝ) : ℝ := 7 / 3 + 10 * (x - 51 / 20) / ![1, 2, 2] j

/-- The change of the coordinate along the axis. -/
def alongShift (j : Fin 3) (k x y : ℝ) : ℝ :=
  straightStep x * (k * (1 - y / (2 * breadth))) +
    growStep x * (bandAlong j x - k * (x / reach + 1))

/-- The change along the slot `j`, in the coordinates of slot `0`. -/
def bandShift (j : Fin 3) (k x y : ℝ) : V :=
  !₂[liftStep x * (k * (x / (3 * reach) + y / (2 * breadth))) + alongShift j k x y,
    liftStep x * (k * (x / (3 * reach) + y / (2 * breadth))),
    liftStep x * (k * (x / (3 * reach) + y / (2 * breadth)))]

/-- The change along a slot vanishes up to 251/100. -/
theorem bandShift_eq_zero (j : Fin 3) (k y : ℝ) {x : ℝ} (h : x ≤ 251 / 100) :
    bandShift j k x y = 0 := by
  ext i
  fin_cases i <;> simp [bandShift, alongShift, liftStep, straightStep, growStep,
    step_eq_zero (show (251 / 100 : ℝ) < 63 / 25 by norm_num) h,
    step_eq_zero (show (253 / 100 : ℝ) < 127 / 50 by norm_num) (by linarith : x ≤ 253 / 100),
    step_eq_zero (show (127 / 50 : ℝ) < 51 / 20 by norm_num) (by linarith : x ≤ 127 / 50)]

/-- A point of the star in the linear coordinates of the middle of a node. -/
def starPoint (p : ℝ × ℂ) : V := starBack !₂[p.2.re, p.2.im, p.1]

/-- Reading the star coordinates of a point built from them returns them. -/
theorem starOf_starPoint (p : ℝ × ℂ) : starOf (starPoint p) = p := by
  rw [starPoint, starOf_starBack]
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [Clasper.ModelBridge.planeChart]

/-- Rotating slots corresponds to turning the node. -/
theorem starPoint_slotRot (j : Fin 3) (p : ℝ × ℂ) :
    starPoint (slotRot j p) = nodeTurn j (starPoint p) :=
  Clasper.ModelBridge.starOf_injective (by rw [starOf_nodeTurn, starOf_starPoint, starOf_starPoint])

/-- The point built from star coordinates is smooth in them. -/
theorem contDiff_starPoint : ContDiff ℝ ∞ starPoint := by
  refine contDiff_starBack.comp (contDiff_euclidean.2 fun i => ?_)
  fin_cases i <;> simp
  · exact Complex.reCLM.contDiff.comp contDiff_snd
  · exact Complex.imCLM.contDiff.comp contDiff_snd
  · exact contDiff_fst

/-- The node in the model space of a slot, scaled by `k`. -/
def nodePoint (k : ℝ) (p : ℝ × ℂ) : V :=
  k • starPoint p + ∑ j, nodeTurn j (bandShift j k (slotX j p.2) (slotY j p.2))

/-- The turn of the node is additive. -/
theorem nodeTurn_add (j : Fin 3) (p q : V) :
    nodeTurn j (p + q) = nodeTurn j p + nodeTurn j q := by
  ext i; simp [nodeTurn]

/-- The turn of the node commutes with scalars. -/
theorem nodeTurn_smul (j : Fin 3) (a : ℝ) (p : V) : nodeTurn j (a • p) = a • nodeTurn j p := by
  ext i; simp [nodeTurn]

/-- The turn of the node is smooth. -/
theorem contDiff_nodeTurn' (j : Fin 3) : ContDiff ℝ ∞ (nodeTurn j : V → V) :=
  contDiff_euclidean.2 fun i => contDiff_coord (i - j)

/-- The change along a slot depends smoothly on both coordinates. -/
theorem contDiff_bandShift (j : Fin 3) (k : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → ℝ} (hx : ContDiff ℝ ∞ f) (hy : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun p => bandShift j k (f p) (g p) := by
  have hl := ((contDiff_step (lo := 251 / 100) (hi := 63 / 25)).comp hx).mul
    ((contDiff_const (c := k)).mul ((hx.div_const (3 * reach)).add (hy.div_const (2 * breadth))))
  have hs := (((contDiff_step (lo := 253 / 100) (hi := 127 / 50)).comp hx).mul
    ((contDiff_const (c := k)).mul
      ((contDiff_const (c := (1 : ℝ))).sub (hy.div_const (2 * breadth))))).add
    (((contDiff_step (lo := 127 / 50) (hi := 51 / 20)).comp hx).mul
      (((contDiff_const (c := (7 / 3 : ℝ))).add
        (((contDiff_const (c := (10 : ℝ))).mul
          (hx.sub (contDiff_const (c := (51 / 20 : ℝ))))).div_const (![1, 2, 2] j))).sub
        ((contDiff_const (c := k)).mul
          ((hx.div_const reach).add (contDiff_const (c := (1 : ℝ)))))))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [bandShift] <;> simp
  · exact hl.add hs
  · exact hl
  · exact hl

/-- The map of the node is smooth. -/
theorem contDiff_nodePoint (k : ℝ) : ContDiff ℝ ∞ (nodePoint k) :=
  (contDiff_starPoint.const_smul k).add (ContDiff.sum fun j _ => (contDiff_nodeTurn' j).comp
    (contDiff_bandShift j k ((contDiff_slotX j).comp contDiff_snd)
      ((contDiff_slotY j).comp contDiff_snd)))

/-- Near the middle the map is linear. -/
theorem nodePoint_eq_smul (k : ℝ) {p : ℝ × ℂ} (h : ∀ j, slotX j p.2 ≤ 251 / 100) :
    nodePoint k p = k • starPoint p := by
  simp [nodePoint, bandShift_eq_zero _ _ _ (h _), nodeTurn]
  ext i; simp

/-- Along a slot only its own change counts. -/
theorem nodePoint_slotRot (k : ℝ) (j : Fin 3) {h : ℝ} {z : ℂ} (hx : -(1 / 2) ≤ z.re)
    (hy : |z.im| ≤ 12 / 5) :
    nodePoint k (slotRot j (h, z)) =
      nodeTurn j (k • starPoint (h, z) + bandShift j k z.re z.im) := by
  rw [nodePoint, starPoint_slotRot, nodeTurn_add, nodeTurn_smul, Finset.sum_eq_single j]
  · simp [slotRot, slotX_slotDir_mul, slotY_slotDir_mul]
  · intro i _ hij
    have := slotX_le_of_ne hij (ζ := slotDir j * z) (by rw [slotY_slotDir_mul]; linarith)
    rw [slotX_slotDir_mul] at this
    rw [bandShift_eq_zero _ _ _ (show slotX i (slotRot j (h, z)).2 ≤ 251 / 100 by
      simp only [slotRot]; linarith)]
    ext l; simp [nodeTurn]
  · simp

/-- From `Re ζ = 63 / 25` on the surface lies in the coordinate plane of the slot. -/
theorem nodePoint_surface (k : ℝ) (j : Fin 3) {x y : ℝ} (hx : 63 / 25 ≤ x) (hy : |y| ≤ 12 / 5) :
    nodePoint k (slotRot j (0, ⟨x, y⟩)) =
      slotPoint j (k * (x / reach + y / (2 * breadth)) + alongShift j k x y)
        (k * (y / breadth)) 0 := by
  rw [nodePoint_slotRot k j (show -(1 / 2 : ℝ) ≤ x by linarith) hy]
  have hr := reach_pos.ne'
  have hb := breadth_pos.ne'
  ext i
  fin_cases j <;> fin_cases i <;>
    simp [nodeTurn, slotPoint, starPoint, starBack, bandShift, liftStep,
      step_eq_one (show (251 / 100 : ℝ) < 63 / 25 by norm_num) hx,
      show (0 : Fin 3) - 1 = 2 from rfl, show (0 : Fin 3) - 2 = 1 from rfl,
      show (1 : Fin 3) - 2 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl] <;>
    field_simp <;> ring

/-- From `Re ζ = 51 / 20` on the map is affine. -/
theorem nodePoint_eq_slotPoint (k : ℝ) (j : Fin 3) {h x y : ℝ} (hx : 51 / 20 ≤ x)
    (hy : |y| ≤ 12 / 5) :
    nodePoint k (slotRot j (h, ⟨x, y⟩)) =
      slotPoint j (bandAlong j x + 100 / 3 * k * h) (k * (y / breadth) + 100 / 3 * k * h)
        (100 / 3 * k * h) := by
  rw [nodePoint_slotRot k j (show -(1 / 2 : ℝ) ≤ x by linarith) hy]
  have hr := reach_pos.ne'
  have hb := breadth_pos.ne'
  ext i
  fin_cases j <;> fin_cases i <;>
    simp [nodeTurn, slotPoint, starPoint, starBack, bandShift, alongShift, liftStep, straightStep,
      growStep, step_eq_one (show (251 / 100 : ℝ) < 63 / 25 by norm_num) (by linarith : (63 / 25 : ℝ) ≤ x),
      step_eq_one (show (253 / 100 : ℝ) < 127 / 50 by norm_num) (by linarith : (127 / 50 : ℝ) ≤ x),
      step_eq_one (show (127 / 50 : ℝ) < 51 / 20 by norm_num) hx,
      show (0 : Fin 3) - 1 = 2 from rfl, show (0 : Fin 3) - 2 = 1 from rfl,
      show (1 : Fin 3) - 2 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl] <;>
    field_simp <;> ring

/-! ### Embedding -/

/-- The star: over each slot only the strip counts. -/
def starDomain : Set ℂ := {ζ | ∀ j, 5 / 2 < slotX j ζ → |slotY j ζ| ≤ 11 / 5}

/-- The coordinate along, seen from the projection, in units of `reach`. -/
def projAlong (j : Fin 3) (k x y : ℝ) : ℝ := x + reach / k * alongShift j k x y

/-- For small scale the projected coordinate along a slot has positive derivative. -/
theorem exists_hasDerivAt_projAlong (j : Fin 3) {k y : ℝ} (hk : 0 < k) (hk' : k ≤ 1 / 10)
    (hy : |y| ≤ 11 / 5) (x : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (fun s => projAlong j k s y) d x := by
  obtain ⟨y₁, y₂⟩ := abs_le.1 hy
  have hr := reach_pos
  have hr1 : 7 / 5 ≤ reach := by
    rw [reach, le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    have : √3 ≤ 174 / 100 := by rw [Real.sqrt_le_iff]; norm_num
    simp only [breadth]; linarith
  obtain ⟨a, ha, hA, -⟩ := exists_hasDerivAt_step (lo := 253 / 100) (hi := 127 / 50) (x := x)
    (by norm_num)
  obtain ⟨g, hg, hG, hgs⟩ := exists_hasDerivAt_step (lo := 127 / 50) (hi := 51 / 20) (x := x)
    (by norm_num)
  set σ : ℝ := ![1, 2, 2] j with hσdef
  have hσ : 1 ≤ σ ∧ σ ≤ 2 := by
    simp only [hσdef]; fin_cases j <;> norm_num
  have hband : HasDerivAt (fun s => bandAlong j s - k * (s / reach + 1)) (10 / σ - k / reach) x := by
    have h1 := ((((hasDerivAt_id x).sub_const (51 / 20 : ℝ)).const_mul 10).div_const σ).const_add
      (7 / 3 : ℝ)
    exact (h1.sub ((((hasDerivAt_id x).div_const reach).add_const 1).const_mul k)).congr_deriv
      (by simp [div_eq_mul_inv])
  have hd := (hasDerivAt_id x).add
    (((hA.mul_const (k * (1 - y / (2 * breadth)))).add (hG.mul hband)).const_mul (reach / k))
  refine ⟨_, ?_, hd.congr_of_eventuallyEq (Eventually.of_forall fun s => by
    simp [projAlong, alongShift, straightStep, growStep])⟩
  have h1 : 0 ≤ a * (k * (1 - y / (2 * breadth))) := by
    refine mul_nonneg ha (mul_nonneg hk.le ?_)
    rw [sub_nonneg, div_le_iff₀ (by simp [breadth])]
    simp only [breadth]; linarith
  have h2 : 0 ≤ g * (bandAlong j x - k * (x / reach + 1)) := by
    rcases eq_or_ne g 0 with h | h
    · simp [h]
    obtain ⟨x₁, x₂⟩ := hgs h
    refine mul_nonneg hg (sub_nonneg.2 ?_)
    have e₁ : x / reach ≤ 2 := by rw [div_le_iff₀ hr]; linarith
    have e₂ : (-1 / 10 : ℝ) ≤ 10 * (x - 51 / 20) / σ := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    rw [bandAlong]
    nlinarith [mul_le_mul hk' (show x / reach + 1 ≤ 3 by linarith)
      (add_nonneg (div_nonneg (by linarith) hr.le) zero_le_one) (by norm_num)]
  have hw : step (127 / 50) (51 / 20) x ≤ 1 := step_le_one
  have hw0 : 0 ≤ step (127 / 50) (51 / 20) x := step_nonneg
  have e : reach / k * (k / reach) = 1 := by field_simp
  have h3 : 0 ≤ reach / k * (10 / σ) :=
    mul_nonneg (div_nonneg hr.le hk.le) (div_nonneg (by norm_num) (by linarith))
  have h4 : 1 ≤ reach / k * (10 / σ) := by
    rw [div_mul_div_comm, le_div_iff₀ (by nlinarith)]
    nlinarith
  have h5 := mul_nonneg (div_nonneg hr.le hk.le) h1
  have h6 := mul_nonneg (div_nonneg hr.le hk.le) h2
  nlinarith [mul_nonneg hw0 (sub_nonneg.2 h4)]

/-- For small scale the projected coordinate along a slot is strictly increasing. -/
theorem strictMono_projAlong (j : Fin 3) {k y : ℝ} (hk : 0 < k) (hk' : k ≤ 1 / 10)
    (hy : |y| ≤ 11 / 5) : StrictMono fun x => projAlong j k x y :=
  Clasper.ModelBridge.strictMono_of_exists_hasDerivAt
    (exists_hasDerivAt_projAlong j hk hk' hy)

/-- Up to 253/100 the projected coordinate along a slot is the coordinate itself. -/
theorem projAlong_eq_self (j : Fin 3) (k y : ℝ) {x : ℝ} (h : x ≤ 253 / 100) :
    projAlong j k x y = x := by
  simp [projAlong, alongShift, straightStep, growStep,
    step_eq_zero (show (253 / 100 : ℝ) < 127 / 50 by norm_num) h,
    step_eq_zero (show (127 / 50 : ℝ) < 51 / 20 by norm_num) (by linarith : x ≤ 127 / 50)]

/-- The projection of a point along a slot. -/
theorem starOf_nodePoint_slotRot (k : ℝ) (hk : k ≠ 0) (j : Fin 3) {h : ℝ} {z : ℂ}
    (hx : -(1 / 2) ≤ z.re) (hy : |z.im| ≤ 11 / 5) :
    (starOf (k⁻¹ • nodePoint k (slotRot j (h, z)))).2 =
      slotDir j * ⟨projAlong j k z.re z.im, z.im⟩ := by
  rw [nodePoint_slotRot k j hx (hy.trans (by norm_num)), ← nodeTurn_smul, starOf_nodeTurn]
  have hr := reach_pos.ne'
  have hb := breadth_pos.ne'
  show slotDir j * _ = _
  congr 1
  refine Complex.ext ?_ ?_ <;>
    simp [starOf, Clasper.ModelBridge.along, Clasper.ModelBridge.across, starPoint, starBack,
      bandShift, projAlong] <;> field_simp <;> ring

/-- A point of the star and its projection. -/
theorem starOf_nodePoint_cases (k : ℝ) (hk : k ≠ 0) {p : ℝ × ℂ} (hp : p.2 ∈ starDomain) :
    ((∀ j, slotX j p.2 ≤ 253 / 100) ∧ (starOf (k⁻¹ • nodePoint k p)).2 = p.2) ∨
      ∃ j, 253 / 100 < slotX j p.2 ∧ |slotY j p.2| ≤ 11 / 5 ∧
        (starOf (k⁻¹ • nodePoint k p)).2 =
          slotDir j * ⟨projAlong j k (slotX j p.2) (slotY j p.2), slotY j p.2⟩ := by
  have key : ∀ j, 5 / 2 < slotX j p.2 → (starOf (k⁻¹ • nodePoint k p)).2 =
      slotDir j * ⟨projAlong j k (slotX j p.2) (slotY j p.2), slotY j p.2⟩ := fun j hj => by
    have e : p = slotRot j (p.1, ⟨slotX j p.2, slotY j p.2⟩) :=
      Prod.ext rfl (slotDir_mul_slot j p.2).symm
    conv_lhs => rw [e]
    exact starOf_nodePoint_slotRot k hk j (show -(1 / 2 : ℝ) ≤ slotX j p.2 by linarith) (hp j hj)
  by_cases h : ∃ j, 253 / 100 < slotX j p.2
  · obtain ⟨j, hj⟩ := h
    exact Or.inr ⟨j, hj, hp j (by linarith), key j (by linarith)⟩
  · refine Or.inl ⟨fun j => not_lt.1 fun hj => h ⟨j, hj⟩, ?_⟩
    by_cases h' : ∃ j, 5 / 2 < slotX j p.2
    · obtain ⟨j, hj⟩ := h'
      rw [key j hj, projAlong_eq_self j k _ (not_lt.1 fun hj => h ⟨j, hj⟩), slotDir_mul_slot]
    · rw [nodePoint_eq_smul k fun j => by
        linarith [not_lt.1 fun hj => h' ⟨j, hj⟩], smul_smul, inv_mul_cancel₀ hk, one_smul,
        starOf_starPoint]

/-- Two points with one projection are over one point of the plane. -/
theorem snd_eq_of_nodePoint_eq {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1 / 10) {p q : ℝ × ℂ}
    (hp : p.2 ∈ starDomain) (hq : q.2 ∈ starDomain) (h : nodePoint k p = nodePoint k q) :
    p.2 = q.2 := by
  have hlt : ∀ j x y, |y| ≤ 11 / 5 → 253 / 100 < x → 253 / 100 < projAlong j k x y :=
    fun j x y hy hx => by
      have := strictMono_projAlong j hk hk' hy hx
      simpa [projAlong_eq_self j k y le_rfl] using this
  have e := congrArg (fun v => (starOf (k⁻¹ • v)).2) h
  rcases starOf_nodePoint_cases k hk.ne' hp with ⟨hp', ep⟩ | ⟨i, hi, hyi, ep⟩ <;>
    rcases starOf_nodePoint_cases k hk.ne' hq with ⟨hq', eq⟩ | ⟨j, hj, hyj, eq⟩ <;>
    rw [ep, eq] at e
  · exact e
  · have := hp' j
    rw [e, slotX_slotDir_mul] at this
    exact absurd this (not_le.2 (hlt j _ _ hyj hj))
  · have := hq' i
    rw [← e, slotX_slotDir_mul] at this
    exact absurd this (not_le.2 (hlt i _ _ hyi hi))
  · have hX := hlt i _ _ hyi hi
    have hY := hlt j _ _ hyj hj
    have hij : i = j := by
      by_contra hne
      have h1 := slotX_le_of_ne (Ne.symm hne)
        (ζ := slotDir i * ⟨projAlong i k (slotX i p.2) (slotY i p.2), slotY i p.2⟩)
        (by rw [slotY_slotDir_mul]; linarith)
      rw [slotX_slotDir_mul] at h1
      rw [e, slotX_slotDir_mul] at h1
      simp at h1 hX hY
      linarith
    subst hij
    have e' := congrArg (fun w => (starRingEnd ℂ) (slotDir i) * w) e
    simp only [conj_slotDir_mul, Complex.mk.injEq] at e'
    obtain ⟨e₁, e₂⟩ := e'
    rw [← e₂] at e₁
    have hx := (strictMono_projAlong i hk hk' hyi).injective e₁
    rw [← slotDir_mul_slot i p.2, ← slotDir_mul_slot i q.2, hx, e₂]

/-- The map is injective over the star. -/
theorem injOn_nodePoint {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1 / 10) :
    InjOn (nodePoint k) {p : ℝ × ℂ | p.2 ∈ starDomain} := by
  intro p hp q hq h
  have e := snd_eq_of_nodePoint_eq hk hk' hp hq h
  refine Prod.ext ?_ e
  simp only [nodePoint, e, add_left_inj] at h
  have := congrArg (fun v => (starOf v).1) (smul_right_injective V hk.ne' h)
  simpa [starOf_starPoint] using this

/-- The coordinates of a slot, seen in space. -/
def slotFrameMap (j : Fin 3) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => !₂[(slotDir j).re * q 0 + (slotDir j).im * q 1,
        (slotDir j).re * q 1 - (slotDir j).im * q 0, q 2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }

/-- Rotating the plane chart of a frame gives the plane chart itself. -/
theorem slotRot_planeChart_slotFrameMap (j : Fin 3) (q : V) :
    slotRot j (Clasper.ModelBridge.planeChart (slotFrameMap j q)) =
      Clasper.ModelBridge.planeChart q := by
  have h : (slotDir j).re * (slotDir j).re + (slotDir j).im * (slotDir j).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
      show ‖slotDir j‖ = 1 from Complex.norm_exp_ofReal_mul_I _]
    norm_num
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [slotRot, slotFrameMap]
  · linear_combination q 0 * h
  · linear_combination q 1 * h

/-- The map preserves the orientation over the star. -/
theorem det_fderiv_nodePoint_pos {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1 / 10) {q : V}
    (hq : (Clasper.ModelBridge.planeChart q).2 ∈ starDomain) :
    0 < (fderiv ℝ (nodePoint k ∘ Clasper.ModelBridge.planeChart) q).toLinearMap.det := by
  have hr := reach_pos
  have hb := breadth_pos
  let A : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    ({ toFun := fun u => k • starBack u
       map_add' := fun v w => by
        ext i; fin_cases i <;> simp [starBack] <;> ring
       map_smul' := fun c v => by
        ext i; fin_cases i <;> simp [starBack] <;> ring } : V →ₗ[ℝ] V)
  have hS : ∀ r : V, HasFDerivAt (fun x => k • starBack x) A r := fun r => A.hasFDerivAt
  by_cases h : ∃ j, 5 / 2 < slotX j (Clasper.ModelBridge.planeChart q).2
  · obtain ⟨j, hj⟩ := h
    -- one slot counts: the map is a change along it between two rotations
    let x₀ := slotX j (Clasper.ModelBridge.planeChart q).2
    let y₀ := slotY j (Clasper.ModelBridge.planeChart q).2
    have hy : |y₀| ≤ 11 / 5 := hq j hj
    let F : V → V := fun r => k • starBack r + bandShift j k (r 0) (r 1)
    have hR : slotFrameMap j q 0 = x₀ ∧ slotFrameMap j q 1 = y₀ := by
      constructor <;> simp [slotFrameMap, x₀, y₀, slotX, slotY, Complex.mul_re, Complex.mul_im] <;>
        ring
    have hev : (nodePoint k ∘ Clasper.ModelBridge.planeChart) =ᶠ[𝓝 q]
        nodeTurn j ∘ F ∘ slotFrameMap j := by
      have hc : ∀ i, Continuous fun r : V => slotX i (Clasper.ModelBridge.planeChart r).2 :=
        fun i => (contDiff_slotX i).continuous.comp
          (continuous_snd.comp Clasper.ModelBridge.planeChart.continuous)
      have hU : ∀ᶠ r in 𝓝 q, ∀ i, i ≠ j → slotX i (Clasper.ModelBridge.planeChart r).2 <
          251 / 100 := by
        refine eventually_all.2 fun i => ?_
        by_cases hij : i = j
        · exact Eventually.of_forall fun r h => absurd hij h
        · filter_upwards [(hc i).continuousAt.eventually (gt_mem_nhds
            (show slotX i (Clasper.ModelBridge.planeChart q).2 < 251 / 100 by
              linarith [slotX_le_of_ne hij (hy.trans (show (11 / 5 : ℝ) ≤ 12 / 5 by norm_num))]))] with r hr _ using hr
      filter_upwards [hU] with r hr
      have e := slotRot_planeChart_slotFrameMap j r
      simp only [comp_apply, nodePoint, F]
      rw [Finset.sum_eq_single j (fun i _ hij => by
          rw [bandShift_eq_zero _ _ _ (hr i hij).le]; ext l; simp [nodeTurn]) (by simp),
        nodeTurn_add, nodeTurn_smul]
      congr 1
      · rw [← e, starPoint_slotRot]
        simp [starPoint]
        congr 2
      · rw [← e]
        simp [slotRot, slotX_slotDir_mul, slotY_slotDir_mul]
    have hsmooth : ContDiff ℝ ∞ F :=
      (contDiff_starBack.const_smul k).add
        (contDiff_bandShift j k (contDiff_coord 0) (contDiff_coord 1))
    have hF : HasFDerivAt F (fderiv ℝ F (slotFrameMap j q)) (slotFrameMap j q) :=
      (hsmooth.differentiable (by simp) _).hasFDerivAt
    set r₀ := slotFrameMap j q
    set L := fderiv ℝ F r₀ with hLdef
    obtain ⟨d, hd, hproj⟩ := exists_hasDerivAt_projAlong j hk hk' hy x₀
    -- the three differences that decide the sign
    have hline : ∀ u : V, HasDerivAt (fun s : ℝ => F (r₀ + s • u)) (L u) 0 := fun u =>
      HasFDerivAt.comp_hasDerivAt_of_eq 0 hF
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add r₀) (by simp)
    have hcoord : ∀ (u : V) (i : Fin 3), HasDerivAt (fun s : ℝ => F (r₀ + s • u) i) (L u i) 0 :=
      fun u i => ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt.comp_hasDerivAt 0
        (hline u))
    have hax : ∀ u : V, L u 1 - L u 2 = k / breadth * u 1 := fun u => by
      refine (((hcoord u 1).sub (hcoord u 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)).unique
        ((((hasDerivAt_id (0 : ℝ)).mul_const (u 1)).const_add (r₀ 1)).const_mul (k / breadth) |>.congr_deriv
          (by simp))
      simp [F, starBack, bandShift]
      field_simp
      ring
    have hh : ∀ i, L (EuclideanSpace.single 2 1) i = 100 * k / 3 := fun i => by
      refine ((hcoord _ i).congr_of_eventuallyEq (Eventually.of_forall fun s => rfl)).unique
        ((((hasDerivAt_id (0 : ℝ)).const_mul (100 * k / 3)).const_add (F r₀ i)).congr_of_eventuallyEq
          (Eventually.of_forall fun s => ?_) |>.congr_deriv (by simp))
      fin_cases i <;> simp [F, starBack, bandShift] <;> ring
    have hx : L (EuclideanSpace.single 0 1) 0 -
        (L (EuclideanSpace.single 0 1) 1 + L (EuclideanSpace.single 0 1) 2) / 2 = k / reach * d := by
      have hp : HasDerivAt (fun s : ℝ => k / reach * projAlong j k (x₀ + s) y₀) (k / reach * d) 0 := by
        have := (HasDerivAt.comp_const_add x₀ 0 (by simpa using hproj)).const_mul (k / reach)
        simpa using this
      refine ((hcoord _ 0).sub (((hcoord _ 1).add (hcoord _ 2)).div_const 2)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).unique hp
      simp [F, starBack, bandShift, projAlong, r₀, hR]
      field_simp
      ring
    have hdetF : 0 < L.toLinearMap.det := by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three]
      simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe, hh]
      have h0 := hax (EuclideanSpace.single 0 1)
      have h1 := hax (EuclideanSpace.single 1 1)
      simp at h0 h1
      have hpos : 0 < 100 * k / 3 * (k / reach * d) * (k / breadth) := by positivity
      refine hpos.trans_eq ?_
      rw [← hx, ← h1]
      linear_combination ((100 * k / 3) * (L (EuclideanSpace.single 1 1) 0 -
        (L (EuclideanSpace.single 1 1) 1 + L (EuclideanSpace.single 1 1) 2) / 2)) * h0
    rw [hev.fderiv_eq]
    let P : V →L[ℝ] V := LinearMap.toContinuousLinearMap
      { toFun := nodeTurn j, map_add' := nodeTurn_add j, map_smul' := nodeTurn_smul j }
    rw [show (nodeTurn j ∘ F ∘ slotFrameMap j : V → V) = P ∘ F ∘ slotFrameMap j from rfl,
      (P.hasFDerivAt.comp q (hF.comp q (slotFrameMap j).hasFDerivAt)).fderiv,
      ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, LinearMap.det_comp]
    have hP : P.toLinearMap.det = 1 := by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three]
      fin_cases j <;> simp [P, LinearMap.toMatrix_apply, nodeTurn,
        show (0 : Fin 3) - 1 = 2 from rfl, show (0 : Fin 3) - 2 = 1 from rfl,
        show (1 : Fin 3) - 2 = 2 from rfl]
    have hQ : (slotFrameMap j).toLinearMap.det = 1 := by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three]
      simp [slotFrameMap, LinearMap.toMatrix_apply]
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
        show ‖slotDir j‖ = 1 from Complex.norm_exp_ofReal_mul_I _]
      norm_num
    rw [hP, hQ, one_mul, mul_one]
    exact hdetF
  · -- in the middle the map is linear
    have hev : (nodePoint k ∘ Clasper.ModelBridge.planeChart) =ᶠ[𝓝 q]
        fun r => k • starBack r := by
      have hU : ∀ᶠ r in 𝓝 q, ∀ i, slotX i (Clasper.ModelBridge.planeChart r).2 < 251 / 100 :=
        eventually_all.2 fun i => ((contDiff_slotX i).continuous.comp
          (continuous_snd.comp Clasper.ModelBridge.planeChart.continuous)).continuousAt.eventually
            (gt_mem_nhds (lt_of_le_of_lt (not_lt.1 fun hi => h ⟨i, hi⟩) (by norm_num)))
      filter_upwards [hU] with r hr
      rw [comp_apply, nodePoint_eq_smul k fun i => (hr i).le]
      simp [starPoint]
      congr 2
      ext i; fin_cases i <;> simp
    rw [hev.fderiv_eq, (hS q).fderiv,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [A, LinearMap.toMatrix_apply, starBack]
    have h : 0 < k ^ 3 * reach⁻¹ * breadth⁻¹ := by positivity
    ring_nf
    linarith

end Manifold3.GraphLink
