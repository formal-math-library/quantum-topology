/-
The map from the star chart of a node back to its box model.
-/
import Canon.Bridge.Proofs.Clasper.Model.BackEdge
import Canon.Bridge.Proofs.Clasper.Model.NodeEmbedding
import Canon.Lemmas.Clasper.ClaspSupport

/-!
# From the star chart back to the boxes of a node

In the linear coordinates of the middle of a node a coordinate is settled into `(-2, 2)`; along an
arm it runs instead by the position in the slot.  First the heights over the outer parts of the
arms are moved down by what the compression of the arms adds.

## Main results

* `Clasper.ModelBridge.nodeBack_mem`, `injOn_nodeBack`, `posDerivAt_nodeBack`
* `Clasper.ModelBridge.contDiff_nodeBack`
* `Clasper.ModelBridge.nodeBack_slotRot`, `nodeBack_arm`: the symmetry and the values on an arm.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V contDiff_coord)
open Canon.Clasper (nodeTurn Constituent slab)

/-! ### Linear coordinates -/

/-- The coordinates of the middle of a node over a point `(u, v, h)` of the star chart. -/
def starBack (q : V) : V :=
  !₂[(100 * q 2 + 2 * (q 0 / reach)) / 3,
    (100 * q 2 - q 0 / reach) / 3 + q 1 / (2 * breadth),
    (100 * q 2 - q 0 / reach) / 3 - q 1 / (2 * breadth)]

theorem starBack_starOf (p : V) : starBack (planeChart.symm (starOf p)) = p := by
  have hr := reach_pos.ne'
  have hb : breadth ≠ 0 := by norm_num [breadth]
  ext i
  fin_cases i <;> simp [starBack, starOf, planeChart, along, across] <;> field_simp <;> ring

theorem starOf_starBack (q : V) : starOf (starBack q) = planeChart q := by
  have hr := reach_pos.ne'
  have hb : breadth ≠ 0 := by norm_num [breadth]
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
    simp [starBack, starOf, along, across] <;> field_simp <;> ring

/-- The position in the slot `i` of a point of the linear coordinates, in units of `reach`. -/
def axial (i : Fin 3) (p : V) : ℝ := (3 * p i - (p 0 + p 1 + p 2)) / 2

theorem sum_axial (p : V) : axial 0 p + axial 1 p + axial 2 p = 0 := by
  simp only [axial]; ring

theorem axial_nodeTurn (i k : Fin 3) (p : V) : axial i (nodeTurn k p) = axial (i - k) p := by
  fin_cases k <;> simp [axial, nodeTurn, show (1 : Fin 3) - 2 = 2 from rfl,
    show (2 : Fin 3) - 1 = 1 from rfl, show (0 : Fin 3) - 1 = 2 from rfl,
    show (0 : Fin 3) - 2 = 1 from rfl] <;> ring

theorem axial_zero_starBack (q : V) : axial 0 (starBack q) = q 0 / reach := by
  simp [axial, starBack]; ring

theorem axial_starBack (i : Fin 3) (u v h h' : ℝ) :
    axial i (starBack !₂[u, v, h]) = axial i (starBack !₂[u, v, h']) := by
  fin_cases i <;> simp [axial, starBack] <;> ring

theorem contDiff_axial (i : Fin 3) : ContDiff ℝ ∞ (axial i) :=
  ((contDiff_const.mul (contDiff_coord i)).sub
    (((contDiff_coord 0).add (contDiff_coord 1)).add (contDiff_coord 2))).div_const 2

theorem contDiff_starBack : ContDiff ℝ ∞ starBack := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (((contDiff_const.mul (contDiff_coord 2)).add
      (contDiff_const.mul ((contDiff_coord 0).div_const _))).div_const 3)
  · exact ((((contDiff_const.mul (contDiff_coord 2)).sub
      ((contDiff_coord 0).div_const _)).div_const 3).add ((contDiff_coord 1).div_const _))
  · exact ((((contDiff_const.mul (contDiff_coord 2)).sub
      ((contDiff_coord 0).div_const _)).div_const 3).sub ((contDiff_coord 1).div_const _))

theorem injective_starBack : Injective starBack := fun p q h =>
  planeChart.injective (by rw [← starOf_starBack, h, starOf_starBack])

theorem posDerivAt_starBack (q : V) : PosDerivAt starBack q := by
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := starBack
      map_add' := fun a b => by ext i; fin_cases i <;> simp [starBack] <;> ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [starBack] <;> ring }
  refine ⟨L, L.hasFDerivAt, ?_⟩
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [L, starBack, LinearMap.toMatrix_apply]
  ring_nf
  have := reach_pos
  norm_num [breadth]
  nlinarith [inv_pos.2 this]

/-! ### The shift of the outer arms -/

/-- The amount by which the compression raises the outer arms, in hundredths. -/
def armExcess (p : V) : ℝ :=
  (nodeX (axial 0 p) - axial 0 p) + (nodeX (axial 1 p) - axial 1 p) +
      (nodeX (axial 2 p) - axial 2 p)

/-- The heights over the outer arms moved down. -/
def armLower (q : V) : V := !₂[q 0, q 1, q 2 - armExcess (starBack q) / 100]

theorem armExcess_starBack (u v h h' : ℝ) :
    armExcess (starBack !₂[u, v, h]) = armExcess (starBack !₂[u, v, h']) := by
  simp only [armExcess, axial_starBack _ u v h h']

theorem contDiff_armExcess : ContDiff ℝ ∞ armExcess :=
  (((nodeX_props.1.comp (contDiff_axial 0)).sub (contDiff_axial 0)).add
    ((nodeX_props.1.comp (contDiff_axial 1)).sub (contDiff_axial 1))).add
      ((nodeX_props.1.comp (contDiff_axial 2)).sub (contDiff_axial 2))

theorem contDiff_armLower : ContDiff ℝ ∞ armLower := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_coord 0
  · exact contDiff_coord 1
  · exact (contDiff_coord 2).sub ((contDiff_armExcess.comp contDiff_starBack).div_const 100)

theorem eta_coords (q : V) : q = !₂[q 0, q 1, q 2] := by ext i; fin_cases i <;> rfl

theorem injective_armLower : Injective armLower := by
  intro p q h
  have h0 := congrArg (fun r : V => r 0) h
  have h1 := congrArg (fun r : V => r 1) h
  have h2 := congrArg (fun r : V => r 2) h
  simp [armLower] at h0 h1 h2
  have e : armExcess (starBack p) = armExcess (starBack q) := by
    rw [eta_coords p, eta_coords q, h0, h1]
    exact armExcess_starBack _ _ _ _
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · rw [e] at h2; exact sub_left_inj.1 h2

theorem posDerivAt_armLower (q : V) : PosDerivAt armLower q := by
  refine .of_triangular (contDiff_armLower.differentiable (by simp) q) (Equiv.refl _)
    (fun i j hij => Eventually.of_forall fun t => ?_) fun i => ?_
  · fin_cases i <;> fin_cases j <;> simp [armLower] at hij ⊢
  · fin_cases i
    · exact ⟨1, one_pos, by simpa [armLower] using (hasDerivAt_id (0 : ℝ)).const_add (q 0)⟩
    · exact ⟨1, one_pos, by simpa [armLower] using (hasDerivAt_id (0 : ℝ)).const_add (q 1)⟩
    · refine ⟨1, one_pos, ?_⟩
      have e : ∀ t : ℝ, armExcess (starBack (q + t • unit 2)) = armExcess (starBack q) := fun
          t => by
        rw [eta_coords (q + t • unit 2)]
        simpa [← eta_coords q] using armExcess_starBack (q 0) (q 1) (q 2 + t) (q 2)
      simpa [armLower, e] using
        (((hasDerivAt_id (0 : ℝ)).const_add (q 2)).sub_const (armExcess (starBack q) / 100))

/-! ### Settling -/

/-- How far a position in a slot is along the arm. -/
def slotStep (u : ℝ) : ℝ := step (79 / 50) (17 / 10) u

theorem slotStep_eq_zero {u : ℝ} (h : u ≤ 79 / 50) : slotStep u = 0 := step_eq_zero (by norm_num) h

theorem slotStep_eq_one {u : ℝ} (h : 17 / 10 ≤ u) : slotStep u = 1 := step_eq_one (by norm_num) h

/-- A coordinate settled, or run along its arm, where the position in its slot is `u`. -/
def axisRun (u s : ℝ) : ℝ := (1 - slotStep u) * settle s + slotStep u * armRun u

theorem axisRun_bounds {u s : ℝ} :
    (u ≤ 79 / 50 → axisRun u s = settle s) ∧ (slotStep u ≠ 0 → settle s < axisRun u s) ∧
      -2 < axisRun u s ∧ (u < 103 / 50 → axisRun u s < 6) := by
  have h0 : 0 ≤ slotStep u := step_nonneg
  have h1 : slotStep u ≤ 1 := step_le_one
  have hs := abs_lt.1 (abs_settle_lt s)
  have hz : u ≤ 79 / 50 → axisRun u s = settle s := fun h => by
    simp [axisRun, slotStep_eq_zero h]
  refine ⟨hz, fun hne => ?_, ?_, fun h => ?_⟩
  · have hu : 79 / 50 < u := not_le.1 fun h => hne (slotStep_eq_zero h)
    have := mul_lt_mul_of_pos_left (hs.2.trans (two_lt_armRun hu.le)) (h0.lt_of_ne' hne)
    rw [axisRun]
    linarith
  · rcases le_or_gt u (79 / 50) with hu | hu
    · rw [hz hu]; exact hs.1
    · rw [axisRun]
      nlinarith [two_lt_armRun hu.le]
  · rcases le_or_gt u (79 / 50) with hu | hu
    · rw [hz hu]; linarith
    · rw [axisRun]
      nlinarith [armRun_lt_six h, two_lt_armRun hu.le]

theorem exists_hasDerivAt_axisRun (c s : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (fun s => axisRun (reach * (s - c)) (nodeX (s - c) + c)) d s := by
  set u := reach * (s - c)
  have hu : HasDerivAt (fun s => reach * (s - c)) reach s := by
    simpa using ((hasDerivAt_id s).sub_const c).const_mul reach
  obtain ⟨e, he, hed⟩ := nodeX_props.2.2.2 (s - c)
  obtain ⟨a, ha, had⟩ := exists_hasDerivAt_settle (nodeX (s - c) + c)
  replace had := HasDerivAt.comp s had
    ((HasDerivAt.comp s hed ((hasDerivAt_id s).sub_const c)).add_const c)
  obtain ⟨b, hb, hbd⟩ := exists_hasDerivAt_armRun u
  obtain ⟨m, hm, hmd, hsupp⟩ := exists_hasDerivAt_step (x := u)
      (by norm_num : (79 / 50 : ℝ) < 17 / 10)
  have ht := HasDerivAt.comp s hmd hu
  refine ⟨(1 - slotStep u) * (a * e) + slotStep u * (b * reach) +
      m * reach * (armRun u - settle (nodeX (s - c) + c)), ?_,
    (((ht.const_sub 1).mul had).add (ht.mul (HasDerivAt.comp s hbd hu))).congr_deriv
      (by simp only [comp_apply, id, slotStep, u, armRun, nodeX]; ring)⟩
  have h0 : 0 ≤ slotStep u := step_nonneg
  have h1 : slotStep u ≤ 1 := step_le_one
  have h2 : 0 ≤ m * reach * (armRun u - settle (nodeX (s - c) + c)) := by
    rcases eq_or_ne m 0 with h | h
    · simp [h]
    · exact mul_nonneg (mul_nonneg hm reach_pos.le)
        (by linarith [two_lt_armRun (hsupp h).1.le,
            (abs_lt.1 (abs_settle_lt (nodeX (s - c) + c))).2])
  nlinarith [mul_le_mul_of_nonneg_left (min_le_left (a * e) (b * reach)) (sub_nonneg.2 h1),
    mul_le_mul_of_nonneg_left (min_le_right (a * e) (b * reach)) h0,
    lt_min (mul_pos ha he) (mul_pos hb reach_pos)]

/-- The coordinates of the boxes of a node over the linear coordinates: the compression along the
slot is undone, and the outer arm runs by the position in the slot. -/
def nodeSettle (p : V) : V :=
  WithLp.toLp 2 fun i => axisRun (reach * axial i p) (p i + (nodeX (axial i p) - axial i p))

theorem nodeSettle_apply (p : V) (i : Fin 3) :
    nodeSettle p i = axisRun (reach * axial i p) (p i + (nodeX (axial i p) - axial i p)) :=
  rfl

/-- At most one position in a slot reaches the compressed part of an arm. -/
def IsSlender (p : V) : Prop :=
  ∀ i j, i ≠ j → reach * axial i p < 153 / 100 ∨ reach * axial j p < 153 / 100

/-- Short of the compressed part of an arm a coordinate is settled. -/
theorem nodeSettle_eq_settle {p : V} {i : Fin 3} (h : reach * axial i p ≤ 153 / 100) :
    nodeSettle p i = settle (p i) := by
  rw [nodeSettle_apply, axisRun_bounds.1 (h.trans (by norm_num)),
    nodeX_eq_self (by nlinarith [reach_bounds.1]), sub_self, add_zero]

/-- A coordinate is read at least as large as it is. -/
theorem settle_le_nodeSettle (p : V) (i : Fin 3) : settle (p i) ≤ nodeSettle p i := by
  have hs := abs_lt.1 (abs_settle_lt (p i))
  have h0 : 0 ≤ slotStep (reach * axial i p) := step_nonneg
  have h1 : slotStep (reach * axial i p) ≤ 1 := step_le_one
  rw [nodeSettle_apply, axisRun]
  rcases le_or_gt (17 / 10) (reach * axial i p) with h | h
  · rw [slotStep_eq_one h, sub_self, zero_mul, zero_add, one_mul]
    linarith [two_lt_armRun (show 79 / 50 ≤ reach * axial i p by linarith)]
  · have hx := strictMono_settle.monotone (show p i ≤ p i + (nodeX (axial i p) - axial i p) by
      linarith [le_nodeX (x := axial i p) (by nlinarith [reach_bounds.1])])
    rcases le_or_gt (reach * axial i p) (79 / 50) with hu | hu
    · rw [slotStep_eq_zero hu]; linarith
    · nlinarith [two_lt_armRun hu.le]

theorem contDiff_nodeSettle : ContDiff ℝ ∞ nodeSettle := by
  refine contDiff_euclidean.2 fun i => ?_
  have hu : ContDiff ℝ ∞ fun p : V => reach * axial i p := contDiff_const.mul (contDiff_axial i)
  have ht : ContDiff ℝ ∞ fun p : V => slotStep (reach * axial i p) :=
    (contDiff_step : ContDiff ℝ ∞ slotStep).comp hu
  exact ((contDiff_const.sub ht).mul (contDiff_settle.comp ((contDiff_coord i).add
    ((nodeX_props.1.comp (contDiff_axial i)).sub (contDiff_axial i))))).add
      (ht.mul (contDiff_armRun.comp hu))

theorem IsSlender.exists_others {p : V} (hp : IsSlender p) :
    ∃ i, ∀ j, j ≠ i → reach * axial j p < 153 / 100 := by
  by_cases h : ∃ i, 153 / 100 ≤ reach * axial i p
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, fun j hj => (hp j i hj).resolve_right (not_lt.2 hi)⟩
  · exact ⟨0, fun j _ => not_le.1 fun hj => h ⟨j, hj⟩⟩

theorem add_ne_self : ∀ i : Fin 3, i + 1 ≠ i ∧ i + 2 ≠ i := by decide

theorem axial_eq_sub (i : Fin 3) (p : V) :
    axial i p = p i - (p (i + 1) + p (i + 2)) / 2 := by
  fin_cases i <;> simp [axial] <;> ring

theorem injOn_nodeSettle : InjOn nodeSettle {p | IsSlender p} := by
  intro p hp q hq h
  have hc : ∀ i, nodeSettle p i = nodeSettle q i := fun i => congrArg (fun r : V => r i) h
  -- the same coordinate runs along an arm for both
  have key : ∀ i j, i ≠ j → 153 / 100 < reach * axial i p →
      reach * axial j q ≤ 153 / 100 := by
    intro i j hij u1
    by_contra u2
    rw [not_le] at u2
    have o1 : ∀ l, l ≠ i → reach * axial l p ≤ 153 / 100 :=
      fun l hl => ((hp l i hl).resolve_right u1.not_gt).le
    have o2 : ∀ l, l ≠ j → reach * axial l q ≤ 153 / 100 :=
      fun l hl => ((hq l j hl).resolve_right u2.not_gt).le
    have bi : p i ≤ q i := strictMono_settle.le_iff_le.1
      ((settle_le_nodeSettle p i).trans_eq ((hc i).trans (nodeSettle_eq_settle (o2 i hij))))
    have bj : q j ≤ p j := strictMono_settle.le_iff_le.1 ((settle_le_nodeSettle q j).trans_eq
      ((hc j).symm.trans (nodeSettle_eq_settle (o1 j hij.symm))))
    have heq : ∀ l, l ≠ i → l ≠ j → p l = q l := fun l hi hj => strictMono_settle.injective (by
      rw [← nodeSettle_eq_settle (o1 l hi), hc l, nodeSettle_eq_settle (o2 l hj)])
    have hle : axial j q ≤ axial j p := by
      rw [axial_eq_sub, axial_eq_sub]
      obtain h | h : i = j + 1 ∨ i = j + 2 := by omega
      · have := heq (j + 2) (by omega) (by omega)
        rw [h] at bi
        linarith
      · have := heq (j + 1) (by omega) (by omega)
        rw [h] at bi
        linarith
    nlinarith [mul_le_mul_of_nonneg_left hle reach_pos.le, o1 j hij.symm]
  -- the coordinate that runs, if any
  obtain ⟨i, hi⟩ : ∃ i, ∀ j, j ≠ i →
      reach * axial j p ≤ 153 / 100 ∧ reach * axial j q ≤ 153 / 100 := by
    by_cases h1 : ∃ i, 153 / 100 < reach * axial i p
    · obtain ⟨i, hi⟩ := h1
      exact ⟨i, fun j hj => ⟨((hp j i hj).resolve_right hi.not_gt).le, key i j hj.symm hi⟩⟩
    · simp only [not_exists, not_lt] at h1
      obtain ⟨i, hi⟩ := IsSlender.exists_others hq
      exact ⟨i, fun j hj => ⟨h1 j, (hi j hj).le⟩⟩
  have hothers : ∀ j, j ≠ i → p j = q j := fun j hj => strictMono_settle.injective (by
    rw [← nodeSettle_eq_settle (hi j hj).1, hc j, nodeSettle_eq_settle (hi j hj).2])
  have ha : ∀ r : V, (∀ j, j ≠ i → r j = p j) → nodeSettle r i =
      axisRun (reach * (r i - (p (i + 1) + p (i + 2)) / 2))
        (nodeX (r i - (p (i + 1) + p (i + 2)) / 2) + (p (i + 1) + p (i + 2)) / 2) := fun r hr => by
    rw [nodeSettle_apply, axial_eq_sub, hr _ (add_ne_self i).1, hr _ (add_ne_self i).2]
    congr 1
    ring
  have e := hc i
  rw [ha p fun _ _ => rfl, ha q fun j hj => (hothers j hj).symm] at e
  have := (strictMono_of_exists_hasDerivAt
    (exists_hasDerivAt_axisRun ((p (i + 1) + p (i + 2)) / 2))).injective e
  ext j
  by_cases hj : j = i
  · rw [hj]; exact this
  · exact hothers j hj

theorem posDerivAt_nodeSettle {p : V} (hp : IsSlender p) : PosDerivAt nodeSettle p := by
  obtain ⟨i, hi⟩ := hp.exists_others
  refine .of_triangular (contDiff_nodeSettle.differentiable (by simp) p) (Equiv.swap i 2)
    (fun a b hab => ?_) fun j => ?_
  · have hai : Equiv.swap i 2 a ≠ i := by
      intro e
      have : a = 2 := (Equiv.swap i 2).injective (e.trans (Equiv.swap_apply_right i 2).symm)
      omega
    have hne : Equiv.swap i 2 a ≠ Equiv.swap i 2 b := fun e => hab.ne ((Equiv.swap i 2).injective e)
    have hc : Continuous fun t : ℝ =>
        reach * axial (Equiv.swap i 2 a) (p + t • unit (Equiv.swap i 2 b)) :=
      continuous_const.mul ((contDiff_axial _).continuous.comp (by fun_prop))
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const
      (show reach * axial (Equiv.swap i 2 a) (p + (0 : ℝ) • unit (Equiv.swap i 2 b)) < 153 / 100 by
        simpa using hi _ hai)] with t ht
    rw [nodeSettle_eq_settle ht.le, nodeSettle_eq_settle (hi _ hai).le]
    simp [hne]
  · by_cases hj : j = i
    · subst hj
      obtain ⟨d, hd, h⟩ := exists_hasDerivAt_axisRun ((p (j + 1) + p (j + 2)) / 2) (p j)
      refine ⟨d, hd, ((HasDerivAt.comp_const_add (p j) 0
        (f := fun s => axisRun (reach * (s - (p (j + 1) + p (j + 2)) / 2))
          (nodeX (s - (p (j + 1) + p (j + 2)) / 2) + (p (j + 1) + p (j + 2)) / 2))
        (by rwa [add_zero])).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))⟩
      show nodeSettle (p + t • unit j) j = _
      rw [nodeSettle_apply, axial_eq_sub]
      simp [(add_ne_self j).1, (add_ne_self j).2]
      ring_nf
    · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_settle (p j)
      have hc : Continuous fun t : ℝ => reach * axial j (p + t • unit j) :=
        continuous_const.mul ((contDiff_axial _).continuous.comp (by fun_prop))
      refine ⟨d, hd, ((HasDerivAt.comp_const_add (p j) 0 (f := settle)
        (by rwa [add_zero])).congr_of_eventuallyEq ?_)⟩
      filter_upwards [hc.continuousAt.eventually_lt continuousAt_const
        (show reach * axial j (p + (0 : ℝ) • unit j) < 153 / 100 by simpa using hi j hj)] with t ht
      show nodeSettle (p + t • unit j) j = _
      rw [nodeSettle_eq_settle ht.le]
      simp

/-! ### The map -/

/-- The map back to the boxes of a node. -/
def nodeBack (z : ℝ × ℂ) : V := nodeSettle (starBack (armLower (planeChart.symm z)))

/-- The part of the chart of a node which goes to its boxes. -/
def nodeBody : Set (ℝ × ℂ) :=
  {z | z ∈ nodeDomain ∧ ∀ k : Fin 3, (slotRotInv k z).2.re < 103 / 50}

theorem axial_starBack_armLower (i : Fin 3) (q : V) :
    axial i (starBack (armLower q)) = axial i (starBack q) := by
  rw [eta_coords q]
  simp only [armLower]
  exact axial_starBack i _ _ _ _

theorem reach_axial_eq (k : Fin 3) (z : ℝ × ℂ) :
    reach * axial k (starBack (planeChart.symm z)) = (slotRotInv k z).2.re := by
  set p := starBack (planeChart.symm z) with hp
  have hz : z = slotRot k (starOf (nodeTurn (-k) p)) := by
    rw [← starOf_nodeTurn, nodeTurn_turn_neg, hp, starOf_starBack,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [hz, slotRotInv_slotRot]
  simp only [starOf]
  rw [show along (nodeTurn (-k) p) = axial 0 (nodeTurn (-k) p) by simp [along, axial]; ring,
    axial_nodeTurn]
  simp

theorem starBack_slotRot (k : Fin 3) (w : ℝ × ℂ) :
    starBack (planeChart.symm (slotRot k w)) = nodeTurn k (starBack (planeChart.symm w)) := by
  refine injective_iff_hasLeftInverse.2 ⟨_, starBack_starOf⟩ ?_
  rw [starOf_nodeTurn, starOf_starBack, starOf_starBack,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

theorem isSlender_of_mem {z : ℝ × ℂ} (hz : z ∈ nodeDomain) :
    IsSlender (starBack (armLower (planeChart.symm z))) := by
  intro i j hij
  simp only [axial_starBack_armLower]
  by_contra h
  simp only [not_or, not_lt] at h
  obtain ⟨hi, hj⟩ := h
  set p := starBack (planeChart.symm z) with hp
  have hs := sum_axial p
  have hsum : ∀ l, l ≠ i → l ≠ j → reach * axial l p ≤ -(306 / 100) := fun l h1 h2 => by
    have : axial i p + axial j p + axial l p = 0 := by
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all <;> linarith
    nlinarith [congrArg (reach * ·) this]
  obtain ⟨l, hl1, hl2⟩ : ∃ l, l ≠ i ∧ l ≠ j := by
    fin_cases i <;> fin_cases j <;> first | (exfalso; exact hij rfl) | decide
  have hl := hsum l hl1 hl2
  rw [hp, reach_axial_eq] at hl
  rcases hz with ⟨-, h3⟩ | hz
  · have := Complex.abs_re_le_norm (slotRotInv l z).2
    have hn : ‖(slotRotInv l z).2‖ = ‖z.2‖ := by
      simp [slotRotInv, slotDir, Complex.norm_exp]
    rw [hn] at this
    linarith [(abs_le.1 this).1]
  · obtain ⟨k, w, ⟨hw1, hw2, hw3, hw4⟩, rfl⟩ := mem_iUnion.1 hz
    have hP := starBack_slotRot k w
    set P := starBack (planeChart.symm w) with hPdef
    have h0 : reach * axial 0 P = w.2.re := by
      rw [reach_axial_eq]; simp [slotRotInv, slotDir]
    have hy : P 1 - P 2 = w.2.im / breadth := by
      simp [P, starBack, planeChart]; ring
    have hbound : ∀ l, l ≠ 0 → reach * axial l P ≤ -w.2.re / 2 + 191 / 100 := fun l hl => by
      have hv := abs_lt.1 hw4
      have hb : reach * (3 / (4 * breadth)) * (11 / 5) ≤ 191 / 100 := by
        have := reach_bounds.2
        norm_num [breadth]
        linarith
      have e : reach * axial l P = -(reach * axial 0 P) / 2 +
          (if l = 1 then 1 else -1) * (reach * (3 / (4 * breadth)) * w.2.im) := by
        have hy' : w.2.im = breadth * (P 1 - P 2) := by
          rw [hy, mul_div_cancel₀ _ (by norm_num [breadth])]
        obtain rfl | rfl : l = 1 ∨ l = 2 := by omega
        all_goals
          simp [axial, hy', breadth]
          ring
      rw [e, h0]
      have hc : 0 ≤ reach * (3 / (4 * breadth)) := by
        have := reach_pos; norm_num [breadth]; positivity
      split_ifs <;> nlinarith
    rw [hp, hP, axial_nodeTurn] at hi hj
    by_cases hik : i - k = 0
    · have := hbound (j - k) (by omega)
      rw [hik, h0] at hi
      linarith
    · have := hbound (i - k) hik
      by_cases hjk : j - k = 0
      · rw [hjk, h0] at hj
        linarith
      · have := hbound (j - k) hjk
        have hl0 : l - k = 0 := by omega
        rw [← reach_axial_eq, hP, axial_nodeTurn, hl0, h0] at hl
        linarith

theorem contDiff_nodeBack : ContDiff ℝ ∞ nodeBack :=
  contDiff_nodeSettle.comp (contDiff_starBack.comp
      (contDiff_armLower.comp planeChart.symm.contDiff))

theorem injOn_nodeBack : InjOn nodeBack nodeDomain := fun _ hz _ hz' h =>
  planeChart.symm.injective (injective_armLower (injective_starBack
    (injOn_nodeSettle (isSlender_of_mem hz) (isSlender_of_mem hz') h)))

theorem posDerivAt_nodeBack {z : ℝ × ℂ} (hz : z ∈ nodeDomain) :
    PosDerivAt (nodeSettle ∘ starBack ∘ armLower) (planeChart.symm z) :=
  PosDerivAt.comp (g := nodeSettle) (f := starBack ∘ armLower)
    (posDerivAt_nodeSettle (isSlender_of_mem hz))
    (PosDerivAt.comp (g := starBack) (f := armLower) (posDerivAt_starBack _)
        (posDerivAt_armLower _))

/-- The body of a node goes into its boxes. -/
theorem nodeBack_mem {z : ℝ × ℂ} (hz : z ∈ nodeBody) :
    nodeBack z ∈ Constituent.node.region := by
  set p := starBack (armLower (planeChart.symm z))
  obtain ⟨i, hi⟩ := (isSlender_of_mem hz.1).exists_others
  have hlt : ∀ k, reach * axial k p < 103 / 50 := fun k => by
    rw [axial_starBack_armLower, reach_axial_eq]; exact hz.2 k
  have hb : ∀ l, -2 ≤ nodeBack z l ∧ nodeBack z l ≤ 6 ∧ (l ≠ i → nodeBack z l ≤ 2) := fun l => by
    show -2 ≤ nodeSettle p l ∧ nodeSettle p l ≤ 6 ∧ (l ≠ i → nodeSettle p l ≤ 2)
    rw [nodeSettle_apply]
    refine ⟨(axisRun_bounds.2.2.1).le, ((axisRun_bounds.2.2.2) (hlt l)).le, fun hl => ?_⟩
    rw [← nodeSettle_apply, nodeSettle_eq_settle (hi l hl).le]
    linarith [(abs_lt.1 (abs_settle_lt (p l))).2]
  simp only [Constituent.region, mem_iUnion]
  refine ⟨i, nodeTurn (-i) (nodeBack z), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, nodeTurn_turn_neg _ _⟩
  all_goals rw [nodeTurn_apply_add]
  · linarith [(hb (0 + i)).1]
  · exact (hb (0 + i)).2.1
  · exact (hb (1 + i)).1
  · exact (hb (1 + i)).2.2 (by omega)
  · exact (hb (2 + i)).1
  · exact (hb (2 + i)).2.2 (by omega)

/-- The map commutes with the turns of the slots. -/
theorem nodeBack_slotRot (k : Fin 3) (z : ℝ × ℂ) :
    nodeBack (slotRot k z) = nodeTurn k (nodeBack z) := by
  have hs := starBack_slotRot k
  have he : ∀ p, armExcess (nodeTurn k p) = armExcess p := fun p => by
    simp only [armExcess, axial_nodeTurn]
    fin_cases k <;> simp [show (1 : Fin 3) - 2 = 2 from rfl, show (2 : Fin 3) - 1 = 1 from rfl,
      show (0 : Fin 3) - 1 = 2 from rfl, show (0 : Fin 3) - 2 = 1 from rfl] <;> ring
  have hl : starBack (armLower (planeChart.symm (slotRot k z))) =
      nodeTurn k (starBack (armLower (planeChart.symm z))) := by
    have e : ∀ w, armLower (planeChart.symm w) =
        planeChart.symm (w.1 - armExcess (starBack (planeChart.symm w)) / 100, w.2) := fun w => by
      ext i; fin_cases i <;> simp [armLower, planeChart]
    rw [e, e, hs, he]
    exact hs (_, z.2)
  ext i
  simp only [nodeBack, hl, nodeSettle_apply, axial_nodeTurn]
  simp [nodeTurn, nodeSettle_apply]

/-! ### An arm -/

/-- The coordinates along an arm, with the heights of a constituent of kind `k`. -/
def armCoords (k : Constituent) (q : V) : V :=
  !₂[armRun (q 0), settle (q 1 / breadth + (100 * q 2 - armRise k (q 0) (q 1 / breadth)) / 3),
    settle ((100 * q 2 - armRise k (q 0) (q 1 / breadth)) / 3)]

/-- Over the start of the box around the band the map of a node is the arm. -/
theorem nodeBack_arm {q : V} (h0 : 17 / 10 ≤ q 0)
    (small : ∀ i : Fin 3, i ≠ 0 → reach * axial i (starBack q) ≤ 153 / 100) :
    nodeSettle (starBack (armLower q)) = armCoords .node q := by
  have hr := reach_pos
  have ex : armExcess (starBack q) = nodeX (q 0 / reach) - q 0 / reach := by
    have hself : ∀ i : Fin 3, i ≠ 0 → nodeX (axial i (starBack q)) = axial i (starBack q) :=
      fun i hi => nodeX_eq_self (by nlinarith [small i hi, reach_bounds.1])
    simp only [armExcess, hself 1 (by decide), hself 2 (by decide), axial_zero_starBack]
    ring
  have hu : reach * axial 0 (starBack q) = q 0 := by
    rw [axial_zero_starBack, mul_div_cancel₀ _ hr.ne']
  have hid : ∀ i : Fin 3, i ≠ 0 → nodeSettle (starBack (armLower q)) i =
      settle (starBack (armLower q) i) := fun i hi =>
    nodeSettle_eq_settle (by rw [axial_starBack_armLower]; exact small i hi)
  ext i
  fin_cases i
  · show nodeSettle _ 0 = _
    rw [nodeSettle_apply, axial_starBack_armLower, hu, axisRun, slotStep_eq_one h0]
    simp [armCoords]
  · show nodeSettle _ 1 = _
    rw [hid 1 (by decide)]
    refine congrArg settle ?_
    simp only [armLower, ex]
    simp [starBack, armRise, armLift, armSlope]
    ring
  · show nodeSettle _ 2 = _
    rw [hid 2 (by decide)]
    refine congrArg settle ?_
    simp only [armLower, ex]
    simp [starBack, armRise, armLift, armSlope]
    ring

end Clasper.ModelBridge
