/-
The standard handlebody of genus three round the flat Y-clasper.
-/
import Canon.Bridge.Proofs.Manifold3.YFiltration.Squeeze
import Canon.FiniteTypeFoundations.Cobordism.Tensor
import Canon.Lemmas.FiniteTypeFoundations.StandardHandlebody
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.StandardPair.Vertices

/-!
# The placement of the standard handlebody of genus three

The box of the handlebody, less its second coordinate, goes piecewise linearly onto a hexagon
about the centre of the node of the flat Y-clasper, and the handle over each foot linearly onto a
window about the hole of a leaf; the second coordinate becomes the height, thirty times
stretched.  Leaf `k` of the flat Y-clasper runs round handle `1`, `2`, `0` for `k = 0`, `1`, `2`.

## Main definitions and results

* `FiniteTypeFoundations.handlebodyPlacement`: the placement.
* `FiniteTypeFoundations.injOn_handlebodyPlacement`, `mapsTo_handlebodyPlacement`: it embeds the
  handlebody in space less the lines through the holes.
* `FiniteTypeFoundations.mem_image_of_mem_hexagon`, `mem_image_of_mem_window`: its interior image.
-/

open Set Clasper

noncomputable section

namespace FiniteTypeFoundations

/-- The place of a point of the section of the box, at twice the first coordinate `xs` and third
coordinate `z`. -/
def boxPlane (xs z : ℝ) : ℂ :=
  ⟨(fanMap rectFan hexFan (3 * xs, 3 * (z + 1))).1 / 80,
    -(Real.sqrt 3 * (fanMap rectFan hexFan (3 * xs, 3 * (z + 1))).2 / 80)⟩

/-- The point of the window of a slot, seen from the slot, with coordinate `X` along the feet and
height `z` over them. -/
def windowPlane (X z : ℝ) : ℂ :=
  ⟨19 / 4 + 100 / 17 * z, Real.sqrt 3 * (147 / 40) * X⟩

/-- The place of a point of the handle `i`. -/
def windowPoint (i : Fin 3) (q : Space) : ℝ × ℂ :=
  slotRot (i + 2) (30 * q 1, windowPlane (handleCoord 3 i q) (q 2))

/-- The handle over which a point lies. -/
def nearestHandle (x : ℝ) : Fin 3 :=
  if x < -(1 / 4) then 0 else if x ≤ 1 / 4 then 1 else 2

/-- **The placement of the handlebody of genus three** round the flat Y-clasper. -/
def handlebodyPlacement (q : Space) : ℝ × ℂ :=
  if q 2 ≤ 0 then (30 * q 1, boxPlane (2 * q 0) (q 2))
  else windowPoint (nearestHandle (q 0)) q

/-- The open hexagon. -/
def hexagon : Set ℂ :=
  {w | ∀ k, hexBound k (80 * w.re, -(80 * w.im / Real.sqrt 3)) < 1}

/-- The hexagon with its sides. -/
def closedHexagon : Set ℂ :=
  {w | ∀ k, hexBound k (80 * w.re, -(80 * w.im / Real.sqrt 3)) ≤ 1}

theorem continuous_boxPlane : Continuous fun p : ℝ × ℝ => boxPlane p.1 p.2 := by
  have h := (continuous_fanMap rectFan hexFan).comp
    (show Continuous fun p : ℝ × ℝ => ((3 * p.1, 3 * (p.2 + 1)) : ℝ × ℝ) by fun_prop)
  have e : (fun p : ℝ × ℝ => boxPlane p.1 p.2) = fun p =>
      Complex.equivRealProdCLM.symm ((fanMap rectFan hexFan (3 * p.1, 3 * (p.2 + 1))).1 / 80,
        -(Real.sqrt 3 * (fanMap rectFan hexFan (3 * p.1, 3 * (p.2 + 1))).2 / 80)) := by
    funext p
    apply Complex.ext <;> simp [boxPlane]
  rw [e]
  refine Complex.equivRealProdCLM.symm.continuous.comp ?_
  exact ((continuous_fst.comp h).div_const 80).prodMk
    ((continuous_const.mul (continuous_snd.comp h)).div_const 80).neg

theorem continuous_windowPoint (i : Fin 3) : Continuous (windowPoint i) := by
  have e : windowPoint i = fun q => slotRot (i + 2) (30 * q 1,
      ((19 / 4 + 100 / 17 * q 2 : ℝ) : ℂ) +
        ((Real.sqrt 3 * (147 / 40) * handleCoord 3 i q : ℝ) : ℂ) * Complex.I) := by
    funext q
    refine congrArg (slotRot (i + 2)) (Prod.ext rfl ?_)
    apply Complex.ext <;> simp [windowPlane]
  rw [e]
  unfold slotRot handleCoord
  fun_prop

/-- The section of the box read back from the hexagon. -/
theorem fanMap_boxPlane (xs z : ℝ) :
    (80 * (boxPlane xs z).re, -(80 * (boxPlane xs z).im / Real.sqrt 3)) =
      fanMap rectFan hexFan (3 * xs, 3 * (z + 1)) := by
  have : Real.sqrt 3 ≠ 0 := by positivity
  ext <;> simp [boxPlane] <;> field_simp

/-- The box goes to the hexagon. -/
theorem boxPlane_mem_closedHexagon {xs z : ℝ} (hx : |xs| ≤ 2) (hz : z ∈ Icc (-2 : ℝ) 0) :
    boxPlane xs z ∈ closedHexagon := by
  simp only [closedHexagon, mem_ofPred_eq, fanMap_boxPlane]
  refine (hexBound_fanMap_iff _).1.2 fun k => ?_
  rw [abs_le] at hx
  fin_cases k <;> simp [rectBound, planeFunctional_apply] <;> linarith [hz.1, hz.2]

/-- A point of the open hexagon comes from the inside of the box. -/
theorem exists_boxPlane_eq {w : ℂ} (hw : w ∈ hexagon) :
    ∃ xs z, |xs| < 2 ∧ z ∈ Ioo (-2 : ℝ) 0 ∧ boxPlane xs z = w := by
  set P : ℝ × ℝ := (80 * w.re, -(80 * w.im / Real.sqrt 3))
  set p := fanMap hexFan rectFan P
  have hp : fanMap rectFan hexFan p = P := isFan_hexFan.fanMap_fanMap isFan_rectFan P
  have hin : ∀ k, rectBound k p < 1 := (hexBound_fanMap_iff p).2.1 (hp.symm ▸ hw)
  have h0 := hin 0
  have h1 := hin 1
  have h2 := hin 2
  have h3 := hin 3
  simp [rectBound, planeFunctional_apply, Matrix.cons_val] at h0 h1 h2 h3
  refine ⟨p.1 / 3, p.2 / 3 - 1, abs_lt.2 ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ?_⟩
  have e : ((3 * (p.1 / 3), 3 * (p.2 / 3 - 1 + 1)) : ℝ × ℝ) = p := by ext <;> simp <;> ring
  have : Real.sqrt 3 ≠ 0 := by positivity
  have hr : boxPlane (p.1 / 3) (p.2 / 3 - 1) = ⟨P.1 / 80, -(Real.sqrt 3 * P.2 / 80)⟩ := by
    rw [boxPlane, e, hp]
  rw [hr]
  apply Complex.ext <;> simp [P] <;> field_simp

/-- The section of the box is embedded. -/
theorem boxPlane_injective {xs z xs' z' : ℝ} (h : boxPlane xs z = boxPlane xs' z') :
    xs = xs' ∧ z = z' := by
  have e := congrArg (fun w : ℂ => fanMap hexFan rectFan
    (80 * w.re, -(80 * w.im / Real.sqrt 3))) h
  simp only [fanMap_boxPlane, isFan_rectFan.fanMap_fanMap isFan_hexFan, Prod.mk.injEq] at e
  exact ⟨by linarith [e.1], by linarith [e.2]⟩

/-- The coordinates of the slots. -/
theorem slotDir_add_two (i : Fin 3) :
    slotDir (i + 2) = if i = 1 then 1 else if i = 2 then ⟨-1 / 2, Real.sqrt 3 / 2⟩
      else ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  fin_cases i <;> simp [slotDir_eq_cases]

/-- Over a foot the box and the handle agree. -/
theorem boxPlane_foot (i : Fin 3) {X : ℝ} (hX : |X| ≤ 1 / 3) :
    boxPlane ((i : ℕ) - 1 + X) 0 = slotDir (i + 2) * windowPlane X 0 := by
  rw [abs_le] at hX
  have key : ∀ j : Fin 10, rectVertex j = (3 * ((i : ℕ) : ℤ) - 4, 3) →
      rectVertex (j + 1) = (3 * ((i : ℕ) : ℤ) - 2, 3) →
      fanMap rectFan hexFan (3 * ((i : ℕ) - 1 + X), 3 * (0 + 1)) =
        ((1 - 3 * X) / 2) • hexFan j + ((1 + 3 * X) / 2) • hexFan (j + 1) := fun j h0 h1 => by
    rw [← isFan_rectFan.fanMap_sector (w := hexFan) (by linarith) (by linarith)]
    congr 1
    ext <;> simp [rectFan, h0, h1] <;> ring
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [slotDir_add_two, boxPlane]
  fin_cases i
  · rw [key 1 (by decide) (by decide)]
    have ha : hexVertex 1 = (-337, 141) := rfl
    have hb : hexVertex 2 = (-43, 239) := rfl
    apply Complex.ext <;> simp [windowPlane, hexFan, ha, hb] <;> grind
  · rw [key 3 (by decide) (by decide)]
    have ha : hexVertex 3 = (380, 98) := rfl
    have hb : hexVertex 4 = (380, -98) := rfl
    apply Complex.ext <;> simp [windowPlane, hexFan, ha, hb] <;> grind
  · rw [key 5 (by decide) (by decide)]
    have ha : hexVertex 5 = (-43, -239) := rfl
    have hb : hexVertex 6 = (-337, -141) := rfl
    apply Complex.ext <;> simp [windowPlane, hexFan, ha, hb] <;> grind

/-- The coordinate along the feet of handle `i`. -/
theorem handleCoord_three (i : Fin 3) (q : Space) :
    handleCoord 3 i q = 2 * q 0 - ((i : ℕ) - 1 : ℝ) := by
  simp only [handleCoord]
  push_cast
  ring

/-- A point near the core of handle `i` lies over it. -/
theorem nearestHandle_eq {i : Fin 3} {q : Space} (h : coreDistSq 3 i q ≤ (1 / 12) ^ 2) :
    nearestHandle (q 0) = i := by
  have hX := abs_le.1 (abs_handleCoord_le h)
  rw [handleCoord_three] at hX
  unfold nearestHandle
  fin_cases i <;> simp at hX ⊢ <;> grind

/-- The placement on the box. -/
theorem handlebodyPlacement_of_nonpos {q : Space} (h : q 2 ≤ 0) :
    handlebodyPlacement q = (30 * q 1, boxPlane (2 * q 0) (q 2)) :=
  if_pos h

/-- The placement on a handle. -/
theorem handlebodyPlacement_of_core {i : Fin 3} {q : Space} (h0 : 0 ≤ q 2)
    (h : coreDistSq 3 i q ≤ (1 / 12) ^ 2) : handlebodyPlacement q = windowPoint i q := by
  rcases h0.eq_or_lt with e | hlt
  · rw [handlebodyPlacement_of_nonpos e.ge, windowPoint, slotRot, ← e]
    refine Prod.ext rfl ?_
    rw [← boxPlane_foot i (abs_handleCoord_le h), handleCoord_three]
    ring_nf
  · rw [handlebodyPlacement, if_neg hlt.not_ge, nearestHandle_eq h]

theorem continuousOn_handlebodyPlacement :
    ContinuousOn handlebodyPlacement (standardHandlebody 3) := by
  have hz : Continuous fun q : Space => q 2 := PiLp.continuous_apply 2 _ 2
  have hB : ContinuousOn handlebodyPlacement {q : Space | q 2 ≤ 0} := by
    refine ContinuousOn.congr ?_ fun q hq => handlebodyPlacement_of_nonpos hq
    exact (Continuous.prodMk (by fun_prop) (continuous_boxPlane.comp
      (Continuous.prodMk (f := fun q : Space => 2 * q 0) (by fun_prop) hz))).continuousOn
  have hW : ∀ i : Fin 3, ContinuousOn handlebodyPlacement
      {q : Space | 0 ≤ q 2 ∧ coreDistSq 3 i q ≤ (1 / 12) ^ 2} := fun i =>
    (continuous_windowPoint i).continuousOn.congr fun q hq =>
      handlebodyPlacement_of_core hq.1 hq.2
  have hcl : ∀ i : Fin 3, IsClosed {q : Space | 0 ≤ q 2 ∧ coreDistSq 3 i q ≤ (1 / 12) ^ 2} :=
    fun i => (isClosed_le continuous_const hz).inter
      (isClosed_le (show Continuous (coreDistSq 3 i) by unfold coreDistSq handleCoord; fun_prop)
        continuous_const)
  refine ((hB.union_of_isClosed ((hW 0).union_of_isClosed ((hW 1).union_of_isClosed (hW 2)
    (hcl 1) (hcl 2)) (hcl 0) ((hcl 1).union (hcl 2))) (isClosed_le hz continuous_const)
    ((hcl 0).union ((hcl 1).union (hcl 2))))).mono ?_
  rintro q ⟨-, -, h | ⟨h, i, hi⟩⟩
  · exact Or.inl h.2
  · fin_cases i
    exacts [Or.inr (Or.inl ⟨h, hi⟩), Or.inr (Or.inr (Or.inl ⟨h, hi⟩)),
      Or.inr (Or.inr (Or.inr ⟨h, hi⟩))]

/-- A window is seen from another slot behind the centre. -/
theorem re_windowPlane_turn {j : Fin 3} (hj : j ≠ 0) {X z : ℝ} (hX : |X| ≤ 1 / 3) (hz : 0 ≤ z) :
    (slotDir j * windowPlane X z).re < 0 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [abs_le] at hX
  fin_cases j
  · exact absurd rfl hj
  all_goals
    simp [slotDir_eq_cases, windowPlane]
    nlinarith

/-- The hexagon lies behind the long side facing each slot. -/
theorem re_closedHexagon_le (k : Fin 3) {w : ℂ} (hw : w ∈ closedHexagon) :
    ((starRingEnd ℂ) (slotDir k) * w).re ≤ 19 / 4 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs0 : Real.sqrt 3 ≠ 0 := by positivity
  have e : 80 * w.im / Real.sqrt 3 = 80 / 3 * (Real.sqrt 3 * w.im) := by
    rw [div_eq_iff hs0]
    linear_combination (-(80 / 3) * w.im) * hs
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  simp [hexBound, planeFunctional_apply, Matrix.cons_val, e] at h0 h1 h2
  fin_cases k <;> simp [slotDir_eq_cases] <;> linarith

/-- A point of the handlebody is in the box or strictly over the feet of a handle. -/
theorem mem_standardHandlebody_cases {q : Space} (hq : q ∈ standardHandlebody 3) :
    (q 2 ∈ Icc (-2 : ℝ) 0 ∧ |2 * q 0| ≤ 2) ∨
      (0 < q 2 ∧ ∃ i, coreDistSq 3 i q ≤ (1 / 12) ^ 2) := by
  have hx : |2 * q 0| ≤ 2 := by rw [abs_mul, abs_two]; linarith [hq.1]
  rcases hq.2.2 with h | ⟨h, hi⟩
  · exact Or.inl ⟨h, hx⟩
  · rcases h.eq_or_lt with e | hlt
    · exact Or.inl ⟨⟨by linarith, e.ge⟩, hx⟩
    · exact Or.inr ⟨hlt, hi⟩

/-- The point of a window seen from its slot. -/
theorem conj_mul_windowPoint (i : Fin 3) (q : Space) :
    (starRingEnd ℂ) (slotDir (i + 2)) * (windowPoint i q).2 =
      windowPlane (handleCoord 3 i q) (q 2) := by
  rw [windowPoint, slotRot, ← mul_assoc, mul_comm _ (slotDir _), slotDir_mul_conj, one_mul]

/-- A point of the box and a point over the feet have different places. -/
theorem boxPlane_ne_windowPoint {i : Fin 3} {q : Space} (hq : 0 < q 2) {xs z : ℝ}
    (hx : |xs| ≤ 2) (hz : z ∈ Icc (-2 : ℝ) 0) : boxPlane xs z ≠ (windowPoint i q).2 := by
  intro e
  have h := re_closedHexagon_le (i + 2) (boxPlane_mem_closedHexagon hx hz)
  rw [e, conj_mul_windowPoint] at h
  simp [windowPlane] at h
  linarith

theorem injOn_handlebodyPlacement : InjOn handlebodyPlacement (standardHandlebody 3) := by
  intro q hq q' hq' e
  have fin : ∀ {a b c : ℝ}, q 0 = a → q 1 = b → q 2 = c → q' 0 = a → q' 1 = b → q' 2 = c →
      q = q' := fun h0 h1 h2 h0' h1' h2' => by
    ext l; fin_cases l
    exacts [h0.trans h0'.symm, h1.trans h1'.symm, h2.trans h2'.symm]
  rcases mem_standardHandlebody_cases hq with ⟨hz, hx⟩ | ⟨hz, i, hi⟩ <;>
    rcases mem_standardHandlebody_cases hq' with ⟨hz', hx'⟩ | ⟨hz', i', hi'⟩
  · rw [handlebodyPlacement_of_nonpos hz.2, handlebodyPlacement_of_nonpos hz'.2,
      Prod.mk.injEq] at e
    obtain ⟨e0, e2⟩ := boxPlane_injective e.2
    exact fin rfl rfl rfl (by linarith) (by linarith [e.1]) e2.symm
  · rw [handlebodyPlacement_of_nonpos hz.2, handlebodyPlacement_of_core hz'.le hi'] at e
    exact absurd (congrArg Prod.snd e) (boxPlane_ne_windowPoint hz' hx hz)
  · rw [handlebodyPlacement_of_nonpos hz'.2, handlebodyPlacement_of_core hz.le hi] at e
    exact absurd (congrArg Prod.snd e).symm (boxPlane_ne_windowPoint hz hx' hz')
  · rw [handlebodyPlacement_of_core hz.le hi, handlebodyPlacement_of_core hz'.le hi'] at e
    obtain rfl : i = i' := by
      by_contra hne
      have h := re_windowPlane_turn (j := i' + 2 - (i + 2))
        (fun h => hne (add_right_cancel (sub_eq_zero.1 h)).symm) (abs_handleCoord_le hi') hz'.le
      have e2 := congrArg (fun p : ℝ × ℂ => (starRingEnd ℂ) (slotDir (i + 2)) * p.2) e
      simp only [conj_mul_windowPoint] at e2
      have hd : slotDir (i' + 2 - (i + 2)) =
          (starRingEnd ℂ) (slotDir (i + 2)) * slotDir (i' + 2) := by
        conv_rhs => rw [show i' + 2 = (i + 2) + (i' + 2 - (i + 2)) by abel, slotDir_add (i + 2), ← mul_assoc,
          mul_comm _ (slotDir (i + 2)), slotDir_mul_conj, one_mul]
      rw [hd, mul_assoc] at h
      simp only [windowPoint, slotRot] at e2
      rw [← e2] at h
      simp [windowPlane] at h
      linarith
    have e2 := congrArg (fun p : ℝ × ℂ => (starRingEnd ℂ) (slotDir (i + 2)) * p.2) e
    simp only [conj_mul_windowPoint] at e2
    have er := congrArg Complex.re e2
    have ei := congrArg Complex.im e2
    simp [windowPlane, handleCoord_three] at er ei
    have e1 := congrArg Prod.fst e
    simp only [windowPoint, slotRot] at e1
    exact fin rfl rfl rfl (by linarith) (by linarith) er.symm

/-- The placement avoids the lines through the holes. -/
theorem mapsTo_handlebodyPlacement :
    MapsTo handlebodyPlacement (standardHandlebody 3) flatYPunctured := by
  intro q hq k e
  have e' : (starRingEnd ℂ) (slotDir k) * (handlebodyPlacement q).2 = 26 / 5 := by
    rw [e, mul_comm (26 / 5 : ℂ), ← mul_assoc, mul_comm _ (slotDir k), slotDir_mul_conj, one_mul]
  rcases mem_standardHandlebody_cases hq with ⟨hz, hx⟩ | ⟨hz, i, hi⟩
  · rw [handlebodyPlacement_of_nonpos hz.2] at e'
    have h := re_closedHexagon_le k (boxPlane_mem_closedHexagon hx hz)
    rw [show (starRingEnd ℂ) (slotDir k) * boxPlane (2 * q 0) (q 2) = 26 / 5 from e'] at h
    norm_num at h
  · rw [handlebodyPlacement_of_core hz.le hi] at e'
    by_cases hk : k = i + 2
    · subst hk
      rw [conj_mul_windowPoint] at e'
      have er := congrArg Complex.re e'
      have ei := congrArg Complex.im e'
      simp [windowPlane] at er ei
      have hX : handleCoord 3 i q = 0 := ei
      unfold coreDistSq at hi
      rw [hX, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hz.le] at hi
      nlinarith [sq_nonneg (q 1)]
    · have h := re_windowPlane_turn (j := i + 2 - k) (fun h => hk (sub_eq_zero.1 h).symm)
        (abs_handleCoord_le hi) hz.le
      have hd : slotDir (i + 2 - k) = (starRingEnd ℂ) (slotDir k) * slotDir (i + 2) := by
        conv_rhs => rw [show i + 2 = k + (i + 2 - k) by abel, slotDir_add k, ← mul_assoc,
          mul_comm _ (slotDir k), slotDir_mul_conj, one_mul]
      simp only [windowPoint, slotRot] at e'
      rw [hd, mul_assoc, e'] at h
      norm_num at h

/-- A point of the box off its sides lies inside the handlebody. -/
theorem lowerBoxInterior_subset_interior :
    lowerBoxInterior ⊆ interior (standardHandlebody 3) :=
  interior_maximal (fun _ hv => ⟨hv.1.le, hv.2.1.le, Or.inl ⟨hv.2.2.1.le, hv.2.2.2.le⟩⟩)
    isOpen_lowerBoxInterior

/-- A point near the core of a handle lies inside the handlebody. -/
theorem mem_interior_of_core {i : Fin 3} {q : Space} (hi : coreDistSq 3 i q < (1 / 12) ^ 2)
    (h2 : 0 ≤ q 2) : q ∈ interior (standardHandlebody 3) := by
  have hc : Continuous (coreDistSq 3 i) := by unfold coreDistSq handleCoord; fun_prop
  refine interior_maximal (t := {v : Space | coreDistSq 3 i v < (1 / 12) ^ 2 ∧ -2 < v 2})
    (fun v hv => ?_) ((isOpen_lt hc continuous_const).and
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 2))) ⟨hi, by linarith⟩
  have hX := abs_le.1 (abs_handleCoord_le hv.1.le)
  rw [handleCoord_three] at hX
  have hy : v 1 ^ 2 ≤ 1 := by
    have := hv.1
    unfold coreDistSq at this
    nlinarith [sq_nonneg (√(handleCoord 3 i v ^ 2 + v 2 ^ 2) - 1 / 4)]
  refine ⟨abs_le.2 ?_, (abs_le_one_iff_mul_self_le_one).2 (by linarith [sq (v 1)]), ?_⟩
  · fin_cases i <;> simp at hX <;> constructor <;> linarith
  · rcases le_total (v 2) 0 with h | h
    · exact Or.inl ⟨hv.2.le, h⟩
    · exact Or.inr ⟨h, i, hv.1.le⟩

/-- **The inside of the hexagon** at heights less than `30` is covered by the inside of the
handlebody. -/
theorem mem_image_of_mem_hexagon {h : ℝ} {w : ℂ} (hh : |h| < 30) (hw : w ∈ hexagon) :
    (h, w) ∈ handlebodyPlacement '' interior (standardHandlebody 3) := by
  obtain ⟨xs, z, hx, hz, rfl⟩ := exists_boxPlane_eq hw
  refine ⟨!₂[xs / 2, h / 30, z], lowerBoxInterior_subset_interior ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [abs_div]; linarith
  · simp [abs_div]; linarith
  · simpa using hz.1
  · simpa using hz.2
  · rw [handlebodyPlacement_of_nonpos (by simpa using hz.2.le)]
    refine Prod.ext ?_ ?_
    · simp; ring
    · simp
      ring_nf

/-- **The inside of a window** is covered by the inside of the handlebody. -/
theorem mem_image_of_mem_window (i : Fin 3) {X z h : ℝ} (hz : 0 ≤ z)
    (hd : (√(X ^ 2 + z ^ 2) - 1 / 4) ^ 2 + (h / 30) ^ 2 < (1 / 12) ^ 2) :
    slotRot (i + 2) (h, windowPlane X z) ∈
      handlebodyPlacement '' interior (standardHandlebody 3) := by
  set q : Space := !₂[(X + ((i : ℕ) - 1)) / 2, h / 30, z]
  have hc : handleCoord 3 i q = X := by simp [handleCoord_three, q]; ring
  have hi : coreDistSq 3 i q < (1 / 12) ^ 2 := by
    rw [coreDistSq, hc]
    simpa [q] using hd
  refine ⟨q, mem_interior_of_core hi (by simpa [q] using hz), ?_⟩
  rw [handlebodyPlacement_of_core (by simpa [q] using hz) hi.le, windowPoint, hc]
  refine congrArg (slotRot (i + 2)) (Prod.ext ?_ ?_) <;> simp [q]
  ring

end FiniteTypeFoundations

end
