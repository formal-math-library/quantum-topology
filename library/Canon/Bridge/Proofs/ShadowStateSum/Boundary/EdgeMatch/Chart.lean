import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeMatch.Flip
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.HoleIsotopy
import Canon.Lemmas.BordismPresentation.GenusZero.AxialMap

/-!
# The boundary of a cone seen as the plane

The point where the orthogonal circle of the slots enters one of the slot discs is sent to
infinity by a Möbius transformation that carries the circle to the real axis.  Continued over the
side it carries the boundary of the cone less that point onto the plane, the reflection to the
conjugation, and each other slot disc to a round disc about a real point, the first one to the
outside of a round disc about `0`.

Route: the straightening of the circle is the Cayley transformation; the rows of round holes so
obtained are moved onto the models by `BordismPresentation.exists_axial_map`.

## Main definitions

* `Canon.CraneYetter.poleMap`, `poleInv`: the transformation and its inverse;
* `Canon.CraneYetter.slotForm`: the quadratic equation of a slot circle in the plane.

## Main results

* `Canon.CraneYetter.exists_slotChart`: the boundary less slot discs is a model of `HoleIsotopy`.
-/

open Set Metric Complex
open scoped ComplexConjugate
open BordismPresentation (IsRow IsAxial exists_axial_map)

noncomputable section

namespace Canon.CraneYetter

/-- The circle of a slot in the bottom of the boundary of a cone. -/
def slotCircle (m : Fin 4) : Set (ℂ × ℝ) := {x | x.2 = -1 ∧ ‖x.1 - slotPoint m 0‖ = 4 / 75}

/-- The radius of the orthogonal circle. -/
def orthoRadius : ℝ := Real.sqrt orthoSq

theorem orthoRadius_sq : orthoRadius ^ 2 = orthoSq :=
  Real.sq_sqrt (by norm_num [orthoSq])

theorem orthoRadius_bounds : 29 / 90 < orthoRadius ∧ orthoRadius < 1 / 3 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num [orthoSq])
  · exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num [orthoSq])

/-- The point of the orthogonal circle nearest to the centre of a slot. -/
def slotPole (m₀ : Fin 4) : ℂ := ((3 * orthoRadius : ℝ) : ℂ) * slotPoint m₀ 0

theorem norm_slotPole (m₀ : Fin 4) : ‖slotPole m₀‖ = orthoRadius := by
  rw [slotPole, norm_mul, norm_slotPoint_zero, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [orthoRadius_bounds.1])]
  ring

theorem slotPole_mul_conj (m₀ : Fin 4) : slotPole m₀ * conj (slotPole m₀) = (orthoSq : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_slotPole, orthoRadius_sq]

theorem slotPole_ne_zero (m₀ : Fin 4) : slotPole m₀ ≠ 0 := fun h => by
  have := norm_slotPole m₀
  rw [h, norm_zero] at this
  linarith [orthoRadius_bounds.1]

theorem slotPole_mem (m₀ : Fin 4) : (slotPole m₀, (-1 : ℝ)) ∈ slotOpenDisc m₀ := by
  refine ⟨rfl, ?_⟩
  show ‖slotPole m₀ - slotPoint m₀ 0‖ < 4 / 75
  have h : slotPole m₀ - slotPoint m₀ 0 =
      ((3 * orthoRadius - 1 : ℝ) : ℂ) * slotPoint m₀ 0 := by
    rw [slotPole]; push_cast; ring
  rw [h, norm_mul, norm_slotPoint_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (by linarith [orthoRadius_bounds.2])]
  linarith [orthoRadius_bounds.1]

/-- The boundary of the cone less the pole, sent to the plane. -/
def poleMap (m₀ : Fin 4) (x : ℂ × ℝ) : ℂ :=
  if x.2 = -1 then I * (x.1 + slotPole m₀) / (slotPole m₀ - x.1)
  else I * (1 + 4 * slotPole m₀ * conj x.1) / (4 * slotPole m₀ * conj x.1 - 1)

/-- The inverse of `poleMap`. -/
def poleInv (m₀ : Fin 4) (v : ℂ) : ℂ × ℝ :=
  if v = -I then (0, -1 / 2) else
    if ‖slotPole m₀ * (v - I) / (v + I)‖ ≤ 1 / 2 then (slotPole m₀ * (v - I) / (v + I), -1)
    else ((4 * conj (slotPole m₀ * (v - I) / (v + I)))⁻¹,
      -‖(4 * conj (slotPole m₀ * (v - I) / (v + I)))⁻¹‖ - 1 / 2)

variable {m₀ : Fin 4}

/-- The denominator on the side does not vanish. -/
theorem side_denom_ne_zero {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) : 4 * slotPole m₀ * conj u - 1 ≠ 0 := by
  intro h
  have := congrArg norm (sub_eq_zero.1 h)
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_slotPole, norm_one, Complex.norm_ofNat] at this
  nlinarith [orthoRadius_bounds.1, orthoRadius_bounds.2, norm_nonneg u]

theorem poleMap_bottom {x : ℂ × ℝ} (h : x.2 = -1) :
    poleMap m₀ x = I * (x.1 + slotPole m₀) / (slotPole m₀ - x.1) :=
  if_pos h

theorem poleMap_side {x : ℂ × ℝ} (hx : x.2 = -‖x.1‖ - 1 / 2) (h1 : ‖x.1‖ ≤ 1 / 2) :
    poleMap m₀ x = I * (1 + 4 * slotPole m₀ * conj x.1) / (4 * slotPole m₀ * conj x.1 - 1) := by
  by_cases h : x.2 = -1
  · have hn : ‖x.1‖ = 1 / 2 := by linarith
    rw [poleMap_bottom h]
    have hsq : x.1 * conj x.1 = ((1 / 4 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
    push_cast at hsq
    have h2 : slotPole m₀ - x.1 ≠ 0 := fun e => by
      have := norm_slotPole m₀
      rw [sub_eq_zero.1 e] at this
      linarith [orthoRadius_bounds.2]
    rw [div_eq_div_iff h2 (side_denom_ne_zero h1)]
    linear_combination 8 * I * slotPole m₀ * hsq
  · exact if_neg h

theorem poleInv_mem (v : ℂ) : poleInv m₀ v ∈ coneBoundaryModel false := by
  rw [poleInv]
  split_ifs with h1 h2
  · convert mem_cone_side (u := 0) (by norm_num) using 2
    norm_num
  · exact mem_cone_bottom.2 h2
  · refine mem_cone_side ?_
    rw [norm_inv, norm_mul, Complex.norm_conj, Complex.norm_ofNat]
    rw [inv_le_comm₀ (by linarith [not_le.1 h2]) (by norm_num)]
    linarith [not_le.1 h2]

/-- A point of the cone other than the pole. -/
theorem sub_slotPole_ne_zero {x : ℂ × ℝ} (hx : x ≠ (slotPole m₀, -1)) (h : x.2 = -1) :
    slotPole m₀ - x.1 ≠ 0 :=
  fun e => hx (Prod.ext (sub_eq_zero.1 e).symm h)

theorem poleInv_poleMap {x : ℂ × ℝ} (hx : x ∈ coneBoundaryModel false)
    (hne : x ≠ (slotPole m₀, -1)) : poleInv m₀ (poleMap m₀ x) = x := by
  have hp := slotPole_ne_zero m₀
  obtain ⟨h1, h2⟩ := mem_cone_cases hx
  by_cases hb : x.2 = -1
  · have hd := sub_slotPole_ne_zero hne hb
    rw [poleMap_bottom hb]
    set v := I * (x.1 + slotPole m₀) / (slotPole m₀ - x.1) with hv
    have e1 : v + I = 2 * I * slotPole m₀ / (slotPole m₀ - x.1) := by
      rw [hv, div_add' _ _ _ hd]; ring
    have e2 : slotPole m₀ * (v - I) / (v + I) = x.1 := by
      rw [e1, hv]; field_simp; ring
    have hvI : v ≠ -I := fun e => by
      rw [e, neg_add_cancel, eq_comm, div_eq_zero_iff] at e1
      simp [hp, hd, I_ne_zero] at e1
    rw [poleInv, if_neg hvI, e2, if_pos h1]
    exact Prod.ext rfl hb.symm
  · have h2 := h2.resolve_left hb
    have hlt : ‖x.1‖ < 1 / 2 := lt_of_le_of_ne h1 fun e => hb (by rw [h2, e]; norm_num)
    rw [poleMap_side h2 h1]
    have hd := side_denom_ne_zero (m₀ := m₀) h1
    set v := I * (1 + 4 * slotPole m₀ * conj x.1) / (4 * slotPole m₀ * conj x.1 - 1) with hv
    have e1 : v + I = 8 * I * slotPole m₀ * conj x.1 / (4 * slotPole m₀ * conj x.1 - 1) := by
      rw [hv, div_add' _ _ _ hd]; ring
    rcases eq_or_ne x.1 0 with h0 | h0
    · have hvI : v = -I := by
        rw [hv, h0]; simp [div_neg]
      rw [poleInv, if_pos hvI]
      exact Prod.ext h0.symm (by rw [h2, h0]; norm_num)
    have hc0 : conj x.1 ≠ 0 := by simpa using h0
    have e0 : v - I = 2 * I / (4 * slotPole m₀ * conj x.1 - 1) := by
      rw [hv, div_sub' hd]; ring
    have e2 : slotPole m₀ * (v - I) / (v + I) = (4 * conj x.1)⁻¹ := by
      rw [e1, e0]
      generalize 4 * slotPole m₀ * conj x.1 - 1 = D at hd ⊢
      field_simp
      ring
    have hvI : v ≠ -I := fun e => by
      rw [e, neg_add_cancel, eq_comm, div_eq_zero_iff] at e1
      simp [hp, hd, h0, I_ne_zero] at e1
    have e3 : (4 * conj ((4 * conj x.1)⁻¹))⁻¹ = x.1 := by
      rw [map_inv₀, map_mul, Complex.conj_conj, map_ofNat]
      field_simp
    rw [poleInv, if_neg hvI, e2, if_neg ?_, e3]
    · exact Prod.ext rfl h2.symm
    · rw [not_le, norm_inv, norm_mul, Complex.norm_conj, Complex.norm_ofNat,
        lt_inv_comm₀ (by norm_num) (by positivity)]
      linarith

theorem poleMap_poleInv (v : ℂ) :
    poleMap m₀ (poleInv m₀ v) = v ∧ poleInv m₀ v ≠ (slotPole m₀, -1) := by
  have hp := slotPole_ne_zero m₀
  have hne : ∀ u : ℂ, ‖u‖ < 1 / 2 → (-‖u‖ - 1 / 2 : ℝ) ≠ -1 := fun u hu => by linarith
  rw [poleInv]
  split_ifs with h1 h2
  · refine ⟨?_, fun e => ?_⟩
    · rw [poleMap, if_neg (by norm_num), h1]; simp [div_neg]
    · have := congrArg Prod.snd e
      norm_num at this
  · have hv : v + I ≠ 0 := fun e => h1 (eq_neg_of_add_eq_zero_left e)
    refine ⟨?_, fun e => ?_⟩
    · rw [poleMap_bottom rfl]
      have e1 : slotPole m₀ * (v - I) / (v + I) + slotPole m₀ =
          slotPole m₀ * (2 * v) / (v + I) := by rw [div_add' _ _ _ hv]; ring
      have e2 : slotPole m₀ - slotPole m₀ * (v - I) / (v + I) =
          slotPole m₀ * (2 * I) / (v + I) := by rw [sub_div' hv]; ring
      dsimp only
      rw [e1, e2]
      field_simp
    · have := congrArg Prod.fst e
      dsimp only at this
      rw [div_eq_iff hv, mul_right_inj' hp] at this
      have : (2 : ℂ) * I = 0 := by linear_combination -this
      simp [I_ne_zero] at this
  · have hv : v + I ≠ 0 := fun e => h1 (eq_neg_of_add_eq_zero_left e)
    set w := slotPole m₀ * (v - I) / (v + I) with hw
    have hw0 : 0 < ‖w‖ := by linarith [not_le.1 h2]
    have hu : ‖(4 * conj w)⁻¹‖ < 1 / 2 := by
      rw [norm_inv, norm_mul, Complex.norm_conj, Complex.norm_ofNat,
        inv_lt_comm₀ (by positivity) (by norm_num)]
      linarith [not_le.1 h2]
    refine ⟨?_, fun e => hne _ hu (congrArg Prod.snd e)⟩
    rw [poleMap, if_neg (hne _ hu)]
    have hvI : v - I ≠ 0 := fun e => by simp [hw, e] at hw0
    dsimp only
    rw [map_inv₀, map_mul, Complex.conj_conj, map_ofNat, hw]
    have e1 : 4 * slotPole m₀ * (4 * (slotPole m₀ * (v - I) / (v + I)))⁻¹ =
        (v + I) / (v - I) := by field_simp
    rw [e1, one_add_div hvI, div_sub_one hvI]
    field_simp
    ring

theorem poleMap_coneFlip {x : ℂ × ℝ} (hx : x ∈ coneBoundaryModel false)
    (hne : x ≠ (slotPole m₀, -1)) : poleMap m₀ (coneFlip x) = conj (poleMap m₀ x) := by
  obtain ⟨h1, h2⟩ := mem_cone_cases hx
  have hpp := slotPole_mul_conj m₀
  set P := slotPole m₀ with hP
  have hq : (orthoSq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by norm_num [orthoSq])
  by_cases hb : x.2 = -1
  · have hd : conj P - conj x.1 ≠ 0 := by
      rw [← map_sub, ne_eq, map_eq_zero]
      exact sub_slotPole_ne_zero hne hb
    have key : I * ((orthoSq : ℂ) + P * conj x.1) / (P * conj x.1 - orthoSq) =
        conj (I * (x.1 + P) / (P - x.1)) := by
      rw [map_div₀, map_mul, Complex.conj_I, map_add, map_sub, ← hpp,
        show P * conj x.1 - P * conj P = -(P * (conj P - conj x.1)) by ring,
        show P * conj P + P * conj x.1 = P * (conj x.1 + conj P) by ring]
      have := slotPole_ne_zero m₀
      rw [← hP] at this
      field_simp
    rw [poleMap_bottom hb, ← key, coneFlip, if_pos hb]
    split_ifs with h
    · have hz : conj x.1 ≠ 0 := by
        have : 0 < ‖x.1‖ := lt_of_lt_of_le (by norm_num [orthoSq]) h
        simpa using norm_pos_iff.1 this
      rw [poleMap_bottom rfl]
      dsimp only
      rw [← hP, div_add' _ _ _ hz, sub_div' hz]
      field_simp
    · have hlt : ‖x.1‖ / (4 * orthoSq) < 1 / 2 := by
        rw [div_lt_iff₀ (by norm_num [orthoSq])]
        linarith [not_le.1 h]
      rw [poleMap, if_neg (by dsimp only; linarith)]
      dsimp only
      rw [Complex.real_smul, map_mul, Complex.conj_ofReal, ← hP]
      have e : 4 * P * (((1 / (4 * orthoSq) : ℝ) : ℂ) * conj x.1) =
          P * conj x.1 / (orthoSq : ℂ) := by
        push_cast; field_simp
      rw [e, one_add_div hq, div_sub_one hq]
      field_simp
  · have h2 := h2.resolve_left hb
    rw [coneFlip_side h2 h1, poleMap_side h2 h1, poleMap_bottom rfl]
    dsimp only
    rw [← hP, map_div₀, map_mul, Complex.conj_I, map_add, map_sub, map_one, map_mul, map_mul,
      Complex.conj_conj, map_ofNat, Complex.real_smul]
    push_cast
    rw [← hpp, show 4 * (P * conj P) * x.1 + P = P * (1 + 4 * conj P * x.1) by ring,
      show P - 4 * (P * conj P) * x.1 = -(P * (4 * conj P * x.1 - 1)) by ring]
    have := slotPole_ne_zero m₀
    rw [← hP] at this
    field_simp

theorem continuousOn_poleMap :
    ContinuousOn (poleMap m₀) (coneBoundaryModel false \ slotOpenDisc m₀) := by
  intro x hx
  let A : Set (ℂ × ℝ) := {x | x.2 = -1 ∧ (x.1, (-1 : ℝ)) ∉ slotOpenDisc m₀}
  let B : Set (ℂ × ℝ) := {x | x.2 = -‖x.1‖ - 1 / 2 ∧ ‖x.1‖ ≤ 1 / 2}
  have hA : ContinuousOn (poleMap m₀) A := by
    refine (((continuousOn_const (c := I)).mul (continuous_fst.continuousOn.add
      (continuousOn_const (c := slotPole m₀)))).div (continuousOn_const.sub
        continuous_fst.continuousOn) fun x hx e => hx.2 ?_).congr fun x hx => poleMap_bottom hx.1
    rw [← sub_eq_zero.1 e]
    exact slotPole_mem m₀
  have hB : ContinuousOn (poleMap m₀) B := by
    refine (ContinuousOn.div (Continuous.continuousOn (f := fun x : ℂ × ℝ =>
      I * (1 + 4 * slotPole m₀ * conj x.1)) (by fun_prop)) (Continuous.continuousOn
        (f := fun x : ℂ × ℝ => 4 * slotPole m₀ * conj x.1 - 1) (by fun_prop))
      fun x hx => side_denom_ne_zero hx.2).congr fun x hx => poleMap_side hx.1 hx.2
  have hAc : IsClosed A := by
    simp only [A, slotOpenDisc, mem_ofPred_eq, true_and, not_lt]
    exact (isClosed_eq continuous_snd continuous_const).inter
      (isClosed_le continuous_const (continuous_fst.sub continuous_const).norm)
  have hBc : IsClosed B := (isClosed_eq continuous_snd
    (continuous_fst.norm.neg.sub continuous_const)).inter
    (isClosed_le continuous_fst.norm continuous_const)
  refine ((hA.union_of_isClosed hB hAc hBc).mono ?_) x hx
  rintro x ⟨hx, hd⟩
  obtain ⟨h1, h2 | h2⟩ := mem_cone_cases hx
  · exact .inl ⟨h2, by rw [← h2]; exact hd⟩
  · exact .inr ⟨h2, h1⟩

/-! ### The slot circles in the plane -/

/-- The equation of the circle of the slot `m` in the plane; negative on the open disc. -/
def slotForm (m₀ m : Fin 4) (v : ℂ) : ℝ :=
  normSq (slotPole m₀ * (v - I) - slotPoint m 0 * (v + I)) - (4 / 75) ^ 2 * normSq (v + I)

theorem slotForm_poleMap {x : ℂ × ℝ} (hx : x ∈ coneBoundaryModel false)
    (hne : x ≠ (slotPole m₀, -1)) (m : Fin 4) :
    (slotForm m₀ m (poleMap m₀ x) < 0 ↔ x ∈ slotOpenDisc m) ∧
      (slotForm m₀ m (poleMap m₀ x) = 0 ↔ x ∈ slotCircle m) := by
  obtain ⟨h1, h2⟩ := mem_cone_cases hx
  set c := slotPoint m 0
  set P := slotPole m₀ with hP
  have hPpos : 0 < normSq P := normSq_pos.2 (slotPole_ne_zero m₀)
  by_cases hb : x.2 = -1
  · have hd := sub_slotPole_ne_zero hne hb
    have e : slotForm m₀ m (poleMap m₀ x) =
        4 * normSq P / normSq (P - x.1) * (‖x.1 - c‖ ^ 2 - (4 / 75) ^ 2) := by
      rw [slotForm, poleMap_bottom hb, ← hP]
      have e1 : I * (x.1 + P) / (P - x.1) + I = 2 * I * P / (P - x.1) := by
        rw [div_add' _ _ _ hd]; ring
      have e2 : P * (I * (x.1 + P) / (P - x.1) - I) - c * (I * (x.1 + P) / (P - x.1) + I) =
          2 * I * P * (x.1 - c) / (P - x.1) := by
        rw [e1, div_sub' hd]; ring
      rw [e2, e1, ← Complex.normSq_eq_norm_sq]
      simp only [map_div₀, map_mul, normSq_I, normSq_ofNat]
      ring
    have hpos : 0 < 4 * normSq P / normSq (P - x.1) :=
      div_pos (by linarith) (normSq_pos.2 hd)
    have hn := norm_nonneg (x.1 - c)
    constructor
    · rw [e]
      refine ⟨fun h => ⟨hb, ?_⟩, fun h => ?_⟩
      · by_contra hh
        have := mul_nonneg hpos.le (sub_nonneg.2 (pow_le_pow_left₀ (by norm_num) (not_lt.1 hh) 2))
        linarith
      · exact mul_neg_of_pos_of_neg hpos (sub_neg.2 (pow_lt_pow_left₀ h.2 hn two_ne_zero))
    · rw [e, mul_eq_zero, or_iff_right hpos.ne', sub_eq_zero,
        sq_eq_sq₀ hn (by norm_num)]
      exact ⟨fun h => ⟨hb, h⟩, fun h => h.2⟩
  · have h2 := h2.resolve_left hb
    have hd := side_denom_ne_zero (m₀ := m₀) h1
    have hD := normSq_pos.2 hd
    rw [← hP] at hd hD
    have e : slotForm m₀ m (poleMap m₀ x) = 4 * normSq P / normSq (4 * P * conj x.1 - 1) *
        (‖1 - 4 * c * conj x.1‖ ^ 2 - (4 / 75 * (4 * ‖x.1‖)) ^ 2) := by
      rw [slotForm, poleMap_side h2 h1, ← hP]
      have e1 : I * (1 + 4 * P * conj x.1) / (4 * P * conj x.1 - 1) + I =
          8 * I * P * conj x.1 / (4 * P * conj x.1 - 1) := by
        rw [div_add' _ _ _ hd]; ring
      have e2 : P * (I * (1 + 4 * P * conj x.1) / (4 * P * conj x.1 - 1) - I) -
          c * (I * (1 + 4 * P * conj x.1) / (4 * P * conj x.1 - 1) + I) =
          2 * I * P * (1 - 4 * c * conj x.1) / (4 * P * conj x.1 - 1) := by
        rw [e1, div_sub' hd]; ring
      rw [e2, e1, ← Complex.normSq_eq_norm_sq]
      simp only [map_div₀, map_mul, normSq_I, normSq_ofNat, normSq_conj]
      rw [Complex.normSq_eq_norm_sq x.1]
      ring
    have hlow : 1 / 3 ≤ ‖1 - 4 * c * conj x.1‖ := by
      refine le_trans ?_ (norm_sub_norm_le _ _)
      rw [norm_one, norm_mul, norm_mul, Complex.norm_conj, norm_slotPoint_zero,
        Complex.norm_ofNat]
      linarith
    have hpos : 0 < slotForm m₀ m (poleMap m₀ x) := by
      rw [e]
      exact mul_pos (div_pos (by linarith) hD) (sub_pos.2 (pow_lt_pow_left₀
        (lt_of_lt_of_le (by linarith [norm_nonneg x.1]) hlow) (by positivity) two_ne_zero))
    exact ⟨iff_of_false hpos.not_gt fun h => hb h.1, iff_of_false hpos.ne' fun h => hb h.1⟩

/-- The centre of a slot turned so that the pole is on the positive real axis, scaled by the radius
of the orthogonal circle. -/
def slotTurnedCentre (m₀ m : Fin 4) : ℂ := slotPole m₀ * conj (slotPoint m 0)

/-- The centre on the axis of a slot circle in the plane. -/
def axisCentre (m₀ m : Fin 4) : ℝ :=
  (slotTurnedCentre m₀ m).im / (orthoSq - (slotTurnedCentre m₀ m).re)

/-- The radius of a slot circle in the plane. -/
def axisRadius (m₀ m : Fin 4) : ℝ :=
  orthoRadius * (4 / 75) / |orthoSq - (slotTurnedCentre m₀ m).re|

theorem axisRadius_pos_of_ne {m₀ m : Fin 4}
    (h : orthoSq - (slotTurnedCentre m₀ m).re ≠ 0) : 0 < axisRadius m₀ m :=
  div_pos (by linarith [orthoRadius_bounds.1]) (abs_pos.2 h)

theorem slotForm_eq (m₀ m : Fin 4) (v : ℂ) :
    slotForm m₀ m v = 2 * ((orthoSq - (slotTurnedCentre m₀ m).re) * ‖v‖ ^ 2 -
      2 * (slotTurnedCentre m₀ m).im * v.re + (orthoSq + (slotTurnedCentre m₀ m).re)) := by
  have hp : normSq (slotPole m₀) = orthoSq := by
    rw [Complex.normSq_eq_norm_sq, norm_slotPole, orthoRadius_sq]
  have hc := normSq_slotPoint_zero m
  have hq : orthoSq = 1 / 9 - (4 / 75) ^ 2 := by norm_num [orthoSq]
  rw [slotForm, slotTurnedCentre, ← Complex.normSq_eq_norm_sq]
  generalize slotPole m₀ = p at *
  generalize slotPoint m 0 = c at *
  simp only [normSq_apply, mul_re, mul_im, sub_re, sub_im, add_re, add_im, I_re, I_im, conj_re,
    conj_im] at *
  rw [hq] at *
  linear_combination ((v.re ^ 2 + v.im ^ 2 + 1) - 2 * v.im) * hp +
    ((v.re ^ 2 + v.im ^ 2 + 1) + 2 * v.im) * hc

/-- The slot circles in the plane are round circles about real points. -/
theorem slotForm_eq_dist (m₀ m : Fin 4)
    (h : orthoSq - (slotTurnedCentre m₀ m).re ≠ 0) (v : ℂ) :
    slotForm m₀ m v = 2 * (orthoSq - (slotTurnedCentre m₀ m).re) *
      (‖v - (axisCentre m₀ m : ℂ)‖ ^ 2 - axisRadius m₀ m ^ 2) := by
  have hp : normSq (slotTurnedCentre m₀ m) = orthoSq * (1 / 9) := by
    rw [slotTurnedCentre, map_mul, normSq_conj, normSq_slotPoint_zero,
      Complex.normSq_eq_norm_sq, norm_slotPole, orthoRadius_sq]
  have hq : orthoSq = 1 / 9 - (4 / 75) ^ 2 := by norm_num [orthoSq]
  rw [slotForm_eq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, axisCentre,
    axisRadius, div_pow, sq_abs, mul_pow, orthoRadius_sq]
  generalize slotTurnedCentre m₀ m = a at *
  simp only [normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero] at *
  field_simp
  rw [hq] at *
  linear_combination -5625 * hp

theorem slotTurnedCentre_self (m₀ : Fin 4) :
    slotTurnedCentre m₀ m₀ = ((orthoRadius / 3 : ℝ) : ℂ) := by
  rw [slotTurnedCentre, slotPole, mul_assoc, Complex.mul_conj, normSq_slotPoint_zero]
  push_cast
  ring

/-- The first slot circle is about `0`, its disc outside. -/
theorem first_slot_sign (m₀ : Fin 4) :
    orthoSq - (slotTurnedCentre m₀ m₀).re < 0 ∧ axisCentre m₀ m₀ = 0 := by
  rw [axisCentre, slotTurnedCentre_self, ofReal_re, ofReal_im, ← orthoRadius_sq]
  exact ⟨by nlinarith [orthoRadius_bounds.1, orthoRadius_bounds.2], zero_div _⟩

/-- Every other slot disc is inside its circle. -/
theorem other_slot_sign {m : Fin 4} (h : m ≠ m₀) :
    0 < orthoSq - (slotTurnedCentre m₀ m).re := by
  by_contra hn
  have hp := slotPole_mem m₀
  refine h (eq_of_mem_slotDisc (x := (slotPole m₀, (-1 : ℝ))) ⟨rfl, ?_⟩
    (slotOpenDisc_subset _ hp))
  refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
  show ‖slotPole m₀ - slotPoint m 0‖ ^ 2 ≤ _
  rw [← Complex.normSq_eq_norm_sq, normSq_sub, normSq_slotPoint_zero,
    Complex.normSq_eq_norm_sq, norm_slotPole, orthoRadius_sq, ← slotTurnedCentre]
  have hq : orthoSq = 1 / 9 - (4 / 75) ^ 2 := by norm_num [orthoSq]
  linarith [not_lt.1 hn]

theorem slotForm_first (v : ℂ) :
    (0 ≤ slotForm m₀ m₀ v ↔ ‖v‖ ≤ axisRadius m₀ m₀) ∧
      (slotForm m₀ m₀ v = 0 ↔ ‖v‖ = axisRadius m₀ m₀) := by
  obtain ⟨h, hc⟩ := first_slot_sign m₀
  have hr := axisRadius_pos_of_ne h.ne
  rw [slotForm_eq_dist m₀ m₀ h.ne, hc, ofReal_zero, sub_zero]
  constructor
  · rw [← sq_le_sq₀ (norm_nonneg v) hr.le]
    constructor <;> intro <;> nlinarith
  · rw [mul_eq_zero, or_iff_right (by linarith), sub_eq_zero, sq_eq_sq₀ (norm_nonneg v) hr.le]

theorem slotForm_other {m : Fin 4} (hm : m ≠ m₀) (v : ℂ) :
    (0 ≤ slotForm m₀ m v ↔ axisRadius m₀ m ≤ ‖v - (axisCentre m₀ m : ℂ)‖) ∧
      (slotForm m₀ m v = 0 ↔ ‖v - (axisCentre m₀ m : ℂ)‖ = axisRadius m₀ m) := by
  have h := other_slot_sign hm
  have hr := axisRadius_pos_of_ne h.ne'
  rw [slotForm_eq_dist m₀ m h.ne']
  constructor
  · rw [← sq_le_sq₀ hr.le (norm_nonneg _)]
    constructor <;> intro <;> nlinarith
  · rw [mul_eq_zero, or_iff_right (by linarith), sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) hr.le]

/-- A real point is in at most one slot disc. -/
theorem eq_of_slotForm_nonpos {m n : Fin 4} {t : ℝ} (hm : slotForm m₀ m t ≤ 0)
    (hn : slotForm m₀ n t ≤ 0) : m = n := by
  have hv : (t : ℂ) + I ≠ 0 := fun e => by simpa using congrArg Complex.im e
  have key : ∀ k, slotForm m₀ k t ≤ 0 →
      (slotPole m₀ * ((t : ℂ) - I) / ((t : ℂ) + I), (-1 : ℝ)) ∈ slotDisc k := fun k hk => by
    refine ⟨rfl, (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_⟩
    dsimp only
    rw [div_sub' hv, mul_comm ((t : ℂ) + I), ← Complex.normSq_eq_norm_sq, map_div₀,
      div_le_iff₀ (normSq_pos.2 hv)]
    rw [slotForm] at hk
    linarith
  exact eq_of_mem_slotDisc (key m hm) (key n hn)

/-- The ends of the interval of another slot are inside the first circle. -/
theorem axis_mem {m : Fin 4} (hm : m ≠ m₀) :
    -axisRadius m₀ m₀ < axisCentre m₀ m - axisRadius m₀ m ∧
      axisCentre m₀ m + axisRadius m₀ m < axisRadius m₀ m₀ := by
  have hr := axisRadius_pos_of_ne (other_slot_sign hm).ne'
  have key : ∀ t : ℝ, |t - axisCentre m₀ m| = axisRadius m₀ m → |t| < axisRadius m₀ m₀ := by
    intro t ht
    by_contra hn
    refine hm (eq_of_slotForm_nonpos (m₀ := m₀) (t := t) ?_ ?_)
    · exact ((slotForm_other hm _).2.2 (by
        rw [← ofReal_sub, norm_real, Real.norm_eq_abs, ht])).le
    · by_contra h
      have h1 := (slotForm_first _).1.1 (not_le.1 h).le
      rw [norm_real, Real.norm_eq_abs] at h1
      exact (not_le.1 h).ne' ((slotForm_first _).2.2 (by
        rw [norm_real, Real.norm_eq_abs]; linarith))
  exact ⟨(abs_lt.1 (key _ (by rw [sub_right_comm, sub_self, zero_sub, abs_neg,
      abs_of_pos hr]))).1,
    (abs_lt.1 (key _ (by rw [add_sub_cancel_left, abs_of_pos hr]))).2⟩

/-- The intervals of two slots are apart, in the order of their centres. -/
theorem axis_lt {m n : Fin 4} (hm : m ≠ m₀) (hn : n ≠ m₀) (hne : m ≠ n)
    (hle : axisCentre m₀ m ≤ axisCentre m₀ n) :
    axisCentre m₀ m + axisRadius m₀ m < axisCentre m₀ n - axisRadius m₀ n := by
  by_contra h
  have hrm := axisRadius_pos_of_ne (other_slot_sign hm).ne'
  have hrn := axisRadius_pos_of_ne (other_slot_sign hn).ne'
  set t := max (axisCentre m₀ m) (axisCentre m₀ n - axisRadius m₀ n)
  refine hne (eq_of_slotForm_nonpos (m₀ := m₀) (t := t) ?_ ?_) <;> refine not_lt.1 fun hpos => ?_
  · have h1 := (slotForm_other hm _).1.1 hpos.le
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonneg (by simp [t])] at h1
    have : t = axisCentre m₀ m + axisRadius m₀ m :=
      le_antisymm (max_le (by linarith) (not_lt.1 h)) (by linarith)
    exact hpos.ne' ((slotForm_other hm _).2.2 (by
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs, this, add_sub_cancel_left, abs_of_pos hrm]))
  · have h1 := (slotForm_other hn _).1.1 hpos.le
    have h2 : t ≤ axisCentre m₀ n := max_le hle (by linarith)
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)] at h1
    have : t = axisCentre m₀ n - axisRadius m₀ n :=
      le_antisymm (by linarith) (le_max_right _ _)
    exact hpos.ne' ((slotForm_other hn _).2.2 (by
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs, this, sub_right_comm, sub_self, zero_sub,
        abs_neg, abs_of_pos hrn]))

/-! ### The chart -/

/-- A bijection of the plane that stretches one closed side of a circle onto that side of another
carries the other closed side onto the other one and the circle onto the circle.  The sign `s` is
`1` for the outside and `-1` for the inside. -/
theorem side_stretch {T : ℂ ≃ₜ ℂ} {a a' : ℂ} {R R' s : ℝ} (hR : 0 < R) (hR' : 0 < R') (hs : s ≠ 0)
    (h : ∀ z, 0 ≤ s * (‖z - a‖ - R) → T z = a' + (R' / R : ℝ) * (z - a)) (z : ℂ) :
    (s * (‖T z - a'‖ - R') ≤ 0 ↔ s * (‖z - a‖ - R) ≤ 0) ∧
      (‖T z - a'‖ = R' ↔ ‖z - a‖ = R) := by
  have hval : ∀ w, 0 ≤ s * (‖w - a‖ - R) →
      s * (‖T w - a'‖ - R') = R' / R * (s * (‖w - a‖ - R)) := fun w hw => by
    rw [h w hw, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  have key : 0 ≤ s * (‖T z - a'‖ - R') → 0 ≤ s * (‖z - a‖ - R) := fun hz => by
    set w := a + (R / R' : ℝ) * (T z - a') with hw
    have hwn : s * (‖w - a‖ - R) = R / R' * (s * (‖T z - a'‖ - R')) := by
      rw [hw, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
      field_simp
    have hw0 : 0 ≤ s * (‖w - a‖ - R) := hwn ▸ mul_nonneg (by positivity) hz
    have : T w = T z := by
      rw [h w hw0, hw, add_sub_cancel_left, ← mul_assoc, ← ofReal_mul, div_mul_div_comm,
        mul_comm R' R, div_self (by positivity), ofReal_one, one_mul, add_sub_cancel]
    rwa [← T.injective this]
  have hpos : 0 < R' / R := by positivity
  refine ⟨⟨fun hz => not_lt.1 fun hlt => ?_, fun hz => not_lt.1 fun hlt => ?_⟩,
    fun hz => ?_, fun hz => ?_⟩
  · exact absurd (hval z hlt.le ▸ mul_pos hpos hlt) hz.not_gt
  · have h1 := hval z (key hlt.le)
    linarith [mul_nonpos_iff.2 (.inl ⟨hpos.le, hz⟩ : _ ∨ R' / R ≤ 0 ∧ 0 ≤ s * (‖z - a‖ - R))]
  · have h1 := hval z (key (by simp [hz]))
    rw [hz, sub_self, mul_zero, eq_comm, mul_eq_zero, or_iff_right hpos.ne', mul_eq_zero,
      or_iff_right hs, sub_eq_zero] at h1
    exact h1
  · have h1 := hval z (by simp [hz])
    rw [hz, sub_self, mul_zero, mul_zero, mul_eq_zero, or_iff_right hs, sub_eq_zero] at h1
    exact h1

/-- **The chart.**  If the slots other than the first are listed along the axis, the boundary of
the cone less their discs and that of the first is the model with the given row of holes, circle
to circle, and the reflection is the conjugation. -/
theorem exists_slotChart {ι : Type*} {k : ℕ} (τ : Fin k ≃ ι) {p : ι → ℂ} {R : ℝ}
    (hreal : ∀ i, (p i).im = 0) (hrow : IsRow 0 R (fun i => (p (τ i)).re) fun _ => 1 / 2)
    (σ : Option ι → Fin 4) (hσ : Function.Injective σ) {S : Finset (Fin 4)}
    (hS : ∀ m, m ∈ S ↔ ∃ q, σ q = m)
    (hsort : ∀ i j : Fin k, i < j →
      axisCentre (σ none) (σ (some (τ i))) ≤ axisCentre (σ none) (σ (some (τ j)))) :
    ∃ e : slotHoles S ≃ₜ holeModel p R,
      (∀ q (x : slotHoles S), (e x : ℂ) ∈ rim p R q ↔ (x : ℂ × ℝ) ∈ slotCircle (σ q)) ∧
      ∀ x y : slotHoles S, (y : ℂ × ℝ) = coneFlip x → (e y : ℂ) = conj (e x : ℂ) := by
  set m₀ := σ none with hm₀
  have hne : ∀ i, σ (some i) ≠ m₀ := fun i e => Option.some_ne_none i (hσ e)
  obtain ⟨T, hT, hTo, hTi⟩ := exists_axial_map (a := 0) (R := axisRadius m₀ m₀)
    (c := fun i => axisCentre m₀ (σ (some (τ i)))) (ρ := fun i => axisRadius m₀ (σ (some (τ i))))
    ⟨axisRadius_pos_of_ne (first_slot_sign m₀).1.ne,
      fun i => axisRadius_pos_of_ne (other_slot_sign (hne _)).ne',
      fun i => by simpa using (axis_mem (hne _)).1, fun i => by simpa using (axis_mem (hne _)).2,
      fun i j hij => axis_lt (hne _) (hne _)
        (fun e => hij.ne (τ.injective (Option.some_injective _ (hσ e)))) (hsort i j hij)⟩ hrow
  have hR := hrow.radius_pos
  have hcmp : ∀ (q : Option ι) (v : ℂ),
      (0 ≤ slotForm m₀ (σ q) v ↔ q.elim (‖T v‖ ≤ R) fun i => 1 / 2 ≤ ‖T v - p i‖) ∧
        (slotForm m₀ (σ q) v = 0 ↔ T v ∈ rim p R q) := by
    rintro (_ | i) v
    · have h := side_stretch (a := 0) (a' := 0) (s := 1)
        (axisRadius_pos_of_ne (first_slot_sign m₀).1.ne) hR one_ne_zero (fun z hz => by
          simpa using hTo z (by simpa using hz)) v
      simp only [sub_zero, one_mul, sub_nonpos] at h
      rw [mem_rim]
      simp only [← hm₀, holeRimCentre, rimRadius, Option.elim_none, sub_zero]
      exact ⟨(slotForm_first v).1.trans h.1.symm, (slotForm_first v).2.trans h.2.symm⟩
    · obtain ⟨j, rfl⟩ := τ.surjective i
      have hp : ((p (τ j)).re : ℂ) = p (τ j) := Complex.ext (by simp) (by simp [hreal])
      have h := side_stretch (a := (axisCentre m₀ (σ (some (τ j))) : ℂ)) (a' := p (τ j)) (s := -1)
        (axisRadius_pos_of_ne (other_slot_sign (hne _)).ne') one_half_pos (by norm_num)
        (fun z hz => by simpa [hp] using hTi j z (by linarith)) v
      simp only [neg_one_mul, neg_nonpos, sub_nonneg] at h
      rw [mem_rim]
      simp only [holeRimCentre, rimRadius, Option.elim_some]
      exact ⟨(slotForm_other (hne _) v).1.trans h.1.symm,
        (slotForm_other (hne _) v).2.trans h.2.symm⟩
  have hmem : ∀ v, T v ∈ holeModel p R ↔ ∀ m ∈ S, 0 ≤ slotForm m₀ m v := fun v => by
    simp only [hS, forall_exists_index, forall_apply_eq_imp_iff]
    simp only [(hcmp _ v).1, Option.forall, Option.elim_none, Option.elim_some]
    rfl
  have hS0 : m₀ ∈ S := (hS _).2 ⟨none, rfl⟩
  have hpole : ∀ x : slotHoles S, (x : ℂ × ℝ) ≠ (slotPole m₀, -1) := fun x e =>
    x.2.2 m₀ hS0 (e ▸ slotPole_mem m₀)
  let E : slotHoles S ≃ holeModel p R :=
    { toFun := fun x => ⟨T (poleMap m₀ x), (hmem _).2 fun m hm =>
        not_lt.1 fun h => x.2.2 m hm ((slotForm_poleMap x.2.1 (hpole x) m).1.1 h)⟩
      invFun := fun v => ⟨poleInv m₀ (T.symm v), poleInv_mem _, fun m hm h => by
        have h1 := (slotForm_poleMap (poleInv_mem _) (poleMap_poleInv _).2 m).1.2 h
        rw [(poleMap_poleInv _).1] at h1
        exact absurd ((hmem _).1 (by rw [T.apply_symm_apply]; exact v.2) m hm) h1.not_ge⟩
      left_inv := fun x => Subtype.ext (by simp [poleInv_poleMap x.2.1 (hpole x)])
      right_inv := fun v => Subtype.ext (by simp [(poleMap_poleInv _).1]) }
  have : CompactSpace (slotHoles S) := isCompact_iff_compactSpace.1 (isCompact_slotHoles S)
  have hc : Continuous E := (T.continuous.comp_continuousOn ((continuousOn_poleMap (m₀ := m₀)).mono
    (t := slotHoles S) fun x hx => ⟨hx.1, hx.2 m₀ hS0⟩)).domRestrict.subtype_mk _
  refine ⟨hc.homeoOfEquivCompactToT2, fun q x => ?_, fun x y hy => ?_⟩
  · exact ((hcmp q _).2).symm.trans (slotForm_poleMap x.2.1 (hpole x) _).2
  · show T (poleMap m₀ y) = conj (T (poleMap m₀ x))
    rw [hy, poleMap_coneFlip x.2.1 (hpole x), hT.map_conj]

end Canon.CraneYetter

end
