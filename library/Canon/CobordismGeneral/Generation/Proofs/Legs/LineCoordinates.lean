import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisModel
import Canon.CobordismGeneral.Generation.Proofs.Data.BirthRowBound
import Canon.CobordismGeneral.Generation.Proofs.Models.FramingCoordinates

/-!
# Coordinates of constant data of a birth

Data with the shape of an axis of a birth, moving continuously over a simplex, have linear
coordinates moving continuously in which the time before the last is the coordinate of the axis,
the earlier rows are the coordinates before it moved along the axis, and the form has the axis in
its kernel, is negative on the coordinates before it and positive on those after it.

## Main definitions

* `CobordismGeneral.Generation.IsLineCoordinates`: what is asked of the coordinates.

## Main results

* `CobordismGeneral.Generation.exists_line_coordinates`: the coordinates.
-/

open Matrix Function Set

noncomputable section

namespace CobordismGeneral.Generation

variable {j l : ℕ} {p : Fin (j + 2)}

/-- The value of a coordinate before the correction along the axis: after the axis the product with
a vector orthogonal to the framing, up to it the row, and without a row the product with the
label. -/
def linePart (M : Coord (j + 2) →L[ℝ] Coord (j + 2)) (T : Coord (j + 2) →L[ℝ] Coord (j + 1))
    (L : Fin (j + 2) → Coord (j + 2)) (i : Fin (j + 2)) (u : Coord (j + 2)) : ℝ :=
  if p < i then M (Pi.single i 1) ⬝ᵥ u
  else if hr : (p : ℕ) ≤ j + i ∧ j + i - p < j + 1 then T u ⟨j + i - p, hr.2⟩
  else L i ⬝ᵥ u

/-- The coordinates of a point: the time before the last on the axis, the others corrected along
it. -/
def lineMap (B : FramingSpace ((p : ℕ) + 1) (j + 2)) (M : Coord (j + 2) →L[ℝ] Coord (j + 2))
    (T : Coord (j + 2) →L[ℝ] Coord (j + 1)) (L : Fin (j + 2) → Coord (j + 2)) :
    Coord (j + 2) →L[ℝ] Coord (j + 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u i ↦ if i = p then T u (Fin.last j) else linePart (p := p) M T L i u -
        linePart (p := p) M T L i (B.1 (Fin.last (p : ℕ))) /
          (B.1 (Fin.last (p : ℕ)) ⬝ᵥ B.1 (Fin.last (p : ℕ))) * T u (Fin.last j)
      map_add' := fun u v ↦ funext fun i ↦ by
        simp only [Pi.add_apply]
        split_ifs
        · simp
        · simp only [linePart]
          split_ifs <;> simp [dotProduct_add] <;> ring
      map_smul' := fun c u ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs
        · simp
        · simp only [linePart]
          split_ifs <;> simp [dotProduct_smul] <;> ring }

namespace IsAxisShape

variable {B : FramingSpace ((p : ℕ) + 1) (j + 2)} {T : Coord (j + 2) →L[ℝ] Coord (j + 1)}
  {H : Coord (j + 2) →L[ℝ] Coord (j + 2) →L[ℝ] ℝ} {L : Fin (j + 2) → Coord (j + 2)}
  {M : Coord (j + 2) →L[ℝ] Coord (j + 2)}

/-- The coordinate of the axis. -/
theorem lineMap_axis (u : Coord (j + 2)) : lineMap B M T L u p = T u (Fin.last j) := by
  simp [lineMap]

/-- A coordinate before the axis with a row. -/
theorem lineMap_row (u : Coord (j + 2)) {e : Fin (j + 1)} (he : (e : ℕ) < j)
    (hep : j ≤ (e : ℕ) + p) :
    lineMap B M T L u ⟨e + p - j, by omega⟩ = T u e - rowTilt B T e * T u (Fin.last j) := by
  have hne : (⟨e + p - j, by omega⟩ : Fin (j + 2)) ≠ p := Fin.ne_of_val_ne (by simp only; omega)
  have hlt : ¬ p < (⟨e + p - j, by omega⟩ : Fin (j + 2)) := by
    simp only [Fin.lt_def]
    omega
  have hr : ∀ v, linePart (p := p) M T L (⟨e + p - j, by omega⟩ : Fin (j + 2)) v = T v e :=
    fun v ↦ by
      simp only [linePart, if_neg hlt]
      rw [dif_pos ⟨by omega, by omega⟩]
      exact congrArg (T v) (Fin.ext (by simp only; omega))
  simp [lineMap, hne, hr, rowTilt]

variable (h : IsAxisShape B T H L)
include h

/-- Along the last vector only the coordinate of the axis is not zero. -/
theorem lineMap_framing :
    lineMap B M T L (B.1 (Fin.last (p : ℕ))) =
      (B.1 (Fin.last (p : ℕ)) ⬝ᵥ B.1 (Fin.last (p : ℕ))) • Pi.single p 1 := by
  funext i
  rcases eq_or_ne i p with rfl | hi
  · rw [lineMap_axis, h.rows_last_framing]
    simp
  · have hb := (dotProduct_self_framing_pos B (Fin.last (p : ℕ))).ne'
    simp [lineMap, hi, h.rows_last_framing, div_mul_cancel₀ _ hb]

variable (h0 : ∀ r : Fin (j + 1), (r : ℕ) + ((p : ℕ) + 1) < j + 1 → ∀ v, T v r = 0)
include h0

/-- Where the coordinates up to the axis vanish the form is positive. -/
theorem pos_of_lineMap {u : Coord (j + 2)} (hu : u ≠ 0)
    (hc : ∀ i, i ≤ p → lineMap B M T L u i = 0) : 0 < H u u := by
  have hX : T u (Fin.last j) = 0 := (lineMap_axis u).symm.trans (hc p le_rfl)
  have hT : T u = 0 := funext fun e ↦ by
    rcases (Nat.le_of_lt_succ e.isLt).lt_or_eq with he | he
    · by_cases hep : j ≤ (e : ℕ) + p
      · have := hc ⟨e + p - j, by omega⟩ (by simp only [Fin.le_def]; omega)
        rwa [lineMap_row u he hep, hX, mul_zero, sub_zero] at this
      · exact h0 e (by omega) u
    · rw [show e = Fin.last j from Fin.ext he, hX]
      rfl
  by_contra hle
  refine (h.slope u hu (not_lt.1 hle) (fun i hi ↦ ?_) (Or.inl fun r _ ↦ by
    rw [hT, Pi.zero_apply])).ne' (by rw [hT, zero_dotProduct])
  induction i using Fin.lastCases with
  | last => simp only [Fin.val_last] at hi; omega
  | cast i =>
    simp only [Fin.val_castSucc] at hi
    rw [alignedRows_castSucc, dotProduct_frameProjection,
      frameProjection_eq_self B.2 (by omega) u]
    have := hc (labelIndex B i.castSucc) (by simp [Fin.le_def, i.isLt.le])
    have hne : labelIndex B i.castSucc ≠ p := Fin.ne_of_val_ne (by simp [i.isLt.ne])
    simp only [lineMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      if_neg hne, linePart, hX, mul_zero, sub_zero] at this
    rwa [if_neg (by simp [Fin.lt_def, i.isLt.le]), dif_neg (by simp; omega)] at this

variable (hM : Bijective M)
  (hrow : ∀ w a, B.1 a ⬝ᵥ M w = w (Fin.castLE B.le a))
  (hfree : ∀ w, (∀ a, w (Fin.castLE B.le a) = 0) → frameProjection B.1 (M w) = 0)
include hM hrow hfree

omit h h0 in
/-- Where the coordinates after the axis vanish a point across the axis is in the span of the
framing. -/
theorem frameProjection_of_lineMap {u : Coord (j + 2)} (hX : T u (Fin.last j) = 0)
    (hc : ∀ i, p < i → lineMap B M T L u i = 0) : frameProjection B.1 u = u := by
  obtain ⟨w, hw⟩ := hM.2 (u - frameProjection B.1 u)
  have hlow : ∀ i, i ≤ p → w i = 0 := fun i hi ↦ by
    have e := hrow w ⟨i, Nat.lt_succ_of_le hi⟩
    rw [hw, dotProduct_sub, ← dotProduct_frameProjection, frameProjection_framing B.2,
      sub_self] at e
    exact e.symm
  have hsum : u - frameProjection B.1 u = ∑ i, w i • M (Pi.single i 1) := by
    rw [← hw]
    conv_lhs => rw [pi_eq_sum_univ' w]
    simp only [map_sum, map_smul]
  have hzero : (u - frameProjection B.1 u) ⬝ᵥ (u - frameProjection B.1 u) = 0 := by
    conv_lhs => enter [1]; rw [hsum]
    rw [sum_dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases le_or_gt i p with hi | hi
    · rw [hlow i hi, zero_smul, zero_dotProduct]
    · have e := hc i hi
      simp only [lineMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        if_neg hi.ne', linePart, if_pos hi, hX, mul_zero, sub_zero] at e
      have hP : frameProjection B.1 (M (Pi.single i 1)) = 0 := hfree _ fun a ↦
        Pi.single_eq_of_ne (Fin.ne_of_val_ne (by
          simp only [Fin.val_castLE]
          exact (Nat.lt_of_lt_of_le a.isLt hi).ne)) _
      rw [smul_dotProduct, dotProduct_sub, e, ← dotProduct_frameProjection, hP, zero_dotProduct,
        sub_zero, smul_zero]
  exact (sub_eq_zero.1 (dotProduct_self_eq_zero.1 hzero)).symm

omit h0 in
/-- Where the coordinates from the axis on vanish the form is negative. -/
theorem neg_of_lineMap {u : Coord (j + 2)} (hu : u ≠ 0)
    (hc : ∀ i, p ≤ i → lineMap B M T L u i = 0) : H u u < 0 := by
  have hX : T u (Fin.last j) = 0 := (lineMap_axis u).symm.trans (hc p le_rfl)
  have hfix := frameProjection_of_lineMap (T := T) (L := L) hM hrow hfree hX
    fun i hi ↦ hc i hi.le
  refine lt_of_le_of_ne (h.nonpos_of_fixed hfix) fun e ↦ hu ?_
  have hx : frameProjection (initVectors B) u = 0 := by
    by_contra hx
    rw [h.apply_self, hfix, sub_self, map_zero, add_zero] at e
    exact (h.neg u hx).ne e
  have hu' := h.frameProjection_eq u
  rw [hfix, hx, zero_add] at hu'
  rw [hu', map_smul, Pi.smul_apply, h.rows_last_framing, smul_eq_mul] at hX
  rw [hu', (mul_eq_zero.1 hX).resolve_right
    (dotProduct_self_framing_pos B (Fin.last (p : ℕ))).ne', zero_smul]

/-- The coordinates are coordinates. -/
theorem bijective_lineMap : Bijective (lineMap B M T L) := by
  have hinj : Injective (lineMap B M T L) := (injective_iff_map_eq_zero _).2 fun u hu ↦ by
    by_contra hne
    have hc : ∀ i, lineMap B M T L u i = 0 := fun i ↦ congrFun hu i
    have := h.pos_of_lineMap h0 hne fun i _ ↦ hc i
    exact (h.neg_of_lineMap hM hrow hfree hne fun i _ ↦ hc i).not_gt this
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (lineMap B M T L : Coord (j + 2) →ₗ[ℝ] Coord (j + 2)))).1 hinj⟩

end IsAxisShape

/-- Coordinates of constant data over a simplex: continuous, with the rows as the coordinates up
to the axis moved along it, and the form with a fold along it. -/
structure IsLineCoordinates (B : Canon.TopologicalSimplex l → FramingSpace ((p : ℕ) + 1) (j + 2))
    (T : Canon.TopologicalSimplex l → Coord (j + 2) →L[ℝ] Coord (j + 1))
    (H : Canon.TopologicalSimplex l → Coord (j + 2) →L[ℝ] Coord (j + 2) →L[ℝ] ℝ)
    (E : Canon.TopologicalSimplex l → Coord (j + 2) →L[ℝ] Coord (j + 2)) : Prop where
  /-- The coordinates move continuously. -/
  continuous : Continuous E
  /-- They are coordinates. -/
  bijective : ∀ s, Bijective (E s)
  /-- The rows are the coordinates up to the axis moved along it. -/
  rows : ∀ s w e, T s (E s w) e = axisRows p w e +
    if e = Fin.last j then 0 else rowTilt (B s) (T s) e * w p
  /-- The axis is in the kernel of the form. -/
  kernel : ∀ s v, H s (E s (Pi.single p 1)) v = 0
  /-- The form is negative on the coordinates before the axis. -/
  neg : ∀ s w, w ≠ 0 → (∀ i, p ≤ i → w i = 0) → H s (E s w) (E s w) < 0
  /-- The form is positive on the coordinates after it. -/
  pos : ∀ s w, w ≠ 0 → (∀ i, i ≤ p → w i = 0) → 0 < H s (E s w) (E s w)

/-- **Coordinates of constant data**: continuous coordinates over a simplex, in which the rows are
the coordinates up to the axis moved along it and the form has a fold. -/
theorem exists_line_coordinates
    (B : C(Canon.TopologicalSimplex l, FramingSpace ((p : ℕ) + 1) (j + 2)))
    {T : Canon.TopologicalSimplex l → Coord (j + 2) →L[ℝ] Coord (j + 1)}
    {H : Canon.TopologicalSimplex l → Coord (j + 2) →L[ℝ] Coord (j + 2) →L[ℝ] ℝ}
    {L : Canon.TopologicalSimplex l → Fin (j + 2) → Coord (j + 2)}
    (hT : Continuous T) (hL : Continuous L) (h : ∀ s, IsAxisShape (B s) (T s) (H s) (L s))
    (h0 : ∀ r : Fin (j + 1), (r : ℕ) + ((p : ℕ) + 1) < j + 1 → ∀ s v, T s v r = 0) :
    ∃ E, IsLineCoordinates B T H E := by
  have hp : (p : ℕ) + 1 ≤ j + 2 := p.isLt
  obtain ⟨M, hMc, hM⟩ := exists_framing_coordinates B hp
  set Φ := fun s ↦ lineMap (B s) (M s) (T s) (L s) with hΦ
  have hbij : ∀ s, Bijective (Φ s) := fun s ↦
    (h s).bijective_lineMap (fun r hr v ↦ h0 r hr s v) (hM s).1 (hM s).2.1 (hM s).2.2.1
  have hb : Continuous fun s ↦ (B s).1 (Fin.last (p : ℕ)) :=
    (continuous_apply _).comp (continuous_subtype_val.comp B.continuous)
  have hΦc : Continuous Φ := continuous_clm_apply.2 fun u ↦ continuous_pi fun i ↦ by
    have hpart : ∀ {v : Canon.TopologicalSimplex l → Coord (j + 2)}, Continuous v →
        Continuous fun s ↦ linePart (p := p) (M s) (T s) (L s) i (v s) := fun {v} hv ↦ by
      simp only [linePart]
      split_ifs with h₁ h₂
      · exact (hMc.clm_apply continuous_const).dotProduct hv
      · exact (continuous_apply _).comp (hT.clm_apply hv)
      · exact ((continuous_apply i).comp hL).dotProduct hv
    have hlast : Continuous fun s ↦ T s u (Fin.last j) :=
      (continuous_apply _).comp (hT.clm_apply continuous_const)
    simp only [hΦ, lineMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact hlast
    · exact (hpart continuous_const).sub (((hpart hb).div (hb.dotProduct hb) fun s ↦
        (dotProduct_self_framing_pos (B s) _).ne').mul hlast)
  have hunit : ∀ s, IsUnit (Φ s) := fun s ↦ ContinuousLinearMap.isUnit_iff_bijective.2 (hbij s)
  have hprop : ∀ s, Bijective ⇑(Ring.inverse (Φ s)) ∧
      (∀ w e, T s (Ring.inverse (Φ s) w) e = axisRows p w e +
        if e = Fin.last j then 0 else rowTilt (B s) (T s) e * w p) ∧
      (∀ v, H s (Ring.inverse (Φ s) (Pi.single p 1)) v = 0) ∧
      (∀ w, w ≠ 0 → (∀ i, p ≤ i → w i = 0) →
        H s (Ring.inverse (Φ s) w) (Ring.inverse (Φ s) w) < 0) ∧
      ∀ w, w ≠ 0 → (∀ i, i ≤ p → w i = 0) →
        0 < H s (Ring.inverse (Φ s) w) (Ring.inverse (Φ s) w) := fun s ↦ by
    have hinv : ∀ w, Φ s (Ring.inverse (Φ s) w) = w := fun w ↦
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hunit s)) w
    have hinv' : ∀ w, Ring.inverse (Φ s) (Φ s w) = w := fun w ↦
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hunit s)) w
    have hne : ∀ w, w ≠ 0 → Ring.inverse (Φ s) w ≠ 0 := fun w hw e ↦ hw (by
      rw [← hinv w, e, map_zero])
    refine ⟨⟨fun w w' e ↦ by simpa [hinv] using congrArg (Φ s) e,
        fun w ↦ ⟨Φ s w, hinv' w⟩⟩, fun w e ↦ ?_, fun v ↦ ?_, fun w hw hc ↦ ?_, fun w hw hc ↦ ?_⟩
    · set u := Ring.inverse (Φ s) w
      have hw : lineMap (B s) (M s) (T s) (L s) u = w := hinv w
      have hwp : T s u (Fin.last j) = w p := by rw [← IsAxisShape.lineMap_axis, hw]
      rcases eq_or_ne e (Fin.last j) with rfl | he
      · rw [if_pos rfl, add_zero, axisRows_last, hwp]
      have he' : (e : ℕ) < j := Fin.val_lt_last he
      rw [if_neg he]
      by_cases hep : j ≤ (e : ℕ) + p
      · have := IsAxisShape.lineMap_row (B := B s) (M := M s) (T := T s) (L := L s) u he' hep
        rw [hw, hwp] at this
        rw [axisRows_apply_of_le _ _ hep, this]
        ring
      · rw [axisRows_apply_of_lt _ _ (not_le.1 hep), h0 e (by omega) s u, rowTilt,
          h0 e (by omega) s _, zero_div, zero_mul, add_zero]
    · have e : Ring.inverse (Φ s) (Pi.single p 1) =
          ((B s).1 (Fin.last (p : ℕ)) ⬝ᵥ (B s).1 (Fin.last (p : ℕ)))⁻¹ •
            (B s).1 (Fin.last (p : ℕ)) := by
        refine (hbij s).1 ?_
        rw [hinv, map_smul, show Φ s ((B s).1 (Fin.last (p : ℕ))) = _ from (h s).lineMap_framing,
          inv_smul_smul₀ (dotProduct_self_framing_pos (B s) _).ne']
      simp [e, (h s).ker v]
    · exact (h s).neg_of_lineMap (hM s).1 (hM s).2.1 (hM s).2.2.1 (hne w hw)
        fun i hi ↦ (congrFun (hinv w) i).trans (hc i hi)
    · exact (h s).pos_of_lineMap (fun r hr v ↦ h0 r hr s v) (hne w hw)
        fun i hi ↦ (congrFun (hinv w) i).trans (hc i hi)
  refine ⟨fun s ↦ Ring.inverse (Φ s), ⟨continuous_iff_continuousAt.2 fun s ↦ ?_,
    fun s ↦ (hprop s).1, fun s ↦ (hprop s).2.1, fun s ↦ (hprop s).2.2.1,
    fun s ↦ (hprop s).2.2.2.1, fun s ↦ (hprop s).2.2.2.2⟩⟩
  obtain ⟨w, hw⟩ := hunit s
  exact ContinuousAt.comp (g := Ring.inverse) (hw ▸ NormedRing.inverse_continuousAt w)
    hΦc.continuousAt

end CobordismGeneral.Generation
