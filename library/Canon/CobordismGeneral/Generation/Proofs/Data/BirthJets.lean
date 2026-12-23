import Canon.CobordismGeneral.Generation.Proofs.Classes.OpenClasses
import Canon.CobordismGeneral.Generation.Proofs.Data.BirthSegments
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Axis
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Exists
import Canon.CobordismGeneral.Sites.Proofs.Shear.Move

/-!
# The jets of the data of births

Rows, form, labels, a second derivative `c` and a cubic coefficient `d` along the time before the
last give a jet, as at a point of the axis of a birth.  Data with the shape of a birth give births
with the slope condition at `c = 0`; data following the framing give allowed points with the
slope condition for every `c`.

## Main definitions

* `CobordismGeneral.Generation.birthAxis T`, `birthJet H T L c d`.

## Main results

* `IsBirthShape.isBirth_birthJet`, `IsBirthShape.isBirthSlope_birthJet`: at `c = 0`.
* `IsBirthSplitting.birthStep_aligned`: following the framing, every `c`.
-/

open Set Matrix

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

open CriticalData
open CobordismGeneral.Shear (lowerTimes)

variable {n j : ℕ}

/-- The time before the last of lower rows. -/
def birthAxis (T : Coord (n + 1) →L[ℝ] Coord n) : Coord (n + 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) ⟨n - 1, by omega⟩).comp
    (lowerTimes.comp T)

/-- The time before the last is the time of the last row. -/
theorem birthAxis_eq_rowDir (T : Coord (n + 1) →L[ℝ] Coord n) (j : ℕ) (u : Coord (n + 1)) :
    birthAxis T u = lowerTimes (T u) (rowDir (Fin.last j)) :=
  congrArg (lowerTimes (T u)) (Fin.ext (val_rowDir_last (n := n) j).symm)

/-- The value of the time before the last. -/
theorem birthAxis_apply (T : Coord (n + 1) →L[ℝ] Coord n) (u : Coord (n + 1)) {r : Fin n}
    (hr : (r : ℕ) + 1 = n) : birthAxis T u = T u r := by
  have e : (⟨n - 1, by omega⟩ : Fin (n + 1)) = r.castSucc := Fin.ext (by simp; omega)
  simp [birthAxis, e]

/-- The jet of linear data with a second derivative and a cubic coefficient along the time before
the last. -/
def birthJet (H : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ)
    (T : Coord (n + 1) →L[ℝ] Coord n) (L : Fin (n + 1) → Coord (n + 1)) (c d : ℝ) :
    CriticalJet (n + 1) :=
  (H + c • (birthAxis T).smulRight (birthAxis T),
    d • (birthAxis T).smulRight ((birthAxis T).smulRight (birthAxis T)), lowerTimes.comp T, L)

variable {H : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ} {T : Coord (n + 1) →L[ℝ] Coord n}
  {L : Fin (n + 1) → Coord (n + 1)} {c d : ℝ}

/-- The Hessian of the jet. -/
theorem birthJet_hessian (u w : Coord (n + 1)) :
    (ofJet (birthJet H T L c d)).hessian u w = H u w + c * (birthAxis T u * birthAxis T w) := by
  simp [ofJet, birthJet]

/-- The Hessian of the jet at `c = 0`. -/
theorem birthJet_hessian_zero (u w : Coord (n + 1)) :
    (ofJet (birthJet H T L 0 d)).hessian u w = H u w := by
  simp [birthJet_hessian]

/-- The cubic term of the jet. -/
theorem birthJet_cubic (u : Coord (n + 1)) :
    (ofJet (birthJet H T L c d)).cubic u = d * birthAxis T u ^ 3 := by
  simp [ofJet, birthJet]
  ring_nf
  simp

/-- The jet has a symmetric Hessian with the form. -/
theorem birthJet_symm (hH : ∀ u w, H u w = H w u) (u w : Coord (n + 1)) :
    (birthJet H T L c d).1 u w = (birthJet H T L c d).1 w u := by
  simp [birthJet, hH u w, mul_comm (birthAxis T u)]

/-- The data of the jet are regular. -/
theorem isRegular_birthJet (hH : ∀ u w, H u w = H w u) :
    (ofJet (birthJet H T L c d)).IsRegular :=
  isRegular_ofJet ⟨_, birthJet_symm hH⟩

/-- The product of rows with timed vectors is the pairing of the rows with the vectors, where
those without a time vanish. -/
theorem dotProduct_timedRow {k : ℕ} (hn : 0 < n) (T : Coord (n + 1) →L[ℝ] Coord n)
    (R : Fin k → Coord (n + 1)) (u : Coord (n + 1))
    (hR : ∀ i : Fin k, n + i < k → R i ⬝ᵥ u = 0) :
    T u ⬝ᵥ timedRow R u = ∑ i : Fin k, lowerTimes (T u) (rowDir i) * (R i ⬝ᵥ u) := by
  have h : ∀ i : Fin k, lowerTimes (T u) (rowDir i) * (R i ⬝ᵥ u) =
      ∑ r : Fin n, if (rowDir i : Fin (n + 1)) = r.castSucc then T u r * (R i ⬝ᵥ u) else 0 := by
    intro i
    obtain ⟨r₀, hr₀⟩ := Fin.exists_castSucc_eq.2 (rowDir_ne_last_of_pos hn i)
    simp [← hr₀]
  rw [Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hr : n ≤ r + k
  · rw [timedRow_apply, dif_pos hr, Finset.sum_eq_single ⟨r + k - n, by omega⟩ (fun i _ hi ↦ ?_)
      (fun h' ↦ absurd (Finset.mem_univ _) h'), if_pos (Fin.ext (by simp [val_rowDir]; omega))]
    split_ifs with e
    · have e' := congrArg Fin.val e
      simp only [val_rowDir, Fin.val_castSucc] at e'
      rw [hR i (Nat.lt_of_not_le fun hle ↦ hi (Fin.ext (by simp only; omega))), mul_zero]
    · rfl
  · rw [timedRow_apply, dif_neg hr, mul_zero, Finset.sum_eq_zero]
    intro i _
    split_ifs with e
    · have e' := congrArg Fin.val e
      simp only [val_rowDir, Fin.val_castSucc] at e'
      rw [hR i (by omega), mul_zero]
    · rfl

variable {B : FramingSpace (j + 1) (n + 1)}

/-- The form is nonnegative where the framing before the last vanishes. -/
theorem IsBirthSplitting.nonneg (h : IsBirthSplitting B H L) {u : Coord (n + 1)}
    (hu : frameProjection (initVectors B) u = 0) : 0 ≤ H u u := by
  rw [h.apply_self, hu, map_zero, zero_add]
  rcases eq_or_ne (u - frameProjection B.1 u) 0 with e | e
  · simp [e]
  · exact (h.pos _ ((frameProjection_eq_zero_iff B.2).1
      (by rw [map_sub, frameProjection_idempotent B.2, sub_self])) e).le

namespace IsBirthShape

/-- The time before the last at the last vector. -/
theorem birthAxis_last (h : IsBirthShape B T H L d) (hn : 0 < n) :
    birthAxis T (B.1 (Fin.last j)) = B.1 (Fin.last j) ⬝ᵥ B.1 (Fin.last j) := by
  have hr : ((⟨n - 1, by omega⟩ : Fin n) : ℕ) + 1 = n := by simp only; omega
  rw [birthAxis_apply T _ hr, h.row_last _ hr]

/-- The projection to the negative directions splits the Hessian of the jet at `c = 0`. -/
theorem isSplitting_birthJet (h : IsBirthShape B T H L d) :
    (ofJet (birthJet H T L 0 d)).IsSplitting j (frameProjection (initVectors B)) where
  idempotent := frameProjection_idempotent (linearIndependent_initVectors B)
  symm := dotProduct_frameProjection _
  finrank_range := finrank_range_frameProjection (linearIndependent_initVectors B)
  orth u w := by
    simp only [birthJet_hessian_zero]
    exact ⟨h.orth u w, (h.symm _ _).trans (h.orth u w)⟩
  neg u hu := by
    rw [birthJet_hessian_zero]
    exact h.neg u hu

/-- **At `c = 0` data with the shape are a birth.** -/
theorem isBirth_birthJet (h : IsBirthShape B T H L d) (hn : 0 < n) :
    (ofJet (birthJet H T L 0 d)).IsBirth j := by
  obtain ⟨z, hz, hzero, hpos, htop⟩ := h.orient
  set b := B.1 (Fin.last j) with hb
  set a := (L (labelIndex B (Fin.last j)) ⬝ᵥ z)⁻¹ with ha
  refine ⟨Nat.lt_of_succ_le B.le, frameProjection (initVectors B), b, a • z,
    h.isSplitting_birthJet, h.frameProjection_init_last, B.2.ne_zero _, fun w ↦ ?_,
    fun u hu hub hu0 ↦ ?_, ?_, ⟨a * ((b ⬝ᵥ z) / (b ⬝ᵥ b)), ?_⟩, fun i ↦ ?_, ?_, ?_⟩
  · rw [birthJet_hessian_zero]
    exact h.ker w
  · rw [birthJet_hessian_zero]
    refine h.pos u (funext fun i ↦ ?_) hu0
    induction i using Fin.lastCases with
    | last => exact (dotProduct_comm _ _).trans hub
    | cast i =>
      exact congrFun ((frameProjection_eq_zero_iff (linearIndependent_initVectors B)).1 hu) i
  · have e : (fun i : Fin j ↦ frameProjection (initVectors B)
        ((ofJet (birthJet H T L 0 d)).label (i.castLE (Nat.lt_of_succ_le B.le).le))) =
        initVectors B := funext fun i ↦ h.label i
    rw [e]
    exact linearIndependent_initVectors B
  · conv_lhs => enter [1]; rw [← hz, h.frameProjection_eq]
    rw [map_smul, ← smul_sub, add_sub_cancel_left, smul_smul]
  · rw [dotProduct_smul]
    exact (congrArg (a • ·) (hzero i)).trans (smul_zero a)
  · rw [dotProduct_smul, smul_eq_mul]
    exact inv_mul_cancel₀ htop.ne'
  · rw [birthJet_cubic, hb, h.birthAxis_last hn, smul_dotProduct, smul_eq_mul, ← hb,
      dotProduct_comm z b]
    have hbb := dotProduct_self_framing_pos B (Fin.last j)
    exact mul_pos (mul_pos (inv_pos.2 htop) hpos) (mul_pos h.cubic_pos (pow_pos hbb 3))

/-- **At `c = 0` data with the shape meet the slope condition of births.** -/
theorem isBirthSlope_birthJet (h : IsBirthShape B T H L d) (hn : 0 < n) :
    (ofJet (birthJet H T L 0 d)).IsBirthSlope j := by
  intro hj _ P v hP hPv hv hker
  set J := ofJet (birthJet H T L 0 d)
  have hJ : J.IsRegular := isRegular_birthJet h.symm
  obtain ⟨-, -, -, -, M, hM, -, -, hMv, hline, -⟩ :=
    exists_birth_splitting hJ (Or.inr ⟨j, j.lt_succ_self, h.isBirth_birthJet hn⟩) hP hPv hv hker
  obtain ⟨hM₀, hneg₀⟩ := h.isSplitting_birthJet.isNegativeProjection hJ fun u hu ↦ by
    rw [birthJet_hessian_zero]
    exact h.nonneg hu
  obtain rfl := hM₀.eq_of_isNegativeOn hM hneg₀
  simp only [LinearMap.toMatrix'_mulVec] at hline hMv
  set b := B.1 (Fin.last j) with hb
  have hbb : 0 < b ⬝ᵥ b := dotProduct_self_framing_pos B (Fin.last j)
  set e := (b ⬝ᵥ v) / (b ⬝ᵥ b)
  have hv' : v = e • b := by
    have hself : H v v = 0 := (birthJet_hessian_zero v v).symm.trans (hker v)
    rw [h.apply_self, hMv, map_zero, zero_add] at hself
    have hr : v - frameProjection B.1 v = 0 := by
      by_contra hr
      exact (h.pos _ ((frameProjection_eq_zero_iff B.2).1
        (by rw [map_sub, frameProjection_idempotent B.2, sub_self])) hr).ne' hself
    conv_lhs => rw [sub_eq_zero.1 hr, h.frameProjection_eq, hMv, zero_add]
  have he : e * e * (b ⬝ᵥ b) = 1 := by
    rw [hv', smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hv
    rw [mul_assoc]
    exact hv
  have hPu : ∀ w, P *ᵥ w = frameProjection B.1 w := fun w ↦ by
    rw [hline, h.frameProjection_eq, hv', smul_dotProduct, smul_eq_mul, smul_smul]
    refine congrArg (fun r : ℝ ↦ frameProjection (initVectors B) w + r • b) ?_
    rw [eq_div_iff hbb.ne', ← hb]
    linear_combination (b ⬝ᵥ w) * he
  have hcubic : J.cubic v = d * (e * (b ⬝ᵥ b)) ^ 3 := by
    rw [birthJet_cubic, hv', map_smul, smul_eq_mul, h.birthAxis_last hn]
  refine ⟨fun u hu hneg ht ↦ ?_, ?_⟩
  swap
  · have hs : J.slope v (rowDir (Fin.last j)) = e * (b ⬝ᵥ b) := by
      change lowerTimes (T v) (rowDir (Fin.last j)) = _
      rw [← birthAxis_eq_rowDir, hv', map_smul, smul_eq_mul, h.birthAxis_last hn]
    rw [hs, hcubic]
    have : e * (b ⬝ᵥ b) * (d * (e * (b ⬝ᵥ b)) ^ 3) = d * (b ⬝ᵥ b) ^ 2 := by
      linear_combination d * (b ⬝ᵥ b) ^ 2 * (e * e * (b ⬝ᵥ b) + 1) * he
    rw [this]
    exact mul_pos h.cubic_pos (pow_pos hbb 2)
  have hrow : ∀ i : Fin (j + 1), P *ᵥ J.label (i.castLE (Nat.succ_le_succ hj)) =
      frameProjection B.1 (L (labelIndex B i)) := fun i ↦ hPu _
  have hzero : ∀ i : Fin (j + 1), n + i < j + 1 → cubicRows B L d i ⬝ᵥ u = 0 := by
    intro i hi
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (show i ≠ Fin.last j by
      rintro rfl
      simp only [Fin.val_last] at hi
      omega)
    rw [cubicRows, Fin.snoc_castSucc, ← hrow]
    exact ht i.castSucc hi
  have key : J.birthPairing hj P v u = T u ⬝ᵥ timedRow (cubicRows B L d) u := by
    rw [dotProduct_timedRow hn T _ u hzero, Fin.sum_univ_castSucc, birthPairing, hcubic]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
    · simp only [cubicRows, Fin.snoc_castSucc]
      exact congrArg (fun w ↦ lowerTimes (T u) (rowDir i.castSucc) * (w ⬝ᵥ u)) (hPu _)
    · simp only [cubicRows, Fin.snoc_last, smul_dotProduct, smul_eq_mul, ← hb]
      rw [hv', smul_dotProduct, smul_eq_mul]
      change lowerTimes (T u) (rowDir (Fin.last j)) * _ = _
      linear_combination
        lowerTimes (T u) (rowDir (Fin.last j)) * d * (b ⬝ᵥ b) * (b ⬝ᵥ u) *
          (e * e * (b ⬝ᵥ b) + 1) * he
  rw [key]
  exact h.slope u hu (birthJet_hessian_zero (H := H) (T := T) (L := L) (d := d) u u ▸ hneg) hzero

/-- At `c = 0` data with the shape are allowed with slope. -/
theorem birthStep_birthJet (h : IsBirthShape B T H L d) (hn : 0 < n) :
    (ofJet (birthJet H T L 0 d)).IsAllowed (j + 1) ∧
      (ofJet (birthJet H T L 0 d)).IsBirthSlope j :=
  ⟨Or.inr ⟨j, j.lt_succ_self, h.isBirth_birthJet hn⟩, h.isBirthSlope_birthJet hn⟩

end IsBirthShape

variable {d : ℝ}

/-- A splitting form plus a nonzero multiple of the square of the last vector has no kernel. -/
theorem IsBirthSplitting.eq_zero_of_bilin_add (h : IsBirthSplitting B H L) {c : ℝ} (hc : c ≠ 0)
    {v : Coord (n + 1)}
    (hker : ∀ w, H v w + c * ((B.1 (Fin.last j) ⬝ᵥ v) * (B.1 (Fin.last j) ⬝ᵥ w)) = 0) :
    v = 0 := by
  set b := B.1 (Fin.last j) with hb
  have hperp : ∀ u, b ⬝ᵥ frameProjection (initVectors B) u = 0 := fun u ↦ by
    rw [← dotProduct_frameProjection, h.frameProjection_init_last, zero_dotProduct]
  have hx : frameProjection (initVectors B) v = 0 := by
    by_contra hx
    have e : H v (frameProjection (initVectors B) v) =
        H (frameProjection (initVectors B) v) (frameProjection (initVectors B) v) := by
      rw [h.symm v]
      have := h.orth v v
      rw [map_sub, sub_eq_zero] at this
      exact this
    have h₀ := hker (frameProjection (initVectors B) v)
    rw [hperp, mul_zero, mul_zero, add_zero, e] at h₀
    exact (h.neg v hx).ne h₀
  have hbv : b ⬝ᵥ v = 0 := by
    have h₀ := hker b
    rw [h.symm, h.ker, zero_add] at h₀
    exact ((mul_eq_zero.1 h₀).resolve_left hc |> mul_eq_zero.1).resolve_right
      (dotProduct_self_framing_pos B (Fin.last j)).ne'
  have hrow : framingRows B.1 v = 0 := funext fun i ↦ by
    induction i using Fin.lastCases with
    | last => exact hbv
    | cast i => exact congrFun ((frameProjection_eq_zero_iff
        (linearIndependent_initVectors B)).1 hx) i
  by_contra hv0
  have h₀ := hker v
  rw [hbv, mul_zero, mul_zero, add_zero] at h₀
  exact (h.pos v hrow hv0).ne' h₀

/-- **Data following the framing are allowed with slope for every second derivative** along the
time before the last. -/
theorem IsBirthSplitting.birthStep_aligned (h : IsBirthSplitting B H L) (hn : 0 < n)
    (hL : L (labelIndex B (Fin.last j)) = B.1 (Fin.last j)) (hd : 0 < d) (c : ℝ) :
    (ofJet (birthJet H (timedRow (alignedRows B L)) L c d)).IsAllowed (j + 1) ∧
      (ofJet (birthJet H (timedRow (alignedRows B L)) L c d)).IsBirthSlope j := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact (h.isBirthShape hL hd).birthStep_birthJet hn
  set J := ofJet (birthJet H (timedRow (alignedRows B L)) L c d)
  set b := B.1 (Fin.last j) with hb
  have hax : ∀ u, birthAxis (timedRow (alignedRows B L)) u = b ⬝ᵥ u := fun u ↦ by
    have hr : ((⟨n - 1, by omega⟩ : Fin n) : ℕ) + 1 = n := by simp only; omega
    rw [birthAxis_apply _ _ hr, timedRow_apply_last _ _ hr, alignedRows_last]
  have hJ : ∀ u w, J.hessian u w = H u w + c * ((b ⬝ᵥ u) * (b ⬝ᵥ w)) := fun u w ↦ by
    rw [birthJet_hessian, hax, hax]
  have hperp : ∀ u, b ⬝ᵥ frameProjection (initVectors B) u = 0 := fun u ↦ by
    rw [← dotProduct_frameProjection, h.frameProjection_init_last, zero_dotProduct]
  have hperp' : ∀ u, b ⬝ᵥ frameProjection B.1 u = b ⬝ᵥ u := fun u ↦
    congrFun (framingRows_frameProjection B.2 u) (Fin.last j)
  have hslope : J.IsBirthSlope j := fun _ _ P v _ _ hv hker ↦ False.elim <| by
    have hv0 : v ≠ 0 := fun e ↦ by simp [e] at hv
    exact hv0 (h.eq_zero_of_bilin_add hc fun w ↦ (hJ v w).symm.trans (hker w))
  refine ⟨?_, hslope⟩
  have hres : ∀ u, frameProjection (initVectors B) (u - frameProjection B.1 u) = 0 := fun u ↦ by
    rw [h.frameProjection_eq, map_sub, map_add, map_smul, h.frameProjection_init_last, smul_zero,
      add_zero, frameProjection_idempotent (linearIndependent_initVectors B), sub_self]
  rcases hc.lt_or_gt with hc | hc
  · refine Or.inl ⟨j + 1, le_rfl, B.le, frameProjection B.1,
      ⟨frameProjection_idempotent B.2, dotProduct_frameProjection _,
        finrank_range_frameProjection B.2, fun u w ↦ ?_, fun u hu ↦ ?_⟩, fun u hu hu0 ↦ ?_, ?_⟩
    · have h₀ : H (frameProjection B.1 u) (w - frameProjection B.1 w) = 0 := by
        have e := h.orth u (w - frameProjection B.1 w)
        rw [hres, sub_zero] at e
        rw [h.frameProjection_eq u, map_add, map_smul, _root_.add_apply, _root_.smul_apply, e,
          h.ker, smul_zero, add_zero]
      have hb₀ : b ⬝ᵥ (w - frameProjection B.1 w) = 0 := by
        rw [dotProduct_sub, hperp', sub_self]
      refine ⟨by rw [hJ, h₀, hb₀, mul_zero, mul_zero, add_zero], ?_⟩
      rw [hJ, h.symm, h₀, hb₀, zero_mul, mul_zero, add_zero]
    · rw [hJ, hperp', h.apply_self, frameProjection_idempotent B.2, sub_self, map_zero, add_zero]
      have hP : frameProjection (initVectors B) (frameProjection B.1 u) =
          frameProjection (initVectors B) u := by
        rw [h.frameProjection_eq, map_add, map_smul, h.frameProjection_init_last, smul_zero,
          add_zero, frameProjection_idempotent (linearIndependent_initVectors B)]
      rw [hP]
      rcases eq_or_ne (frameProjection (initVectors B) u) 0 with e | e
      · have hbu : b ⬝ᵥ u ≠ 0 := fun e' ↦ hu (by
          rw [h.frameProjection_eq, e, ← hb, e', zero_div, zero_smul, add_zero])
        simp only [e, map_zero, zero_add]
        exact mul_neg_of_neg_of_pos hc (mul_self_pos.2 hbu)
      · nlinarith [h.neg u e, mul_nonpos_of_nonpos_of_nonneg hc.le (mul_self_nonneg (b ⬝ᵥ u))]
    · have hrow := (frameProjection_eq_zero_iff B.2).1 hu
      rw [hJ, show b ⬝ᵥ u = 0 from congrFun hrow (Fin.last j), mul_zero, mul_zero, add_zero]
      exact h.pos u hrow hu0
    · have e : (fun i : Fin (j + 1) ↦ frameProjection B.1 (J.label (i.castLE B.le))) =
          alignedRows B L := funext fun i ↦ by
        induction i using Fin.lastCases with
        | last =>
          rw [alignedRows_last]
          exact (congrArg (frameProjection B.1) hL).trans (frameProjection_framing B.2 _)
        | cast i => exact (alignedRows_castSucc B L i).symm
      rw [e]
      exact h.linearIndependent_alignedRows
  · refine Or.inl ⟨j, j.le_succ, (Nat.lt_of_succ_le B.le).le, frameProjection (initVectors B),
      ⟨frameProjection_idempotent (linearIndependent_initVectors B), dotProduct_frameProjection _,
        finrank_range_frameProjection (linearIndependent_initVectors B), fun u w ↦ ?_,
        fun u hu ↦ ?_⟩, fun u hu hu0 ↦ ?_, ?_⟩
    · refine ⟨by rw [hJ, h.orth, hperp, zero_mul, mul_zero, add_zero], ?_⟩
      rw [hJ, h.symm, h.orth, hperp, mul_zero, mul_zero, add_zero]
    · rw [hJ, hperp, mul_zero, mul_zero, add_zero]
      exact h.neg u hu
    · rw [hJ]
      rcases eq_or_ne (b ⬝ᵥ u) 0 with e | e
      · rw [e, mul_zero, mul_zero, add_zero]
        refine h.pos u (funext fun i ↦ ?_) hu0
        induction i using Fin.lastCases with
        | last => exact e
        | cast i => exact congrFun ((frameProjection_eq_zero_iff
            (linearIndependent_initVectors B)).1 hu) i
      · nlinarith [h.nonneg hu, mul_pos hc (mul_self_pos.2 e)]
    · have e : (fun i : Fin j ↦ frameProjection (initVectors B)
          (J.label (i.castLE (Nat.lt_of_succ_le B.le).le))) = initVectors B :=
        funext fun i ↦ h.label i
      rw [e]
      exact linearIndependent_initVectors B

end CobordismGeneral.Generation
