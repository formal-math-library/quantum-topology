import Canon.HigherFusion.GappedBoundary.Proofs.Sheets.Paths
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.NormalTimes

/-!
# Sheets on grids of bands

Grids of two bands at the ends of the unit interval, or of the whole interval in a direction with
one interval.  Every sheet over a point with at most two intervals in each direction is joined to
one on such a grid with bands of width two fifths: the box is made the unit cube, the intervals
are shrunk to narrow bands and the times are compressed towards the ends.

## Main definitions

* `HigherFusion.Sheets.movingBands`: grids of bands of a moving width.

## Main results

* `HigherFusion.Sheets.exists_grid_eq_bands`: every sheet is joined to one on bands of width
  two fifths.
-/

open CategoryTheory Simplicial Opposite Set Function Canon Canon.Bordism
open scoped ContDiff
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

noncomputable section

namespace HigherFusion.Sheets

variable {n : ℕ}

/-- In each direction the interval `[0, 1]`, or the band `[0, b]` followed by copies of the band
`[1 - b, 1]`. -/
def movingBands {l : ℕ} (k : Fin n → ℕ) (b : C(TopologicalSimplex l, ℝ))
    (hb : ∀ s, 0 < b s ∧ b s ≤ 1) : IntervalGrid k l := fun i ↦
  { lo := fun p s ↦ if p = 0 then 0 else 1 - b s
    hi := fun p s ↦ if p = 0 ∧ k i ≠ 0 then b s else 1
    continuous_lo := fun p ↦ by split_ifs <;> fun_prop
    continuous_hi := fun p ↦ by split_ifs <;> fun_prop
    lo_lt_hi := fun p s ↦ by
      obtain ⟨h₁, h₂⟩ := hb s
      by_cases hp : p = 0 <;> simp [hp] <;> (try split_ifs) <;> linarith
    monotone_lo := fun s p q h ↦ by
      by_cases hq : q = 0
      · simp [Fin.le_zero_iff.1 (hq ▸ h), hq]
      · simp only [if_neg hq]
        split_ifs <;> linarith [(hb s).2]
    monotone_hi := fun s p q h ↦ by
      by_cases hq : q = 0
      · simp [Fin.le_zero_iff.1 (hq ▸ h), hq]
      · simp only [if_neg (show ¬(q = 0 ∧ k i ≠ 0) from fun h' ↦ hq h'.1)]
        split_ifs <;> linarith [(hb s).2] }

/-- Bands of a fixed width over a point. -/
abbrev fixedBands (k : Fin n → ℕ) (q : ℝ) (hq : 0 < q ∧ q ≤ 1) :
    IntervalGrid k (⦋0⦌ : SimplexCategory).len :=
  movingBands k (ContinuousMap.const _ q) fun _ ↦ hq

section Bands

variable {l : ℕ} {k : Fin n → ℕ} {b : C(TopologicalSimplex l, ℝ)}
  {hb : ∀ s, 0 < b s ∧ b s ≤ 1} {i : Fin n} {s : TopologicalSimplex l}

/-- The outer ends of bands. -/
theorem movingBands_ends : (movingBands k b hb i).lo 0 s = 0 ∧
    (movingBands k b hb i).hi (Fin.last _) s = 1 :=
  ⟨show (if (0 : Fin (k i + 1)) = 0 then (0 : ℝ) else 1 - b s) = 0 from if_pos rfl,
    show (if Fin.last (k i) = 0 ∧ k i ≠ 0 then b s else 1) = 1 from
      if_neg fun h ↦ h.2 (by simpa [Fin.ext_iff] using h.1)⟩

/-- An interval is the first or the last when there are at most two. -/
theorem eq_zero_or_eq_last (hk : k i ≤ 1) (p : Fin (k i + 1)) :
    p = 0 ∨ p = Fin.last (k i) ∧ k i = 1 ∧ p ≠ 0 := by
  rcases Nat.eq_zero_or_pos (p : ℕ) with h | h
  · exact Or.inl (Fin.ext h)
  · have : (p : ℕ) < k i + 1 := p.2
    exact Or.inr ⟨Fin.ext (by simp only [Fin.val_last]; omega), by omega,
      fun e ↦ by rw [e] at h; simp at h⟩

/-- A time lies in a band, with more intervals, exactly at the ends. -/
theorem mem_band {t : ℝ} {p : Fin (k i + 1)}
    (h : t ∈ Icc ((movingBands k b hb i).lo p s) ((movingBands k b hb i).hi p s)) :
    k i = 0 ∨ t ≤ b s ∨ 1 - b s ≤ t := by
  by_cases hp : p = 0
  · rcases eq_or_ne (k i) 0 with h₀ | h₀
    · exact Or.inl h₀
    · exact Or.inr (Or.inl (h.2.trans_eq (if_pos ⟨hp, h₀⟩)))
  · exact Or.inr (Or.inr ((if_neg hp).ge.trans h.1))

/-- A time of the unit interval at the ends, or any with one interval, lies in a band. -/
theorem exists_mem_band {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (h : k i = 0 ∨ t ≤ b s ∨ 1 - b s ≤ t) :
    ∃ p, t ∈ Icc ((movingBands k b hb i).lo p s) ((movingBands k b hb i).hi p s) := by
  rcases eq_or_ne (k i) 0 with h₀ | h₀
  · exact ⟨0, movingBands_ends.1.le.trans ht.1.le, ht.2.le.trans (if_neg fun h' ↦ h'.2 h₀).ge⟩
  rcases h.resolve_left h₀ with h | h
  · exact ⟨0, movingBands_ends.1.le.trans ht.1.le, h.trans (by simp [movingBands, h₀])⟩
  · have hl : Fin.last (k i) ≠ 0 := fun e ↦ h₀ (by simpa [Fin.ext_iff] using e)
    exact ⟨Fin.last _, (if_neg hl).le.trans h, ht.2.le.trans movingBands_ends.2.ge⟩

/-- The box of a grid of bands is the unit cube. -/
theorem mem_box_movingBands {x : (Fin n → ℝ) × TopologicalSimplex l} :
    x ∈ (movingBands k b hb).box ↔ ∀ i, x.1 i ∈ Ioo (0 : ℝ) 1 := by
  simp only [IntervalGrid.box, mem_ofPred_eq, movingBands_ends.1, movingBands_ends.2]

end Bands

/-- The grid of bands is the one of bands of width one quarter. -/
theorem fixedBands_quarter (k : Fin n → ℕ) :
    fixedBands k (1 / 4) (by norm_num) = bandGrid k 0 := by
  funext i
  ext p s
  · show (if p = 0 then 0 else 1 - 1 / 4 : ℝ) = if p = 0 then 0 else 3 / 4
    norm_num
  · rfl

variable {v : MultiSimplex n}

/-- A grid of bands restricted to an end of the interval. -/
theorem movingBands_reindex (b : C(TopologicalSimplex (⦋1⦌ : SimplexCategory).len, ℝ))
    (hb : ∀ s, 0 < b s ∧ b s ≤ 1) (d : Fin 2) {q : ℝ} (hq : 0 < q ∧ q ≤ 1)
    (h : b (endPoint d) = q) :
    (movingBands (fun i ↦ (v i).len) b hb).reindex (fun _ ↦ OrderHom.id)
        (SimplexCategory.δ d : ⦋0⦌ ⟶ ⦋1⦌) = fixedBands (fun i ↦ (v i).len) q hq := by
  funext i
  ext p s
  · show (if p = 0 then 0 else 1 - b _) = if p = 0 then 0 else 1 - q
    rw [map_δ_eq_endPoint, h]
  · show (if p = 0 ∧ (v i).len ≠ 0 then b _ else 1) = if p = 0 ∧ (v i).len ≠ 0 then q else 1
    rw [map_δ_eq_endPoint, h]

variable (S : Sheet (fun i ↦ (v i).len) (⦋0⦌ : SimplexCategory).len)

/-- A sheet is joined to one whose box is the unit cube. -/
theorem exists_unit_box :
    ∃ T : Sheet (fun i ↦ (v i).len) (⦋0⦌ : SimplexCategory).len,
      SSet.π₀.mk S.point = SSet.π₀.mk T.point ∧
        ∀ i, (T.grid i).lo 0 default = 0 ∧ (T.grid i).hi (Fin.last _) default = 1 := by
  let α : Fin n → ℝ := fun i ↦ (S.grid i).lo 0 default
  let β : Fin n → ℝ := fun i ↦ (S.grid i).hi (Fin.last _) default
  have hαβ : ∀ i, α i < β i := fun i ↦
    ((S.grid i).lo_lt_hi 0 default).trans_le ((S.grid i).monotone_hi _ (Fin.zero_le _))
  let sl : Fin n → TopologicalSimplex (⦋1⦌ : SimplexCategory).len → ℝ :=
    fun i s ↦ (1 - edgeTime s) * 1 + edgeTime s * (β i - α i)
  have hsl : ∀ i s, 0 < sl i s := fun i s ↦ by
    rcases (edgeTime s).2.1.lt_or_eq with h | h
    · exact add_pos_of_nonneg_of_pos (by simpa using (edgeTime s).2.2)
        (mul_pos h (sub_pos.2 (hαβ i)))
    · simp [sl, ← h]
  have hu : Continuous fun s : TopologicalSimplex (⦋1⦌ : SimplexCategory).len ↦
      (edgeTime s : ℝ) := continuous_subtype_val.comp edgeTime.continuous
  have hslc : ∀ i, Continuous (sl i) := fun i ↦
    ((continuous_const.sub hu).mul continuous_const).add (hu.mul continuous_const)
  let J : IntervalGrid (fun i ↦ (v i).len) (⦋1⦌ : SimplexCategory).len := fun i ↦
    { lo := fun j s ↦ ((S.grid i).lo j default - edgeTime s * α i) / sl i s
      hi := fun j s ↦ ((S.grid i).hi j default - edgeTime s * α i) / sl i s
      continuous_lo := fun j ↦ Continuous.div (continuous_const.sub (hu.mul continuous_const))
        (hslc i) fun s ↦ (hsl i s).ne'
      continuous_hi := fun j ↦ Continuous.div (continuous_const.sub (hu.mul continuous_const))
        (hslc i) fun s ↦ (hsl i s).ne'
      lo_lt_hi := fun j s ↦ div_lt_div_of_pos_right (by linarith [(S.grid i).lo_lt_hi j default])
        (hsl i s)
      monotone_lo := fun s p q h ↦ div_le_div_of_nonneg_right
        (by linarith [(S.grid i).monotone_lo default h]) (hsl i s).le
      monotone_hi := fun s p q h ↦ div_le_div_of_nonneg_right
        (by linarith [(S.grid i).monotone_hi default h]) (hsl i s).le }
  have hblend : ∀ i s t, blend (fun t ↦ (β i - α i) * t + α i) (edgeTime s) t =
      sl i s * t + edgeTime s * α i := fun i s t ↦ by simp only [blend, sl]; ring
  have hlo : ∀ i j s t, (J i).lo j s ≤ t ↔
      (S.grid i).lo j default ≤ sl i s * t + edgeTime s * α i := fun i j s t ↦ by
    show _ / sl i s ≤ t ↔ _
    rw [div_le_iff₀ (hsl i s)]
    constructor <;> intro <;> linarith [mul_comm t (sl i s)]
  have hhi : ∀ i j s t, t ≤ (J i).hi j s ↔
      sl i s * t + edgeTime s * α i ≤ (S.grid i).hi j default := fun i j s t ↦ by
    show t ≤ _ / sl i s ↔ _
    rw [le_div_iff₀ (hsl i s)]
    constructor <;> intro <;> linarith [mul_comm t (sl i s)]
  obtain ⟨T, hT, hgrid, -⟩ := exists_diagonalPath S (fun i t ↦ (β i - α i) * t + α i)
    (fun i ↦ (contDiff_const.mul contDiff_id).add contDiff_const)
    (fun i t ↦ by simpa using hαβ i) (ContinuousMap.id _) rfl rfl J
    (by
      funext i
      ext j s
      · show (_ - _) / sl i _ = _
        rw [map_δ_eq_endPoint]
        simp [sl, edgeTime_δ_one, Subsingleton.elim s default]
      · show (_ - _) / sl i _ = _
        rw [map_δ_eq_endPoint]
        simp [sl, edgeTime_δ_one, Subsingleton.elim s default])
    (fun s i t ht ↦ by
      show blend _ (edgeTime s) t ∈ _
      rw [hblend]
      constructor
      · have := (div_lt_iff₀ (hsl i s)).1 ht.1
        linarith [mul_comm t (sl i s)]
      · have := (lt_div_iff₀ (hsl i s)).1 ht.2
        linarith [mul_comm t (sl i s)])
    (fun s i j t _ hj ↦ ⟨j, by
      show blend _ (edgeTime s) t ∈ _
      rw [hblend]
      exact ⟨(hlo i j s t).1 hj.1, (hhi i j s t).1 hj.2⟩⟩)
  · refine ⟨T, hT, fun i ↦ ?_⟩
    rw [hgrid]
    constructor
    · show (_ - _) / sl i _ = 0
      rw [map_δ_eq_endPoint]
      simp [sl, edgeTime_δ_zero, α]
    · show (_ - _) / sl i _ = 1
      rw [map_δ_eq_endPoint]
      simp [sl, edgeTime_δ_zero, α, β, (sub_pos.2 (hαβ i)).ne', div_self]

/-- A sheet over the unit cube is joined to one on narrow bands. -/
theorem exists_narrow (hv : ∀ i, (v i).len ≤ 1)
    (hS : ∀ i, (S.grid i).lo 0 default = 0 ∧ (S.grid i).hi (Fin.last _) default = 1) :
    ∃ (q : ℝ) (hq : 0 < q ∧ q ≤ 1) (T : Sheet (fun i ↦ (v i).len) (⦋0⦌ : SimplexCategory).len),
      q ≤ 2 / 5 ∧ SSet.π₀.mk S.point = SSet.π₀.mk T.point ∧
        T.grid = fixedBands (fun i ↦ (v i).len) q hq := by
  obtain ⟨q, hq₀, hq, hqi⟩ : ∃ q : ℝ, 0 < q ∧ q ≤ 2 / 5 ∧ ∀ i,
      q ≤ (S.grid i).hi 0 default ∧ (S.grid i).lo (Fin.last _) default ≤ 1 - q := by
    have : ∀ᶠ q in nhdsWithin (0 : ℝ) (Ioi 0), q ≤ 2 / 5 ∧ ∀ i,
        q ≤ (S.grid i).hi 0 default ∧ (S.grid i).lo (Fin.last _) default ≤ 1 - q := by
      refine nhdsWithin_le_nhds (Filter.Eventually.and (eventually_le_nhds (by norm_num))
        (Filter.eventually_all.2 fun i ↦ Filter.Eventually.and (eventually_le_nhds ?_) ?_))
      · exact (hS i).1.ge.trans_lt ((S.grid i).lo_lt_hi 0 default)
      · exact (eventually_le_nhds (show (0 : ℝ) < 1 - (S.grid i).lo (Fin.last _) default by
          linarith [(S.grid i).lo_lt_hi (Fin.last _) default, (hS i).2])).mono fun x hx ↦ by
            linarith
    obtain ⟨q, ⟨h₁, h₂⟩, hq⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨q, hq, h₁, h₂⟩
  have hq₁ : 0 < q ∧ q ≤ 1 := ⟨hq₀, by linarith⟩
  let K : IntervalGrid (fun i ↦ (v i).len) (⦋1⦌ : SimplexCategory).len :=
    (S.grid.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌)).combine
      (movingBands _ (ContinuousMap.const _ q) fun _ ↦ hq₁) edgeTime
  have hs : ∀ s, TopologicalSimplex.map (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌) s = default :=
    fun s ↦ Subsingleton.elim (α := TopologicalSimplex (⦋0⦌ : SimplexCategory).len) _ _
  have hsub : ∀ i j s, (S.grid i).lo j default ≤ (K i).lo j s ∧
      (K i).hi j s ≤ (S.grid i).hi j default := fun i j s ↦ by
    have key : (S.grid i).lo j default ≤ (if j = 0 then 0 else 1 - q) ∧
        (if j = 0 ∧ (v i).len ≠ 0 then q else 1) ≤ (S.grid i).hi j default := by
      rcases eq_zero_or_eq_last (k := fun i ↦ (v i).len) (hv i) j with rfl | ⟨rfl, h₁, h₀⟩
      · refine ⟨(hS i).1.le.trans (if_pos rfl).ge, ?_⟩
        split_ifs with h
        · exact (hqi i).1
        · have e : Fin.last (v i).len = 0 := Fin.ext (by simpa using h)
          exact ((hS i).2.symm.trans (by rw [e])).le
      · rw [if_neg h₀, if_neg fun h ↦ h₀ h.1]
        exact ⟨(hqi i).2, (hS i).2.ge⟩
    obtain ⟨hu₀, hu₁⟩ := (edgeTime s).2
    show _ ≤ (1 - (edgeTime s : ℝ)) * (S.grid i).lo j _ +
      edgeTime s * (if j = 0 then 0 else 1 - q) ∧
      (1 - (edgeTime s : ℝ)) * (S.grid i).hi j _ +
        edgeTime s * (if j = 0 ∧ (v i).len ≠ 0 then q else 1) ≤ _
    rw [hs]
    constructor <;>
      nlinarith [mul_le_mul_of_nonneg_left key.1 hu₀, mul_le_mul_of_nonneg_left key.2 hu₀]
  obtain ⟨T, hT, hgrid, -⟩ := exists_diagonalPath S (fun _ ↦ id) (fun _ ↦ contDiff_id)
    (fun _ _ ↦ by simp) (ContinuousMap.id _) rfl rfl K
    (by
      funext i
      ext j s
      · show (1 - (edgeTime _ : ℝ)) * (S.grid i).lo j (TopologicalSimplex.map _ _) +
          edgeTime _ * _ = _
        rw [map_δ_eq_endPoint, edgeTime_δ_one, Subsingleton.elim (TopologicalSimplex.map _ _) s]
        simp
      · show (1 - (edgeTime _ : ℝ)) * (S.grid i).hi j (TopologicalSimplex.map _ _) +
          edgeTime _ * _ = _
        rw [map_δ_eq_endPoint, edgeTime_δ_one, Subsingleton.elim (TopologicalSimplex.map _ _) s]
        simp)
    (fun s i t ht ↦ by
      show blend id (edgeTime s : ℝ) t ∈ _
      rw [show blend id (edgeTime s : ℝ) t = t by simp [blend]; ring]
      exact ⟨(hsub i 0 s).1.trans_lt ht.1, ht.2.trans_le (hsub i _ s).2⟩)
    (fun s i j t _ hj ↦ ⟨j, by
      show blend id (edgeTime s : ℝ) t ∈ _
      rw [show blend id (edgeTime s : ℝ) t = t by simp [blend]; ring]
      exact ⟨(hsub i j s).1.trans hj.1, hj.2.trans (hsub i j s).2⟩⟩)
  refine ⟨q, hq₁, T, hq, hT, hgrid.trans ?_⟩
  funext i
  ext j s
  all_goals
    show (1 - (edgeTime _ : ℝ)) * _ + edgeTime _ * _ = _
    rw [map_δ_eq_endPoint, edgeTime_δ_zero]
    simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    rfl

/-- The compression of the unit interval towards its ends. -/
def compress (q t : ℝ) : ℝ := q * t + (1 - q) * Real.smoothTransition (5 * t - 2)

/-- A sheet on narrow bands is joined to one on bands of width two fifths. -/
theorem exists_widen {q : ℝ} (hq : 0 < q ∧ q ≤ 1) (hq' : q ≤ 2 / 5)
    (hS : S.grid = fixedBands (fun i ↦ (v i).len) q hq) :
    ∃ T : Sheet (fun i ↦ (v i).len) (⦋0⦌ : SimplexCategory).len,
      SSet.π₀.mk S.point = SSet.π₀.mk T.point ∧
        T.grid = fixedBands (fun i ↦ (v i).len) (2 / 5) (by norm_num) := by
  have hψ : ContDiff ℝ ∞ (compress q) :=
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hd : ∀ t, 0 < deriv (compress q) t := fun t ↦ by
    have h₂ : Monotone fun t : ℝ ↦ (1 - q) * Real.smoothTransition (5 * t - 2) := fun a b h ↦
      mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith)) (by linarith [hq.2])
    have h₁ : DifferentiableAt ℝ (fun t : ℝ ↦ (1 - q) * Real.smoothTransition (5 * t - 2)) t :=
      ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const))).differentiable (n := ∞)
          (by simp)) t
    show 0 < deriv (fun t ↦ q * t + (1 - q) * Real.smoothTransition (5 * t - 2)) t
    rw [deriv_fun_add (by fun_prop) h₁, deriv_const_mul _ differentiableAt_id]
    simpa using add_pos_of_pos_of_nonneg hq.1 h₂.deriv_nonneg
  have hlow : ∀ t, t ≤ 2 / 5 → compress q t = q * t := fun t ht ↦ by
    simp [compress, Real.smoothTransition.zero_of_nonpos (show 5 * t - 2 ≤ 0 by linarith)]
  have hhigh : ∀ t, 3 / 5 ≤ t → compress q t = q * t + (1 - q) := fun t ht ↦ by
    simp [compress, Real.smoothTransition.one_of_one_le (show 1 ≤ 5 * t - 2 by linarith)]
  have hunit : ∀ t ∈ Ioo (0 : ℝ) 1, compress q t ∈ Ioo (0 : ℝ) 1 := fun t ht ↦ by
    have hm : StrictMono (compress q) := strictMono_of_deriv_pos hd
    have h0 : compress q 0 = 0 := by rw [hlow 0 (by norm_num), mul_zero]
    have h1 : compress q 1 = 1 := by rw [hhigh 1 (by norm_num)]; ring
    exact ⟨h0 ▸ hm ht.1, h1 ▸ hm ht.2⟩
  let w : C(unitInterval, unitInterval) :=
    ⟨fun u ↦ ⟨min (2 * u) 1, le_min (mul_nonneg two_pos.le u.2.1) zero_le_one, min_le_right _ _⟩,
      by fun_prop⟩
  let b : C(TopologicalSimplex (⦋1⦌ : SimplexCategory).len, ℝ) :=
    ⟨fun s ↦ q + (2 / 5 - q) * max (2 * (edgeTime s : ℝ) - 1) 0, continuous_const.add
      (continuous_const.mul (((continuous_const.mul (continuous_subtype_val.comp
        edgeTime.continuous)).sub continuous_const).max continuous_const))⟩
  have hb' : ∀ s, q ≤ b s ∧ b s ≤ 2 / 5 := fun s ↦ by
    have h₀ := le_max_right (2 * (edgeTime s : ℝ) - 1) 0
    have h₁ : max (2 * (edgeTime s : ℝ) - 1) 0 ≤ 1 :=
      max_le (by linarith [(edgeTime s).2.2]) zero_le_one
    exact ⟨le_add_of_nonneg_right (mul_nonneg (by linarith) h₀), by
      show q + _ ≤ _
      nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2 / 5 - q by linarith)]⟩
  have hb : ∀ s, 0 < b s ∧ b s ≤ 1 := fun s ↦
    ⟨hq.1.trans_le (hb' s).1, (hb' s).2.trans (by norm_num)⟩
  have key : ∀ s t, t ∈ Ioo (0 : ℝ) 1 → (t ≤ b s → blend (compress q) (w (edgeTime s)) t ≤ q) ∧
      (1 - b s ≤ t → 1 - q ≤ blend (compress q) (w (edgeTime s)) t) := fun s t ht ↦ by
    have hw := (w (edgeTime s)).2
    have full : (2 * (edgeTime s : ℝ) - 1 ≤ 0 ∧ b s = q) ∨ (w (edgeTime s) : ℝ) = 1 := by
      rcases le_total (2 * (edgeTime s : ℝ) - 1) 0 with h | h
      · exact Or.inl ⟨h, by simp [b, max_eq_right h]⟩
      · exact Or.inr (min_eq_right (by linarith))
    constructor <;> intro h
    · have hc : compress q t ≤ q := by
        rw [hlow t (h.trans (hb' s).2)]
        exact mul_le_of_le_one_right hq.1.le ht.2.le
      rcases full with ⟨-, hbq⟩ | hw₁
      · show (1 - (w (edgeTime s) : ℝ)) * t + w (edgeTime s) * compress q t ≤ q
        nlinarith [mul_le_mul_of_nonneg_left hc hw.1,
          mul_le_mul_of_nonneg_left (hbq ▸ h) (sub_nonneg.2 hw.2)]
      · simpa [blend, hw₁] using hc
    · have hc : 1 - q ≤ compress q t := by
        rw [hhigh t (by linarith [(hb' s).2])]
        nlinarith [ht.1, hq.1]
      rcases full with ⟨-, hbq⟩ | hw₁
      · show _ ≤ (1 - (w (edgeTime s) : ℝ)) * t + w (edgeTime s) * compress q t
        nlinarith [mul_le_mul_of_nonneg_left hc hw.1,
          mul_le_mul_of_nonneg_left (hbq ▸ h) (sub_nonneg.2 hw.2)]
      · simpa [blend, hw₁] using hc
  have hin : ∀ s t, t ∈ Ioo (0 : ℝ) 1 →
      blend (compress q) (w (edgeTime s)) t ∈ Ioo (0 : ℝ) 1 := fun s t ht ↦ by
    have := convex_Ioo (0 : ℝ) 1 ht (hunit t ht) (sub_nonneg.2 (w (edgeTime s)).2.2)
      (w (edgeTime s)).2.1 (sub_add_cancel _ _)
    simpa [blend] using this
  obtain ⟨T, hT, hgrid, -⟩ := exists_diagonalPath S (fun _ ↦ compress q) (fun _ ↦ hψ)
    (fun _ ↦ hd) w (Subtype.ext (by simp [w])) (Subtype.ext (by norm_num [w]))
    (movingBands _ b hb) ((movingBands_reindex b hb 1 hq
      (by simp [b, edgeTime_δ_one])).trans hS.symm)
    (fun s i t ht ↦ by
      rw [hS]
      obtain ⟨h₁, h₂⟩ := hin s t ⟨movingBands_ends.1.symm.trans_lt ht.1,
        ht.2.trans_eq movingBands_ends.2⟩
      exact ⟨movingBands_ends.1.trans_lt h₁, h₂.trans_eq movingBands_ends.2.symm⟩)
    (fun s i j t ht hj ↦ by
      have ht' : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨movingBands_ends.1.symm.trans_lt ht.1, ht.2.trans_eq movingBands_ends.2⟩
      rw [hS]
      exact exists_mem_band (k := fun i ↦ (v i).len) (hin s t ht')
        ((mem_band hj).imp id (Or.imp (key s t ht').1 (key s t ht').2)))
  exact ⟨T, hT, hgrid.trans (movingBands_reindex b hb 0 (by norm_num)
    (by norm_num [b, edgeTime_δ_zero]))⟩

/-- **A sheet is joined to one on bands of width two fifths.** -/
theorem exists_grid_eq_bands (hv : ∀ i, (v i).len ≤ 1) :
    ∃ T : Sheet (fun i ↦ (v i).len) (⦋0⦌ : SimplexCategory).len,
      SSet.π₀.mk S.point = SSet.π₀.mk T.point ∧
        T.grid = fixedBands (fun i ↦ (v i).len) (2 / 5) (by norm_num) := by
  obtain ⟨S₁, h₁, hS₁⟩ := exists_unit_box S
  obtain ⟨q, hq, S₂, hq', h₂, hS₂⟩ := exists_narrow S₁ hv hS₁
  obtain ⟨S₃, h₃, hS₃⟩ := exists_widen S₂ hq hq' hS₂
  exact ⟨S₃, (h₁.trans h₂).trans h₃, hS₃⟩

end HigherFusion.Sheets
