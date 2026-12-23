/-
The carried passages lie in their cells and advance along their polygons.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.FingerCurve
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PassageProfiles
import Canon.Lemmas.FloerApplications.HaydenSundberg.SheetCentre

/-!
# Cells and directions on the passages

Between two times of change the image of a passage is over the segment between two vertices of the
image polygon.  Near the centre of the bore the sheet is its tangent up to the margin of the cells
and elsewhere it is in the range that the cells allow, so the curve is in the cell of that piece.
One direction advances on two pieces in a row and on the curve along either; at the two ends of a
passage it can be taken perpendicular to `y`.

## Main results

* `FarFloer.HaydenSundberg.profileCurve_mem_risingCell`.
* `FarFloer.HaydenSundberg.exists_passage_direction`.
-/

open Set Complex
open Knot.PolygonChain (Point point diff)
open scoped InnerProductSpace

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### The sheet over the cells -/

/-- **Near the centre** the sheet is the level of the polygons up to the margin of the cells: the
level is within one fine unit of the tangent, and the sheet within `1/2000`. -/
theorem pairX_near_centre (s : Fin 2) {v w : ℤ} (hv : |v| ≤ 8000000) (hw : |w| ≤ 8000000) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) :
    |4000000000 * pairX (((1 - σ) * (fineCentre s + v : ℤ) + σ * (fineCentre s + w : ℤ)) /
        4000000000) - ((1 - σ) * sheetLevel s (fineCentre s + v) +
          σ * sheetLevel s (fineCentre s + w))| ≤ 2000002 := by
  set m : ℤ := ![137, 600] s
  set b : ℤ := ![803, 500] s * fineUnit / 2
  have level : ∀ {v : ℤ}, |v| ≤ 8000000 →
      |(sheetLevel s (fineCentre s + v) : ℝ) - ((b : ℝ) + m * v / 5)| ≤ 1 := by
    intro v hv
    obtain ⟨v₁, v₂⟩ := abs_le.1 hv
    have hc : cornerLevel s (fineCentre s + v) = none := by
      rw [cornerLevel, if_neg, if_neg] <;>
        · rw [abs_le]
          fin_cases s <;> simp [fineFinger, fineCentre, fineUnit] <;> omega
    have e : sheetLevel s (fineCentre s + v) = b + m * v / 5 := by
      rw [sheetLevel, hc, Option.getD_none, add_sub_cancel_left]
    have h₁ : m * v / 5 * 5 ≤ m * v ∧ m * v < m * v / 5 * 5 + 5 := by omega
    obtain ⟨h₁, h₂⟩ := h₁
    have h₁ := (Int.cast_le (R := ℝ)).2 h₁
    have h₂ := (Int.cast_lt (R := ℝ)).2 h₂
    rw [e, abs_le]
    push_cast at h₁ h₂ ⊢
    constructor <;> linarith
  have lv := abs_le.1 (level hv)
  have lw := abs_le.1 (level hw)
  set z := (1 - σ) * (v : ℝ) + σ * w
  have hz : |z| ≤ 8000000 := by
    have hv' : |(v : ℝ)| ≤ 8000000 := by exact_mod_cast hv
    have hw' : |(w : ℝ)| ≤ 8000000 := by exact_mod_cast hw
    calc |z| ≤ |(1 - σ) * (v : ℝ)| + |σ * (w : ℝ)| := abs_add_le _ _
      _ ≤ (1 - σ) * 8000000 + σ * 8000000 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hσ.2), abs_of_nonneg hσ.1]
        exact add_le_add (mul_le_mul_of_nonneg_left hv' (sub_nonneg.2 hσ.2))
          (mul_le_mul_of_nonneg_left hw' hσ.1)
      _ = 8000000 := by ring
  have hX : |4000000000 * pairX ((fineCentre s + z) / 4000000000) - ((b : ℝ) + m * z / 5)| ≤
      2000000 := by
    obtain ⟨z₁, z₂⟩ := abs_le.1 hz
    fin_cases s
    · have := abs_le.1 (abs_pairX_sub_tangent_band_le (y := (3250 * 4000000000 + z) / 4000000000)
        (abs_le.2 ⟨by linarith, by linarith⟩))
      simp [b, m, fineCentre, fineUnit]
      norm_num at this ⊢
      exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
    · have := abs_le.1 (abs_pairX_sub_tangent_arch_le (y := (3550 * 4000000000 + z) / 4000000000)
        (abs_le.2 ⟨by linarith, by linarith⟩))
      simp [b, m, fineCentre, fineUnit]
      norm_num at this ⊢
      exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  have ey : (1 - σ) * ((fineCentre s + v : ℤ) : ℝ) + σ * ((fineCentre s + w : ℤ) : ℝ) =
      fineCentre s + z := by
    push_cast
    ring
  rw [ey]
  have hX := abs_le.1 hX
  have h1σ := sub_nonneg.2 hσ.2
  refine abs_le.2 ⟨?_, ?_⟩ <;>
    nlinarith [mul_le_mul_of_nonneg_left lv.1 h1σ, mul_le_mul_of_nonneg_left lv.2 h1σ,
      mul_le_mul_of_nonneg_left lw.1 hσ.1, mul_le_mul_of_nonneg_left lw.2 hσ.1]

/-- **The range of the sheet allowed by the cells holds it.** -/
theorem pairX_mem_levelRange (s : Fin 2) {y y' : ℤ} {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    4000000000 * pairX (((1 - σ) * y + σ * y') / 4000000000) ∈
      Icc ((levelRange s y y').1 : ℝ) (levelRange s y y').2 := by
  set Y := ((1 - σ) * (y : ℝ) + σ * y') / 4000000000 with hY
  have hall : 4000000000 * pairX Y ∈
      Icc (((-787 * fineUnit : ℤ)) : ℝ) ((1687 * fineUnit : ℤ) : ℝ) := by
    have := rise_mem 801 809 Y
    have := rise_mem 820 830 Y
    have := rise_mem 3001 3009 Y
    have := rise_mem 3100 3110 Y
    have := rise_mem 3245 3255 Y
    have := rise_mem 3400 3410 Y
    have := rise_mem 3545 3555 Y
    simp only [pairX, fineUnit, mem_Icc]
    push_cast
    constructor <;> linarith
  unfold levelRange
  split_ifs with h
  swap
  · exact hall
  cases hc : cornerLevel s y with
  | none => exact hall
  | some v =>
    rw [hc] at h
    have side : ∀ {x v : ℤ}, cornerLevel s x = some v →
        (|x - (fineFinger s - 5 * fineUnit)| ≤ 6 * fineUnit / 10 ∧ v = ![550, 350] s * fineUnit) ∨
        (|x - (fineFinger s + 5 * fineUnit)| ≤ 6 * fineUnit / 10 ∧
          v = ![750, 150] s * fineUnit) := by
      intro x v hx
      rw [← sub_add, ← sub_sub]
      unfold cornerLevel at hx
      split_ifs at hx <;> simp_all
    obtain ⟨c, hcy, hcy', hXc⟩ : ∃ c : ℤ, |y - c| ≤ 6 * fineUnit / 10 ∧
        |y' - c| ≤ 6 * fineUnit / 10 ∧
        ∀ t : ℝ, |t - c / 4000000000| ≤ 3/5 → 4000000000 * pairX t = v := by
      rcases side hc with ⟨hy, hv⟩ | ⟨hy, hv⟩ <;> rcases side h.symm with ⟨hy', hv'⟩ | ⟨hy', hv'⟩
      rotate_left
      · exact absurd (hv.symm.trans hv') (by fin_cases s <;> norm_num [fineUnit])
      · exact absurd (hv.symm.trans hv') (by fin_cases s <;> norm_num [fineUnit])
      all_goals refine ⟨_, hy, hy', fun t ht => ?_⟩
      all_goals obtain ⟨t₁, t₂⟩ := abs_le.1 ht
      · fin_cases s <;> norm_num [fineFinger, fineUnit, hv] at t₁ t₂ ⊢
        · rw [pairX_middle (by linarith) (by linarith), rise_eq_one (by norm_num) (by linarith)]
          norm_num
        · rw [pairX_low (by linarith), rise_eq_one (by norm_num) (by linarith)]
          norm_num
      · fin_cases s <;> norm_num [fineFinger, fineUnit, hv] at t₁ t₂ ⊢
        · rw [pairX_middle (by linarith) (by linarith), rise_eq_zero (by norm_num) (by linarith)]
          norm_num
        · rw [pairX_low (by linarith), rise_eq_zero (by norm_num) (by linarith)]
          norm_num
    simp only [Option.elim_some]
    rw [hY, hXc]
    · exact ⟨le_rfl, le_rfl⟩
    have k : ∀ {x : ℤ}, |x - c| ≤ 6 * fineUnit / 10 → |(x : ℝ) - c| ≤ 2400000000 := fun h => by
      norm_num [fineUnit] at h
      exact_mod_cast h
    obtain ⟨a₁, a₂⟩ := abs_le.1 (k hcy)
    obtain ⟨b₁, b₂⟩ := abs_le.1 (k hcy')
    have h1σ := sub_nonneg.2 hσ.2
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4000000000),
      div_le_iff₀ (by norm_num)]
    refine abs_le.2 ⟨?_, ?_⟩ <;>
      nlinarith [mul_le_mul_of_nonneg_left a₁ h1σ, mul_le_mul_of_nonneg_left a₂ h1σ,
        mul_le_mul_of_nonneg_left b₁ hσ.1, mul_le_mul_of_nonneg_left b₂ hσ.1]

/-! ### Points in hulls -/

/-- A point within `d` of a listed cube's centre is in the hull of its corners. -/
theorem mem_cellSet_padCorners {r : ℝ} (hr : 0 ≤ r) {d : ℤ} {P : Point} {x : E3}
    (hx : ∀ i, |x i - point r P i| ≤ r * d) : x ∈ cellSet r (padCorners d P) :=
  cellSet_mono r (List.append_subset.2 ⟨List.Subset.refl _, List.Subset.refl _⟩)
    (mem_cellSet_padded hr (left_mem_Icc.2 zero_le_one) fun i => by simpa using hx i)

/-- **A point over a segment of the plane**, with `x` between bounds that interpolate those at its
two ends, is in a hull that holds the four points. -/
theorem mem_cellSet_prism {r : ℝ} {L : List Point} {P Q : ℤ × ℤ} {a₀ a₁ b₀ b₁ : ℤ}
    (ha₀ : point r (a₀, P) ∈ cellSet r L) (ha₁ : point r (a₁, P) ∈ cellSet r L)
    (hb₀ : point r (b₀, Q) ∈ cellSet r L) (hb₁ : point r (b₁, Q) ∈ cellSet r L) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) {p : E3}
    (hlo : r * ((1 - σ) * a₀ + σ * b₀) ≤ p 0) (hhi : p 0 ≤ r * ((1 - σ) * a₁ + σ * b₁))
    (hy : p 1 = r * ((1 - σ) * P.1 + σ * Q.1)) (hz : p 2 = r * ((1 - σ) * P.2 + σ * Q.2)) :
    p ∈ cellSet r L := by
  have hc := (isCompact_convex_cellSet r L).2
  have m₀ := hc ha₀ hb₀ (sub_nonneg.2 hσ.2) hσ.1 (sub_add_cancel 1 σ)
  have m₁ := hc ha₁ hb₁ (sub_nonneg.2 hσ.2) hσ.1 (sub_add_cancel 1 σ)
  obtain ⟨τ, μ, hτ, hμ, hsum, e⟩ :=
    (segment_eq_Icc (hlo.trans hhi) ▸ (⟨hlo, hhi⟩ : p 0 ∈ Icc _ _) :
      p 0 ∈ segment ℝ (r * ((1 - σ) * a₀ + σ * b₀)) (r * ((1 - σ) * a₁ + σ * b₁)))
  convert hc m₀ m₁ hτ hμ hsum using 1
  ext j
  fin_cases j <;> simp [point] at e hy hz ⊢
  · linear_combination -e
  · linear_combination hy - (r * ((1 - σ) * P.1 + σ * Q.1)) * hsum
  · linear_combination hz - (r * ((1 - σ) * P.2 + σ * Q.2)) * hsum

/-! ### The vertices and the times -/

theorem fineFloor_le (t : ℤ) : (fineFloor t : ℝ) ≤ 4000000000 * (t / 3931200) := by
  have h : fineFloor t * 3931200 ≤ t * 4000000000 := by
    simp only [fineFloor, fineUnit]
    omega
  have h := (Int.cast_le (R := ℝ)).2 h
  push_cast at h
  linarith

theorem le_fineCeil (t : ℤ) : 4000000000 * ((t : ℝ) / 3931200) ≤ fineCeil t := by
  have h : t * 4000000000 ≤ fineCeil t * 3931200 := by
    simp only [fineCeil, fineUnit]
    omega
  have h := (Int.cast_le (R := ℝ)).2 h
  push_cast at h
  linarith

/-- The knots of a passage: there are 86, their times are the times of change, and the inner
vertices of the passage are over them. -/
theorem knot_facts (s : Fin 2) (A B : Point) :
    (passageKnots s (passageOffset s A)).length = 86 ∧
      ∀ j < 86, ((passageKnots s (passageOffset s A)).getD j (0, 0, 0)).1 =
          pieceTimes.getD j 0 ∧
        (risingVertices s A B).getD (j + 1) (0, 0, 0) =
          knotVertex s ((passageKnots s (passageOffset s A)).getD j (0, 0, 0)) := by
  set K := passageKnots s (passageOffset s A) with hK
  have hlen : K.length = 86 := by
    simp [hK, passageKnots, pieceOffsets, pathOffsets, pieceTimes_facts.1, List.length_flatMap]
  refine ⟨hlen, fun j hj => ⟨?_, ?_⟩⟩
  · rw [List.getD_eq_getElem _ _ (hlen ▸ hj), List.getD_eq_getElem _ _
      (pieceTimes_facts.1 ▸ hj)]
    simp [hK, passageKnots]
  · simp only [risingVertices, ← hK, List.cons_append, List.getD_cons_succ]
    rw [List.getD_append _ _ _ _ (by simp [hlen, hj]),
      List.getD_eq_getElem _ _ (by simp [hlen, hj]),
      List.getD_eq_getElem _ _ (hlen ▸ hj), List.getElem_map]

/-- **The image of a passage is in the cell of its piece.** -/
theorem profileCurve_mem_risingCell {s i : Fin 2} {h : ℤ} (hh : h ∈ [(-1 : ℤ), 1]) {e : ℕ}
    (he : e ∈ movedPassages s i) {j : ℕ} (hj : j < 87) {u : ℝ} (hu : InPiece j u) :
    let A := edgeStart h i e
    let B := edgeEnd h i e
    let δ := coarseOffset (passageOffset s A)
    (j = 0 → 1/4000000000 * ((if A.1 ≤ B.1 then A else B).1 - 20000 : ℤ) ≤
      profileCurve s δ u 0) →
    (j = 86 → profileCurve s δ u 0 ≤
      1/4000000000 * ((if A.1 ≤ B.1 then B else A).1 + 20000 : ℤ)) →
    profileCurve s δ u ∈ cellSet (1/4000000000) (risingCell s A B j) := by
  intro A B δ hlo hhi
  obtain ⟨hyz, -, hA1, -, hd, -, -, -, hlen, -, -, h0, h86, -⟩ := passage_facts s i h hh e he
  change A.2 = B.2 at hyz
  change A.2.1 = fineCentre s + 20000 * (passageOffset s A).1 at hA1
  change |(passageOffset s A).1| ≤ 400 at hd
  set lo := if A.1 ≤ B.1 then A else B with hlo'
  set hi := if A.1 ≤ B.1 then B else A with hhi'
  set V := risingVertices s A B with hV
  set K := passageKnots s (passageOffset s A) with hK
  obtain ⟨hKlen, hknot⟩ := knot_facts s A B
  obtain ⟨σ, hσ, a, -, eplane, -⟩ := exists_profilePlane_piece hh he hj hu
  obtain ⟨e₀, e₁, e₂⟩ := profileCurve_apply s δ u
  set P := (V.getD j (0, 0, 0)).2 with hP
  set Q := (V.getD (j + 1) (0, 0, 0)).2 with hQ
  have hy : profileCurve s δ u 1 = 1/4000000000 * ((1 - σ) * P.1 + σ * Q.1) := by
    rw [e₁, eplane]
    simp [finePlane]
    ring
  have hz : profileCurve s δ u 2 = 1/4000000000 * ((1 - σ) * P.2 + σ * Q.2) := by
    rw [e₂, eplane]
    simp [finePlane]
    ring
  have hre : (profilePlane s δ u).re = ((1 - σ) * P.1 + σ * Q.1) / 4000000000 := by
    rw [← e₁, hy]
    ring
  have hpos : (0 : ℝ) < 1/4000000000 := by norm_num
  have cube : ∀ (R : Point) (x : ℤ), |x - R.1| ≤ 20000 →
      point (1/4000000000) (x, R.2) ∈ cellSet (1/4000000000) (padCorners 20000 R) :=
    fun R x hx => mem_cellSet_padCorners hpos.le fun m => by
      have hx : |(x : ℝ) - R.1| ≤ 20000 := by exact_mod_cast hx
      fin_cases m <;> simp [point]
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4000000000⁻¹)]
      exact mul_le_mul_of_nonneg_left hx (by norm_num)
  have hd1 : |20000 * (passageOffset s A).1| ≤ 8000000 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 20000)]
    linarith [hd]
  rcases (show j = 0 ∨ j = 86 ∨ 0 < j ∧ j < 86 by omega) with rfl | rfl | ⟨hj0, hj86⟩
  · obtain ⟨ht, hVk⟩ := hknot 0 (by norm_num)
    set k := K.getD 0 (0, 0, 0) with hk
    have hPQ : Q = P := sub_eq_zero.1 h0
    have hPlo : P = lo.2 := rfl
    have hlo2 : lo.2 = A.2 := by rw [hlo']; split_ifs <;> simp [hyz]
    have hQk : Q = (fineCentre s + k.2.1, k.2.2) := by rw [hQ, hVk]; rfl
    have hk1 : k.2.1 = 20000 * (passageOffset s A).1 := by
      have := congrArg Prod.fst ((hQk.symm.trans hPQ).trans (hPlo.trans hlo2))
      simp only at this
      rw [hA1] at this
      omega
    have hX := pairX_near_centre s (v := k.2.1) (w := k.2.1) (by rwa [hk1]) (by rwa [hk1]) hσ
    have hkQ : (fineCentre s + k.2.1 : ℤ) = Q.1 := by rw [hQk]
    rw [hPQ, show (P.1 : ℤ) = fineCentre s + k.2.1 by rw [← hPQ, hkQ]] at hre
    rw [← hre, ← add_mul, sub_add_cancel, one_mul, abs_le] at hX
    have hcell : risingCell s A B 0 = lo :: centreStage s (fineCeil k.1) k.2 ++
        padCorners 20000 lo := by
      simp only [risingCell, if_pos, ← hK, ← hlo']
      rw [List.headD_eq_head?_getD, hk, List.getD_eq_getElem?_getD, List.head?_eq_getElem?]
      rfl
    rw [hcell]
    refine mem_cellSet_prism (P := P) (Q := P) (σ := σ)
      (a₀ := lo.1 - 20000) (b₀ := lo.1 - 20000)
      (a₁ := fineCeil k.1 + sheetLevel s (fineCentre s + k.2.1) + 2000002)
      (b₁ := fineCeil k.1 + sheetLevel s (fineCentre s + k.2.1) + 2000002) ?_ ?_ ?_ ?_ hσ ?_ ?_
      (by rw [hy, hPQ]) (by rw [hz, hPQ])
    · rw [hPlo]
      exact cellSet_mono _ (List.subset_append_right _ _) (cube lo _ (by norm_num))
    · exact point_mem_cellSet _ (by simp [centreStage, ← hPQ, hQk])
    · rw [hPlo]
      exact cellSet_mono _ (List.subset_append_right _ _) (cube lo _ (by norm_num))
    · exact point_mem_cellSet _ (by simp [centreStage, ← hPQ, hQk])
    · rw [← add_mul, sub_add_cancel, one_mul]
      exact hlo rfl
    · rw [e₀, ← add_mul, sub_add_cancel, one_mul]
      have := le_fineCeil k.1
      have hu' : u ≤ (k.1 : ℝ) / 3931200 := by rw [ht]; exact hu.2 (by norm_num)
      push_cast
      linarith [hX.2]
  · obtain ⟨ht, hVk⟩ := hknot 85 (by norm_num)
    set k := K.getD 85 (0, 0, 0) with hk
    have hPQ : Q = P := sub_eq_zero.1 h86
    have hQhi : Q = hi.2 := by
      simp only [hQ, hV, risingVertices, List.cons_append, List.getD_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by simp [hKlen])]
      simp [hKlen, hhi']
    have hhi2 : hi.2 = A.2 := by rw [hhi']; split_ifs <;> simp [hyz]
    have hPk : P = (fineCentre s + k.2.1, k.2.2) := by rw [hP, hVk]; rfl
    have hk1 : k.2.1 = 20000 * (passageOffset s A).1 := by
      have := congrArg Prod.fst ((hPk.symm.trans hPQ.symm).trans (hQhi.trans hhi2))
      simp only at this
      rw [hA1] at this
      omega
    have hX := pairX_near_centre s (v := k.2.1) (w := k.2.1) (by rwa [hk1]) (by rwa [hk1]) hσ
    have hkP : (fineCentre s + k.2.1 : ℤ) = P.1 := by rw [hPk]
    rw [hPQ, ← hkP] at hre
    rw [← hre, ← add_mul, sub_add_cancel, one_mul, abs_le] at hX
    have hcell : risingCell s A B 86 = hi :: centreStage s (fineFloor k.1) k.2 ++
        padCorners 20000 hi := by
      simp only [risingCell, if_neg (by norm_num : ¬(86 = 0)), if_pos, ← hK, ← hhi']
      rw [List.getLastD_eq_getLast?, hk, List.getD_eq_getElem?_getD, List.getLast?_eq_getElem?,
        hKlen]
      rfl
    rw [hcell]
    refine mem_cellSet_prism (P := P) (Q := P) (σ := σ)
      (a₀ := fineFloor k.1 + sheetLevel s (fineCentre s + k.2.1) + -2000002)
      (b₀ := fineFloor k.1 + sheetLevel s (fineCentre s + k.2.1) + -2000002)
      (a₁ := hi.1 + 20000) (b₁ := hi.1 + 20000) ?_ ?_ ?_ ?_ hσ ?_ ?_
      (by rw [hy, hPQ]) (by rw [hz, hPQ])
    · exact point_mem_cellSet _ (by simp [centreStage, hPk])
    · rw [← hPQ, hQhi]
      exact cellSet_mono _ (List.subset_append_right _ _) (cube hi _ (by norm_num))
    · exact point_mem_cellSet _ (by simp [centreStage, hPk])
    · rw [← hPQ, hQhi]
      exact cellSet_mono _ (List.subset_append_right _ _) (cube hi _ (by norm_num))
    · rw [e₀, ← add_mul, sub_add_cancel, one_mul]
      have := fineFloor_le k.1
      have hu' : (k.1 : ℝ) / 3931200 ≤ u := by rw [ht]; exact hu.1 (by norm_num)
      push_cast
      linarith [hX.1]
    · rw [← add_mul, sub_add_cancel, one_mul]
      exact hhi rfl
  · obtain ⟨htk, hVk⟩ := hknot (j - 1) (by omega)
    obtain ⟨htl, hVl⟩ := hknot j hj86
    rw [show j - 1 + 1 = j by omega] at hVk
    set k := K.getD (j - 1) (0, 0, 0) with hk
    set l := K.getD j (0, 0, 0) with hl
    have hPk : P = (fineCentre s + k.2.1, k.2.2) := by rw [hP, hVk]; rfl
    have hQl : Q = (fineCentre s + l.2.1, l.2.2) := by rw [hQ, hVl]; rfl
    have hu₀ : (k.1 : ℝ) / 3931200 ≤ u := by rw [htk]; exact hu.1 hj0
    have hu₁ : u ≤ (l.1 : ℝ) / 3931200 := by rw [htl]; exact hu.2 hj86
    have hf := fineFloor_le k.1
    have hc := le_fineCeil l.1
    have hcell : risingCell s A B j = pieceCell s k l := by
      simp only [risingCell, if_neg hj0.ne', if_neg hj86.ne, ← hK]
      rfl
    rw [hcell, pieceCell]
    rw [hPk, hQl] at hy hz hre
    split_ifs with hcase
    · have hX := pairX_near_centre s hcase.1 hcase.2 hσ
      rw [← hre, abs_le] at hX
      refine mem_cellSet_prism (P := (fineCentre s + k.2.1, k.2.2))
        (Q := (fineCentre s + l.2.1, l.2.2))
        (a₀ := fineFloor k.1 + sheetLevel s (fineCentre s + k.2.1) + -2000002)
        (b₀ := fineFloor k.1 + sheetLevel s (fineCentre s + l.2.1) + -2000002)
        (a₁ := fineCeil l.1 + sheetLevel s (fineCentre s + k.2.1) + 2000002)
        (b₁ := fineCeil l.1 + sheetLevel s (fineCentre s + l.2.1) + 2000002)
        (point_mem_cellSet _ (by simp [centreStage])) (point_mem_cellSet _ (by simp [centreStage]))
        (point_mem_cellSet _ (by simp [centreStage])) (point_mem_cellSet _ (by simp [centreStage]))
        hσ ?_ ?_ hy hz <;> rw [e₀] <;> push_cast
      · linarith [hX.1]
      · linarith [hX.2]
    · have hX := pairX_mem_levelRange s (y := fineCentre s + k.2.1) (y' := fineCentre s + l.2.1) hσ
      rw [← hre] at hX
      refine mem_cellSet_prism (P := (fineCentre s + k.2.1, k.2.2))
        (Q := (fineCentre s + l.2.1, l.2.2))
        (a₀ := fineFloor k.1 + (levelRange s (fineCentre s + k.2.1) (fineCentre s + l.2.1)).1)
        (b₀ := fineFloor k.1 + (levelRange s (fineCentre s + k.2.1) (fineCentre s + l.2.1)).1)
        (a₁ := fineCeil l.1 + (levelRange s (fineCentre s + k.2.1) (fineCentre s + l.2.1)).2)
        (b₁ := fineCeil l.1 + (levelRange s (fineCentre s + k.2.1) (fineCentre s + l.2.1)).2)
        (point_mem_cellSet _ (by simp)) (point_mem_cellSet _ (by simp))
        (point_mem_cellSet _ (by simp)) (point_mem_cellSet _ (by simp))
        hσ ?_ ?_ hy hz <;> rw [e₀] <;> push_cast
      · linarith [hX.1]
      · linarith [hX.2]

/-! ### Directions -/

/-- The differences in the plane along the pieces of a passage at the offset `d`. -/
def pieceSteps (s : Fin 2) (d : ℤ × ℤ) : List (ℤ × ℤ) :=
  0 :: (List.zipWith (fun a b => b - a) (pieceOffsets s d) (pieceOffsets s d).tail ++ [0])

/-- The difference in the plane along the piece `j`. -/
def pieceStep (s : Fin 2) (d : ℤ × ℤ) (j : ℕ) : ℤ × ℤ :=
  (pieceSteps s d).getD j 0

/-- There are 87 pieces. -/
theorem length_pieceSteps (s : Fin 2) (d : ℤ × ℤ) : (pieceSteps s d).length = 87 := by
  simp [pieceSteps, pieceOffsets, pathOffsets, List.length_flatMap]

/-- It is the difference of the two vertices. -/
theorem risingStep_eq {s i : Fin 2} {h : ℤ} (hh : h ∈ [(-1 : ℤ), 1]) {e : ℕ}
    (he : e ∈ movedPassages s i) {j : ℕ} (hj : j < 87) :
    risingStep (risingVertices s (edgeStart h i e) (edgeEnd h i e)) j =
      pieceStep s (passageOffset s (edgeStart h i e)) j := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h0, h86, -⟩ := passage_facts s i h hh e he
  set d := passageOffset s (edgeStart h i e) with hd
  have hO : (pieceOffsets s d).length = 86 := by
    simp [pieceOffsets, pathOffsets, List.length_flatMap]
  rcases (show j = 0 ∨ j = 86 ∨ 0 < j ∧ j < 86 by omega) with rfl | rfl | ⟨hj₀, hj₁⟩
  · exact h0
  · rw [h86, pieceStep, List.getD_eq_getElem _ _ (by simp [length_pieceSteps])]
    simp [pieceSteps, hO]
  · obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    obtain ⟨hlen, hknot⟩ := knot_facts s (edgeStart h i e) (edgeEnd h i e)
    rw [← hd] at hlen hknot
    have e₂ : ∀ k < 86, ((passageKnots s d).getD k (0, 0, 0)).2 = (pieceOffsets s d).getD k 0 :=
      fun k hk => by
        rw [List.getD_eq_getElem _ _ (hlen ▸ hk), List.getD_eq_getElem _ _ (hO ▸ hk)]
        simp [passageKnots]
    rw [pieceStep, List.getD_eq_getElem _ _ (by simp [length_pieceSteps]; omega)]
    simp only [pieceSteps, List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp [hO]; omega), List.getElem_zipWith, List.getElem_tail,
      risingStep, (hknot j (by omega)).2, (hknot (j + 1) hj₁).2]
    have a := e₂ j (by omega)
    have b := e₂ (j + 1) hj₁
    rw [List.getD_eq_getElem (pieceOffsets s d) _ (by omega)] at a b
    rw [← a, ← b]
    ext <;> simp [knotVertex, diff]

/-- The plane part of the direction for the pieces `j` and `j + 1`: perpendicular to `y` at the two
ends of the passage. -/
def turnVector (s : Fin 2) (d : ℤ × ℤ) (j : ℕ) : ℤ × ℤ :=
  (if j = 0 ∨ j = 85 then 0 else (pieceStep s d j).1 + (pieceStep s d (j + 1)).1,
    (pieceStep s d j).2 + (pieceStep s d (j + 1)).2)

/-- The offsets of the passages through a bore. -/
def passageOffsets : Fin 2 → List (ℤ × ℤ) :=
  ![[(-200, 200), (-140, 234), (200, -200), (260, -166)],
    [(-200, 200), (-140, 234), (200, -200), (0, 0), (260, -166), (60, 34)]]

set_option maxRecDepth 100000 in
/-- These are all of them. -/
theorem passageOffset_mem : ∀ s i : Fin 2, ∀ h ∈ [(-1 : ℤ), 1], ∀ e ∈ movedPassages s i,
    passageOffset s (edgeStart h i e) ∈ passageOffsets s := by
  decide +kernel

/-- From the piece `j` on, the sum of two steps in a row, perpendicular to `y` at the ends,
advances on both of them. -/
def turnsB : ℕ → List (ℤ × ℤ) → Bool
  | j, D :: E :: l =>
    let x := if j = 0 ∨ j = 85 then 0 else D.1 + E.1
    let y := D.2 + E.2
    ((D == (0, 0)) || decide (1 ≤ D.1 * x + D.2 * y)) &&
      ((E == (0, 0)) || decide (1 ≤ E.1 * x + E.2 * y)) && turnsB (j + 1) (E :: l)
  | _, _ => true

/-- What the check says of two steps in a row. -/
theorem advances_of_turnsB : ∀ {l : List (ℤ × ℤ)} {k j : ℕ}, turnsB k l = true →
    j + 1 < l.length → ∀ D ∈ [l.getD j 0, l.getD (j + 1) 0], D = (0, 0) ∨
      1 ≤ D.1 * (if k + j = 0 ∨ k + j = 85 then 0 else (l.getD j 0).1 + (l.getD (j + 1) 0).1) +
        D.2 * ((l.getD j 0).2 + (l.getD (j + 1) 0).2)
  | [], _, _, _, hj => by simp at hj
  | [_], _, _, _, hj => by simp at hj
  | A :: B :: l, k, 0, h, _ => by
    simp only [turnsB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simpa using h.1
  | A :: B :: l, k, j + 1, h, hj => by
    simp only [turnsB, Bool.and_eq_true] at h
    simpa [Nat.add_right_comm, Nat.add_assoc] using
      advances_of_turnsB (j := j) h.2 (by simpa using hj)

set_option maxRecDepth 100000 in
/-- The check holds at the offsets of the passages. -/
theorem turnsB_pieceSteps : ∀ s : Fin 2, ∀ d ∈ passageOffsets s,
    turnsB 0 (pieceSteps s d) = true := by
  decide +kernel

/-- It advances on both pieces where their plane points move. -/
theorem turnVector_advances (s : Fin 2) {d : ℤ × ℤ} (hd : d ∈ passageOffsets s) (j : Fin 86) :
    ∀ D ∈ [pieceStep s d j, pieceStep s d (j + 1)], D = (0, 0) ∨
      1 ≤ D.1 * (turnVector s d j).1 + D.2 * (turnVector s d j).2 := by
  simpa [turnVector, pieceStep] using advances_of_turnsB (turnsB_pieceSteps s d hd)
    (j := j) (by rw [length_pieceSteps]; omega)

/-- **A direction for two pieces in a row**: it advances on both edges and on the image of the
passage along either, it increases with `x`, and at the ends it is perpendicular to `y`. -/
theorem exists_passage_direction {s i : Fin 2} {h : ℤ} (hh : h ∈ [(-1 : ℤ), 1]) {e : ℕ}
    (he : e ∈ movedPassages s i) {j : ℕ} (hj : j < 86) :
    let A := edgeStart h i e
    let V := risingVertices s A (edgeEnd h i e)
    let δ := coarseOffset (passageOffset s A)
    ∃ W : E3, W 0 = 1 ∧ (j = 0 ∨ j = 85 → W 1 = 0) ∧
      (∀ k ∈ [j, j + 1], 0 < ⟪point (1/4000000000) (V.getD (k + 1) (0, 0, 0)) -
        point (1/4000000000) (V.getD k (0, 0, 0)), W⟫_ℝ) ∧
      ∀ k ∈ [j, j + 1], ∀ u, InPiece k u → 0 < ⟪deriv (profileCurve s δ) u, W⟫_ℝ := by
  intro A V δ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hup, -, -, hdom⟩ := passage_facts s i h hh e he
  obtain ⟨M, hM⟩ := exists_slope_le 0 4000
  set v := turnVector s (passageOffset s A) j
  set g : ℕ → ℝ := fun k => |M| * |((risingStep V k).1 : ℝ)| +
    |(((V.getD (k + 1) (0, 0, 0)).1 - (V.getD k (0, 0, 0)).1 : ℤ) : ℝ)|
  set l : ℝ := g j + g (j + 1) + 1 with hl
  have hg : ∀ k, 0 ≤ g k := fun k => by positivity
  have hgl : ∀ k ∈ [j, j + 1], g k < l := by
    simp only [List.forall_mem_cons, hl]
    exact ⟨by linarith [hg (j + 1)], by linarith [hg j], by simp⟩
  have hk87 : ∀ k ∈ [j, j + 1], k < 87 := by simp; omega
  have key : ∀ k ∈ [j, j + 1], risingStep V k = (0, 0) ∨
      (1 : ℝ) ≤ (risingStep V k).1 * v.1 + (risingStep V k).2 * v.2 := fun k hk =>
    (turnVector_advances s (passageOffset_mem s i h hh e he) ⟨j, hj⟩ _ (by
      rw [risingStep_eq hh he (hk87 k hk)]
      rcases List.mem_pair.1 hk with rfl | rfl <;> simp)).imp id
      fun h => by exact_mod_cast h
  refine ⟨!₂[1, l * v.1, l * v.2], rfl, fun hend => by simp [v, turnVector, hend], ?_, ?_⟩
  · intro k hk
    have ee : ⟪point (1/4000000000) (V.getD (k + 1) (0, 0, 0)) -
        point (1/4000000000) (V.getD k (0, 0, 0)), !₂[1, l * v.1, l * v.2]⟫_ℝ =
        1/4000000000 * ((((V.getD (k + 1) (0, 0, 0)).1 - (V.getD k (0, 0, 0)).1 : ℤ) : ℝ) +
          l * ((risingStep V k).1 * v.1 + (risingStep V k).2 * v.2)) := by
      simp [point, risingStep, diff, PiLp.inner_apply, Fin.sum_univ_three]
      ring
    rw [ee]
    refine mul_pos (by norm_num) ?_
    rcases key k hk with h0 | h1
    · have := hup ⟨k, hk87 k hk⟩ h0
      simp only [h0, Int.cast_zero, zero_mul, add_zero, mul_zero, Int.cast_pos, sub_pos]
      exact this
    · nlinarith [neg_abs_le (((V.getD (k + 1) (0, 0, 0)).1 - (V.getD k (0, 0, 0)).1 : ℤ) : ℝ),
        hgl k hk, mul_nonneg (abs_nonneg M) (abs_nonneg ((risingStep V k).1 : ℝ)), hg k]
  · intro k hk u hu
    obtain ⟨σ, hσ, a, ha, hp, hd⟩ := exists_profilePlane_piece hh he (hk87 k hk) hu
    rw [(hasDerivAt_profileCurve hd).deriv]
    set m := deriv pairX (profilePlane s δ u).re with hm
    have hmM : |m| ≤ |M| := by
      refine (hM _ ?_).trans (le_abs_self M)
      rw [hp]
      have b : ∀ n ≤ k + 1, 0 ≤ ((V.getD n (0, 0, 0)).2.1 : ℝ) ∧
          ((V.getD n (0, 0, 0)).2.1 : ℝ) ≤ 4000 * 4000000000 := fun n hn => by
        obtain ⟨p, q⟩ := hdom ⟨n, by have := hk87 k hk; omega⟩
        refine ⟨by exact_mod_cast p, ?_⟩
        have := (Int.cast_le (R := ℝ)).2 q
        simp only [fineUnit] at this
        push_cast at this
        simp only [V, A]
        linarith
      obtain ⟨p₀, p₁⟩ := b k (by omega)
      obtain ⟨q₀, q₁⟩ := b (k + 1) le_rfl
      simp only [V, A] at p₀ p₁ q₀ q₁
      have e : ∀ P Q : ℤ × ℤ, (finePlane P + σ • (finePlane Q - finePlane P)).re =
          ((1 - σ) * P.1 + σ * Q.1) / 4000000000 := fun P Q => by
        simp [finePlane]
        ring
      rw [mem_Icc, e, le_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
      constructor <;> nlinarith [mul_nonneg hσ.1 q₀, mul_nonneg (sub_nonneg.2 hσ.2) p₀,
        mul_le_mul_of_nonneg_left q₁ hσ.1, mul_le_mul_of_nonneg_left p₁ (sub_nonneg.2 hσ.2)]
    have ei : ⟪!₂[1 + m * (a * ((risingStep V k).1 : ℝ)), a * (risingStep V k).1,
        a * (risingStep V k).2], !₂[1, l * v.1, l * v.2]⟫_ℝ =
        1 + a * (m * (risingStep V k).1 +
          l * ((risingStep V k).1 * v.1 + (risingStep V k).2 * v.2)) := by
      simp [PiLp.inner_apply, Fin.sum_univ_three]
      ring
    have eD : (V.getD (k + 1) (0, 0, 0)).2 - (V.getD k (0, 0, 0)).2 = risingStep V k := rfl
    rw [eD, ei]
    rcases key k hk with h0 | h1
    · simp [h0]
    · have h2 : |m * ((risingStep V k).1 : ℝ)| ≤ g k := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right hmM (abs_nonneg _)).trans
          (le_add_of_nonneg_right (abs_nonneg _))
      have h3 : 0 ≤ m * (risingStep V k).1 +
          l * ((risingStep V k).1 * v.1 + (risingStep V k).2 * v.2) := by
        nlinarith [neg_abs_le (m * ((risingStep V k).1 : ℝ)), hgl k hk, hg k]
      positivity

end FarFloer.HaydenSundberg

end
