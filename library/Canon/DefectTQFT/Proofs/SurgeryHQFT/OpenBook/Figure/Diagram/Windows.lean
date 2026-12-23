/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Coordinates.Path
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Isotopy
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.SpiderMove
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.StraightSupport

/-!
# The windows of the moves of the spiders

The window of a flip is the inside of its quadrilateral during a stretch of time round the middle
of the flip, inside the straight page.  Of the straight picture it meets the spider of the flip
and the strands of its four triangles only.  The middle may be shifted to any mean of the ends of
the legs with weights at most one half: then with nearly unstraightened legs, a small range and a
small corner the move of the spider keeps this part of the picture in the window, and moves
nothing of it at the ends of the stretch.

## Main definitions

* `Cell.quadCorner`, `Cell.quadInside`: the corners and the inside of a quadrilateral.
* `Cell.windowRoom`, `Cell.windowPart`: a window and the part of the picture in it.
* `Cell.legEnd`, `Cell.windowShift`: the ends of the legs and the shift to a mean of them.

## Main results

* `Cell.windowRoom_mem_straightDomain`, `Cell.pairwise_disjoint_windowRoom`: windows are inside
  and apart.
* `Cell.isCompact_windowPart`, `Cell.mem_windowPart`: the part of the picture.
* `Cell.exists_windowBound`: the move of the spider stays in the window.
-/

open Set Filter Function Topology RibbonGraphB
open scoped ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip Schedule after)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (bary)
open MoveBall (solid lowerDepth upperDepth)

/-! ### The model -/

/-- The coordinates of a combination of two points of the model. -/
theorem bary_add_smul_eq (v u : ℝ × ℝ × ℝ) (a : ℝ) (i : Fin 4) :
    bary (v + a • u) i = bary v i + a * (bary u i - 1 / 4) := by
  rw [MoveBall.bary_add_smul]
  rfl

/-- The coordinates of a mean. -/
theorem bary_sum_smul {μ : Fin 4 → ℝ} (hμ : ∑ j, μ j = 1) (u : Fin 4 → ℝ × ℝ × ℝ) (i : Fin 4) :
    bary (∑ j, μ j • u j) i = ∑ j, μ j * bary (u j) i := by
  simp only [Fin.sum_univ_four] at hμ
  fin_cases i <;> simp [Fin.sum_univ_four, bary] <;> linear_combination (-1 / 4 : ℝ) * hμ

/-- The coordinates of the model add up through the vertical one. -/
theorem bary_zero_add_two (v : ℝ × ℝ × ℝ) : bary v 0 + bary v 2 = (1 + v.2.2) / 2 := by
  simp [bary]
  ring

/-- The tetrahedron is compact. -/
theorem isCompact_solid : IsCompact solid := by
  refine Metric.isCompact_of_isClosed_isBounded MoveBall.isClosed_solid
    ((isBounded_iff_forall_norm_le).2 ⟨2, fun w hw => ?_⟩)
  have h₀ := hw 0
  have h₁ := hw 1
  have h₂ := hw 2
  have h₃ := hw 3
  simp [bary] at h₀ h₁ h₂ h₃
  simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **A point of a piece has room for a shift**: off the ends of the legs each coordinate is more
than a twelfth of the roof over the heights, read in any order of the corners. -/
theorem roof_lt_bary {w : ℝ × ℝ × ℝ}
    (hw : w ∈ DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1)
    (ρ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    max 0 (1 - |3 * (slot ρ w).2.2|) / 12 < bary w i := by
  have hz : (slot ρ w).2.2 = 2 * (bary w (ρ 0) + bary w (ρ 2)) - 1 := by
    have h := bary_zero_add_two (slot ρ w)
    simp only [bary_slot] at h
    linarith
  have hpos := piece_subset_openTetrahedron hw i
  have hne : ρ 0 ≠ ρ 2 := ρ.injective.ne (by decide)
  have main : 1 / 12 < bary w i ∨ ∃ r,
      |(slot ρ w).2.2| ≥ r ∧ (1 - 3 * r) / 12 < bary w i := by
    rcases hw with ⟨q, hq, rfl⟩ | hw
    · left
      obtain ⟨⟨a₀, a₁⟩, b₀, b₁⟩ := hq
      have hs : Real.sqrt 2 / 2 ≤ 1 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      have hx : |3 / 5 * (q.1 - 1 / 2) * (Real.sqrt 2 / 2)| ≤ 3 / 10 := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 2 / 2)]
        calc |3 / 5 * (q.1 - 1 / 2)| * (Real.sqrt 2 / 2) ≤ 3 / 10 * 1 :=
              mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) hs (by positivity) (by norm_num)
          _ = _ := mul_one _
      obtain ⟨x₀, x₁⟩ := abs_le.1 hx
      fin_cases i <;> simp [DualModel.square, bary] <;> linarith
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hw
      set z := DualModel.height j t with hzdef
      obtain ⟨r₀, r₁⟩ := DualModel.tenth_le_radius z
      set r := DualModel.radius z with hrdef
      have hz₃ : |z| < 1 / 3 := by
        rw [hzdef, DualModel.abs_height ht.1]
        linarith [ht.2]
      obtain ⟨z₀, z₁⟩ := abs_lt.1 hz₃
      rcases le_or_gt |z| (1 / 5) with hle | hgt
      · left
        obtain ⟨z₂, z₃⟩ := abs_le.1 hle
        have hr : r = 1 / 10 := DualModel.radius_eq_tenth hle
        have key : ∀ c : ℝ, |c| ≤ 1 → |DualModel.side j * r * c| ≤ 1 / 10 := fun c hc => by
          rw [abs_mul, abs_mul, DualModel.abs_side, one_mul, hr, abs_of_pos (by norm_num)]
          exact mul_le_of_le_one_right (by norm_num) hc
        obtain ⟨s₀, s₁⟩ := abs_le.1 (key _ (Real.abs_sin_le_one (DualModel.angle z)))
        obtain ⟨c₀, c₁⟩ := abs_le.1 (key _ (Real.abs_cos_le_one (DualModel.angle z)))
        fin_cases i <;>
          simp [DualModel.leg, DualModel.turn, bary, ← hzdef, ← hrdef] <;> linarith
      · refine Or.inr ⟨r, ?_, ?_⟩
        · rw [hz]
          have hr : r ≤ |z| := r₁.trans_eq (max_eq_right (by linarith))
          have hrr : |DualModel.side j * r| = r := by
            rw [abs_mul, DualModel.abs_side, one_mul, abs_of_pos (DualModel.radius_pos z)]
          obtain ⟨a, c, ha, hc⟩ : ∃ a c, ρ 0 = a ∧ ρ 2 = c := ⟨_, _, rfl, rfl⟩
          rw [ha, hc] at hne ⊢
          rcases lt_abs.1 hgt with h | h
          · have hang := DualModel.angle_eq_quarter (z := z) h.le
            fin_cases a <;> fin_cases c <;> simp at hne <;>
              simp [DualModel.leg, DualModel.turn, bary, ← hzdef, ← hrdef, hang] <;>
              ring_nf <;> (try rw [abs_neg]) <;>
              first | exact hr | exact hrr.ge
          · have hang := DualModel.angle_eq_zero (z := z) (by linarith)
            fin_cases a <;> fin_cases c <;> simp at hne <;>
              simp [DualModel.leg, DualModel.turn, bary, ← hzdef, ← hrdef, hang] <;>
              ring_nf <;> (try rw [abs_neg]) <;>
              first | exact hr | exact hrr.ge
        · have hr : r ≤ |z| := r₁.trans_eq (max_eq_right (by linarith))
          have key : ∀ c : ℝ, |c| ≤ 1 → |DualModel.side j * r * c| ≤ r := fun c hc => by
            rw [abs_mul, abs_mul, DualModel.abs_side, one_mul,
              abs_of_pos (DualModel.radius_pos z)]
            exact mul_le_of_le_one_right (DualModel.radius_pos z).le hc
          obtain ⟨s₀, s₁⟩ := abs_le.1 (key _ (Real.abs_sin_le_one (DualModel.angle z)))
          obtain ⟨c₀, c₁⟩ := abs_le.1 (key _ (Real.abs_cos_le_one (DualModel.angle z)))
          have := le_abs_self z
          have := neg_abs_le z
          fin_cases i <;>
            simp [DualModel.leg, DualModel.turn, bary, ← hzdef, ← hrdef] <;> linarith
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < 3 by norm_num), div_lt_iff₀ (by norm_num), max_lt_iff]
  refine ⟨by positivity, ?_⟩
  rcases main with h | ⟨r, hr, h⟩ <;> linarith [abs_nonneg (slot ρ w).2.2]

/-! ### Quadrilaterals -/

/-- **The inside of a quadrilateral.** -/
def quadInside (P : Fin 4 → ℂ) : Set ℂ :=
  place P '' DualModel.openTetrahedron

variable {P : Fin 4 → ℂ}

theorem place_eq_add (P : Fin 4 → ℂ) (u : ℝ × ℝ × ℝ) :
    place P u = place P 0 + ∑ a, MoveBall.baryRate a u • P a := by
  simpa using place_add_smul P 0 u 1

theorem place_mean {μ : Fin 4 → ℝ} (hμ : ∑ j, μ j = 1) (u : Fin 4 → ℝ × ℝ × ℝ) :
    place P (∑ j, μ j • u j) = ∑ j, μ j • place P (u j) := by
  simp only [place, bary_sum_smul hμ, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem convex_quadInside (P : Fin 4 → ℂ) : Convex ℝ (quadInside P) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
  have e : ∀ i, bary (a • u + b • v) i = a * bary u i + b * bary v i := fun i => by
    obtain rfl : b = 1 - a := by linarith
    fin_cases i <;> simp [bary] <;> ring
  refine ⟨a • u + b • v, fun i => ?_, ?_⟩
  · rw [e]
    rcases ha.eq_or_lt with rfl | h
    · simpa [show b = 1 by linarith] using hv i
    · linarith [mul_pos h (hu i), mul_nonneg hb (hv i).le]
  · simp only [place, e, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]

theorem isOpen_quadInside (hP : LinearIndependent ℝ ![P 1 - P 3, P 2 - P 0]) :
    IsOpen (quadInside P) := by
  let L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun u => ∑ a, MoveBall.baryRate a u • P a
      map_add' := fun u v => by
        simp [Fin.sum_univ_four, MoveBall.baryRate, bary]; ring
      map_smul' := fun t u => by
        simp [Fin.sum_univ_four, MoveBall.baryRate, bary]; ring }
  have hL : Surjective L := by
    rw [← LinearMap.range_eq_top]
    refine top_le_iff.1 ((hP.span_eq_top_of_card_eq_finrank (by simp)).ge.trans
      (Submodule.span_le.2 ?_))
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · refine ⟨(2, 0, 0), ?_⟩
      simp [L, Fin.sum_univ_four, MoveBall.baryRate, bary]
      ring
    · refine ⟨(0, 2, 0), ?_⟩
      simp [L, Fin.sum_univ_four, MoveBall.baryRate, bary]
      ring
  have e : place P = (fun z => place P 0 + z) ∘ L := funext fun u => place_eq_add P u
  rw [quadInside, e, image_comp]
  exact (isOpenMap_add_left _) _
    ((L.isOpenMap_of_finiteDimensional hL) _ DualModel.isOpen_openTetrahedron)

/-- A point of the model off the two edges over the diagonals goes inside. -/
theorem place_mem_quadInside {r : Ratios} (hP : IsCut r P) {u : ℝ × ℝ × ℝ} (hu : u ∈ solid)
    (h : 0 < lowerDepth u ∨ 0 < upperDepth u) : place P u ∈ quadInside P := by
  rw [MoveBall.lowerDepth_eq, MoveBall.upperDepth_eq] at h
  have h₂ : r.coeff 2 = 1 - r.coeff 0 := by linarith [r.sum₀]
  have h₃ : r.coeff 3 = 1 - r.coeff 1 := by linarith [r.sum₁]
  have h₄ : ∀ a, r.coeff a < 1 := fun a => by
    match a with
    | 0 => linarith [r.pos 2, r.sum₀]
    | 1 => linarith [r.pos 3, r.sum₁]
    | 2 => linarith [r.pos 0, r.sum₀]
    | 3 => linarith [r.pos 1, r.sum₁]
  have key : ∀ t : ℝ, (∀ a, 0 < bary u a + t * MoveBall.baryRate a ((slope r).1, (slope r).2, 1)) →
      place P u ∈ quadInside P := fun t ht =>
    ⟨_, fun a => by rw [MoveBall.bary_add_smul]; exact ht a, place_add_smul_slope hP u t⟩
  rcases h with h | h
  · obtain ⟨h0, h2⟩ := lt_min_iff.1 (by linarith : 0 < min (bary u 0) (bary u 2))
    refine key (-min (bary u 0) (bary u 2)) fun a => ?_
    have m₀ := min_le_left (bary u 0) (bary u 2)
    have m₂ := min_le_right (bary u 0) (bary u 2)
    have hm : 0 < min (bary u 0) (bary u 2) := lt_min h0 h2
    have hc := mul_lt_mul_of_pos_left (h₄ a) hm
    have hc' := mul_pos hm (r.pos a)
    rw [baryRate_slope]
    fin_cases a <;> simp [DualModel.isUpper] at hc hc' ⊢ <;>
      linarith [hu 1, hu 3]
  · obtain ⟨h1, h3⟩ := lt_min_iff.1 (by linarith : 0 < min (bary u 1) (bary u 3))
    refine key (min (bary u 1) (bary u 3)) fun a => ?_
    have m₁ := min_le_left (bary u 1) (bary u 3)
    have m₃ := min_le_right (bary u 1) (bary u 3)
    have hm : 0 < min (bary u 1) (bary u 3) := lt_min h1 h3
    have hc := mul_lt_mul_of_pos_left (h₄ a) hm
    have hc' := mul_pos hm (r.pos a)
    rw [baryRate_slope]
    fin_cases a <;> simp [DualModel.isUpper] at hc hc' ⊢ <;>
      linarith [hu 0, hu 2]

/-- The end of a leg goes inside, read in any order. -/
theorem place_leg_one_mem {r : Ratios} (hP : IsCut r P) (ρ : Equiv.Perm (Fin 4)) (j : Fin 4) :
    place P (slot ρ (DualModel.leg j 1)) ∈ quadInside P := by
  have hb : ∀ a, bary (slot ρ (DualModel.leg j 1)) a = if ρ a = j then 0 else 1 / 3 := fun a => by
    rw [bary_slot, TetraSystem.bary_leg_one]
    rcases Fin.eq_self_or_eq_succAbove j (ρ a) with h | ⟨m, h⟩
    · simp [h]
    · simp [h, Fin.succAbove_ne]
  refine place_mem_quadInside hP (fun a => by rw [hb]; split <;> norm_num) ?_
  rw [MoveBall.lowerDepth_eq, MoveBall.upperDepth_eq]
  have key : ∀ a, a ≠ ρ.symm j → 0 < bary (slot ρ (DualModel.leg j 1)) a := fun a ha => by
    rw [hb, if_neg fun e => ha (by rw [← e, Equiv.symm_apply_apply])]
    norm_num
  obtain ⟨b, hbj⟩ : ∃ b, ρ.symm j = b := ⟨_, rfl⟩
  rw [hbj] at key
  fin_cases b
  · exact Or.inr (mul_pos four_pos (lt_min (key 1 (by decide)) (key 3 (by decide))))
  · exact Or.inl (mul_pos four_pos (lt_min (key 0 (by decide)) (key 2 (by decide))))
  · exact Or.inr (mul_pos four_pos (lt_min (key 1 (by decide)) (key 3 (by decide))))
  · exact Or.inl (mul_pos four_pos (lt_min (key 0 (by decide)) (key 2 (by decide))))

/-! ### Windows -/

variable {n N : ℕ} {W : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)} (hr : Schedule W T l)

/-- The corners of the quadrilateral of a flip, with the centres at its depth. -/
def quadCorner (k : Fin l.length) : Fin 4 → ℂ :=
  flipCorner (centres W (hr.depth (k.1 + 1))) l[k.1]

theorem spiderCorner_eq (k : Fin l.length) :
    flipCorner ((centres W ∘ hr.time) (((k.1 : ℝ) + 1 / 2) / l.length)) l[k.1] =
      quadCorner hr k := by
  rw [centres_time_middle hr k]
  rfl

theorem isCut_quadCorner (k : Fin l.length) : IsCut (hr.ratios k) (quadCorner hr k) :=
  hr.coeff_smul_position k

theorem linearIndependent_quadCorner (k : Fin l.length) : LinearIndependent ℝ
    ![quadCorner hr k 1 - quadCorner hr k 3, quadCorner hr k 2 - quadCorner hr k 0] :=
  linearIndependent_diagonals (hr.valid k.isLt) (hr.isStage_end k.isLt.le)

/-- **The window of a flip**: the inside of its quadrilateral at times within `b` of its middle, in
the units of one flip. -/
def windowRoom (k : Fin l.length) (b : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | straightPoint p ∈ quadInside (quadCorner hr k) ∧
    |(l.length : ℝ) * p.2.2 - (k.1 + 1 / 2)| < b}

theorem windowRoom_mono (k : Fin l.length) {b b' : ℝ} (h : b ≤ b') :
    windowRoom hr k b ⊆ windowRoom hr k b' :=
  fun _ hp => ⟨hp.1, hp.2.trans_le h⟩

theorem isOpen_windowRoom (k : Fin l.length) (b : ℝ) : IsOpen (windowRoom hr k b) :=
  ((isOpen_quadInside (linearIndependent_quadCorner hr k)).preimage
    Coordinates.contDiff_straightPoint.continuous).inter
    (isOpen_lt ((continuous_const.mul (continuous_snd.comp continuous_snd)).sub
      continuous_const).abs continuous_const)

theorem convex_windowRoom (k : Fin l.length) (b : ℝ) : Convex ℝ (windowRoom hr k b) := by
  rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ a c ha hc hac
  refine ⟨?_, ?_⟩
  · convert convex_quadInside _ hp hq ha hc hac using 1
    refine Complex.ext ?_ ?_ <;> simp [straightPoint]
  · obtain ⟨p₀, p₁⟩ := abs_lt.1 hp'
    obtain ⟨q₀, q₁⟩ := abs_lt.1 hq'
    have e : (l.length : ℝ) * (a • p + c • q).2.2 - (k.1 + 1 / 2) =
        a * ((l.length : ℝ) * p.2.2 - (k.1 + 1 / 2)) +
          c * ((l.length : ℝ) * q.2.2 - (k.1 + 1 / 2)) := by
      simp
      linear_combination ((k.1 : ℝ) + 1 / 2) * hac
    rw [e, abs_lt]
    exact (convex_Ioo (-b) b) ⟨p₀, p₁⟩ ⟨q₀, q₁⟩ ha hc hac

theorem pairwise_disjoint_windowRoom {b : ℝ} (hb : b ≤ 1 / 2) :
    Pairwise (Disjoint on fun k => windowRoom hr k b) := fun k k' hk =>
  Set.disjoint_left.2 fun p ⟨_, hp⟩ ⟨_, hp'⟩ => by
    obtain ⟨p₀, p₁⟩ := abs_lt.1 hp
    obtain ⟨q₀, q₁⟩ := abs_lt.1 hp'
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with h | h
    · have : (k.1 : ℝ) + 1 ≤ k'.1 := by exact_mod_cast h
      linarith
    · have : (k'.1 : ℝ) + 1 ≤ k.1 := by exact_mod_cast h
      linarith

/-- **A window is inside the straight page.** -/
theorem windowRoom_mem_straightDomain {k : Fin l.length} {b : ℝ} (hb : b ≤ 1 / 10)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ windowRoom hr k b) :
    p.2.2 ∈ Ioo (0 : ℝ) 1 ∧ straightPoint p ∈ straightDomain (centres W (hr.time p.2.2)) := by
  obtain ⟨⟨u, hu, e⟩, ht⟩ := hp
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 k.pos
  have hk : (k.1 : ℝ) + 1 ≤ l.length := by exact_mod_cast k.isLt
  obtain ⟨t₀, t₁⟩ := abs_lt.1 ht
  have h₀ : 0 < p.2.2 :=
    pos_of_mul_pos_right (by linarith [(Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1)]) hF.le
  have h₁ : p.2.2 < 1 :=
    lt_of_mul_lt_mul_left (by linarith : (l.length : ℝ) * p.2.2 < l.length * 1) hF.le
  have hus : u ∈ solid := fun i => (hu i).le
  have hd : 0 < lowerDepth u := by
    rw [MoveBall.lowerDepth_eq]
    exact mul_pos four_pos (lt_min (hu 0) (hu 2))
  have h := (bookChart_quad hr
    (q := ContinuousMap.const (page n × Icc (0 : ℝ) 1) PUnit.unit.{1}) (fun _ => rfl) k
    (t := ⟨p.2.2, h₀.le, h₁.le⟩) (ht.le.trans hb)
    ((proj_fibrePoint_mem_iff l[k.1].order (hr.ratios k) hus).2 (Or.inl hd))).1
  rw [sum_fibrePoint_smul _ _ hus] at h
  have hc : centres W (hr.time p.2.2) = centres W (hr.depth (k.1 + 1)) :=
    centres_time_of_window hr k (ht.le.trans hb)
  refine ⟨⟨h₀, h₁⟩, ?_⟩
  rw [← e, quadCorner, ← hc]
  exact h

/-- A window is off the axis. -/
theorem windowRoom_subset_upright {k : Fin l.length} {b : ℝ} (hb : b ≤ 1 / 10) :
    windowRoom hr k b ⊆ Coordinates.upright n := fun _ hp =>
  have h := windowRoom_mem_straightDomain hr hb hp
  ⟨h.1, Coordinates.re_straightPos_lt (Coordinates.offSlits_of_mem_straightDomain h.2).2⟩

/-- **The part of the straight picture in a window.** -/
def windowPart (S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (k : Fin l.length) :
    Set (ℝ × ℝ × ℝ) :=
  straightSupport hr S ∩ {p | straightPoint p ∈ place (quadCorner hr k) '' solid ∧
    |(l.length : ℝ) * p.2.2 - (k.1 + 1 / 2)| ≤ 1 / 20}

variable {e : Fin l.length → ℝ × ℝ} {δ : Fin l.length → ℝ}
  {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

theorem isCompact_windowPart (hS : ∀ k, IsStraightening (e k) (δ k) (S k)) (k : Fin l.length) :
    IsCompact (windowPart hr S k) :=
  (isCompact_straightSupport hr hS).inter_right
    (((isCompact_solid.image (contDiff_place _).continuous).isClosed.preimage
      Coordinates.contDiff_straightPoint.continuous).inter
      (isClosed_le ((continuous_const.mul (continuous_snd.comp continuous_snd)).sub
        continuous_const).abs continuous_const))

/-- **Nothing else of the picture is in a window.** -/
theorem mem_windowPart {k : Fin l.length} {b : ℝ} (hb : b ≤ 1 / 20) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ straightSupport hr S) (hk : p ∈ windowRoom hr k b) : p ∈ windowPart hr S k := by
  obtain ⟨⟨u, hu, hp'⟩, ht⟩ := hk
  exact ⟨hp, ⟨u, fun i => (hu i).le, hp'⟩, ht.le.trans hb⟩

/-- **The end of a leg**: the middle of the triangle opposite a corner. -/
def legEnd (k : Fin l.length) (j : Fin 4) : ℂ :=
  place (quadCorner hr k) (slot l[k.1].order (DualModel.leg j 1))

/-- **The shift of the middle of a window to a mean of the ends of the legs.** -/
def windowShift (k : Fin l.length) (μ : Fin 4 → ℝ) : ℝ × ℝ :=
  let o := toSpace (place (quadCorner hr k) 0) (windowTime l.length k 0)
  let x := Coordinates.screenFrame o (toSpace (∑ j, μ j • legEnd hr k j) o.2.2)
  (x.1, x.2.1)

/-- The middle of the triangle over the face opposite a corner is the end of its leg. -/
theorem centroid_eq_legEnd (k : Fin l.length) (j : Fin 4) (r : Bool) :
    centroid (centres W (hr.depth (k.1 + 1))) (l[k.1].vertex ∘ j.succAbove, r) =
      legEnd hr k j := by
  set ρ := l[k.1].order
  set c := centres W (hr.depth (k.1 + 1))
  have h : legEnd hr k j =
      ∑ i, bary (DualModel.leg j 1) i • position c (l[k.1].vertex i) := by
    rw [legEnd, place, ← Equiv.sum_comp ρ fun i => bary (DualModel.leg j 1) i • _]
    exact Finset.sum_congr rfl fun a _ => by rw [bary_slot]; rfl
  rw [h, Fin.sum_univ_succAbove _ j, TetraSystem.bary_leg_one, centroid, Finset.smul_sum]
  simp

/-- The middle of a triangle is its point with equal weights. -/
theorem centroid_eq_point (c : Fin n → ℂ) (T : Fin N → Ordered (Vertex n)) (i : Fin N) :
    centroid c (T i) = point (position c) (fun i => Stages.anticlockwise (T i)) i
      (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) := by
  simp only [centroid, point, Finset.smul_sum]
  refine (Equiv.sum_comp (Stages.turnover (T i).2)
    fun m => (1 / 3 : ℝ) • position c ((T i).1 m)).symm.trans (Finset.sum_congr rfl fun m _ => ?_)
  rw [show (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) m = (Fintype.card (Fin 3) : ℝ)⁻¹
    from rfl]
  simp [Stages.anticlockwise]

/-- The middle of a triangle is in no other. -/
theorem eq_of_centroid_eq_point {c : Fin n → ℂ} {T : Fin N → Ordered (Vertex n)}
    (h : Stages.IsStage c T) {i j : Fin N} {q : stdSimplex ℝ (Fin 3)}
    (e : centroid c (T i) = point (position c) (fun i => Stages.anticlockwise (T i)) j q) :
    j = i := by
  set tri := fun i => Stages.anticlockwise (T i)
  refine Finset.mem_singleton.1 (h.isPositive.mem_of_near
    (O := {y | ∀ m, 0 < edgeCross (position c) tri i m y}) ?_ (S := {i})
    (fun y hy _ _ => ⟨i, by simp, hy⟩) (j := j) (q := q) fun m => ?_)
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun q =>
      isOpen_lt continuous_const (continuous_edgeCross _ _ _ _)
  · rw [← e, centroid_eq_point, edgeCross_point]
    refine mul_pos ?_ (h.isPositive.area_pos i)
    rw [show (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) m = (Fintype.card (Fin 3) : ℝ)⁻¹
      from rfl]
    positivity

/-- **The middle of a triangle that a flip does not change is outside its quadrilateral.** -/
theorem centroid_notMem_place (k : Fin l.length) {i : Fin N} (hi : ∀ b, l[k.1].pair b ≠ i) :
    centroid (centres W (hr.depth (k.1 + 1))) (after T (l.take k.1) i) ∉
      place (quadCorner hr k) '' solid := by
  rintro ⟨u, hu, hu'⟩
  set c := centres W (hr.depth (k.1 + 1))
  set ρ := l[k.1].order
  obtain ⟨b, x, ex⟩ :=
    exists_proj_lowerFace ρ (hr.ratios k) (proj ρ (hr.ratios k) (fibrePoint ρ u))
  refine hi b (eq_of_centroid_eq_point (T := after T (l.take k.1)) (hr.isStage_end k.isLt.le)
    (q := stdSimplex.map (Stages.turnover (l[k.1].lower b).2) x) ?_)
  rw [← hu', point_face (v := l[k.1].vertex) (a := lowerFace ρ b) fun q => by
      rw [(hr.valid k.isLt).eq_lower, Stages.anticlockwise_turnover]
      rfl,
    ← Equiv.sum_comp ρ, ← sum_fibrePoint_smul ρ _ hu]
  exact (place_eq_of_proj_eq (isCut_quadCorner hr k) ex).symm

/-- **The strands over a window**: those of the four triangles at the ends of their legs, and
others, outside the quadrilateral. -/
theorem lane_cases {k : Fin l.length} {m : ℕ} (hm : m ≤ l.length) {i : Fin N} {s : ℝ}
    (hs : s ∈ laneSpan l m i) (hw : |(l.length : ℝ) * s - (k.1 + 1 / 2)| ≤ 1 / 20)
    (hin : centroid ((centres W ∘ hr.time) s) (after T (l.take m) i) ∈
      place (quadCorner hr k) '' solid) :
    ∃ j, centroid ((centres W ∘ hr.time) s) (after T (l.take m) i) = legEnd hr k j ∧
      MoveBall.rate / 12 ≤ |(l.length : ℝ) * s - (k.1 + 1 / 2)| := by
  classical
  obtain ⟨-, h₀, h₁⟩ := hs
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 k.pos
  rw [div_le_iff₀ hF] at h₀
  rw [le_div_iff₀ hF] at h₁
  obtain ⟨w₀, w₁⟩ := abs_le.1 hw
  have hr₀ : (0 : ℝ) ≤ MoveBall.rate / 12 := by norm_num [MoveBall.rate]
  have hlow : (m : ℝ) < k.1 + 2 := by split_ifs at h₀ <;> linarith
  have hhigh : (k.1 : ℝ) < m + 1 := by split_ifs at h₁ <;> linarith
  have hmk : m = k.1 ∨ m = k.1 + 1 := by
    have a : m < k.1 + 2 := by exact_mod_cast hlow
    have b : k.1 < m + 1 := by exact_mod_cast hhigh
    omega
  have hc : (centres W ∘ hr.time) s = centres W (hr.depth (k.1 + 1)) :=
    centres_time_of_window hr k (hw.trans (by norm_num))
  rw [hc] at hin ⊢
  have hv := hr.valid k.isLt
  have hout := fun i hi => centroid_notMem_place hr k (i := i) hi
  rcases hmk with rfl | rfl
  · by_cases hi : ∃ b, l[k.1].pair b = i
    · rw [if_pos ⟨k.isLt, hi⟩] at h₁
      obtain ⟨b, rfl⟩ := hi
      refine ⟨lowerFace l[k.1].order b, ?_, le_trans ?_ (neg_le_abs _)⟩
      · rw [hv.eq_lower]
        exact centroid_eq_legEnd hr k _ _
      · linarith
    · exact absurd hin (hout i (not_exists.1 hi))
  · have hnext : after T (l.take (k.1 + 1)) = l[k.1].apply (after T (l.take k.1)) :=
      Schedule.after_take_succ k.isLt
    rw [hnext] at hin ⊢
    by_cases hi : ∃ b, l[k.1].pair b = i
    · obtain ⟨b, rfl⟩ := hi
      rw [if_pos ⟨by simp, b, k.1.succ_pos, by simp⟩] at h₀
      push_cast at h₀
      refine ⟨upperFace l[k.1].order b, ?_, le_trans ?_ (le_abs_self _)⟩
      · rw [Flip.apply_pair hv.pair_ne]
        exact centroid_eq_legEnd hr k _ _
      · linarith
    · rw [Flip.apply_of_ne _ _ (not_exists.1 hi)] at hin
      exact absurd hin (hout i (not_exists.1 hi))

/-- **The move of a spider stays in its window.** -/
theorem exists_windowBound (k : Fin l.length) {μ : Fin 4 → ℝ} (hμ : ∀ j, μ j ≤ 1 / 2)
    (hsum : ∑ j, μ j = 1)
    (hdepth : ∀ j, (legEnd hr k j).im ≠ (place (quadCorner hr k) 0).im)
    {M : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ)}
    (hM : ∀ u, Coordinates.screenFrame
        (toSpace (place (quadCorner hr k) 0) (windowTime l.length k 0))
        (toSpace (place (quadCorner hr k) u) (windowTime l.length k u)) = M u) :
    ∃ η > 0, ∃ ε > 0, ∀ S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      (∀ j, ∀ w ∈ solid, S j w ∈ solid) → (∀ w ∈ solid, ‖S k w - w‖ ≤ η) →
      windowPart hr S k ⊆ windowRoom hr k (1 / 10) ∧
      ∀ B : Coordinates.SpiderMove, B.IsFit →
        B.origin = toSpace (place (quadCorner hr k) 0) (windowTime l.length k 0) →
        B.frame = M → B.shift = windowShift hr k μ →
        B.height = MoveBall.rate / (12 * l.length) → B.range < ε → B.corner < ε →
        ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ windowPart hr S k,
          B.apply r p ∈ windowRoom hr k (1 / 20) ∨ p ∈ B.still := by
  classical
  set P := quadCorner hr k with hPdef
  set ρ := l[k.1].order
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 k.pos
  have hcut := isCut_quadCorner hr k
  set o := toSpace (place P 0) (windowTime l.length k 0) with ho
  set h := MoveBall.rate / (12 * (l.length : ℝ)) with hhdef
  have hh : 0 < h := div_pos (by norm_num [MoveBall.rate]) (by positivity)
  set d := windowShift hr k μ with hd
  set m := ∑ j, μ j • slot ρ (DualModel.leg j 1) with hm
  have hmi : ∀ i, bary m i = (1 - μ (ρ i)) / 3 := fun i => by
    have e : ∀ j, μ j * bary (slot ρ (DualModel.leg j 1)) i =
        μ j / 3 - if j = ρ i then μ j / 3 else 0 := fun j => by
      rw [bary_slot, TetraSystem.bary_leg_one]
      rcases Fin.eq_self_or_eq_succAbove j (ρ i) with hj | ⟨q, hj⟩
      · simp [hj]
      · simp [hj, (Fin.succAbove_ne j q).symm]
        ring
    rw [hm, bary_sum_smul hsum, Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib,
      ← Finset.sum_div, hsum]
    simp
    ring
  -- the translation
  have hshift : ∀ (p : ℝ × ℝ × ℝ) (a : ℝ), Coordinates.screenUnframe o
      (Coordinates.screenFrame o p + a • (d.1, d.2, 0)) =
        toSpace (straightPoint p + a • (place P m - place P 0)) p.2.2 := fun p a => by
    rw [hm, place_mean hsum]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [hd, windowShift, ← hPdef, legEnd, Coordinates.screenFrame,
        Coordinates.screenUnframe, toSpace, straightPoint] <;> ring
  have hbend : ∀ (v : ℝ × ℝ × ℝ) (a : ℝ),
      place P (v + a • m) = place P v + a • (place P m - place P 0) := fun v a => by
    rw [place_add_smul, place_eq_add P m, add_sub_cancel_left]
  have htime : ∀ v, (l.length : ℝ) * windowTime l.length k.1 v - (k.1 + 1 / 2) =
      MoveBall.rate * (v.2.2 / 4) := fun v => by
    rw [windowTime, mul_div_cancel₀ _ hF.ne']
    ring
  -- where the spider may be
  set roof : ℝ × ℝ × ℝ → ℝ := fun v => max 0 (1 - |3 * v.2.2|) with hroof
  set G := {v | place P v ∈ quadInside P ∧ place P (v + roof v • m) ∈ quadInside P} with hGdef
  have hG : IsOpen G := ((isOpen_quadInside (linearIndependent_quadCorner hr k)).preimage
    (contDiff_place P).continuous).inter
    ((isOpen_quadInside (linearIndependent_quadCorner hr k)).preimage
      ((contDiff_place P).continuous.comp (continuous_id.add
        ((continuous_const.max (continuous_const.sub
          (continuous_const.mul (continuous_snd.comp continuous_snd)).abs)).smul
            continuous_const))))
  set K₀ := slot ρ '' (DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Icc (0 : ℝ) 1)
  have hK₀ : IsCompact K₀ := (((isCompact_Icc.prod isCompact_Icc :
      IsCompact unitSquare).image DualModel.contDiff_square.continuous).union
    (isCompact_iUnion fun j => isCompact_Icc.image (DualModel.contDiff_leg j).continuous)).image
      (contDiff_slot ρ).continuous
  have hK₀G : K₀ ⊆ G := by
    rintro _ ⟨w, hw, rfl⟩
    by_cases hw' : w ∈ DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1
    · have hpos := piece_subset_openTetrahedron hw'
      refine ⟨mem_image_of_mem _ fun i => by rw [bary_slot]; exact hpos _,
        mem_image_of_mem _ fun i => ?_⟩
      rw [bary_add_smul_eq, hmi, bary_slot]
      have hroom := roof_lt_bary hw' ρ (ρ i)
      have : 0 ≤ roof (slot ρ w) := le_max_left _ _
      simp only [hroof] at hroom this ⊢
      nlinarith [hμ (ρ i)]
    · obtain ⟨j, rfl⟩ : ∃ j, w = DualModel.leg j 1 := by
        rcases hw with hw | hw
        · exact absurd (Or.inl hw) hw'
        · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hw
          rcases ht.2.lt_or_eq with h | rfl
          · exact (hw' (Or.inr (mem_iUnion.2 ⟨j, t, ⟨ht.1, h⟩, rfl⟩))).elim
          · exact ⟨j, rfl⟩
      have hmem := place_leg_one_mem hcut ρ j
      have hzero : roof (slot ρ (DualModel.leg j 1)) = 0 := by
        refine max_eq_left (sub_nonpos.2 ?_)
        have hz := bary_zero_add_two (slot ρ (DualModel.leg j 1))
        have hne : ρ 0 ≠ ρ 2 := ρ.injective.ne (by decide)
        simp only [bary_slot, TetraSystem.bary_leg_one] at hz
        rcases Fin.eq_self_or_eq_succAbove j (ρ 0) with h₀ | ⟨q₀, h₀⟩ <;>
          rcases Fin.eq_self_or_eq_succAbove j (ρ 2) with h₂ | ⟨q₂, h₂⟩ <;>
          first
          | exact absurd (h₀.trans h₂.symm) hne
          | (simp [h₀, h₂] at hz; rw [le_abs];
             first | (left; linarith) | (right; linarith))
      exact ⟨hmem, by rw [hzero, zero_smul, add_zero]; exact hmem⟩
  obtain ⟨η, hη, hηG⟩ := hK₀.exists_cthickening_subset_open hG hK₀G
  -- the picture in the window
  set A := Metric.cthickening η K₀ ∩ solid
  set K := (fun v => toSpace (place P v) (windowTime l.length k.1 v)) '' A ∪
    ⋃ j : Fin 4, (fun s => toSpace (legEnd hr k j) s) '' (Icc (((k.1 : ℝ) + 9 / 20) / l.length)
      (((k.1 : ℝ) + 11 / 20) / l.length) ∩
        {s | MoveBall.rate / 12 ≤ |(l.length : ℝ) * s - (k.1 + 1 / 2)|}) with hKdef
  have hK : IsCompact K := ((hK₀.cthickening.inter_right MoveBall.isClosed_solid).image
      (contDiff_window P l.length k.1).continuous).union
    (isCompact_iUnion fun j => (isCompact_Icc.inter_right (isClosed_le continuous_const
      ((continuous_const.mul continuous_id).sub continuous_const).abs)).image
        (by unfold toSpace; fun_prop))
  have hspider : ∀ v ∈ A, toSpace (place P v) (windowTime l.length k.1 v) ∈
      windowRoom hr k (1 / 20) := by
    intro v hv
    refine ⟨?_, ?_⟩
    · exact (hηG hv.1).1
    · show |(l.length : ℝ) * windowTime l.length k.1 v - _| < _
      obtain ⟨z₀, z₁⟩ := abs_le.1 (MoveBall.abs_vertical_le hv.2)
      rw [htime, MoveBall.rate, abs_lt]
      constructor <;> linarith
  have hlane : ∀ (j : Fin 4) (s : ℝ), toSpace (legEnd hr k j) s ∈
      {p | straightPoint p ∈ quadInside P} := fun j s => place_leg_one_mem hcut ρ j
  obtain ⟨ε, hε, hbound⟩ := Coordinates.SpiderMove.exists_bound (o := o) (M := M) hh (d := d)
    (U := windowRoom hr k (1 / 20)) (K := K) (isOpen_windowRoom hr k _) (convex_windowRoom hr k _)
    ⟨mem_image_of_mem _ fun i => by fin_cases i <;> simp [bary], by
      simp [ho, toSpace, windowTime, mul_div_cancel₀ _ hF.ne']⟩
    (by
      have := hshift o 1
      rw [one_smul, one_smul, show Coordinates.screenFrame o o = 0 by
        simp [Coordinates.screenFrame, Prod.ext_iff], zero_add] at this
      rw [this, show straightPoint o + (place P m - place P 0) = place P m by
        simp [ho, straightPoint, toSpace]]
      exact ⟨mem_image_of_mem _ fun i => by rw [hmi]; linarith [hμ (ρ i)], by
        simp [ho, toSpace, windowTime, mul_div_cancel₀ _ hF.ne']⟩)
    hK (by
      rintro p (⟨v, hv, rfl⟩ | hp)
      · refine Or.inl ⟨hspider v hv, ?_⟩
        rw [hshift]
        refine ⟨?_, (hspider v hv).2⟩
        have e : |(Coordinates.screenFrame o
            (toSpace (place P v) (windowTime l.length k.1 v))).2.2 / h| = |3 * v.2.2| := by
          rw [← abs_neg]
          congr 1
          simp [Coordinates.screenFrame, ho, hhdef, toSpace, windowTime, MoveBall.rate]
          field_simp
          ring
        rw [e]
        show straightPoint (toSpace (place P v) _) + _ ∈ quadInside P
        rw [show straightPoint (toSpace (place P v) (windowTime l.length k.1 v)) = place P v
          from rfl, ← hbend]
        exact (hηG hv.1).2
      · obtain ⟨j, s, ⟨⟨hs₀, hs₁⟩, hs⟩, rfl⟩ := mem_iUnion.1 hp
        rw [div_le_iff₀ hF] at hs₀
        rw [le_div_iff₀ hF] at hs₁
        have eH : (Coordinates.screenFrame o (toSpace (legEnd hr k j) s)).2.2 / h =
            -((l.length : ℝ) * s - (k.1 + 1 / 2)) / (MoveBall.rate / 12) := by
          simp [Coordinates.screenFrame, ho, hhdef, toSpace, windowTime, MoveBall.rate]
          field_simp
        have hone : 1 ≤ |(Coordinates.screenFrame o (toSpace (legEnd hr k j) s)).2.2 / h| := by
          rw [eH, abs_div, abs_neg, abs_of_pos (show 0 < MoveBall.rate / 12 by
            norm_num [MoveBall.rate]), one_le_div (by norm_num [MoveBall.rate])]
          exact hs
        rcases lt_or_eq_of_le (show |(l.length : ℝ) * s - (k.1 + 1 / 2)| ≤ 1 / 20 from
            abs_le.2 ⟨by linarith, by linarith⟩) with hlt | heq
        · refine Or.inl ⟨⟨hlane j s, hlt⟩, ?_⟩
          rw [max_eq_left (by linarith), zero_smul, add_zero,
            Coordinates.screenUnframe_screenFrame]
          exact ⟨hlane j s, hlt⟩
        · refine Or.inr ⟨?_, ?_, ?_⟩
          · set v := M.symm (Coordinates.screenFrame o (toSpace (legEnd hr k j) s)) with hv
            have hz : (M v).2.2 = -(MoveBall.rate * (v.2.2 / 4)) / l.length := by
              rw [← hM v]
              simp [Coordinates.screenFrame, ho, toSpace, windowTime]
              field_simp
              ring
            rw [hv, M.apply_symm_apply] at hz
            rw [← hv] at hz
            have hv10 : |v.2.2| = 10 := by
              have e2 : (l.length : ℝ) * s - (k.1 + 1 / 2) = MoveBall.rate * (v.2.2 / 4) := by
                simp [Coordinates.screenFrame, ho, toSpace, windowTime] at hz
                field_simp at hz
                linear_combination (-1 / 8 : ℝ) * hz
              norm_num [e2, MoveBall.rate, abs_mul, abs_div] at heq
              linarith
            unfold MoveBall.radiusSq MoveBall.squeezeOuterSq MoveBall.outerRadiusSq
            nlinarith [sq_abs v.2.2, sq_nonneg v.1, sq_nonneg v.2.1]
          · simpa [Coordinates.screenFrame, ho, toSpace, sub_eq_zero] using (hdepth j).symm
          · have h1 : 1 < |(Coordinates.screenFrame o (toSpace (legEnd hr k j) s)).2.2 / h| := by
              rw [eH, abs_div, abs_neg, heq, MoveBall.rate]
              norm_num
            rwa [abs_div, abs_of_pos hh, one_lt_div hh] at h1)
  refine ⟨η, hη, ε, hε, fun S hmem hclose => ?_⟩
  have hsub : windowPart hr S k ⊆ K := by
    rintro p ⟨hp | hp, hin, ht⟩ <;> simp only [mem_iUnion] at hp
    · obtain ⟨k', w, hw, rfl⟩ := hp
      have hws : w ∈ solid := by
        rcases hw with ⟨q, hq, rfl⟩ | hw
        · exact fun i => (DualModel.square_mem_openTetrahedron hq i).le
        · obtain ⟨j, t, htj, rfl⟩ := mem_iUnion.1 hw
          rcases htj.2.lt_or_eq with h | rfl
          · exact fun i => (DualModel.leg_mem_openTetrahedron j ⟨htj.1, h⟩ i).le
          · intro i
            rw [TetraSystem.bary_leg_one]
            cases i using Fin.succAboveCases j <;> simp
      have hvs := hmem k' _ (slot_mem_solid l[k'.1].order hws)
      obtain ⟨a₀, a₁⟩ := abs_le.1 (abs_windowTime_sub_le k' hvs).1
      obtain ⟨b₀, b₁⟩ := abs_le.1 ht
      simp only [spider, toSpace] at b₀ b₁
      obtain rfl : k' = k := by
        refine Fin.ext ?_
        have a : (k'.1 : ℝ) < k.1 + 1 := by linarith
        have b : (k.1 : ℝ) < k'.1 + 1 := by linarith
        have a' : k'.1 < k.1 + 1 := by exact_mod_cast a
        have b' : k.1 < k'.1 + 1 := by exact_mod_cast b
        omega
      refine Or.inl ⟨S k' (slot ρ w), ⟨Metric.mem_cthickening_of_dist_le _ _ η _
        (mem_image_of_mem _ hw) (by rw [dist_eq_norm]; exact hclose _ (slot_mem_solid ρ hws)),
        hvs⟩, ?_⟩
      rw [spider, spiderCorner_eq]
    · obtain ⟨m, i, s, hs, rfl⟩ := hp
      obtain ⟨j, e, hs'⟩ := lane_cases hr (Nat.lt_succ_iff.1 m.2) hs ht hin
      refine Or.inr (mem_iUnion.2 ⟨j, s, ⟨?_, hs'⟩, ?_⟩)
      · obtain ⟨b₀, b₁⟩ := abs_le.1 ht
        simp only [toSpace] at b₀ b₁
        rw [mem_Icc, div_le_iff₀ hF, le_div_iff₀ hF]
        constructor <;> linarith
      · simp only [← e]
  refine ⟨fun p hp => ?_, fun B hB e₁ e₂ e₃ e₄ hr₁ hr₂ r hr' p hp =>
    hbound B hB e₁ e₂ e₃ e₄ hr₁ hr₂ r hr' p (hsub hp)⟩
  rcases hsub hp with ⟨v, hv, rfl⟩ | hp'
  · exact windowRoom_mono hr k (by norm_num) (hspider v hv)
  · obtain ⟨j, s, ⟨⟨hs₀, hs₁⟩, -⟩, rfl⟩ := mem_iUnion.1 hp'
    rw [div_le_iff₀ hF] at hs₀
    rw [le_div_iff₀ hF] at hs₁
    exact ⟨hlane j s, by simp only [toSpace]; rw [abs_lt]; constructor <;> linarith⟩

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
