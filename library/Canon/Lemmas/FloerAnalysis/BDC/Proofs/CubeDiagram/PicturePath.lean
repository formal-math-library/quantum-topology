/-
The edges of a picture as paths between the middles of the crossings.
-/
import Canon.Lemmas.Diagram.Picture.Chains
import Canon.Lemmas.Reidemeister.PolyPath

/-!
# The paths of a picture

The path of a dart of a picture, with the two half diagonals at its ends, is one piecewise linear
path from the middle of a crossing to the middle of a crossing.  Two of these paths meet only in
the middles, unless they are one path run both ways, and together they are what the picture draws
with no crossing smoothed.

## Main definitions

* `FloerAnalysis.BDC.routePoint`, `FloerAnalysis.BDC.routePath`: the path and its points.

## Main results

* `FloerAnalysis.BDC.routePath_eq`, `FloerAnalysis.BDC.iUnion_routePath`.
-/

open Set Diagram Diagram.PD

noncomputable section

namespace FloerAnalysis.BDC

variable (D : PD) (path : D.Dart → List (ℝ × ℝ))

/-- The number of segments of the path of a dart, the half diagonals included. -/
def routeLen (d : D.Dart) : ℕ :=
  (path d).length + 1

/-- The points of the path of a dart, from middle to middle. -/
def routePoint (d : D.Dart) (k : ℤ) : ℝ × ℝ :=
  (D.centre path d.1 :: (path d ++ [D.centre path (D.edge d).1])).getD k.toNat 0

/-- The path of a dart from middle to middle. -/
def routePath (d : D.Dart) : ℝ → ℝ × ℝ :=
  Reidemeister.polyPath (routePoint D path d)

variable {D} {path}

theorem continuous_routePath (d : D.Dart) : Continuous (routePath D path d) :=
  Reidemeister.continuous_polyPath _

/-- The path on one of its segments. -/
theorem routePath_add (d : D.Dart) (i : ℕ) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    routePath D path d (i + σ) =
      segPoint (routePoint D path d i) (routePoint D path d (i + 1)) σ := by
  rw [routePath, Reidemeister.polyPath_of_mem _ (k := (i : ℤ)) (by push_cast; linarith [hσ.1])
    (by push_cast; linarith [hσ.2])]
  refine Prod.ext ?_ ?_ <;> simp [segPoint]

theorem routePath_natCast (d : D.Dart) (k : ℕ) :
    routePath D path d k = routePoint D path d k := by
  rw [routePath, ← Int.cast_natCast, Reidemeister.polyPath_intCast]

theorem routePoint_zero (d : D.Dart) : routePoint D path d 0 = D.centre path d.1 := rfl

theorem routePoint_succ (d : D.Dart) {r : ℕ} (hr : r < (path d).length) :
    routePoint D path d ((r : ℤ) + 1) = (path d)[r] := by
  rw [routePoint, show ((r : ℤ) + 1).toNat = r + 1 by omega, List.getD_cons_succ]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append, hr]

theorem routePoint_last (d : D.Dart) :
    routePoint D path d (routeLen D path d) = D.centre path (D.edge d).1 := by
  simp [routePoint, routeLen]

/-- The parameters along a path are sums of the number of a segment and a part of it. -/
theorem exists_index {d : D.Dart} {τ : ℝ} (hτ : τ ∈ Icc 0 (routeLen D path d : ℝ)) :
    ∃ (i : ℕ) (σ : ℝ), i < routeLen D path d ∧ σ ∈ Icc (0 : ℝ) 1 ∧ τ = i + σ := by
  by_cases h : ⌊τ⌋₊ < routeLen D path d
  · exact ⟨⌊τ⌋₊, τ - ⌊τ⌋₊, h, ⟨by linarith [Nat.floor_le hτ.1],
      by linarith [Nat.lt_floor_add_one τ]⟩, by ring⟩
  · refine ⟨(path d).length, 1, Nat.lt_succ_self _, ⟨zero_le_one, le_rfl⟩, le_antisymm ?_ ?_⟩
    · exact hτ.2.trans_eq (by simp [routeLen])
    · have h' : (routeLen D path d : ℝ) ≤ τ :=
        le_trans (by exact_mod_cast not_lt.1 h) (Nat.floor_le hτ.1)
      simpa [routeLen] using h'

section Picture

variable (h : D.IsPicture path [])

include h

theorem path_edge (d : D.Dart) : path (D.edge d) = (path d).reverse :=
  h.isDrawing.path_edge d

theorem routeLen_edge (d : D.Dart) : routeLen D path (D.edge d) = routeLen D path d := by
  simp [routeLen, path_edge h]

theorem routePoint_one (d : D.Dart) : routePoint D path d 1 = (path d).headI := by
  have h3 := h.three_le d
  simpa [h.headI_eq] using routePoint_succ (path := path) d (r := 0) (by omega)

theorem routePoint_edge (d : D.Dart) {k : ℕ} (hk : k ≤ routeLen D path d) :
    routePoint D path (D.edge d) k =
      routePoint D path d ((routeLen D path d - k : ℕ) : ℤ) := by
  rcases k with _ | r
  · rw [Nat.cast_zero, Nat.sub_zero, routePoint_zero, routePoint_last]
  simp only [routeLen] at hk ⊢
  by_cases hr : r < (path d).length
  · rw [Nat.cast_succ, routePoint_succ _ (by rwa [path_edge h, List.length_reverse]),
      List.getElem_of_eq (path_edge h d), List.getElem_reverse,
      show (((path d).length + 1 - (r + 1) : ℕ) : ℤ) =
        (((path d).length - 1 - r : ℕ) : ℤ) + 1 by omega, routePoint_succ]
  · have e : r + 1 = routeLen D path (D.edge d) := by
      rw [routeLen_edge h, routeLen]
      omega
    rw [e, routePoint_last, D.edge_edge, routeLen_edge h]
    simp [routeLen, routePoint_zero]

theorem routePath_edge (d : D.Dart) {τ : ℝ} (hτ : τ ∈ Icc 0 (routeLen D path d : ℝ)) :
    routePath D path (D.edge d) τ = routePath D path d (routeLen D path d - τ) := by
  obtain ⟨i, σ, hi, hσ, rfl⟩ := exists_index hτ
  obtain ⟨j, hj⟩ : ∃ j : ℕ, routeLen D path d = i + j + 1 :=
    ⟨routeLen D path d - i - 1, by omega⟩
  have e : (routeLen D path d : ℝ) - (i + σ) = j + (1 - σ) := by
    rw [hj]
    push_cast
    ring
  rw [e, routePath_add _ _ hσ, routePath_add _ _ (σ := 1 - σ)
      ⟨by linarith [hσ.2], by linarith [hσ.1]⟩,
    show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; rfl, routePoint_edge h d hi.le,
    routePoint_edge h d hi, show ((routeLen D path d - i : ℕ) : ℤ) = (j : ℤ) + 1 by omega,
    show ((routeLen D path d - (i + 1) : ℕ) : ℤ) = (j : ℤ) by omega, PD.segPoint_swap]

/-- A point of a half diagonal in the frame. -/
theorem segPoint_centre_headI (c : D.Crossing) (j : ZMod 4) (σ : ℝ) :
    segPoint (D.centre path c) (path (c, D.overIndex c + j)).headI σ =
      D.frame path c (σ • PD.cornerCoord j) := by
  rw [← h.frame_corner, ← PD.frame_zero, ← PD.frame_segPoint]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp [segPoint]

/-- The first segment of a path is a half diagonal. -/
theorem routePath_first (c : D.Crossing) (i : ZMod 4) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    routePath D path (c, i) σ = D.frame path c (σ • PD.cornerCoord (i - D.overIndex c)) := by
  have e := routePath_add (D := D) (path := path) (c, i) 0 hσ
  simp only [Nat.cast_zero, zero_add, routePoint_zero, routePoint_one h] at e
  rw [e, ← segPoint_centre_headI h, add_sub_cancel]

/-- Two segments of the paths, one of them not the last, have no inner point in common unless
they are one segment. -/
theorem segment_eq_of_lt {d d' : D.Dart} {i i' : ℕ} (hi : i < (path d).length)
    (hi' : i' < (path d').length) {σ σ' : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hσ' : σ' ∈ Icc (0 : ℝ) 1)
    (he : routePath D path d (i + σ) = routePath D path d' (i' + σ')) :
    d' = d ∧ i' = i ∧ σ' = σ ∨
      d' = D.edge d ∧ i + i' + 1 = routeLen D path d ∧ σ' = 1 - σ := by
  have hI := Ioo_subset_Icc_self hσ
  have half : ∀ (d₁ : D.Dart) (s : ℝ) (d₂ : D.Dart) (r : ℕ) (t : ℝ),
      r + 1 < (path d₂).length → s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      routePath D path d₁ s = routePath D path d₂ ((r + 1 : ℕ) + t) →
      (t = 0 ∨ t = 1) ∧ s = 1 := by
    rintro ⟨c, k⟩ s d₂ r t hr hs ht e
    rw [routePath_first h c k hs, routePath_add _ _ ht, Nat.cast_succ,
      routePoint_succ _ (Nat.lt_of_succ_lt hr),
      show ((r : ℤ) + 1 + 1) = ((r + 1 : ℕ) : ℤ) + 1 by push_cast; rfl,
      routePoint_succ _ hr] at e
    have hn : |(s • PD.cornerCoord (k - D.overIndex c)).1| +
        |(s • PD.cornerCoord (k - D.overIndex c)).2| = s := by
      simp [abs_mul, abs_of_nonneg hs.1, ← mul_add, PD.cornerCoord_norm]
    obtain ⟨h1, j, hj⟩ := h.clear_corner (PD.adj_getElem d₂ hr) ht (hn.trans_le hs.2) e.symm
    exact ⟨h1, by rw [hj, PD.cornerCoord_norm] at hn; exact hn.symm⟩
  rcases i with _ | r
  · rcases i' with _ | r'
    · obtain ⟨c, k⟩ := d
      obtain ⟨c', k'⟩ := d'
      simp only [Nat.cast_zero, zero_add] at he
      rw [routePath_first h c k hI, routePath_first h c' k' hσ'] at he
      have hn : ∀ (s : ℝ) (j : ZMod 4), 0 ≤ s →
          |(s • PD.cornerCoord j).1| + |(s • PD.cornerCoord j).2| = s := fun s j hs => by
        simp [abs_mul, abs_of_nonneg hs, ← mul_add, PD.cornerCoord_norm]
      obtain rfl : c' = c := by
        by_contra hne
        exact Set.disjoint_left.1 (h.boxes c c' (Ne.symm hne))
          ⟨_, (hn σ _ hI.1).trans_le (hI.2.trans (by norm_num)), rfl⟩
          ⟨_, (hn σ' _ hσ'.1).trans_le (hσ'.2.trans (by norm_num)), he.symm⟩
      have hv := h.frame_injective c' he
      obtain rfl : σ' = σ := by
        rw [← hn σ' (k' - D.overIndex c') hσ'.1, ← hv, hn _ _ hI.1]
      have hj := smul_right_injective (ℝ × ℝ) hσ.1.ne' hv
      have key : ∀ a b : ZMod 4, PD.cornerCoord a = PD.cornerCoord b → a = b := by
        intro a b hab
        rcases PD.zmod_four a with rfl | rfl | rfl | rfl <;>
          rcases PD.zmod_four b with rfl | rfl | rfl | rfl <;>
          first | rfl | (revert hab; norm_num [PD.cornerCoord, show (1 : ZMod 4) ≠ 0 by decide,
            show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide,
            show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
            show (3 : ZMod 4) ≠ 2 by decide])
      exact Or.inl ⟨by rw [sub_left_injective (key _ _ hj)], rfl, rfl⟩
    · simp only [Nat.cast_zero, zero_add] at he
      exact absurd (half d σ d' r' σ' hi' hI hσ' he).2 hσ.2.ne
  · rcases i' with _ | r'
    · simp only [Nat.cast_zero, zero_add] at he
      rcases (half d' σ' d r σ hi hσ' hI he.symm).1 with e | e
      · exact absurd e hσ.1.ne'
      · exact absurd e hσ.2.ne
    · have e := he
      rw [routePath_add _ _ hI, routePath_add _ _ hσ', Nat.cast_succ, Nat.cast_succ,
        routePoint_succ _ (Nat.lt_of_succ_lt hi), routePoint_succ _ (Nat.lt_of_succ_lt hi'),
        show ((r : ℤ) + 1 + 1) = ((r + 1 : ℕ) : ℤ) + 1 by push_cast; rfl,
        show ((r' : ℤ) + 1 + 1) = ((r' + 1 : ℕ) : ℤ) + 1 by push_cast; rfl,
        routePoint_succ _ hi, routePoint_succ _ hi'] at e
      have hinj : ∀ t t' : ℝ, segPoint (path d)[r] (path d)[r + 1] t =
          segPoint (path d)[r] (path d)[r + 1] t' → t = t' := by
        intro t t' ht
        by_contra hne
        have h' : (path d)[r] = (path d)[r + 1] := by
          have e1 := congrArg Prod.fst ht
          have e2 := congrArg Prod.snd ht
          simp only [segPoint, add_right_inj, mul_eq_mul_right_iff, sub_eq_zero, hne,
            false_or] at e1 e2
          exact (Prod.ext e1 e2).symm
        rcases h.isDrawing.point_inj d d r (r + 1) _ _ h' with ⟨-, e⟩ | ⟨e, -⟩
        · omega
        · exact D.edge_ne d e.symm
      rcases h.isDrawing.seg_seg d d' r r' hi hi' σ σ' hI hσ' e with
        ⟨rfl, rfl⟩ | ⟨rfl, hlen⟩ | ⟨hends, -⟩
      · exact Or.inl ⟨rfl, rfl, (hinj _ _ e).symm⟩
      · refine Or.inr ⟨rfl, by simp [routeLen]; omega, ?_⟩
        have e2 : segPoint (path d)[r + 1] (path d)[r] σ' =
            segPoint (path (D.edge d))[r'] (path (D.edge d))[r' + 1] σ' := by
          rw [List.getElem_of_eq (path_edge h d), List.getElem_of_eq (path_edge h d),
            List.getElem_reverse, List.getElem_reverse]
          congr 2 <;> omega
        rw [← e2] at e
        have := hinj σ (1 - σ') (e.trans (by
          rw [← PD.segPoint_swap (path d)[r] (path d)[r + 1] (1 - σ'), sub_sub_cancel]))
        linarith
      · rcases hends with e' | e'
        · exact absurd e' hσ.1.ne'
        · exact absurd e' hσ.2.ne

/-- Two segments of the paths have no inner point in common unless they are one segment. -/
theorem segment_eq {d d' : D.Dart} {i i' : ℕ} (hi : i < routeLen D path d)
    (hi' : i' < routeLen D path d') {σ σ' : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hσ' : σ' ∈ Icc (0 : ℝ) 1)
    (he : routePath D path d (i + σ) = routePath D path d' (i' + σ')) :
    d' = d ∧ i' = i ∧ σ' = σ ∨
      d' = D.edge d ∧ i + i' + 1 = routeLen D path d ∧ σ' = 1 - σ := by
  -- the last segment is the first one of the reversed path
  have rev : ∀ (d : D.Dart) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      routePath D path d ((path d).length + s) = routePath D path (D.edge d) ((0 : ℕ) + (1 - s)) :=
    fun d s hs => by
      have := h.three_le d
      rw [routePath_edge h d ⟨by push_cast; linarith [hs.2], by
        simp [routeLen]; linarith [hs.1]⟩]
      congr 1
      simp [routeLen]
      ring
  simp only [routeLen] at hi hi' ⊢
  have h3 : ∀ d : D.Dart, 0 < (path d).length := fun d =>
    lt_of_lt_of_le (by norm_num) (h.three_le d)
  have hlen : ∀ d : D.Dart, (path (D.edge d)).length = (path d).length := fun d => by
    rw [path_edge h, List.length_reverse]
  have key : ∀ {d d' : D.Dart} {i : ℕ} {i' : ℕ} {σ σ' : ℝ}, i < (path d).length →
      i' < (path d').length + 1 → σ ∈ Ioo (0 : ℝ) 1 → σ' ∈ Icc (0 : ℝ) 1 →
      routePath D path d (i + σ) = routePath D path d' (i' + σ') →
      d' = d ∧ i' = i ∧ σ' = σ ∨
        d' = D.edge d ∧ i + i' + 1 = (path d).length + 1 ∧ σ' = 1 - σ := by
    intro d d' i i' σ σ' hi hi' hσ hσ' he
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hlt | rfl
    · exact segment_eq_of_lt h hi hlt hσ hσ' he
    rw [rev d' σ' hσ'] at he
    rcases segment_eq_of_lt h hi (h3 _) hσ ⟨by linarith [hσ'.2], by linarith [hσ'.1]⟩ he with
      ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · refine Or.inr ⟨by rw [← e1, D.edge_edge], ?_, by linarith⟩
      subst e1
      rw [hlen, ← e2]
      omega
    · have hd : d' = d := by rw [← D.edge_edge d', e1, D.edge_edge]
      subst hd
      simp only [routeLen] at e2
      exact Or.inl ⟨rfl, by omega, by linarith⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
  · exact key hlt hi' hσ hσ' he
  rw [rev d σ (Ioo_subset_Icc_self hσ)] at he
  rcases key (h3 _) hi' ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ hσ' he with
    ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · exact Or.inr ⟨e1, by omega, e3⟩
  · rw [hlen] at e2
    exact Or.inl ⟨by rw [e1, D.edge_edge], by omega, by linarith⟩

/-- A middle is not a point of a path. -/
theorem centre_ne_getElem (c : D.Crossing) (d : D.Dart) {r : ℕ} (hr : r < (path d).length) :
    D.centre path c ≠ (path d)[r] := by
  intro e
  rw [← PD.frame_zero] at e
  obtain ⟨j, hj⟩ := h.isPoint_frame (c := c) (v := (0, 0))
    (Or.inl ⟨d, mem_univ d, e ▸ List.getElem_mem hr⟩) (by norm_num)
  have := PD.cornerCoord_norm j
  rw [← hj] at this
  simp at this

/-- Two paths meet in an inner point only when they are one path. -/
theorem routePath_eq (d d' : D.Dart) {τ : ℝ} (hτ : τ ∈ Ioo 0 (routeLen D path d : ℝ)) {τ' : ℝ}
    (hτ' : τ' ∈ Icc 0 (routeLen D path d' : ℝ))
    (he : routePath D path d τ = routePath D path d' τ') :
    d' = d ∧ τ' = τ ∨ d' = D.edge d ∧ τ' = routeLen D path d - τ := by
  obtain ⟨i, σ, hi, hσ, rfl⟩ := exists_index (Ioo_subset_Icc_self hτ)
  obtain ⟨i', σ', hi', hσ', rfl⟩ := exists_index hτ'
  by_cases h1 : σ ∈ Ioo (0 : ℝ) 1
  · rcases segment_eq h hi hi' h1 hσ' he with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · exact Or.inl ⟨e1, by rw [e2, e3]⟩
    · refine Or.inr ⟨e1, ?_⟩
      rw [e3, ← e2]
      push_cast
      ring
  by_cases h2 : σ' ∈ Ioo (0 : ℝ) 1
  · rcases segment_eq h hi' hi h2 hσ he.symm with ⟨-, -, e3⟩ | ⟨-, -, e3⟩
    · exact absurd (e3 ▸ h2) h1
    · exact absurd (show σ ∈ Ioo (0 : ℝ) 1 from
        ⟨by linarith [h2.2], by linarith [h2.1]⟩) h1
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (i : ℝ) + σ = k := by
    rcases eq_or_lt_of_le hσ.1 with e | e
    · exact ⟨i, by simp [← e]⟩
    · exact ⟨i + 1, by simp [le_antisymm hσ.2 (not_lt.1 fun h' => h1 ⟨e, h'⟩)]⟩
  obtain ⟨k', hk'⟩ : ∃ k : ℕ, (i' : ℝ) + σ' = k := by
    rcases eq_or_lt_of_le hσ'.1 with e | e
    · exact ⟨i', by simp [← e]⟩
    · exact ⟨i' + 1, by simp [le_antisymm hσ'.2 (not_lt.1 fun h' => h2 ⟨e, h'⟩)]⟩
  rw [hk] at hτ he ⊢
  rw [hk'] at hτ' he ⊢
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 :=
    ⟨k - 1, by have : 0 < k := (by exact_mod_cast hτ.1); omega⟩
  have hr : r < (path d).length := by
    have := hτ.2
    simp [routeLen] at this
    exact_mod_cast this
  rw [routePath_natCast, routePath_natCast, Nat.cast_succ, routePoint_succ _ hr] at he
  have hk'le : k' ≤ routeLen D path d' := by exact_mod_cast hτ'.2
  rcases k' with _ | r'
  · rw [Nat.cast_zero, routePoint_zero] at he
    exact absurd he.symm (centre_ne_getElem h _ _ hr)
  by_cases hr' : r' < (path d').length
  · rw [Nat.cast_succ, routePoint_succ _ hr'] at he
    rcases h.isDrawing.point_inj d d' r r' hr hr' he with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨e1, by rw [e2]⟩
    · refine Or.inr ⟨e1, ?_⟩
      simp only [routeLen, ← e2]
      push_cast
      ring
  · rw [show r' + 1 = routeLen D path d' by simp only [routeLen] at hk'le ⊢; omega,
      routePoint_last] at he
    exact absurd he.symm (centre_ne_getElem h _ _ hr)

/-- The paths together are what the picture draws with no crossing smoothed. -/
theorem iUnion_routePath : (⋃ d, routePath D path d '' Icc 0 (routeLen D path d : ℝ)) =
    D.stateShadow path [] fun _ => none := by
  apply Subset.antisymm
  · refine iUnion_subset fun d => ?_
    rintro _ ⟨τ, hτ, rfl⟩
    obtain ⟨i, σ, hi, hσ, rfl⟩ := exists_index hτ
    have first : ∀ (d : D.Dart) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
        routePath D path d s ∈ D.stateShadow path [] fun _ => none := by
      rintro ⟨c, k⟩ s hs
      refine Or.inr (mem_iUnion.2 ⟨c, _, ?_, (routePath_first h c k hs).symm⟩)
      rcases PD.zmod_four (k - D.overIndex c) with e | e | e | e <;> rw [e]
      · exact Or.inl ⟨(1 - s) / 2, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by
          simp [segPoint, PD.cornerCoord]; ring⟩
      · exact Or.inr ⟨(1 - s) / 2, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by
          simp [segPoint, PD.cornerCoord, show (1 : ZMod 4) ≠ 0 by decide]; ring⟩
      · exact Or.inl ⟨(1 + s) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by
          simp [segPoint, PD.cornerCoord, show (2 : ZMod 4) ≠ 0 by decide,
            show (2 : ZMod 4) ≠ 1 by decide]; ring⟩
      · exact Or.inr ⟨(1 + s) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by
          simp [segPoint, PD.cornerCoord, show (3 : ZMod 4) ≠ 0 by decide,
            show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide]; ring⟩
    rcases i with _ | r
    · simpa using first d σ hσ
    by_cases hr : r + 1 < (path d).length
    · refine Or.inl ⟨_, _, PD.adj_getElem d hr, σ, hσ, ?_⟩
      rw [routePath_add _ _ hσ, Nat.cast_succ, routePoint_succ _ (Nat.lt_of_succ_lt hr),
        show ((r : ℤ) + 1 + 1) = ((r + 1 : ℕ) : ℤ) + 1 by push_cast; rfl, routePoint_succ _ hr]
    · have hT : r + 1 + 1 = routeLen D path d := by
        simp only [routeLen] at hi ⊢
        omega
      rw [show ((r + 1 : ℕ) : ℝ) + σ = routeLen D path d - (1 - σ) by rw [← hT]; push_cast; ring,
        ← routePath_edge h d ⟨by linarith [hσ.2], by
          rw [← hT]; push_cast; linarith [hσ.1, r.cast_nonneg (α := ℝ)]⟩]
      exact first _ _ ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  · rintro z (⟨p, q, hpq, t, ht, rfl⟩ | hz)
    · rcases hpq with ⟨d, -, hd⟩ | ⟨l, hl, -⟩
      · obtain ⟨r, hr, e | e⟩ := consec_iff_getElem.1 (show Consec (path d) p q from hd) <;>
          obtain ⟨rfl, rfl⟩ := e
        · refine mem_iUnion.2 ⟨d, (r + 1 : ℕ) + t, ⟨by
            push_cast
            linarith [ht.1, r.cast_nonneg (α := ℝ)], ?_⟩, ?_⟩
          · have : (r : ℝ) + 1 + 1 ≤ (path d).length := by exact_mod_cast hr
            simp [routeLen]
            linarith [ht.2]
          · rw [routePath_add _ _ ht, Nat.cast_succ, routePoint_succ _ (Nat.lt_of_succ_lt hr),
              show ((r : ℤ) + 1 + 1) = ((r + 1 : ℕ) : ℤ) + 1 by push_cast; rfl,
              routePoint_succ _ hr]
        · refine mem_iUnion.2 ⟨d, (r + 1 : ℕ) + (1 - t), ⟨by
            push_cast; linarith [ht.2, r.cast_nonneg (α := ℝ)], ?_⟩, ?_⟩
          · have : (r : ℝ) + 1 + 1 ≤ (path d).length := by exact_mod_cast hr
            simp [routeLen]
            linarith [ht.1]
          · rw [routePath_add _ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, Nat.cast_succ,
              routePoint_succ _ (Nat.lt_of_succ_lt hr),
              show ((r : ℤ) + 1 + 1) = ((r + 1 : ℕ) : ℤ) + 1 by push_cast; rfl,
              routePoint_succ _ hr, PD.segPoint_swap]
      · cases hl
    · obtain ⟨c, v, hv, rfl⟩ := mem_iUnion.1 hz
      have onLeg : ∀ (j : ZMod 4) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
          D.frame path c (s • PD.cornerCoord j) ∈
            ⋃ d, routePath D path d '' Icc 0 (routeLen D path d : ℝ) := fun j s hs => by
        refine mem_iUnion.2 ⟨(c, D.overIndex c + j), s, ⟨hs.1, ?_⟩, ?_⟩
        · simp [routeLen]
          linarith [hs.2, ((path (c, D.overIndex c + j)).length).cast_nonneg (α := ℝ)]
        · rw [routePath_first h c _ hs, add_sub_cancel_left]
      rcases hv with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> rcases le_total t (1 / 2) with h2 | h2
      · convert onLeg 0 (1 - 2 * t) ⟨by linarith, by linarith [ht.1]⟩ using 2
        simp [segPoint, PD.cornerCoord]; ring
      · convert onLeg 2 (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩ using 2
        simp [segPoint, PD.cornerCoord, show (2 : ZMod 4) ≠ 0 by decide,
          show (2 : ZMod 4) ≠ 1 by decide]; ring
      · convert onLeg 1 (1 - 2 * t) ⟨by linarith, by linarith [ht.1]⟩ using 2
        simp [segPoint, PD.cornerCoord, show (1 : ZMod 4) ≠ 0 by decide]; ring
      · convert onLeg 3 (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩ using 2
        simp [segPoint, PD.cornerCoord, show (3 : ZMod 4) ≠ 0 by decide,
          show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide]; ring

end Picture

end FloerAnalysis.BDC
