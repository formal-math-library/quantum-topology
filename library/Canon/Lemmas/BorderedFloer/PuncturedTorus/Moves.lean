import Canon.Lemmas.BorderedFloer.PuncturedTorus.Polygon

/-!
# Moves on polygons in the punctured torus

Rotating the list of steps, deleting a rest and replacing a step followed by its inverse by two
rests do not change the free homotopy class of the polygon.

## Main results

* `BorderedFloer.PuncturedTorus.polygon_rotate`, `BorderedFloer.PuncturedTorus.polygon_remove_rest`,
  `BorderedFloer.PuncturedTorus.polygon_cancel`.
-/

open Set

noncomputable section

namespace BorderedFloer.PuncturedTorus

variable {l l' : List (Option (Fin 2 × Bool))}

/-- The corner one period later. -/
theorem corner_length (hl : l ≠ []) : corner l l.length = totalStep l := by
  simpa using corner_add_length hl 0

/-- Equal corners give equal polygons, and corners one step apart give a shift of parameter. -/
theorem polygon_rotate (hl : l ≠ []) :
    IsFreelyHomotopic (polygon l) (polygon (l.rotate 1)) := by
  have hl' : l.rotate 1 ≠ [] := by simpa using hl
  have hN : (l.length : ℝ) ≠ 0 := by simpa using hl
  have hcorner : corner (l.rotate 1) = fun j => corner l (j + 1) - corner l 1 := by
    refine eq_of_succ_sub_eq (by simp) fun j => ?_
    rw [corner_succ hl', corner_succ hl (j + 1)]
    have hstep : stepAt hl' j = stepAt hl (j + 1) := by
      simp only [stepAt, List.length_rotate, List.getElem_rotate]
      congr 1
      have hN' : (0 : ℤ) < l.length := by exact_mod_cast List.length_pos_of_ne_nil hl
      have h0 := Int.emod_nonneg j hN'.ne'
      have h1 := Int.emod_lt_of_pos j hN'
      have h2 := Int.emod_nonneg (j + 1) hN'.ne'
      zify
      rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h2, Int.add_emod]
      simp
    rw [hstep]
    abel
  refine isFreelyHomotopic_trans (isFreelyHomotopic_comp_add (isClosedCurve_polygon hl)
    (1 / l.length)) ?_
  refine ⟨fun _ t => polygon l (t + 1 / l.length), corner l 1, ?_, fun u _ => ?_, rfl, fun t => ?_⟩
  · exact (isClosedCurve_polygon hl).1.comp (continuous_snd.add continuous_const)
  · obtain ⟨hc, ⟨p, hp⟩, ha⟩ := isClosedCurve_polygon hl
    exact ⟨⟨p, fun t => (congrArg (polygon l) (add_right_comm t 1 (1 / (l.length : ℝ)))).trans (hp _)⟩,
      fun t => ha _⟩
  · have e : (l.length : ℝ) * (t + 1 / l.length) = (l.length : ℝ) * t + ((1 : ℤ) : ℝ) := by
      push_cast
      field_simp
    simp only [polygon, List.length_rotate, interp, hcorner, e, Int.floor_add_intCast,
      Int.fract_add_intCast, sub_eq_add_neg, centre_add, latticePoint_neg]
    simp only [← sub_eq_add_neg, sub_sub_sub_cancel_right]
    abel

/-- Polygons with steps of one number whose corners lie, segment by segment, in the hulls of common
charts are freely homotopic. -/
theorem polygon_of_hulls (hl : l ≠ []) (hl' : l' ≠ []) (hlen : l.length = l'.length)
    (htot : totalStep l = totalStep l')
    (h : ∀ j, ∃ i : Chart, centre (corner l j) ∈ i.hull ∧ centre (corner l (j + 1)) ∈ i.hull ∧
      centre (corner l' j) ∈ i.hull ∧ centre (corner l' (j + 1)) ∈ i.hull) :
    IsFreelyHomotopic (polygon l) (polygon l') := by
  refine isFreelyHomotopic_of_segment (isClosedCurve_polygon hl).1 (isClosedCurve_polygon hl').1
    (polygon_add_one hl) (fun t => htot ▸ polygon_add_one hl' t) fun t u hu q => ?_
  obtain ⟨i, h1, h2, h3, h4⟩ := h ⌊(l.length : ℝ) * t⌋
  refine Chart.ne_latticePoint_of_mem_hull (Chart.convex_hull i
    (interp_mem_hull (Int.floor_le _) (Int.lt_floor_add_one _).le h1 h2) ?_
    (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel _ _)) q
  rw [polygon, ← hlen]
  exact interp_mem_hull (Int.floor_le _) (Int.lt_floor_add_one _).le h3 h4

/-- A rest at the end of the steps only changes the parameter. -/
theorem polygon_concat_none (hl : l ≠ []) :
    IsFreelyHomotopic (polygon l) (polygon (l ++ [none])) := by
  have hl' : l ++ [none] ≠ [] := by simp
  set N := l.length with hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast List.length_pos_of_ne_nil hl
  have hNz : (0 : ℤ) < N := by exact_mod_cast List.length_pos_of_ne_nil hl
  let φ : ℝ → ℝ := fun t => t + (min 1 ((N + 1) / N * Int.fract t) - Int.fract t)
  have hφ : Continuous φ := by
    refine continuous_id.add (ContinuousOn.comp_fract'' (f := fun x : ℝ => min 1 (((N : ℝ) + 1) / N * x) - x)
      (((continuous_const.min (continuous_const.mul continuous_id))).sub
        continuous_id).continuousOn ?_)
    rw [mul_zero, mul_one, min_eq_right zero_le_one, sub_zero, min_eq_left, sub_self]
    rw [le_div_iff₀ hNpos]
    linarith
  have hper : ∀ t, φ (t + 1) = φ t + 1 := fun t => by simp [φ]; ring
  refine isFreelyHomotopic_trans
    (isFreelyHomotopic_comp (isClosedCurve_polygon hl) hφ hper) ?_
  have heq : (fun t => polygon l (φ t)) = polygon (l ++ [none]) := by
    funext t
    set n := ⌊t⌋
    set f := Int.fract t
    have hf0 : 0 ≤ f := Int.fract_nonneg t
    have hf1 : f < 1 := Int.fract_lt_one t
    have ht : t = n + f := (Int.floor_add_fract t).symm
    set i := ⌊((N : ℝ) + 1) * f⌋
    have hi0 : 0 ≤ i := Int.floor_nonneg.2 (by positivity)
    have hiN : i ≤ N := by
      have : i < (N : ℤ) + 1 := Int.floor_lt.2 (by push_cast; nlinarith)
      omega
    have hil := Int.floor_le (((N : ℝ) + 1) * f)
    have hiu := Int.lt_floor_add_one (((N : ℝ) + 1) * f)
    have hcorner : ∀ m : ℤ, 0 ≤ m → m ≤ N + 1 →
        corner (l ++ [none]) (n * (N + 1) + m) = corner l (n * N + min m N) := by
      intro m hm0 hm1
      have htot : totalStep (l ++ [none]) = totalStep l := by simp [totalStep, stepOf]
      have hlen : ((l ++ [none]).length : ℤ) = N + 1 := by simp [hN]
      have hA : ∀ r : ℤ, corner (l ++ [none]) (n * (N + 1) + r) =
          n • totalStep l + corner (l ++ [none]) r := fun r => by
        simp only [corner, hlen, htot]
        rw [Int.mul_add_emod_self_right, Int.mul_add_ediv_right _ _ (by omega), add_smul,
          add_assoc]
      have hB : ∀ r : ℤ, corner l (n * N + r) = n • totalStep l + corner l r := fun r => by
        simp only [corner, ← hN]
        rw [Int.mul_add_emod_self_right, Int.mul_add_ediv_right _ _ hNz.ne', add_smul, add_assoc]
      rw [hA, hB]
      congr 1
      rcases lt_or_ge m N with hm | hm
      · simp only [corner, hlen, ← hN, min_eq_left hm.le, Int.emod_eq_of_lt hm0 hm,
          Int.emod_eq_of_lt hm0 (show m < (N : ℤ) + 1 by omega),
          Int.ediv_eq_zero_of_lt hm0 hm, Int.ediv_eq_zero_of_lt hm0 (show m < (N : ℤ) + 1 by omega),
          zero_smul]
        rw [List.take_append_of_le_length (by omega)]
      · rw [min_eq_right hm, hN, corner_length hl]
        rcases eq_or_lt_of_le hm with rfl | hm'
        · simp only [corner, hlen, Int.emod_eq_of_lt hm0 (show (N : ℤ) < N + 1 by omega),
            Int.ediv_eq_zero_of_lt hm0 (show (N : ℤ) < N + 1 by omega), zero_smul, zero_add,
            Int.toNat_natCast]
          rw [List.take_append_of_le_length le_rfl, List.take_length]
          rfl
        · obtain rfl : m = ((l ++ [none]).length : ℤ) := by rw [hlen]; omega
          rw [corner_length hl', htot]
    have hR : polygon (l ++ [none]) t = interp (fun j => centre (corner (l ++ [none]) j))
        (((n * (N + 1) + i : ℤ) : ℝ) + (((N : ℝ) + 1) * f - i)) := by
      rw [polygon]
      congr 1
      simp only [List.length_append, List.length_singleton, ← hN]
      rw [ht]
      push_cast
      ring
    rw [hR, interp_eq (n := n * (N + 1) + i) (by linarith) (by linarith),
      hcorner i hi0 (by omega), add_assoc _ i 1, hcorner (i + 1) (by omega) (by omega),
      add_sub_cancel_left]
    rcases lt_or_ge i N with hiN' | hiN'
    · have hc : ((i : ℤ) : ℝ) + 1 ≤ N := by exact_mod_cast hiN'
      have hmin : φ t = n + ((N : ℝ) + 1) / N * f := by
        show t + (min 1 (((N : ℝ) + 1) / N * f) - f) = _
        rw [min_eq_right, ht]
        · ring
        · rw [div_mul_eq_mul_div, div_le_one hNpos]
          linarith
      rw [polygon, ← hN, hmin, show (N : ℝ) * (n + ((N : ℝ) + 1) / N * f) =
        ((n * N + i : ℤ) : ℝ) + (((N : ℝ) + 1) * f - i) by push_cast; field_simp; ring,
        interp_eq (n := n * N + i) (by linarith) (by linarith), add_sub_cancel_left,
        min_eq_left hiN, min_eq_left (show i + 1 ≤ (N : ℤ) by omega), add_assoc]
    · have hiN2 : i = N := le_antisymm hiN hiN'
      have hmin : φ t = n + 1 := by
        show t + (min 1 (((N : ℝ) + 1) / N * f) - f) = _
        rw [min_eq_left, ht]
        · ring
        · rw [div_mul_eq_mul_div, one_le_div hNpos]
          have : ((i : ℤ) : ℝ) = N := by exact_mod_cast hiN2
          linarith
      rw [polygon, ← hN, hmin, hiN2, show (N : ℝ) * (n + 1 : ℝ) = ((n * N + N : ℤ) : ℝ) by
        push_cast; ring, interp_intCast, min_self, min_eq_right (show (N : ℤ) ≤ N + 1 by omega),
        sub_self, smul_zero, add_zero]
  rw [heq]
  exact isFreelyHomotopic_refl (isClosedCurve_polygon hl')

/-- Rotations of the steps give freely homotopic polygons. -/
theorem polygon_rotate_nat (hl : l ≠ []) (n : ℕ) :
    IsFreelyHomotopic (polygon l) (polygon (l.rotate n)) := by
  induction n with
  | zero => simpa using isFreelyHomotopic_refl (isClosedCurve_polygon hl)
  | succ n ih =>
    refine isFreelyHomotopic_trans ih ?_
    rw [← List.rotate_rotate l n 1]
    exact polygon_rotate (by simpa using hl)

/-- Cyclic rotations of the steps give freely homotopic polygons. -/
theorem polygon_of_isRotated (hl : l ≠ []) (h : List.IsRotated l l') :
    IsFreelyHomotopic (polygon l) (polygon l') := by
  obtain ⟨n, rfl⟩ := h
  exact polygon_rotate_nat hl n

/-- A rest may be deleted anywhere. -/
theorem polygon_remove_rest (a b : List (Option (Fin 2 × Bool))) (h : a ++ b ≠ []) :
    IsFreelyHomotopic (polygon (a ++ none :: b)) (polygon (a ++ b)) := by
  have h' : b ++ a ≠ [] := by simpa [and_comm] using h
  have r1 : List.IsRotated (a ++ none :: b) (b ++ a ++ [none]) :=
    List.IsRotated.trans (List.isRotated_append (l := a)) (by
      simpa using List.isRotated_append (l := [none]) (l' := b ++ a))
  exact isFreelyHomotopic_trans (polygon_of_isRotated (by simp) r1)
    (isFreelyHomotopic_trans (isFreelyHomotopic_symm (polygon_concat_none h'))
      (polygon_of_isRotated h' List.isRotated_append))

/-- A step at the front followed by its inverse may be replaced by two rests. -/
theorem polygon_cancel (x : Fin 2 × Bool) (r : List (Option (Fin 2 × Bool))) :
    IsFreelyHomotopic (polygon (some x :: some (x.1, !x.2) :: r))
      (polygon (none :: none :: r)) := by
  set l₁ := some x :: some (x.1, !x.2) :: r
  set l₂ := (none :: none :: r : List (Option (Fin 2 × Bool)))
  have hl₁ : l₁ ≠ [] := by simp [l₁]
  have hl₂ : l₂ ≠ [] := by simp [l₂]
  have hpair : stepOf (some x) + stepOf (some (x.1, !x.2)) = 0 := by
    obtain ⟨a, e⟩ := x
    fin_cases a <;> cases e <;> rfl
  have htot : totalStep l₁ = totalStep l₂ := by
    simp only [totalStep, l₁, l₂, List.map_cons, List.sum_cons, stepOf.eq_1, zero_add,
      ← add_assoc, hpair]
  have hlen : l₁.length = l₂.length := rfl
  -- the corners agree except one step into each period
  have hcorner : ∀ j, corner l₁ j = corner l₂ j ∨
      (corner l₂ (j - 1) = corner l₂ j ∧ corner l₁ j = corner l₂ j + stepOf (some x) ∧
        corner l₁ (j - 1) = corner l₂ j ∧ corner l₁ (j + 1) = corner l₂ j ∧
        corner l₂ (j + 1) = corner l₂ j) := by
    intro j
    set M : ℤ := (l₁.length : ℤ) with hM
    have hM2 : (2 : ℤ) ≤ M := by simp [hM, l₁]; omega
    have h0 := Int.emod_nonneg j (show M ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos j (show 0 < M by omega)
    have key : ∀ q r : ℤ, 0 ≤ r → r < M → ∀ l : List (Option (Fin 2 × Bool)),
        (l.length : ℤ) = M → corner l (r + M * q) =
          q • totalStep l + ((l.take r.toNat).map stepOf).sum := by
      intro q r hr0 hr1 l hl
      simp only [corner, hl]
      rw [((Int.ediv_emod_unique (show 0 < M by omega)).2 ⟨rfl, hr0, hr1⟩).1,
        ((Int.ediv_emod_unique (show 0 < M by omega)).2 ⟨rfl, hr0, hr1⟩).2]
    have hj : j = j % M + M * (j / M) := (Int.emod_add_mul_ediv j M).symm
    by_cases h : j % M = 1
    · refine Or.inr ?_
      have e0 : j - 1 = 0 + M * (j / M) := by omega
      have e1 : j = 1 + M * (j / M) := by omega
      have e2 : ∀ l : List (Option (Fin 2 × Bool)), ∀ hl : l ≠ [],
          corner l (j + 1) = corner l j + stepOf (stepAt hl j) := fun l hl => corner_succ hl j
      have hs : ∀ hl : l₁ ≠ [], stepAt hl j = some (x.1, !x.2) := fun hl => by
        have e : (j % (l₁.length : ℤ)).toNat = 1 := by rw [← hM, h]; rfl
        simp only [stepAt, e]
        rfl
      have hs' : ∀ hl : l₂ ≠ [], stepAt hl j = none := fun hl => by
        have e : (j % (l₂.length : ℤ)).toNat = 1 := by
          rw [show (l₂.length : ℤ) = M from rfl, h]; rfl
        simp only [stepAt, e]
        rfl
      have c1 := key (j / M) 0 le_rfl (by omega) l₁ rfl
      have c2 := key (j / M) 0 le_rfl (by omega) l₂ rfl
      have c3 := key (j / M) 1 (by omega) (by omega) l₁ rfl
      have c4 := key (j / M) 1 (by omega) (by omega) l₂ rfl
      rw [← e0] at c1 c2
      rw [← e1] at c3 c4
      simp [l₁, l₂, stepOf.eq_1] at c1 c2 c3 c4
      rw [e2 l₁ hl₁, e2 l₂ hl₂, hs, hs', c1, c2, c3, c4]
      simp only [l₁, l₂] at htot
      rw [htot, stepOf.eq_1, add_zero, add_assoc, hpair, add_zero]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · refine Or.inl ?_
      rw [hj, key _ _ h0 h1 l₁ rfl, key _ _ h0 h1 l₂ rfl, htot]
      obtain h | h : (j % M).toNat = 0 ∨ 2 ≤ (j % M).toNat := by omega
      · simp [h]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h
        rw [hk]
        simp [l₁, l₂, stepOf.eq_1, ← add_assoc, hpair]
  refine polygon_of_hulls hl₁ hl₂ hlen htot fun j => ?_
  rcases hcorner j with e | ⟨-, e2, -, e4, e5⟩
  · rcases hcorner (j + 1) with e' | ⟨f1, f2, f3, -, -⟩
    · obtain ⟨i, hi, hi'⟩ := exists_hull (corner l₁ j) (stepAt hl₁ j)
      rw [← corner_succ hl₁] at hi'
      exact ⟨i, hi, hi', e ▸ hi, e' ▸ hi'⟩
    · rw [add_sub_cancel_right] at f1 f3
      obtain ⟨i, hi, hi'⟩ := exists_hull (corner l₂ (j + 1)) (some x)
      rw [← f2] at hi'
      exact ⟨i, f3 ▸ hi, hi', f1 ▸ hi, hi⟩
  · obtain ⟨i, hi, hi'⟩ := exists_hull (corner l₂ j) (some x)
    rw [← e2] at hi'
    exact ⟨i, hi', e4 ▸ hi, hi, e5 ▸ hi⟩

end BorderedFloer.PuncturedTorus
