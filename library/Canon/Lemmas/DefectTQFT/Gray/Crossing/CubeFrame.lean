import Canon.Lemmas.DefectTQFT.Gray.Crossing.LaneMovie
import Canon.Lemmas.DefectTQFT.Gray.Drawing.CrossingMovie

/-!
# Frames of lane movies from their values on the cube

A height and times given on the unit cube only, that lead from below both lanes to above them
and from after the last step to before the first one, are those of a frame of a movie of two
lanes on the cube, up to marks.

## Main results

* `DefectTQFT.exists_laneFrame_of_cube`.
-/

noncomputable section

open Set

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
  {X : StepSequence G f f'} {Y : StepSequence G g g'}

/-- The height `u` at `x`, squeezed between lines of slope `M` near the two ends and lines of
slope `1 / 4` inside. -/
def pinHeight (M x u : ℝ) : ℝ :=
  max (min (min (max u (x / 4 - 1 / 2)) (M * x - 1 / 2)) (7 / 2 - (1 - x) / 4))
    (7 / 2 - M * (1 - x))

variable {M : ℝ}

/-- At the lower end the squeezed height is `-1 / 2`. -/
theorem pinHeight_zero (hM : 4 ≤ M) (u : ℝ) : pinHeight M 0 u = -(1 / 2) := by
  simp only [pinHeight, mul_zero, zero_div, zero_sub, sub_zero, mul_one]
  grind

/-- At the upper end the squeezed height is `7 / 2`. -/
theorem pinHeight_one (u : ℝ) : pinHeight M 1 u = 7 / 2 := by
  simp only [pinHeight, sub_self, mul_zero, zero_div, sub_zero, mul_one]
  grind

/-- The squeezed height increases with both arguments. -/
theorem pinHeight_lt (hM : 4 ≤ M) {x x' u u' : ℝ} (hx : x < x') (hu : u < u') :
    pinHeight M x u < pinHeight M x' u' := by
  refine max_lt_max (lt_min ?_ ?_) (by nlinarith)
  · refine (min_le_left _ _).trans_lt (lt_min ?_ ?_)
    · exact (min_le_left _ _).trans_lt (max_lt_max hu (by linarith))
    · exact (min_le_right _ _).trans_lt (by nlinarith)
  · exact (min_le_right _ _).trans_lt (by linarith)

/-- A height that is outside the lanes near the two ends keeps its side or value. -/
theorem pinHeight_cases {η x u : ℝ} (hη : 0 < η) (hM : 8 ≤ M * η) (hη2 : η ≤ 1 / 2)
    (hu : x ≤ η → u ≤ 0) (hu' : 1 - η ≤ x → 3 ≤ u) :
    pinHeight M x u ≤ 0 ∧ u ≤ 0 ∨ 3 ≤ pinHeight M x u ∧ 3 ≤ u ∨ pinHeight M x u = u := by
  have hM0 : 0 ≤ M := nonneg_of_mul_nonneg_left (by linarith) hη
  rcases le_or_gt u 0 with h | h
  · have hxη : x < 1 - η := not_le.1 fun e => absurd (hu' e) (by linarith)
    refine .inl ⟨max_le ((min_le_left _ _).trans ((min_le_left _ _).trans
      (max_le h (by linarith)))) (by nlinarith), h⟩
  have hxη : η < x := not_le.1 fun e => absurd (hu e) (by linarith)
  rcases le_or_gt 3 u with h' | h'
  · refine .inr (.inl ⟨le_max_of_le_left (le_min (le_min (le_max_of_le_left h') ?_) ?_), h'⟩)
    · nlinarith
    · linarith
  have hxη' : x < 1 - η := not_le.1 fun e => absurd (hu' e) (by linarith)
  refine .inr (.inr ?_)
  rw [pinHeight, max_eq_left (a := u) (by linarith),
    min_eq_left (b := M * x - 1 / 2) (by nlinarith), min_eq_left (by linarith),
    max_eq_left (by nlinarith)]

/-- A height and times on the cube are those of a frame of a movie of two lanes, up to marks. -/
theorem exists_laneFrame_of_cube {H : ℝ × ℝ × ℝ → ℝ} {τ : ℕ → ℝ × ℝ → ℝ}
    (hH : IsPiecewiseAffine H)
    (hmono : ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
      StrictMonoOn (fun x => H (x, y, z)) (Icc 0 1))
    (hH₀ : ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, H (0, y, z) < 0)
    (hH₁ : ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, 3 < H (1, y, z))
    (hτ : ∀ l ≤ 1, IsPiecewiseAffine (τ l))
    (hanti : ∀ l ≤ 1, ∀ z ∈ Icc (0 : ℝ) 1, StrictAntiOn (fun y => τ l (y, z)) (Icc 0 1))
    (hτ₀ : ∀ l ≤ 1, ∀ z ∈ Icc (0 : ℝ) 1, (laneLength X Y l : ℝ) + 1 / 8 ≤ τ l (0, z))
    (hτ₁ : ∀ l ≤ 1, ∀ z ∈ Icc (0 : ℝ) 1, τ l (1, z) ≤ -(1 / 8))
    (hsteady : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
      (∀ x ∈ Icc (0 : ℝ) 1, H (x, y, z) = H (x, y, max ε (min (1 - ε) z))) ∧
        ∀ l ≤ 1, τ l (y, z) = τ l (y, max ε (min (1 - ε) z))) :
    ∃ (h : ℝ × ℝ × ℝ → ℝ) (σ : ℕ → ℝ × ℝ → ℝ), IsLaneFrame X Y h σ ∧
      (∀ q ∈ Icc (0 : Fin 3 → ℝ) 1, laneMovie glyph X Y h σ q =
        if 3 / 2 ≤ H (q 0, q 1, q 2)
        then X.drawingAt glyph (τ 1 (q 1, q 2)) (H (q 0, q 1, q 2) - 2)
        else Y.drawingAt glyph (τ 0 (q 1, q 2)) (H (q 0, q 1, q 2))) ∧
      ∀ l ≤ 1, ∀ y, ∀ e : Bool,
        stepShare (laneLength X Y l) (σ l (y, if e then 1 else 0)) =
          stepShare (laneLength X Y l) (τ l (max 0 (min 1 y), if e then 1 else 0)) := by
  obtain ⟨ε, hε, hε2, hs⟩ := hsteady
  have hrest : ∀ {x x' : ℝ}, x < x' → max 0 (min 1 x) = max 0 (min 1 x') →
      min x 0 + max (x - 1) 0 < min x' 0 + max (x' - 1) 0 := by
    intro x x' h e
    grind
  have hone : ∀ {x : ℝ}, 1 ≤ x → max 0 (min 1 x) = 1 := fun h => by
    rw [min_eq_left h, max_eq_right zero_le_one]
  set cl : ℝ → ℝ := fun y => max 0 (min 1 y) with hcl
  have hcl01 : ∀ y, cl y ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hc₀ : Continuous fun p : ℝ × ℝ × ℝ => H p := hH.continuous
  obtain ⟨η₁, hη₁, hlo⟩ := exists_pos_forall_le hK hc₀ fun v hv => hH₀ v.1 hv.1 v.2 hv.2
  obtain ⟨η₂, hη₂, hhi⟩ := exists_pos_forall_le hK
    (S := fun p : ℝ × ℝ × ℝ => 3 - H (1 - p.1, p.2)) (by fun_prop) fun v hv => by
      simpa using hH₁ v.1 hv.1 v.2 hv.2
  set η := min (1 / 2) (min η₁ η₂) with hη
  have hη0 : 0 < η := lt_min one_half_pos (lt_min hη₁ hη₂)
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  set M : ℝ := 8 / η
  have hM : 4 ≤ M := by rw [le_div_iff₀ hη0]; linarith
  have hMη : M * η = 8 := div_mul_cancel₀ _ hη0.ne'
  -- the height is squeezed between steep lines near the two ends and flat ones inside
  set k := pinHeight M with hk
  set h : ℝ × ℝ × ℝ → ℝ := fun p =>
    k (cl p.1) (H (cl p.1, cl p.2.1, max ε (min (1 - ε) p.2.2))) + min p.1 0 + max (p.1 - 1) 0
    with hh
  set σ : ℕ → ℝ × ℝ → ℝ := fun l w =>
    τ l (cl w.1, max ε (min (1 - ε) w.2)) - min w.1 0 - max (w.1 - 1) 0 with hσ
  have hzε : ∀ z, max ε (min (1 - ε) z) ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨le_max_of_le_left hε.le, max_le (by linarith) ((min_le_left _ _).trans (by linarith))⟩
  have k0 : ∀ u, k 0 u = -(1 / 2) := pinHeight_zero hM
  have k1 : ∀ u, k 1 u = 7 / 2 := pinHeight_one
  have c : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ),
      IsPiecewiseAffine fun _ : E => r := fun r => IsPiecewiseAffine.const r
  have hclpa : IsPiecewiseAffine cl := (c 0).max ((c 1).min IsPiecewiseAffine.id)
  have hεpa : IsPiecewiseAffine fun z => max ε (min (1 - ε) z) :=
    (c ε).max ((c _).min IsPiecewiseAffine.id)
  have frame : IsLaneFrame X Y h σ := by
    refine
      { height := ?_
        height_mono := fun y z x x' hx => ?_
        height_le := fun y z x hx => ?_
        height_ge := fun y z x hx => ?_
        time := fun l hl => ?_
        time_anti := fun l hl z y y' hy => ?_
        time_zero := fun l hl z => ?_
        time_one := fun l hl z => ?_
        steady := ⟨ε, hε, hε2, fun y z => ⟨fun x => ?_, fun l _ => ?_⟩⟩ }
    · have hx : IsPiecewiseAffine fun p : ℝ × ℝ × ℝ => p.1 := IsPiecewiseAffine.fst
      have hy : IsPiecewiseAffine fun p : ℝ × ℝ × ℝ => p.2.1 :=
        IsPiecewiseAffine.fst.comp IsPiecewiseAffine.snd
      have hz : IsPiecewiseAffine fun p : ℝ × ℝ × ℝ => p.2.2 :=
        IsPiecewiseAffine.snd.comp IsPiecewiseAffine.snd
      have hu := hH.comp ((hclpa.comp hx).prodMk ((hclpa.comp hy).prodMk (hεpa.comp hz)))
      have hd : ∀ {r : ℝ} {F : ℝ × ℝ × ℝ → ℝ}, IsPiecewiseAffine F →
          IsPiecewiseAffine fun p => F p / r := fun {r F} hF => by
        simpa only [div_eq_mul_inv] using hF.mul_const r⁻¹
      simp only [hh, hk, pinHeight]
      exact ((((((hu.max ((hd (hclpa.comp hx)).sub (c _))).min
        (((hclpa.comp hx).const_mul M).sub (c _))).min
        ((c _).sub (hd ((c 1).sub (hclpa.comp hx))))).max
        ((c _).sub (((c 1).sub (hclpa.comp hx)).const_mul M)))).add (hx.min (c 0))).add
        ((hx.sub (c 1)).max (c 0))
    · have hr : min x 0 + max (x - 1) 0 ≤ min x' 0 + max (x' - 1) 0 :=
        add_le_add (min_le_min hx.le le_rfl) (max_le_max (by linarith) le_rfl)
      simp only [hh, add_assoc]
      rcases (show cl x ≤ cl x' from max_le_max le_rfl (min_le_min le_rfl hx.le)).eq_or_lt
        with e | e
      · rw [e]
        linarith [hrest hx e]
      · have hu := hmono (cl y) (hcl01 y) _ (hzε z) (hcl01 x) (hcl01 x') e
        simp only at hu
        exact add_lt_add_of_lt_of_le (pinHeight_lt hM e hu) hr
    · simp only [hh, hcl, max_eq_left ((min_le_right (1 : ℝ) x).trans hx), k0,
        min_eq_left hx, max_eq_right (show x - 1 ≤ 0 by linarith)]
      ring
    · have e : cl x = 1 := hone hx
      simp only [hh, e, k1, min_eq_right (show (0 : ℝ) ≤ x by linarith),
        max_eq_left (sub_nonneg.2 hx)]
      norm_num
      ring
    · exact (((hτ l hl).comp ((hclpa.comp IsPiecewiseAffine.fst).prodMk
        (hεpa.comp IsPiecewiseAffine.snd))).sub (IsPiecewiseAffine.fst.min (c 0))).sub
        ((IsPiecewiseAffine.fst.sub (c 1)).max (c 0))
    · simp only [hσ]
      have h₁ : min y 0 + max (y - 1) 0 ≤ min y' 0 + max (y' - 1) 0 :=
        add_le_add (min_le_min hy.le le_rfl) (max_le_max (by linarith) le_rfl)
      rcases (show cl y ≤ cl y' from max_le_max le_rfl (min_le_min le_rfl hy.le)).eq_or_lt
        with e | e
      · rw [e]
        linarith [hrest hy e]
      · have := hanti l hl _ (hzε z) (hcl01 y) (hcl01 y') e
        simp only at this
        linarith
    · simp only [hσ, hcl, min_self, zero_sub, max_eq_right (show (-1 : ℝ) ≤ 0 by norm_num),
        sub_zero, min_eq_right (zero_le_one : (0 : ℝ) ≤ 1), max_self]
      exact hτ₀ l hl _ (hzε z)
    · simp only [hσ, hcl, min_self, sub_self, max_self, min_eq_right (zero_le_one : (0 : ℝ) ≤ 1),
        sub_zero, max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)]
      exact hτ₁ l hl _ (hzε z)
    · have e : max ε (min (1 - ε) (max ε (min (1 - ε) z))) = max ε (min (1 - ε) z) := by grind
      simp only [hh, e]
    · have e : max ε (min (1 - ε) (max ε (min (1 - ε) z))) = max ε (min (1 - ε) z) := by grind
      simp only [hσ, e]
  refine ⟨h, σ, frame, fun q hq => ?_, fun l hl y e => ?_⟩
  · have hq' : ∀ i, q i ∈ Icc (0 : ℝ) 1 := fun i => ⟨hq.1 i, hq.2 i⟩
    have ec : ∀ i, cl (q i) = q i := fun i => by
      simp only [hcl, min_eq_right (hq' i).2, max_eq_right (hq' i).1]
    have eσ : ∀ l ≤ 1, σ l (q 1, q 2) = τ l (q 1, q 2) := fun l hl => by
      simp only [hσ, ec, min_eq_right (hq' 1).1, max_eq_right (sub_nonpos.2 (hq' 1).2), sub_zero,
        ← (hs _ (hq' 1) _ (hq' 2)).2 l hl]
    set u := H (q 0, q 1, q 2)
    have eh : h (q 0, q 1, q 2) = k (q 0) u := by
      simp only [hh, ec, min_eq_right (hq' 0).1, max_eq_right (sub_nonpos.2 (hq' 0).2), add_zero,
        ← (hs _ (hq' 1) _ (hq' 2)).1 _ (hq' 0), u]
    rw [laneMovie_apply, eh, eσ 1 le_rfl, eσ 0 zero_le_one]
    have hb : (q 0 ≤ η → u ≤ 0) ∧ (1 - η ≤ q 0 → 3 ≤ u) := by
      refine ⟨fun e => hlo _ ⟨(hq' 0).1, e.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
        (q 1, q 2) ⟨hq' 1, hq' 2⟩, fun e => ?_⟩
      have := hhi (1 - q 0) ⟨sub_nonneg.2 (hq' 0).2, by
        linarith [(min_le_right (1 / 2 : ℝ) (min η₁ η₂)).trans (min_le_right η₁ η₂)]⟩
        (q 1, q 2) ⟨hq' 1, hq' 2⟩
      simp only [sub_sub_cancel] at this
      linarith
    rcases pinHeight_cases hη0 hMη.ge hη2 hb.1 hb.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | h₁
    · rw [if_neg (by linarith), if_neg (by linarith), (Y.drawingAt_outside glyph _ _).2 h₁,
        (Y.drawingAt_outside glyph _ _).2 h₂]
    · rw [if_pos (by linarith), if_pos (by linarith),
        (X.drawingAt_outside glyph _ _).1 (by linarith),
        (X.drawingAt_outside glyph _ _).1 (by linarith)]
    · rw [hk, h₁]
  · set z : ℝ := if e then 1 else 0
    have hz : z ∈ Icc (0 : ℝ) 1 := by simp only [z]; split_ifs <;> simp
    simp only [hσ, ← (hs _ (hcl01 y) _ hz).2 l hl]
    rcases le_total y 0 with hy | hy
    · have e0 : cl y = 0 := max_eq_left ((min_le_right _ _).trans hy)
      rw [show max 0 (min 1 y) = 0 from e0, e0, max_eq_right (show y - 1 ≤ 0 by linarith)]
      have := hτ₀ l hl z hz
      rw [stepShare_of_ge (show _ ≤ τ l (0, z) by linarith), stepShare_of_ge]
      linarith [min_le_right y 0]
    rcases le_total y 1 with hy' | hy'
    · rw [min_eq_right hy, max_eq_right (sub_nonpos.2 hy'), sub_zero, sub_zero]
    · have e1 : cl y = 1 := hone hy'
      rw [show max 0 (min 1 y) = 1 from e1, e1, min_eq_right hy]
      have := hτ₁ l hl z hz
      rw [stepShare_of_le _ (show τ l (1, z) ≤ 1 / 4 by linarith), stepShare_of_le]
      linarith [le_max_right (y - 1) 0]

end DefectTQFT

end
