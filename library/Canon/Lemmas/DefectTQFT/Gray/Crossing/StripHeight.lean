import Canon.Lemmas.DefectTQFT.Gray.Crossing.StripCoords
import Canon.Lemmas.DefectTQFT.Gray.Crossing.LaneAtom

/-!
# The height of three bands

A height of two lanes in front of straight surfaces at a height of their own is read in the bands
of the back lane whiskered; a stretched cell of a movie shows the two lanes at clamped
coordinates.

## Main results

* `DefectTQFT.exists_bandHeight_right`, `DefectTQFT.laneMovie_unstretch`.
-/

noncomputable section

open Set

namespace DefectTQFT

universe u

/-- The height `R` of straight surfaces and, from `J (R w)` on, the height `G` of two lanes in
front of them, read in bands `S₀` at time `θ`. -/
theorem exists_bandHeight_right {R : ℝ × ℝ × ℝ → ℝ} {G : ℝ → ℝ × ℝ → ℝ} {J : ℝ → ℝ}
    {S₀ : ℝ × ℝ → ℝ} {θ : ℝ × ℝ → ℝ} {x₀ : ℝ}
    (pR : IsPiecewiseAffine R) (mR : ∀ w, StrictMono fun x => R (x, w))
    (R0 : ∀ w, R (0, w) < -(1 / 2)) (R1 : ∀ w, 7 / 2 ≤ R (1, w))
    (pJ : IsPiecewiseAffine J) (mJ : StrictMono J) (J0 : J (3 / 2) = x₀) (hx₀ : x₀ < 0)
    (J1 : ∀ r, 7 / 2 ≤ r → 1 ≤ J r)
    (pG : IsPiecewiseAffine fun w : ℝ × ℝ × ℝ => G w.1 w.2) (mG : ∀ w, StrictMono fun x => G x w)
    (G0 : ∀ w, ∀ x ≤ 0, G x w = x - 1 / 2) (G1 : ∀ w x, 1 ≤ x → G x w = x + 5 / 2)
    (pS : IsPiecewiseAffine S₀) (mS : ∀ τ, StrictMono fun x => S₀ (x, τ))
    (S0 : ∀ τ, ∀ x ≤ 0, S₀ (x, τ) = x - 1 / 2) (S1 : ∀ τ x, 1 ≤ x → S₀ (x, τ) = x + 5 / 2)
    (pθ : IsPiecewiseAffine θ) :
    ∃ H : ℝ × ℝ × ℝ → ℝ, IsPiecewiseAffine H ∧ (∀ w, StrictMono fun x => H (x, w)) ∧
      (∀ w, H (0, w) < 0) ∧ (∀ w, 3 < H (1, w)) ∧
      (∀ x w w', R (x, w) = R (x, w') → (∀ s, G s w = G s w') → θ w = θ w' →
        H (x, w) = H (x, w')) ∧
      ∀ x w, ∃ Z X, (R (x, w) < 3 / 2 → Z = R (x, w)) ∧
        (3 / 2 ≤ R (x, w) → (0 ≤ G (J (R (x, w))) w → Z = G (J (R (x, w))) w + 2) ∧
          (G (J (R (x, w))) w < 0 → Z ∈ Icc (3 / 2 : ℝ) 2)) ∧
        S₀ (X, θ w) = Z ∧ H (x, w) = X + ramp 3 4 Z / 2 := by
  have hsurj : ∀ τ, Function.Surjective fun x => S₀ (x, τ) := fun τ z =>
    mem_range_of_exists_le_of_exists_ge (pS.continuous.comp (by fun_prop))
      ⟨min 0 (z + 1 / 2), by
        show S₀ (_, τ) ≤ z
        rw [S0 τ _ (min_le_left _ _)]; linarith [min_le_right 0 (z + 1 / 2)]⟩
      ⟨max 1 (z - 5 / 2), by
        show z ≤ S₀ (_, τ)
        rw [S1 τ _ (le_max_left _ _)]; linarith [le_max_right 1 (z - 5 / 2)]⟩
  set ν : ℝ := 1 / (2 - 2 * (x₀ - 1 / 2))
  have hν0 : 0 < ν := one_div_pos.2 (by linarith)
  have hν1 : ν * (2 - 2 * (x₀ - 1 / 2)) = 1 := div_mul_cancel₀ _ (by linarith)
  set u : ℝ × ℝ × ℝ → ℝ := fun p => G (max (J (R p)) x₀) p.2 with hu
  set Z : ℝ × ℝ × ℝ → ℝ := fun p =>
    min (R p) (3 / 2) + max (u p + 1 / 2) (ν * (u p - (x₀ - 1 / 2))) with hZ
  have hlow : ∀ p, R p < 3 / 2 → Z p = R p := fun p hp => by
    have hle : J (R p) ≤ x₀ := J0 ▸ mJ.monotone hp.le
    simp only [hZ, hu, max_eq_right hle, min_eq_left hp.le, G0 _ x₀ hx₀.le]
    rw [max_eq_right (by linarith), sub_self, mul_zero, add_zero]
  have hhigh : ∀ p, 3 / 2 ≤ R p → (0 ≤ G (J (R p)) p.2 → Z p = G (J (R p)) p.2 + 2) ∧
      (G (J (R p)) p.2 < 0 → Z p ∈ Icc (3 / 2 : ℝ) 2) := fun p hp => by
    have hge : x₀ ≤ J (R p) := J0 ▸ mJ.monotone hp
    have hge' : x₀ - 1 / 2 ≤ G (J (R p)) p.2 := by
      have : G x₀ p.2 ≤ G (J (R p)) p.2 := (mG p.2).monotone hge
      linarith [G0 p.2 x₀ hx₀.le]
    simp only [hZ, hu, max_eq_left hge, min_eq_right hp]
    refine ⟨fun h0 => ?_, fun h0 => ⟨?_, ?_⟩⟩
    · rw [max_eq_left (by nlinarith)]; ring
    · nlinarith [le_max_right (G (J (R p)) p.2 + 1 / 2) (ν * (G (J (R p)) p.2 - (x₀ - 1 / 2)))]
    · have := max_le (show G (J (R p)) p.2 + 1 / 2 ≤ 1 / 2 by linarith)
        (show ν * (G (J (R p)) p.2 - (x₀ - 1 / 2)) ≤ 1 / 2 by nlinarith)
      linarith
  have hZm : ∀ w, StrictMono fun x => Z (x, w) := fun w x x' e => by
    have hR := mR w e
    simp only at hR
    have h₁ : u (x, w) ≤ u (x', w) :=
      (mG w).monotone (max_le_max (mJ.monotone hR.le) le_rfl)
    simp only [hZ]
    rcases lt_or_ge (R (x, w)) (3 / 2) with e' | e'
    · refine add_lt_add_of_lt_of_le ?_ (max_le_max (by linarith) (by nlinarith))
      exact lt_min ((min_le_left _ _).trans_lt hR) ((min_le_left _ _).trans_lt e')
    · have h₂ : u (x, w) < u (x', w) := mG w (by
        rw [max_eq_left (show x₀ ≤ J (R (x, w)) from J0 ▸ mJ.monotone e')]
        exact lt_max_of_lt_left (mJ hR))
      exact add_lt_add_of_le_of_lt (min_le_min hR.le le_rfl)
        (max_lt_max (by linarith) (by nlinarith))
  refine ⟨fun p => fibreInverse S₀ (Z p, θ p.2) + ramp 3 4 (Z p) / 2, ?_, fun w x x' e => ?_,
    fun w => ?_, fun w => ?_, fun x w w' e₁ e₂ e₃ => ?_,
    fun x w => ⟨Z (x, w), _, hlow (x, w), hhigh (x, w), apply_fibreInverse hsurj _ _, rfl⟩⟩
  · have pu : IsPiecewiseAffine u :=
      pG.comp (((pJ.comp pR).max (IsPiecewiseAffine.const _)).prodMk IsPiecewiseAffine.snd)
    have pZ : IsPiecewiseAffine Z := (pR.min (IsPiecewiseAffine.const _)).add
      ((pu.add (IsPiecewiseAffine.const _)).max ((pu.sub (IsPiecewiseAffine.const _)).const_mul ν))
    refine ((isPiecewiseAffine_fibreInverse pS mS hsurj).comp
      (pZ.prodMk (pθ.comp IsPiecewiseAffine.snd))).add ?_
    simpa only [div_eq_mul_inv, Function.comp_def] using
      ((isPiecewiseAffine_ramp 3 4).comp pZ).mul_const (2 : ℝ)⁻¹
  · refine add_lt_add_of_lt_of_le ((mS (θ w)).lt_iff_lt.1 ?_)
      (by linarith [monotone_ramp (by norm_num : (3 : ℝ) < 4) (hZm w e).le])
    rw [apply_fibreInverse hsurj, apply_fibreInverse hsurj]
    exact hZm w e
  · have hz := hlow (0, w) (by linarith [R0 w])
    have hlt : fibreInverse S₀ (Z (0, w), θ w) < 0 := (mS (θ w)).lt_iff_lt.1 (by
      rw [apply_fibreInverse hsurj, S0 _ 0 le_rfl, hz]; linarith [R0 w])
    simp only
    rw [ramp_of_le (by norm_num) (by linarith [R0 w])]
    linarith
  · have hJ := J1 _ (R1 w)
    have hu1 : 7 / 2 ≤ G (J (R (1, w))) w := by rw [G1 _ _ hJ]; linarith
    have hz := (hhigh (1, w) (by linarith [R1 w])).1 (by linarith)
    have hlt : 3 ≤ fibreInverse S₀ (Z (1, w), θ w) := (mS (θ w)).le_iff_le.1 (by
      rw [apply_fibreInverse hsurj, S1 _ 3 (by norm_num), hz]; linarith)
    simp only
    rw [ramp_of_ge (by norm_num) (by linarith)]
    linarith
  · simp only [hZ, hu, e₁, e₂, e₃]

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
  {X : StepSequence G f f'} {Y : StepSequence G g g'}

/-- A cell of a movie seen at a stretched point shows its lanes at the nearest point of the cube,
the times unclamped. -/
theorem laneMovie_unstretch {h : ℝ × ℝ × ℝ → ℝ} {σ : ℕ → ℝ × ℝ → ℝ} (hh : IsLaneFrame X Y h σ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4) {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    (hT : ∀ r i, T r i = stretchCoord t (r i))
    (hcube : ∀ r ∈ Icc (0 : Fin 3 → ℝ) 1, laneMovie glyph X Y h σ (T.symm (cubeClamp (T r))) =
      laneMovie glyph X Y h σ r) (r : Fin 3 → ℝ) :
    laneMovie glyph X Y h σ (T.symm (cubeClamp (T r))) =
      if 3 / 2 ≤ h (r 0, max 0 (min 1 (r 1)), max 0 (min 1 (r 2)))
      then X.drawingAt glyph (σ 1 (r 1, max 0 (min 1 (r 2))))
        (h (r 0, max 0 (min 1 (r 1)), max 0 (min 1 (r 2))) - 2)
      else Y.drawingAt glyph (σ 0 (r 1, max 0 (min 1 (r 2))))
        (h (r 0, max 0 (min 1 (r 1)), max 0 (min 1 (r 2)))) := by
  have hmem : cubeClamp r ∈ Icc (0 : Fin 3 → ℝ) 1 :=
    ⟨fun i => cubeClamp_nonneg r i, fun i => max_le zero_le_one (min_le_left _ _)⟩
  rw [show T.symm (cubeClamp (T r)) = T.symm (cubeClamp (T (cubeClamp r))) by
    rw [stretch_symm_clamp ht ht0 hT, stretch_symm_clamp ht ht0 hT]
    funext i
    simp only [cubeClamp]
    grind, hcube _ hmem, laneMovie_apply]
  have hshl : ∀ l ≤ 1, stepShare (laneLength X Y l) (σ l (cubeClamp r 1, cubeClamp r 2)) =
      stepShare (laneLength X Y l) (σ l (r 1, cubeClamp r 2)) := fun l hl => by
    set τ : ℝ → ℝ := fun y => σ l (y, cubeClamp r 2)
    have ha : StrictAnti τ := hh.time_anti l hl _
    have h0 := hh.time_zero l hl (cubeClamp r 2)
    have h1 := hh.time_one l hl (cubeClamp r 2)
    show stepShare _ (τ (max 0 (min 1 (r 1)))) = stepShare _ (τ (r 1))
    rcases le_total (r 1) 0 with h | h
    · rw [max_eq_left ((min_le_right _ _).trans h),
        stepShare_of_ge (show (laneLength X Y l : ℝ) - 1 / 4 ≤ τ 0 by linarith),
        stepShare_of_ge (show (laneLength X Y l : ℝ) - 1 / 4 ≤ τ (r 1) by
          linarith [ha.antitone h])]
    rcases le_total 1 (r 1) with h' | h'
    · rw [min_eq_left h', max_eq_right zero_le_one,
        stepShare_of_le _ (show τ 1 ≤ 1 / 4 by linarith),
        stepShare_of_le _ (show τ (r 1) ≤ 1 / 4 by linarith [ha.antitone h'])]
    rw [min_eq_right h', max_eq_right h]
  rw [X.drawingAt_congr_share glyph (hshl 1 le_rfl),
    Y.drawingAt_congr_share glyph (hshl 0 zero_le_one)]
  simp only [cubeClamp]
  refine twoLanes_eq glyph X Y ?_
  set y := max 0 (min 1 (r 1))
  set z := max 0 (min 1 (r 2))
  rcases le_total (r 0) 0 with hx | hx
  · rw [max_eq_left ((min_le_right _ _).trans hx), hh.height_le y z 0 le_rfl,
      hh.height_le y z _ hx]
    exact .inr (.inl ⟨by norm_num, by linarith⟩)
  rcases le_total 1 (r 0) with hx' | hx'
  · rw [min_eq_left hx', max_eq_right zero_le_one, hh.height_ge y z 1 le_rfl,
      hh.height_ge y z _ hx']
    exact .inr (.inr ⟨by norm_num, by norm_num; linarith⟩)
  · rw [min_eq_right hx', max_eq_right hx]; exact .inl rfl

end DefectTQFT

end
