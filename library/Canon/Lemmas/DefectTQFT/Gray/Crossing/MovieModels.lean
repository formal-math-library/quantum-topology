import Canon.Lemmas.DefectTQFT.Gray.Crossing.LaneBall
import Canon.Lemmas.DefectTQFT.Gray.Realise.BallMarks

/-!
# Movies of two lanes point by point

In clocks normalised to the unit interval a movie of two lanes shows above and below the height
`3 / 2` the products on the two sequences read along triangular maps, which overlap in a gap. So
it is semilinear, regular and a product near every point.

## Main results

* `DefectTQFT.IsLaneFrame.exists_clocks`, `DefectTQFT.IsLaneFrame.isSemilinear_laneMovie`,
  `DefectTQFT.IsLaneFrame.hasLocalModel_laneMovie`, `DefectTQFT.IsLaneFrame.isRegularPicture`.
-/

noncomputable section

open Set Filter Topology Function

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
  {X : StepSequence G f f'} {Y : StepSequence G g g'} {h : ℝ × ℝ × ℝ → ℝ} {σ : ℕ → ℝ × ℝ → ℝ}

/-- The times of a movie of two lanes as clocks: piecewise affine increasing bijections in which
the movie shows the products of the two sequences. -/
theorem IsLaneFrame.exists_clocks (F : IsLaneFrame X Y h σ) :
    ∃ E : ℕ → ℝ × ℝ → ℝ, (∀ l ≤ 1, IsPiecewiseAffine (E l) ∧
        (∀ z, StrictMono fun y => E l (y, z)) ∧ ∀ z, Surjective fun y => E l (y, z)) ∧
      ∀ q, laneMovie glyph X Y h σ q = if 3 / 2 ≤ h (q 0, q 1, q 2)
        then productMark glyph X ![h (q 0, q 1, q 2) - 2, E 1 (q 1, q 2), q 2]
        else productMark glyph Y ![h (q 0, q 1, q 2), E 0 (q 1, q 2), q 2] := by
  obtain ⟨σ', F', soft, sh⟩ := F.exists_soft
  set K : ℕ → ℝ := fun l => max (laneLength X Y l : ℝ) 1 with hK
  have hK0 : ∀ l, 0 < K l := fun l => lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨fun l w => 1 - σ' l w / K l, fun l hl => ⟨?_, fun z y y' hy => ?_, fun z u => ?_⟩,
    fun q => ?_⟩
  · exact (IsPiecewiseAffine.const 1).sub
      ((show (fun w => σ' l w / K l) = fun w => σ' l w * (K l)⁻¹ from
        funext fun w => div_eq_mul_inv _ _) ▸ (F'.time l hl).mul_const _)
  · have := F'.time_anti l hl z hy
    simp only [sub_lt_sub_iff_left]
    gcongr
  · have hc : Continuous fun y => σ' l (y, z) := (F'.time l hl).continuous.comp (by fun_prop)
    obtain ⟨soft₀, soft₁⟩ := soft l hl z
    set v := (1 - u) * K l with hv
    obtain ⟨y, hy⟩ : ∃ y, σ' l (y, z) = v := by
      set y₀ := min 0 ((laneLength X Y l : ℝ) + 1 / 8 - v)
      set y₁ := max 1 (7 / 8 - v)
      have h₀ : v ≤ σ' l (y₀, z) := by
        rw [soft₀ y₀ (min_le_left _ _)]
        linarith [min_le_right (0 : ℝ) ((laneLength X Y l : ℝ) + 1 / 8 - v)]
      have h₁ : σ' l (y₁, z) ≤ v := by
        rw [soft₁ y₁ (le_max_left _ _)]
        linarith [le_max_right (1 : ℝ) (7 / 8 - v)]
      obtain ⟨y, -, hy⟩ := intermediate_value_Icc'
        ((min_le_left (0 : ℝ) _).trans (zero_le_one.trans (le_max_left _ _))) hc.continuousOn
        ⟨h₁, h₀⟩
      exact ⟨y, hy⟩
    exact ⟨y, show 1 - σ' l (y, z) / K l = u by
      rw [hy, hv, mul_div_assoc, div_self (hK0 l).ne', mul_one, sub_sub_cancel]⟩
  · rw [laneMovie_apply]
    simp only [productMark, StepSequence.drawing, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_sub_cancel]
    have e : ∀ l ≤ 1, ∀ w : ℝ × ℝ,
        stepShare (laneLength X Y l) (σ' l w / K l * laneLength X Y l) =
          stepShare (laneLength X Y l) (σ l w) := fun l hl w => by
      rcases Nat.eq_zero_or_pos (laneLength X Y l) with h0 | h0
      · rw [h0, stepShare_zero, stepShare_zero]
      · rw [show K l = (laneLength X Y l : ℝ) from max_eq_left (Nat.one_le_cast.2 h0),
          div_mul_cancel₀ _ (Nat.cast_pos.2 h0).ne', sh l hl w]
    split_ifs
    exacts [X.drawingAt_congr_share glyph (e 1 le_rfl _).symm _,
      Y.drawingAt_congr_share glyph (e 0 zero_le_one _).symm _]

/-- A movie of two lanes is semilinear. -/
theorem IsLaneFrame.isSemilinear_laneMovie (F : IsLaneFrame X Y h σ) :
    IsSemilinear (laneMovie glyph X Y h σ) := by
  obtain ⟨E, hE, hm⟩ := F.exists_clocks glyph
  have hh : IsPiecewiseAffine fun q : Fin 3 → ℝ => h (q 0, q 1, q 2) := F.height.comp
    ((isPiecewiseAffine_coord 0).prodMk
      ((isPiecewiseAffine_coord 1).prodMk (isPiecewiseAffine_coord 2)))
  have hτ : ∀ l ≤ 1, IsPiecewiseAffine fun q : Fin 3 → ℝ => E l (q 1, q 2) := fun l hl =>
    (hE l hl).1.comp ((isPiecewiseAffine_coord 1).prodMk (isPiecewiseAffine_coord 2))
  rw [show laneMovie glyph X Y h σ = _ from funext hm]
  simp only [productMark, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ((IsPiecewiseAffine.const _).isSemilinear_le hh).ite
    (X.isSemilinear_drawing_comp glyph (hh.sub (IsPiecewiseAffine.const _)) (hτ 1 le_rfl))
    (Y.isSemilinear_drawing_comp glyph hh (hτ 0 zero_le_one))

/-- The two sequences of a movie show the same between their lanes. -/
theorem drawing_eq_of_gap {x : ℝ} (h₁ : 1 ≤ x) (h₂ : x ≤ 2) (t t' : ℝ) :
    X.drawing glyph (x - 2) t' = Y.drawing glyph x t :=
  ((X.drawingAt_outside glyph _ _).2 (by linarith)).trans
    ((Y.drawingAt_outside glyph _ _).1 h₁).symm

/-- A movie of two lanes has local models everywhere. -/
theorem IsLaneFrame.hasLocalModel_laneMovie (hglyph : glyph.IsLineOrFold)
    (F : IsLaneFrame X Y h σ) (p : Fin 3 → ℝ) :
    HasLocalModel (laneMovie glyph X Y h σ) p := by
  obtain ⟨E, hE, hm⟩ := F.exists_clocks glyph
  have lane : ∀ l ≤ 1, ∀ d : ℝ, ∃ R : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsTriangular R ∧
      ∀ r, R r = ![h (r 0, r 1, r 2) - d, E l (r 1, r 2), r 2] := fun l hl d => by
    refine exists_triangular (a := fun w => h w - d) (b := E l) (c := id)
      (F.height.sub (IsPiecewiseAffine.const _))
      (fun y z x x' hx => sub_lt_sub_right (F.height_mono y z hx) d) (fun y z u => ?_)
      (hE l hl).1 (hE l hl).2.1 (hE l hl).2.2
      IsPiecewiseAffine.id strictMono_id surjective_id
    obtain ⟨x, hx⟩ := F.height_surjective y z (u + d)
    exact ⟨x, by simp only at hx ⊢; linarith⟩
  have hc : Tendsto (fun r : Fin 3 → ℝ => h (r 0, r 1, r 2)) (𝓝 p) (𝓝 (h (p 0, p 1, p 2))) :=
    (F.height.continuous.comp (by fun_prop)).tendsto p
  by_cases hp : 5 / 4 < h (p 0, p 1, p 2)
  · obtain ⟨R, hR, hRq⟩ := lane 1 le_rfl 2
    refine hasLocalModel_of_product hglyph X hR ?_
    filter_upwards [hc.eventually_const_lt hp] with r hr
    rw [hm, hRq]
    split_ifs with h'
    · rfl
    · simp only [productMark, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (drawing_eq_of_gap glyph (by linarith) (by linarith [not_le.1 h']) _ _).symm
  · obtain ⟨R, hR, hRq⟩ := lane 0 zero_le_one 0
    refine hasLocalModel_of_product hglyph Y hR ?_
    filter_upwards [hc.eventually_lt_const (show h (p 0, p 1, p 2) < 3 / 2 by linarith)] with r hr
    rw [hm, hRq, if_neg (not_le.2 hr), sub_zero]

/-- A movie of two lanes is regular. -/
theorem IsLaneFrame.isRegularPicture (hglyph : glyph.IsLineOrTurn) (F : IsLaneFrame X Y h σ)
    (S : Set (Fin 3 → ℝ)) : IsRegularPicture (laneMovie glyph X Y h σ) S := by
  obtain ⟨E, hE, hm⟩ := F.exists_clocks glyph
  refine (isRegularPicture_laneMark (T := fun _ => univ)
    (P := fun l => if l = 0 then diagramCell glyph Y else diagramCell glyph X)
    (a := fun q => h (q 0, q 1, q 2)) (h := id) (τ := E)
    (F.height.continuous.comp (by fun_prop))
    (fun q r e₁ e₂ e => (F.height_mono (q 1) (q 2)).injective (by simpa [e₁, e₂] using e))
    continuous_id 1 (fun l hl => (hE l hl).1.continuous) (fun l _ => ?_)
    (fun _ _ _ _ => mem_univ _) (fun l hl q _ hgap => ?_) (fun l hl q _ x _ => ?_)
    fun l hl q _ _ y e => ((hE l hl).2.1 (q 2)).injective e).congr fun q _ => ?_
  · split_ifs <;> exact StepSequence.isRegularPicture glyph hglyph _
  · obtain rfl : l = 0 := Nat.lt_one_iff.1 hl
    simp only [Nat.cast_zero, mul_zero, zero_add] at hgap
    simp only [if_true, zero_add, one_ne_zero, if_false, diagramCell, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.cast_zero, mul_zero, sub_zero, id_eq]
    exact (drawing_eq_of_gap glyph hgap.1.le hgap.2.le _ _).symm
  · refine ⟨fun w => (fibreInverse (E l) w, w.2), ?_, ?_, fun w => ?_⟩
    · exact ((continuous_fibreInverse (hE l hl).1.continuous (hE l hl).2.1 (hE l hl).2.2).prodMk
        continuous_snd).continuousAt
    · exact Prod.ext (fibreInverse_apply (hE l hl).2.1 _ _) rfl
    · exact Prod.ext (apply_fibreInverse (hE l hl).2.2 _ _) rfl
  · rw [hm]
    simp only [laneMark_succ, laneMark_zero, id_eq, diagramCell, productMark, one_ne_zero,
      if_true, if_false, Nat.cast_zero, mul_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_add]

end DefectTQFT

end
