/-
The frame of a Gray product.
-/
import Canon.Lemmas.DefectTQFT.Gray.Drawing.BoxDiagram
import Canon.Lemmas.DefectTQFT.Gray.Frame.Framed

/-!
# The frame of a Gray product

A chart of a Gray product presents its diagram as two lanes read at one middle coordinate. From
charts of two products a triangular map is built along which the picture of the ball of the Gray
product shows, outside the open cube, the cell of the sphere between the two products: the level
moves affinely, the middle coordinate and the height pass from the first chart to the second.

## Main definitions and results

* `DefectTQFT.IsBlockBands`, `DefectTQFT.exists_isBlockBands`.
* `DefectTQFT.IsBoxChart`, `DefectTQFT.exists_isBoxChart`.
* `DefectTQFT.IsBoxChart.exists_frame`.
-/

noncomputable section

open Set Function

namespace DefectTQFT

universe u

/-- The bands of two blocks along the first axis. -/
structure IsBlockBands (B : Bands) : Prop where
  lo_eq : B.lo = -1 / 2
  hi_eq : B.hi = 7 / 2
  c₁_eq : B.c₁ = 2
  w₁_eq : B.w₁ = 1
  c₂_eq : B.c₂ = 0
  w₂_eq : B.w₂ = 1
  mid_eq : B.mid = 3 / 2

/-- Bands of two blocks exist. -/
theorem exists_isBlockBands : ∃ B : Bands, IsBlockBands B := by
  obtain ⟨B, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := exists_blockBands
  exact ⟨B, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}

/-- Maps of the middle coordinate and of the height that present the diagram of a Gray product as
two lanes, separating the words by the bands `B`. -/
structure IsBoxChart (B : Bands) (X : StepSequence G f f') (Y : StepSequence G g g') (V : ℝ → ℝ)
    (S : ℝ × ℝ → ℝ) : Prop where
  pa_middle : IsPiecewiseAffine V
  mono_middle : StrictMono V
  middle_of_le : ∀ y ≤ 0, V y = y
  middle_of_ge : ∀ y, 1 ≤ y → V y = y + 1
  pa_height : IsPiecewiseAffine S
  mono_height : ∀ v, StrictMono fun x => S (x, v)
  height_of_le : ∀ v, ∀ x ≤ 0, S (x, v) = x - 1 / 2
  height_of_ge : ∀ v x, 1 ≤ x → S (x, v) = x + 5 / 2
  height_last : ∀ v ≤ 0, ∀ x, S (x, v) = B.split f'.letters.length g'.letters.length x
  height_first : ∀ v, 2 ≤ v → ∀ x, S (x, v) = B.split f.letters.length g.letters.length x
  drawing_eq : ∀ x y w, (X.box Y).drawing glyph x y = laneMark 1
    (fun l => if l = 0 then diagramCell glyph Y else diagramCell glyph X)
    (S (x, V y)) (fun l => innerCoord (V y - l)) w

variable {B : Bands}

/-- Every Gray product has a chart. -/
theorem exists_isBoxChart (hB : IsBlockBands B) (X : StepSequence G f f')
    (Y : StepSequence G g g') : ∃ V S, IsBoxChart glyph B X Y V S := by
  obtain ⟨V, S, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, -⟩ :=
    StepSequence.exists_boxDiagram glyph hB.lo_eq hB.hi_eq hB.c₁_eq hB.w₁_eq hB.c₂_eq hB.w₂_eq
      hB.mid_eq X Y
  exact ⟨V, S, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩

/-- Every Gray product has a chart in which each factor does its share of the steps. -/
theorem exists_isBoxChart_shares (hB : IsBlockBands B) (X : StepSequence G f f')
    (Y : StepSequence G g g') : ∃ V S, IsBoxChart glyph B X Y V S ∧
      ∀ y, stepShare X.gens.length ((1 - innerCoord (V y - 1)) * X.gens.length) =
          stepShare X.gens.length ((1 - y) * (X.gens.length + Y.gens.length)) ∧
        stepShare Y.gens.length ((1 - innerCoord (V y)) * Y.gens.length) =
          stepShare Y.gens.length
            ((1 - y) * (X.gens.length + Y.gens.length) - X.gens.length) := by
  obtain ⟨V, S, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩ :=
    StepSequence.exists_boxDiagram glyph hB.lo_eq hB.hi_eq hB.c₁_eq hB.w₁_eq hB.c₂_eq hB.w₂_eq
      hB.mid_eq X Y
  exact ⟨V, S, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, h₁₂⟩

variable {X X' : StepSequence G f f'} {Y Y' : StepSequence G g g'} {V V' : ℝ → ℝ}
  {S S' : ℝ × ℝ → ℝ}

/-- Charts of two products give a triangular map along which the ball of the Gray product shows
the cell of the sphere between them outside the open cube; it takes the planes beyond the faces
of the cube to planes beyond the core of the ball. -/
theorem IsBoxChart.exists_frame (hB : IsBlockBands B) (h : IsBoxChart glyph B X Y V S)
    (h' : IsBoxChart glyph B X' Y' V' S') :
    ∃ Φ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsTriangular Φ ∧
      (∀ r, Φ r 2 = (r 2 + 1 / 2) / 2) ∧
      (∀ r, Φ r 1 = blend 2 (r 2) (V (r 1)) (V' (r 1))) ∧
      (∀ r, Φ r 0 = (blend 4 (r 2) (S (r 0, Φ r 1)) (S' (r 0, Φ r 1)) + 1 / 2) / 2) ∧
      (∀ r i, r i < 0 → Φ r i = Φ (fun _ => r i) i ∧ Φ r i < ![1 / 4, 1 / 4, 1 / 4] i) ∧
      (∀ r i, 1 < r i → Φ r i = Φ (fun _ => r i) i ∧ ![7 / 4, 7 / 4, 3 / 4] i < Φ r i) ∧
      ∀ r : Fin 3 → ℝ, (∃ i, r i ≤ 0 ∨ 1 ≤ r i) →
        boxMark glyph X X' Y Y' (Φ r) = sphereCell glyph (X.box Y) (X'.box Y') r := by
  have hb : IsPiecewiseAffine fun z : ℝ × ℝ => blend 2 z.2 (V z.1) (V' z.1) :=
    IsPiecewiseAffine.blend 2 IsPiecewiseAffine.snd (h.pa_middle.comp IsPiecewiseAffine.fst)
      (h'.pa_middle.comp IsPiecewiseAffine.fst)
  set W : ℝ × ℝ → ℝ := fun z => blend 2 z.2 (V z.1) (V' z.1) with hW
  set U : ℝ × ℝ × ℝ → ℝ := fun p =>
    (blend 4 p.2.2 (S (p.1, W p.2)) (S' (p.1, W p.2)) + 1 / 2) / 2 with hU
  have hU' : IsPiecewiseAffine U := by
    have hxW : IsPiecewiseAffine fun p : ℝ × ℝ × ℝ => (p.1, W p.2) :=
      IsPiecewiseAffine.fst.prodMk (hb.comp IsPiecewiseAffine.snd)
    simp only [hU, div_eq_mul_inv]
    exact ((IsPiecewiseAffine.blend 4 (IsPiecewiseAffine.snd.comp IsPiecewiseAffine.snd)
      (h.pa_height.comp hxW) (h'.pa_height.comp hxW)).add (IsPiecewiseAffine.const _)).mul_const _
  have Wlo : ∀ y ≤ 0, ∀ z, W (y, z) = y := fun y hy z => by
    simp only [hW, h.middle_of_le y hy, h'.middle_of_le y hy, blend_self]
  have Whi : ∀ y, 1 ≤ y → ∀ z, W (y, z) = y + 1 := fun y hy z => by
    simp only [hW, h.middle_of_ge y hy, h'.middle_of_ge y hy, blend_self]
  have Ulo : ∀ x ≤ 0, ∀ y z, U (x, y, z) = x / 2 := fun x hx y z => by
    simp only [hU, h.height_of_le _ x hx, h'.height_of_le _ x hx, blend_self]
    ring
  have Uhi : ∀ x, 1 ≤ x → ∀ y z, U (x, y, z) = x / 2 + 3 / 2 := fun x hx y z => by
    simp only [hU, h.height_of_ge _ x hx, h'.height_of_ge _ x hx, blend_self]
    ring
  obtain ⟨Φ, hΦ, e⟩ := exists_triangular hU'
    (fun y z x x' hx => by
      have := blend_strictMono 4 z (h.mono_height (W (y, z))) (h'.mono_height (W (y, z))) hx
      simp only [hU] at this ⊢
      linarith)
    (fun y z t => mem_range_of_exists_le_of_exists_ge
      (hU'.continuous.comp (by fun_prop : Continuous fun x : ℝ => (x, y, z)))
      ⟨min 0 (2 * t), by
        show U (_, y, z) ≤ t
        rw [Ulo _ (min_le_left _ _)]
        linarith [min_le_right 0 (2 * t)]⟩
      ⟨max 1 (2 * t), by
        show t ≤ U (_, y, z)
        rw [Uhi _ (le_max_left _ _)]
        linarith [le_max_right 1 (2 * t)]⟩)
    hb (fun z => blend_strictMono 2 z h.mono_middle h'.mono_middle)
    (fun z t => mem_range_of_exists_le_of_exists_ge
      (hb.continuous.comp (by fun_prop : Continuous fun y : ℝ => (y, z)))
      ⟨min 0 t, by
        show W (_, z) ≤ t
        rw [Wlo _ (min_le_left _ _)]
        exact min_le_right _ _⟩
      ⟨max 1 t, by
        show t ≤ W (_, z)
        rw [Whi _ (le_max_left _ _)]
        linarith [le_max_right 1 t]⟩)
    (c := fun z => (z + 1 / 2) / 2)
    (by
      simp only [div_eq_mul_inv]
      exact (IsPiecewiseAffine.id.add (IsPiecewiseAffine.const _)).mul_const _)
    (fun x y hxy => by simp only; linarith) fun t => ⟨2 * t - 1 / 2, by ring⟩
  have e0 : ∀ r, Φ r 0 = U (r 0, r 1, r 2) := fun r => by simp [e]
  have e1 : ∀ r, Φ r 1 = W (r 1, r 2) := fun r => by simp [e, hW]
  have e2 : ∀ r, Φ r 2 = (r 2 + 1 / 2) / 2 := fun r => by simp [e]
  refine ⟨Φ, hΦ, e2, e1, fun r => by rw [e0, e1], fun r i hi => ?_, fun r i hi => ?_,
    fun r hr => ?_⟩
  · fin_cases i
    · have hi : r 0 < 0 := hi
      simp only [Fin.zero_eta, e0, Ulo _ hi.le, Matrix.cons_val_zero, true_and]
      linarith
    · have hi : r 1 < 0 := hi
      simp only [Fin.mk_one, e1, Wlo _ hi.le, Matrix.cons_val_one, Matrix.cons_val_zero, true_and]
      linarith
    · have hi : r 2 < 0 := hi
      show Φ r 2 = Φ (fun _ => r 2) 2 ∧ Φ r 2 < 1 / 4
      rw [e2, e2]
      exact ⟨rfl, by linarith⟩
  · fin_cases i
    · have hi : 1 < r 0 := hi
      simp only [Fin.zero_eta, e0, Uhi _ hi.le, Matrix.cons_val_zero, true_and]
      linarith
    · have hi : 1 < r 1 := hi
      simp only [Fin.mk_one, e1, Whi _ hi.le, Matrix.cons_val_one, Matrix.cons_val_zero, true_and]
      linarith
    · have hi : 1 < r 2 := hi
      show Φ r 2 = Φ (fun _ => r 2) 2 ∧ 3 / 4 < Φ r 2
      rw [e2, e2]
      exact ⟨rfl, by linarith⟩
  rw [boxMark_eq_lanes]
  set v := W (r 1, r 2) with hv
  set u := blend 4 (r 2) (S (r 0, v)) (S' (r 0, v)) with hu
  have i0 : innerCoord (Φ r 0) = u := by
    simp only [innerCoord, e0, hU, hu, hv]; ring
  have i2 : innerCoord (Φ r 2) = r 2 := by simp only [innerCoord, e2]; ring
  rw [i0, i2, e1, ← hv]
  simp only [laneMark_succ, laneMark_zero, Nat.cast_zero, mul_zero, zero_add, one_ne_zero,
    if_true, if_false]
  rcases le_or_gt (r 2) 0 with hw | hw
  · have dV : |V (r 1) - V' (r 1)| ≤ 2 := by
      have := abs_sub_le_of_eq_outside zero_le_one h.mono_middle.monotone h'.mono_middle.monotone
        (fun y hy => by rw [h.middle_of_le y hy, h'.middle_of_le y hy])
        (fun y hy => by rw [h.middle_of_ge y hy, h'.middle_of_ge y hy]) (r 1)
      rwa [h.middle_of_ge 1 le_rfl, h.middle_of_le 0 le_rfl,
        show (1 : ℝ) + 1 - 0 = 2 by norm_num] at this
    have dS : |S (r 0, v) - S' (r 0, v)| ≤ 4 := by
      have := abs_sub_le_of_eq_outside zero_le_one (h.mono_height v).monotone
        (h'.mono_height v).monotone
        (fun x hx => by rw [h.height_of_le v x hx, h'.height_of_le v x hx])
        (fun x hx => by rw [h.height_of_ge v x hx, h'.height_of_ge v x hx]) (r 0)
      rwa [h.height_of_ge v 1 le_rfl, h.height_of_le v 0 le_rfl,
        show (1 : ℝ) + 5 / 2 - (0 - 1 / 2) = 4 by norm_num] at this
    have ev : v = V (r 1) := blend_eq_left (dV.trans (by linarith))
    have eu : u = S (r 0, v) := blend_eq_left (dS.trans (by linarith))
    show _ = sphereMark glyph (X.box Y) (X'.box Y') (cubeClamp r)
    rw [sphereMark_below glyph _ _ hw, h.drawing_eq _ _ (r 2), eu, ev]
    simp only [laneMark_succ, laneMark_zero, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add,
      one_ne_zero, if_true, if_false, sub_zero, sphereCell]
    split_ifs
    · exact sphereMark_below glyph X X' (q := ![_, _, r 2]) hw
    · exact sphereMark_below glyph Y Y' (q := ![_, _, r 2]) hw
  rcases le_or_gt 1 (r 2) with hw' | hw'
  · have eone : ∀ {K p q : ℝ}, 0 ≤ K → blend K (r 2) p q = q := fun {K p q} hK => by
      rw [blend, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hK (by linarith : 1 - r 2 ≤ 0))]
      simp
    have ev : v = V' (r 1) := eone two_pos.le
    have eu : u = S' (r 0, v) := eone (by norm_num)
    show _ = sphereMark glyph (X.box Y) (X'.box Y') (cubeClamp r)
    rw [sphereMark_above glyph _ _ hw', h'.drawing_eq _ _ (r 2), eu, ev]
    simp only [laneMark_succ, laneMark_zero, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add,
      one_ne_zero, if_true, if_false, sub_zero, sphereCell]
    split_ifs
    · exact sphereMark_above glyph X X' (q := ![_, _, r 2]) hw'
    · exact sphereMark_above glyph Y Y' (q := ![_, _, r 2]) hw'
  have word : ∀ {k : SurfaceWord A.data a b} {l : SurfaceWord A.data b c},
      u = B.split k.letters.length l.letters.length (r 0) →
      (k.comp l).drawing (r 0) = if (3 : ℝ) / 2 ≤ u then k.drawing (u - 2) else l.drawing u :=
    fun {k l} eu => by
      rw [eu, SurfaceWord.drawing_comp B.pos₁ B.pos₂ B.le_mid B.mid_le k l (B.isSplit _ _)]
      simp only [hB.mid_eq, hB.c₁_eq, hB.w₁_eq, hB.c₂_eq, hB.w₂_eq, sub_zero, div_one]
  rcases le_or_gt (r 1) 0 with hy | hy
  · have ev : v = r 1 := Wlo _ hy _
    have hv0 : v ≤ 0 := ev ▸ hy
    show _ = sphereMark glyph (X.box Y) (X'.box Y') (cubeClamp r)
    rw [sphereMark_low glyph _ _ hy, word (k := f') (l := g') (by
      rw [hu, h.height_last v hv0, h'.height_last v hv0, blend_self])]
    simp only [sphereCell]
    split_ifs
    · exact sphereMark_low glyph X X' (q := ![_, innerCoord (v - 1), _])
        (show innerCoord (v - 1) ≤ 0 by simp only [innerCoord]; linarith)
    · exact sphereMark_low glyph Y Y' (q := ![_, innerCoord v, _])
        (show innerCoord v ≤ 0 by simp only [innerCoord]; linarith)
  rcases le_or_gt 1 (r 1) with hy' | hy'
  · have ev : v = r 1 + 1 := Whi _ hy' _
    have hv2 : 2 ≤ v := by linarith
    show _ = sphereMark glyph (X.box Y) (X'.box Y') (cubeClamp r)
    rw [sphereMark_high glyph _ _ hy', word (k := f) (l := g) (by
      rw [hu, h.height_first v hv2, h'.height_first v hv2, blend_self])]
    simp only [sphereCell]
    split_ifs
    · exact sphereMark_high glyph X X' (q := ![_, innerCoord (v - 1), _])
        (show 1 ≤ innerCoord (v - 1) by simp only [innerCoord]; linarith)
    · exact sphereMark_high glyph Y Y' (q := ![_, innerCoord v, _])
        (show 1 ≤ innerCoord v by simp only [innerCoord]; linarith)
  obtain ⟨i, hi⟩ := hr
  fin_cases i
  · rcases hi with hi | hi
    · have hi : r 0 ≤ 0 := hi
      have eu : u = r 0 - 1 / 2 := by
        rw [hu, h.height_of_le _ _ hi, h'.height_of_le _ _ hi, blend_self]
      show _ = sphereMark glyph (X.box Y) (X'.box Y') (cubeClamp r)
      rw [sphereMark_behind glyph _ _ hi, if_neg (by linarith)]
      exact sphereMark_behind glyph Y Y' (q := ![u, _, _]) (show u ≤ 0 by linarith)
    · have hi : 1 ≤ r 0 := hi
      have eu : u = r 0 + 5 / 2 := by
        rw [hu, h.height_of_ge _ _ hi, h'.height_of_ge _ _ hi, blend_self]
      show _ = sphereMark glyph (X.box Y) (X'.box Y') (cubeClamp r)
      rw [sphereMark_front glyph _ _ hi, if_pos (by linarith)]
      exact sphereMark_front glyph X X' (q := ![u - 2, _, _]) (show 1 ≤ u - 2 by linarith)
  · exact absurd hi (not_or.2 ⟨not_le.2 hy, not_le.2 hy'⟩)
  · exact absurd hi (not_or.2 ⟨not_le.2 hw, not_le.2 hw'⟩)

end DefectTQFT

end
