/-
The pictures of the balls of a presentation, point by point.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.ProductModel
import Canon.Lemmas.DefectTQFT.Gray.Realise.DrawingSemilinear
import Canon.DefectTQFT.Gray.BendPictures

/-!
# The pictures of the balls of a presentation

The pictures of the balls of identities, of the three compositions, of the crossing and of the
bends are semilinear, and those of identities, compositions and crossings are products at every
point off the closed holes, so they have local models there.

## Main results

* `DefectTQFT.isSemilinear_productMark`, and the same for the other pictures of balls.
* `DefectTQFT.exists_strict_of_mem_nhds`: interior points of a box with holes.
* `DefectTQFT.hasLocalModel_cellMark`, `DefectTQFT.hasLocalModel_vcompMark`,
  `DefectTQFT.hasLocalModel_hcompMark`, `DefectTQFT.hasLocalModel_boxMark`,
  `DefectTQFT.hasLocalModel_crossingMark`.
-/

open Set Filter Topology

noncomputable section

universe u

namespace DefectTQFT

/-- A point inside a box with holes is strictly inside the box and strictly beside each hole. -/
theorem exists_strict_of_mem_nhds {size : Fin 3 → ℝ} {holes : List (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
    (h : boxWithHoles size holes ∈ 𝓝 p) :
    (∀ i, p i ∈ Ioo 0 (size i)) ∧
      ∀ o ∈ holes, ∃ i, p i - o i < 1 / 4 ∨ 3 / 4 < p i - o i := by
  refine ⟨fun i => ?_, fun o ho => ?_⟩
  · have hmem : (fun t : ℝ => Function.update p i t) ⁻¹' boxWithHoles size holes ∈ 𝓝 (p i) :=
      (show Continuous fun t : ℝ => Function.update p i t by fun_prop).continuousAt
        |>.preimage_mem_nhds (by rwa [Function.update_eq_self])
    have hsub : (fun t : ℝ => Function.update p i t) ⁻¹' boxWithHoles size holes ⊆
        Icc 0 (size i) := fun t ht => by simpa using ht.1 i
    rw [← interior_Icc]
    exact mem_interior_iff_mem_nhds.2 (mem_of_superset hmem hsub)
  · by_contra hn
    simp only [not_exists, not_or, not_lt] at hn
    set c : Fin 3 → ℝ := fun i => o i + 1 / 2 with hc
    have ht : Tendsto (fun t : ℝ => p + t • (c - p)) (𝓝[>] 0) (𝓝 p) :=
      ((by fun_prop : Continuous fun t : ℝ => p + t • (c - p)).tendsto' 0 p (by simp)).mono_left
        nhdsWithin_le_nhds
    obtain ⟨t, ⟨hmem, ht0⟩, ht1⟩ := (((ht.eventually_mem h).and self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos))).exists
    obtain ⟨i, hi⟩ := hmem.2 o ho
    obtain ⟨h1, h2⟩ := hn i
    have h0 : (0 : ℝ) < t := ht0
    have h1' : t < 1 := ht1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hc] at hi
    rcases hi with hi | hi <;> nlinarith

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f g h : SurfaceWord A.data a b}

/-- A coordinate is piecewise affine. -/
theorem isPiecewiseAffine_coord (i : Fin 3) : IsPiecewiseAffine fun q : Fin 3 → ℝ => q i :=
  IsPiecewiseAffine.id.apply i

/-- The inner coordinate of a piecewise affine function is piecewise affine. -/
theorem isPiecewiseAffine_innerCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : IsPiecewiseAffine F) : IsPiecewiseAffine fun x => innerCoord (F x) :=
  (hF.const_mul 2).sub (IsPiecewiseAffine.const _)

/-- A drawing read at piecewise affine coordinates is semilinear. -/
theorem StepSequence.isSemilinear_drawing_comp (X : StepSequence G f g) {U V : (Fin 3 → ℝ) → ℝ}
    (hU : IsPiecewiseAffine U) (hV : IsPiecewiseAffine V) :
    IsSemilinear fun q => X.drawing glyph (U q) (V q) :=
  X.isSemilinear_drawingAt glyph (((IsPiecewiseAffine.const _).sub hV).mul_const _) hU

/-- The picture of an identity is semilinear. -/
theorem isSemilinear_productMark (X : StepSequence G f g) :
    IsSemilinear (productMark glyph X) :=
  X.isSemilinear_drawing_comp glyph (isPiecewiseAffine_coord 0) (isPiecewiseAffine_coord 1)

/-- A shifted cell is semilinear. -/
theorem isSemilinear_cellMark (X X' : StepSequence G f g) (o : Fin 3 → ℝ) :
    IsSemilinear fun q => cellMark glyph X X' (q - o) :=
  (isSemilinear_sphereMark glyph X X').comp (IsPiecewiseAffine.pi fun i =>
    (IsPiecewiseAffine.const _).max ((IsPiecewiseAffine.const _).min
      (isPiecewiseAffine_innerCoord ((isPiecewiseAffine_coord i).sub
        (IsPiecewiseAffine.const (o i))))))

/-- The picture of vertical composition is semilinear. -/
theorem isSemilinear_vcompMark (X Y W : StepSequence G f g) :
    IsSemilinear (vcompMark glyph X Y W) :=
  ((isPiecewiseAffine_coord 2).isSemilinear_le (IsPiecewiseAffine.const 1)).ite
    (by simpa using isSemilinear_cellMark glyph X Y 0) (isSemilinear_cellMark glyph Y W _)

/-- The picture of horizontal composition is semilinear. -/
theorem isSemilinear_hcompMark (X X' : StepSequence G f g) (Y Y' : StepSequence G g h) :
    IsSemilinear (hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y')) :=
  ((IsPiecewiseAffine.const 1).isSemilinear_le (isPiecewiseAffine_coord 1)).ite
    (isSemilinear_cellMark glyph X X' _)
    (by simpa [cellPicture] using isSemilinear_cellMark glyph Y Y' 0)

/-- A picture that near a point shows straight surfaces at a height that increases with the first
coordinate has a local model there. -/
theorem hasLocalModel_of_word (hglyph : glyph.IsLineOrFold) (w : SurfaceWord A.data a b)
    {μ : (Fin 3 → ℝ) → Mark D.Label} {p : Fin 3 → ℝ} {c : ℝ}
    (h : ∀ᶠ r in 𝓝 p, μ r = w.drawing (innerCoord (r 0 - c))) : HasLocalModel μ p := by
  obtain ⟨R, R1, R2, hR⟩ := exists_axisMap
    (g := fun i x => innerCoord (x - (![c, 0, 0] : Fin 3 → ℝ) i))
    (fun i => isPiecewiseAffine_innerCoord (IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const _)))
    (fun i x y hxy => by simp only [innerCoord]; linarith)
    fun i y => ⟨(y + 1 / 2) / 2 + (![c, 0, 0] : Fin 3 → ℝ) i, by simp only [innerCoord]; ring⟩
  refine hasLocalModel_of_product hglyph (StepSequence.nil (G := G) (f := w))
    (R := R) (.of_axisBox ⟨R1, R2, fun i x => innerCoord (x - (![c, 0, 0] : Fin 3 → ℝ) i),
      fun i x y hxy => by simp only [innerCoord]; linarith, hR⟩) ?_
  filter_upwards [h] with r hr
  rw [hr]
  show _ = w.drawing (R r 0)
  rw [hR]
  rfl

/-- A picture that near a point strictly beside a hole shows the cell of two diagrams around it
has a local model there. -/
theorem hasLocalModel_cellMark (hglyph : glyph.IsLineOrFold) (X X' : StepSequence G f g)
    {μ : (Fin 3 → ℝ) → Mark D.Label} {o p : Fin 3 → ℝ}
    (hp : ∃ i, p i - o i < 1 / 4 ∨ 3 / 4 < p i - o i)
    (h : ∀ᶠ r in 𝓝 p, μ r = cellMark glyph X X' (r - o)) : HasLocalModel μ p := by
  obtain ⟨R, R1, R2, hR⟩ := exists_axisMap (g := fun i x => innerCoord (x - o i))
    (fun i => isPiecewiseAffine_innerCoord (IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const _)))
    (fun i x y hxy => by simp only [innerCoord]; linarith)
    fun i y => ⟨(y + 1 / 2) / 2 + o i, by simp only [innerCoord]; ring⟩
  have hRt : IsTriangular R :=
    .of_axisBox ⟨R1, R2, fun i x => innerCoord (x - o i),
      fun i x y hxy => by simp only [innerCoord]; linarith, hR⟩
  have hcell : ∀ r, cellMark glyph X X' (r - o) = sphereMark glyph X X' (cubeClamp (R r)) :=
    fun r => by
      rw [cellMark_eq]
      congr 2
      funext i
      rw [hR]
      rfl
  have hc : ∀ i, Continuous fun r => R r i := fun i => (continuous_apply i).comp R.continuous
  obtain ⟨i, hi⟩ := hp
  have hR' : R p i < 0 ∨ 1 < R p i := by
    rw [hR]; simp only [innerCoord]
    rcases hi with hi | hi
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  have low : R p i < 0 → ∀ᶠ r in 𝓝 p, R r i ≤ 0 := fun hlt =>
    (((hc i).tendsto p).eventually_lt_const hlt).mono fun r hr => hr.le
  have high : 1 < R p i → ∀ᶠ r in 𝓝 p, 1 ≤ R r i := fun hlt =>
    (((hc i).tendsto p).eventually_const_lt hlt).mono fun r hr => hr.le
  have word : ∀ (w : SurfaceWord A.data a b),
      (∀ᶠ r in 𝓝 p, cellMark glyph X X' (r - o) = w.drawing (R r 0)) → HasLocalModel μ p :=
    fun w hw => hasLocalModel_of_word glyph hglyph w (c := o 0) (by
      filter_upwards [h, hw] with r hr hr'
      rw [hr, hr', hR])
  fin_cases i
  · refine hasLocalModel_of_product hglyph X hRt ?_
    rcases hR' with hl | hl
    · filter_upwards [h, low hl] with r hr hs
      rw [hr, hcell, sphereMark_behind glyph X X' hs]
      exact ((X.drawingAt_outside glyph _ _).2 hs).symm
    · filter_upwards [h, high hl] with r hr hs
      rw [hr, hcell, sphereMark_front glyph X X' hs]
      exact ((X.drawingAt_outside glyph _ _).1 hs).symm
  · rcases hR' with hl | hl
    · exact word g ((low hl).mono fun r hs => by rw [hcell, sphereMark_low glyph X X' hs])
    · exact word f ((high hl).mono fun r hs => by rw [hcell, sphereMark_high glyph X X' hs])
  · rcases hR' with hl | hl
    · refine hasLocalModel_of_product hglyph X hRt ?_
      filter_upwards [h, low hl] with r hr hs
      rw [hr, hcell, sphereMark_below glyph X X' hs]
      rfl
    · refine hasLocalModel_of_product hglyph X' hRt ?_
      filter_upwards [h, high hl] with r hr hs
      rw [hr, hcell, sphereMark_above glyph X X' hs]
      rfl

/-- The picture of vertical composition has local models inside. -/
theorem hasLocalModel_vcompMark (hglyph : glyph.IsLineOrFold) (X Y W : StepSequence G f g)
    {p : Fin 3 → ℝ} (hp : boxWithHoles ![1, 1, 2] [0, Pi.single 2 1] ∈ 𝓝 p) :
    HasLocalModel (vcompMark glyph X Y W) p := by
  obtain ⟨-, hh⟩ := exists_strict_of_mem_nhds hp
  have hc := (continuous_apply (2 : Fin 3)).tendsto p
  rcases lt_trichotomy (p 2) 1 with hz | hz | hz
  · refine hasLocalModel_cellMark glyph hglyph X Y (hh 0 (by simp)) ?_
    filter_upwards [hc.eventually_lt_const hz] with r hr
    simp [vcompMark, hr.le]
  · refine hasLocalModel_cellMark glyph hglyph Y W (hh (Pi.single 2 1) (by simp)) ?_
    filter_upwards [hc.eventually_mem (Ioo_mem_nhds (show (3 / 4 : ℝ) < p 2 by linarith)
      (show p 2 < 5 / 4 by linarith))] with r hr
    rw [vcompMark]
    split_ifs
    · rw [cellMark_eq, cellMark_eq, sphereMark_above glyph X Y, sphereMark_below glyph Y W]
      · simp [innerCoord]
      · simp [innerCoord]; linarith [hr.2]
      · simp [innerCoord]; linarith [hr.1]
    · rfl
  · refine hasLocalModel_cellMark glyph hglyph Y W (hh (Pi.single 2 1) (by simp)) ?_
    filter_upwards [hc.eventually_const_lt hz] with r hr
    rw [vcompMark, if_neg (not_le.2 hr)]

/-- The picture of horizontal composition has local models inside. -/
theorem hasLocalModel_hcompMark (hglyph : glyph.IsLineOrFold) (X X' : StepSequence G f g)
    (Y Y' : StepSequence G g h) {p : Fin 3 → ℝ}
    (hp : boxWithHoles ![1, 2, 1] [Pi.single 1 1, 0] ∈ 𝓝 p) :
    HasLocalModel (hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y')) p := by
  obtain ⟨-, hh⟩ := exists_strict_of_mem_nhds hp
  have hc := (continuous_apply (1 : Fin 3)).tendsto p
  rcases lt_trichotomy (p 1) 1 with hz | hz | hz
  · refine hasLocalModel_cellMark glyph hglyph Y Y' (hh 0 (by simp)) ?_
    filter_upwards [hc.eventually_lt_const hz] with r hr
    simp [hcompMark_cellPicture, not_le.2 hr]
  · refine hasLocalModel_cellMark glyph hglyph Y Y' (hh 0 (by simp)) ?_
    filter_upwards [hc.eventually_mem (Ioo_mem_nhds (show (3 / 4 : ℝ) < p 1 by linarith)
      (show p 1 < 5 / 4 by linarith))] with r hr
    rw [hcompMark_cellPicture, sub_zero]
    split_ifs
    · rw [cellMark_eq, cellMark_eq, sphereMark_low glyph X X', sphereMark_high glyph Y Y']
      · simp [innerCoord]
      · simp [innerCoord]; linarith [hr.1]
      · simp [innerCoord]; linarith [hr.2]
    · rfl
  · refine hasLocalModel_cellMark glyph hglyph X X' (hh (Pi.single 1 1) (by simp)) ?_
    filter_upwards [hc.eventually_const_lt hz] with r hr
    rw [hcompMark_cellPicture, if_pos hr.le]

section Box

variable {c : D.Label 3} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}

/-- The picture of a Gray product is semilinear. -/
theorem isSemilinear_boxMark (X X' : StepSequence G f f') (Y Y' : StepSequence G g g') :
    IsSemilinear (boxMark glyph X X' Y Y') :=
  ((IsPiecewiseAffine.const 1).isSemilinear_le (isPiecewiseAffine_coord 0)).ite
    (((IsPiecewiseAffine.const 1).isSemilinear_le (isPiecewiseAffine_coord 1)).ite
      (isSemilinear_cellMark glyph X X' _) (f'.isSemilinear_drawing
        (isPiecewiseAffine_innerCoord ((isPiecewiseAffine_coord 0).sub
          (IsPiecewiseAffine.const 1)))))
    (((IsPiecewiseAffine.const 1).isSemilinear_le (isPiecewiseAffine_coord 1)).ite
      (g.isSemilinear_drawing (isPiecewiseAffine_innerCoord (isPiecewiseAffine_coord 0)))
      (by simpa using isSemilinear_cellMark glyph Y Y' 0))

/-- The picture of a crossing is semilinear. -/
theorem isSemilinear_crossingMark (X : StepSequence G f f') (Y : StepSequence G g g') :
    IsSemilinear (crossingMark glyph X Y) :=
  ((IsPiecewiseAffine.const 1).isSemilinear_le (isPiecewiseAffine_coord 0)).ite
    (X.isSemilinear_drawing_comp glyph
      (isPiecewiseAffine_innerCoord ((isPiecewiseAffine_coord 0).sub (IsPiecewiseAffine.const 1)))
      (isPiecewiseAffine_innerCoord ((isPiecewiseAffine_coord 1).sub
        ((IsPiecewiseAffine.const 1).sub (isPiecewiseAffine_coord 2)))))
    (Y.isSemilinear_drawing_comp glyph (isPiecewiseAffine_innerCoord (isPiecewiseAffine_coord 0))
      (isPiecewiseAffine_innerCoord ((isPiecewiseAffine_coord 1).sub (isPiecewiseAffine_coord 2))))

/-- The picture of a Gray product has local models inside. -/
theorem hasLocalModel_boxMark (hglyph : glyph.IsLineOrFold) (X X' : StepSequence G f f')
    (Y Y' : StepSequence G g g') {p : Fin 3 → ℝ}
    (hp : boxWithHoles ![2, 2, 1] [Pi.single 0 1 + Pi.single 1 1, 0] ∈ 𝓝 p) :
    HasLocalModel (boxMark glyph X X' Y Y') p := by
  obtain ⟨-, hh⟩ := exists_strict_of_mem_nhds hp
  have h0 := (continuous_apply (0 : Fin 3)).tendsto p
  have h1 := (continuous_apply (1 : Fin 3)).tendsto p
  rcases lt_trichotomy (p 0) 1 with hx | hx | hx
  · rcases lt_trichotomy (p 1) 1 with hy | hy | hy
    · refine hasLocalModel_cellMark glyph hglyph Y Y' (hh 0 (by simp)) ?_
      filter_upwards [h0.eventually_lt_const hx, h1.eventually_lt_const hy] with r hr hs
      simp [boxMark, not_le.2 hr, not_le.2 hs]
    · refine hasLocalModel_of_word glyph hglyph g (c := 0) ?_
      filter_upwards [h0.eventually_lt_const hx, h1.eventually_mem
        (Ioo_mem_nhds (show (3 / 4 : ℝ) < p 1 by linarith) (show p 1 < 5 / 4 by linarith))]
        with r hr hs
      rw [boxMark, if_neg (not_le.2 hr), sub_zero]
      split_ifs
      · rfl
      · rw [cellMark_eq, sphereMark_high glyph Y Y' (by simp [innerCoord]; linarith [hs.1])]
    · refine hasLocalModel_of_word glyph hglyph g (c := 0) ?_
      filter_upwards [h0.eventually_lt_const hx, h1.eventually_const_lt hy] with r hr hs
      simp [boxMark, not_le.2 hr, hs.le]
  · -- between the lanes lies the middle bulk
    refine hasLocalModel_of_word glyph hglyph f' (c := 1) ?_
    filter_upwards [h0.eventually_mem (Ioo_mem_nhds (show (3 / 4 : ℝ) < p 0 by linarith)
      (show p 0 < 5 / 4 by linarith))] with r hr
    have hg : 1 ≤ innerCoord (r 0) := by simp only [innerCoord]; linarith [hr.1]
    have hf : innerCoord (r 0 - 1) ≤ 0 := by simp only [innerCoord]; linarith [hr.2]
    rw [(f'.drawing_outside _).2 hf, boxMark]
    split_ifs
    · rw [cellMark_eq, sphereMark_behind glyph X X' (by simpa using hf)]
    · exact (f'.drawing_outside _).2 hf
    · exact (g.drawing_outside _).1 hg
    · rw [cellMark_eq, sphereMark_front glyph Y Y' hg]
  · rcases lt_trichotomy (p 1) 1 with hy | hy | hy
    · refine hasLocalModel_of_word glyph hglyph f' (c := 1) ?_
      filter_upwards [h0.eventually_const_lt hx, h1.eventually_lt_const hy] with r hr hs
      simp [boxMark, hr.le, not_le.2 hs]
    · refine hasLocalModel_of_word glyph hglyph f' (c := 1) ?_
      filter_upwards [h0.eventually_const_lt hx, h1.eventually_mem
        (Ioo_mem_nhds (show (3 / 4 : ℝ) < p 1 by linarith) (show p 1 < 5 / 4 by linarith))]
        with r hr hs
      rw [boxMark, if_pos hr.le]
      split_ifs
      · rw [cellMark_eq, sphereMark_low glyph X X' (by simp [innerCoord]; linarith [hs.2])]
        simp
      · rfl
    · refine hasLocalModel_cellMark glyph hglyph X X'
        (hh (Pi.single 0 1 + Pi.single 1 1) (by simp)) ?_
      filter_upwards [h0.eventually_const_lt hx, h1.eventually_const_lt hy] with r hr hs
      simp [boxMark, hr.le, hs.le]

/-- The picture of a crossing has local models everywhere. -/
theorem hasLocalModel_crossingMark (hglyph : glyph.IsLineOrFold) (X : StepSequence G f f')
    (Y : StepSequence G g g') (p : Fin 3 → ℝ) : HasLocalModel (crossingMark glyph X Y) p := by
  have h0 := (continuous_apply (0 : Fin 3)).tendsto p
  -- a lane is a diagram read along a shear
  have lane : ∀ (x₀ s t : ℝ), ∃ R : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsTriangular R ∧
      ∀ r, R r = ![innerCoord (r 0 - x₀), innerCoord (r 1 + s * r 2 + t), r 2] := fun x₀ s t => by
    refine exists_triangular (a := fun w => innerCoord (w.1 - x₀))
      (b := fun w => innerCoord (w.1 + s * w.2 + t)) (c := id)
      (isPiecewiseAffine_innerCoord (IsPiecewiseAffine.fst.sub (IsPiecewiseAffine.const _)))
      (fun _ _ x y hxy => by simp only [innerCoord]; linarith)
      (fun _ _ u => ⟨(u + 1 / 2) / 2 + x₀, by simp only [innerCoord]; ring⟩)
      (isPiecewiseAffine_innerCoord ((IsPiecewiseAffine.fst.add
        (IsPiecewiseAffine.snd.const_mul s)).add (IsPiecewiseAffine.const _)))
      (fun z x y hxy => by simp only [innerCoord]; linarith)
      (fun z u => ⟨(u + 1 / 2) / 2 - s * z - t, by simp only [innerCoord]; ring⟩)
      IsPiecewiseAffine.id strictMono_id Function.surjective_id
  rcases lt_trichotomy (p 0) 1 with hx | hx | hx
  · obtain ⟨R, hR, hRq⟩ := lane 0 (-1) 0
    refine hasLocalModel_of_product hglyph Y hR ?_
    filter_upwards [h0.eventually_lt_const hx] with r hr
    rw [crossingMark, if_neg (not_le.2 hr)]
    simp only [productMark, hRq, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1 <;> congr 1 <;> ring
  · refine hasLocalModel_of_word glyph hglyph f (c := 1) ?_
    filter_upwards [h0.eventually_mem (Ioo_mem_nhds (show (3 / 4 : ℝ) < p 0 by linarith)
      (show p 0 < 5 / 4 by linarith))] with r hr
    have hf : innerCoord (r 0 - 1) ≤ 0 := by simp only [innerCoord]; linarith [hr.2]
    rw [(f.drawing_outside _).2 hf, crossingMark]
    split_ifs
    · exact (X.drawingAt_outside glyph _ _).2 hf
    · exact (Y.drawingAt_outside glyph _ _).1 (by simp only [innerCoord]; linarith [hr.1])
  · obtain ⟨R, hR, hRq⟩ := lane 1 1 (-1)
    refine hasLocalModel_of_product hglyph X hR ?_
    filter_upwards [h0.eventually_const_lt hx] with r hr
    rw [crossingMark, if_pos hr.le]
    simp only [productMark, hRq, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    congr 1
    ring

end Box

/-- A bend over a diagram is semilinear. -/
theorem isSemilinear_evMark (X : FoldedSequence f g) : IsSemilinear (evMark X) := by
  have hy := isPiecewiseAffine_coord 1
  have hd := X.isSemilinear_drawing_comp FoldedLabel.glyph (isPiecewiseAffine_coord 0)
    (((((hy.const_mul 2).sub (IsPiecewiseAffine.const 1)).max
      ((hy.const_mul 2).sub (IsPiecewiseAffine.const 1)).neg)).add
      ((IsPiecewiseAffine.const 0).max ((IsPiecewiseAffine.const 1).min
        (isPiecewiseAffine_innerCoord (isPiecewiseAffine_coord 2)))))
  exact ((IsPiecewiseAffine.const (1 / 2)).isSemilinear_le hy).ite hd (hd.map Mark.reverseLine)

/-- A bend under a diagram is semilinear. -/
theorem isSemilinear_coevMark (X : FoldedSequence f g) : IsSemilinear (coevMark X) := by
  have hy := isPiecewiseAffine_coord 1
  have hd := X.isSemilinear_drawing_comp FoldedLabel.glyph (isPiecewiseAffine_coord 0)
    (((IsPiecewiseAffine.const 0).max ((IsPiecewiseAffine.const 1).min
      (isPiecewiseAffine_innerCoord (isPiecewiseAffine_coord 2)))).sub
      (((hy.const_mul 2).sub (IsPiecewiseAffine.const 1)).max
        ((hy.const_mul 2).sub (IsPiecewiseAffine.const 1)).neg))
  exact (hy.isSemilinear_le (IsPiecewiseAffine.const (1 / 2))).ite hd (hd.map Mark.reverseLine)

end DefectTQFT

end
