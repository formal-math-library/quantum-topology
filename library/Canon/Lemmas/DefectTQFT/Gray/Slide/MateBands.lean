import Canon.Lemmas.DefectTQFT.Gray.Bend.ClosedBalls
import Canon.Lemmas.DefectTQFT.Gray.Slide.MatePicture

/-!
# The three bands of the picture of the mate

A band of the picture of the mate is one unit of its height, read in a row of cells. A framed
normal form that shows a band up to a map of the middle and last coordinates is one in the band
along every grid whose times read the sequences at the bottom and at the top.

## Main definitions and results

* `DefectTQFT.mateBand`: a band, and `DefectTQFT.mateBand_clamp`.
* `DefectTQFT.DualPresentation.exists_isFrameNormal_band`.
* `DefectTQFT.isColumnTime_squeezed`: the times of the bands.
-/

noncomputable section

open Function Set CategoryTheory

namespace DefectTQFT

universe u

variable {η : ℝ}

/-- Squeezing a bend is piecewise affine, increases and is onto. -/
theorem bendSqueeze_homeo (hη₀ : 0 < η) :
    IsPiecewiseAffine (bendSqueeze η) ∧ StrictMono (bendSqueeze η) ∧
      Surjective (bendSqueeze η) := by
  have c : ∀ r : ℝ, IsPiecewiseAffine fun _ : ℝ => r := fun r => IsPiecewiseAffine.const r
  have t := IsPiecewiseAffine.id (E := ℝ)
  have hp : IsPiecewiseAffine (bendSqueeze η) :=
    (t.min ((c (1 - η)).add (((t.sub (c 1)).add (c η)).const_mul η))).max
      (t.min ((t.const_mul 2).sub (c 3)))
  refine ⟨hp, fun s s' h => ?_, fun u => ?_⟩
  · simp only [bendSqueeze]
    exact max_lt_max (min_lt_min h (by nlinarith)) (min_lt_min h (by linarith))
  · refine mem_range_of_exists_le_of_exists_ge hp.continuous
      ⟨u, max_le (min_le_left _ _) (min_le_left _ _)⟩ ⟨max u 3, ?_⟩
    refine le_max_of_le_right (le_min (le_max_left _ _) ?_)
    linarith [le_max_left u 3, le_max_right u 3]

/-- Squeezing a bend at the top is piecewise affine, increases and is onto. -/
theorem bendSqueezeTop_homeo (hη₀ : 0 < η) :
    IsPiecewiseAffine (bendSqueezeTop η) ∧ StrictMono (bendSqueezeTop η) ∧
      Surjective (bendSqueezeTop η) := by
  obtain ⟨hp, hm, hs⟩ := bendSqueeze_homeo hη₀
  refine ⟨(IsPiecewiseAffine.const 3).sub (hp.comp ((IsPiecewiseAffine.const 3).sub
    IsPiecewiseAffine.id)), fun s s' h => ?_, fun u => ?_⟩
  · simp only [bendSqueezeTop]
    linarith [hm (show 3 - s' < 3 - s by linarith)]
  · obtain ⟨t, ht⟩ := hs (3 - u)
    exact ⟨3 - t, by simp [bendSqueezeTop, ht]⟩

/-- Outside its three legs a bend is not squeezed, from below or from above. -/
theorem bendSqueeze_outside (hη₀ : 0 < η) (hη : η ≤ 1 / 4) {s : ℝ} (hs : s ≤ 0 ∨ 3 ≤ s) :
    bendSqueeze η s = s ∧ bendSqueezeTop η s = s := by
  obtain ⟨lo, hi, -⟩ := bendSqueeze_spec hη₀ hη s
  obtain ⟨lo', hi', -⟩ := bendSqueeze_spec hη₀ hη (3 - s)
  rw [bendSqueezeTop]
  rcases hs with h | h
  · exact ⟨lo (by linarith), by
      rw [hi' (by linarith), min_eq_left (by linarith)]; ring⟩
  · exact ⟨by rw [hi (by linarith), min_eq_left (by linarith)],
      by rw [lo' (by linarith)]; ring⟩

section Times

variable {φ V : ℝ → ℝ}

/-- A squeezed time of two columns has the properties that the times of a band need. -/
theorem isColumnTime_squeezed (hφ : IsPiecewiseAffine φ) (hm : StrictMono φ)
    (hout : ∀ s, s ≤ 0 ∨ 3 ≤ s → φ s = s) (V1 : IsPiecewiseAffine V) (V2 : StrictMono V)
    (V3 : ∀ y ≤ 0, V y = y) (V4 : ∀ y, 1 ≤ y → V y = y + 1) :
    IsPiecewiseAffine (fun y => φ (columnTime V y)) ∧
      StrictMono (fun y => φ (columnTime V y)) ∧
      (∀ y ≤ -1 / 4, φ (columnTime V y) = y) ∧
      (∀ y, 5 / 4 ≤ y → φ (columnTime V y) = y + 2) ∧
      (∀ y, y ≤ 0 ∨ 1 ≤ y →
        φ (columnTime V y) = columnTime (fun y => y + max 0 (min 1 y)) y) ∧
      φ (columnTime V 0) < 0 ∧ 3 < φ (columnTime V 1) := by
  have m := strictMono_columnTime V2
  have e₀ := columnTime_zero (V3 0 le_rfl)
  have e₁ := columnTime_one ((V4 1 le_rfl).trans (by norm_num))
  refine ⟨hφ.comp (isPiecewiseAffine_columnTime V1), hm.comp m, fun y hy => ?_, fun y hy => ?_,
    fun y hy => ?_, ?_, ?_⟩
  · rw [columnTime_low V3 hy, hout y (.inl (by linarith))]
  · rw [columnTime_high V4 hy, hout _ (.inr (by linarith))]
  · rw [hout _ (hy.imp (fun h => (m.monotone h).trans (by rw [e₀]; norm_num))
      fun h => le_trans (by rw [e₁]; norm_num) (m.monotone h)), columnTime_outside V3 V4 hy]
  · rw [hout _ (.inl (by rw [e₀]; norm_num)), e₀]
    norm_num
  · rw [hout _ (.inr (by rw [e₁]; norm_num)), e₁]
    norm_num

end Times

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  {f g : SurfaceWord A.data a b}

/-- The band of the picture of the mate above the height `k`, read in a row of cells. -/
def mateBand (X Y : FoldedSequence f g) (k : ℝ) (r : Fin 3 → ℝ) : Mark D.Label :=
  mateMark X Y ![r 0, r 1, k + max 0 (min 1 (r 2))]

variable {X Y : FoldedSequence f g} {k : ℝ}

/-- A band only sees the nearest point of its box. -/
theorem mateBand_clamp (hk : k ∈ Icc (0 : ℝ) 4) (r : Fin 3 → ℝ) :
    mateBand X Y k (boxClamp 0 ![1, 3, 1] r) = mateBand X Y k r := by
  obtain ⟨h₀, h₄⟩ := hk
  rw [mateBand, mateBand, ← mateMark_clamp X Y, ← mateMark_clamp X Y ![r 0, r 1, _]]
  congr 1
  funext i
  fin_cases i <;> simp [boxClamp]

/-- On the four walls beside a band it shows the bulks and the two words. -/
theorem mateBand_walls (r : Fin 3 → ℝ) :
    (r 0 ≤ 0 → mateBand X Y k r = .bulk b) ∧ (1 ≤ r 0 → mateBand X Y k r = .bulk a) ∧
      (r 1 ≤ 0 → mateBand X Y k r = f.drawing (r 0)) ∧
      (3 ≤ r 1 → mateBand X Y k r = g.drawing (r 0)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    rw [mateBand, mateMark_apply] <;> dsimp only <;>
    set z := k + max 0 (min 1 (r 2))
  · have e : ∀ (Z : FoldedSequence f g) v, Z.drawing FoldedLabel.glyph (r 0) v = .bulk b :=
      fun Z v => (Z.drawingAt_outside _ _ _).2 h
    simp only [e]
    split_ifs <;> rfl
  · have e : ∀ (Z : FoldedSequence f g) v, Z.drawing FoldedLabel.glyph (r 0) v = .bulk a :=
      fun Z v => (Z.drawingAt_outside _ _ _).1 h
    simp only [e]
    split_ifs <;> rfl
  · have hh : 1 ≤ zigzagHeight 3 (3 - r 1) (max 0 (min 5 z)) := by
      simp only [zigzagHeight, zigzagLevel]; grind
    rw [if_neg (by grind : ¬(2 ≤ r 1 ∨ 1 ≤ r 1 ∧ z ≤ 5 / 2)),
      Y.drawing_of_one_le _ hh, if_neg (fun h' : r 1 ∈ Icc (1 : ℝ) 2 => by linarith [h'.1])]
    exact SurfaceWord.reverseLine_drawing_eq _ _
  · have hh : zigzagHeight 3 (3 - r 1) (max 0 (min 5 z)) ≤ 0 := by
      simp only [zigzagHeight, zigzagLevel]; grind
    rw [if_pos (Or.inl (by linarith)), X.drawing_of_nonpos _ hh,
      if_neg (fun h' : r 1 ∈ Icc (1 : ℝ) 2 => by linarith [h'.2])]
    exact SurfaceWord.reverseLine_drawing_eq _ _

/-- A band does not see the margins across the surfaces. -/
theorem mateBand_congr (hX : StepSequence.HasMargin FoldedLabel.glyph η X)
    (hY : StepSequence.HasMargin FoldedLabel.glyph η Y) {x x' : ℝ}
    (h : marginClamp η x = marginClamp η x') (y z : ℝ) :
    mateBand X Y k ![x, y, z] = mateBand X Y k ![x', y, z] := by
  have e : ∀ Z : FoldedSequence f g, StepSequence.HasMargin FoldedLabel.glyph η Z → ∀ v,
      Z.drawing FoldedLabel.glyph x v = Z.drawing FoldedLabel.glyph x' v := fun Z hZ v => by
    rw [hZ x, h, ← hZ x']
  simp only [mateBand, mateMark_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  split_ifs <;> simp only [e X hX, e Y hY]

namespace DualPresentation

variable (P : DualPresentation A) {M : DefectObj D} {Z₀ Z₁ : FoldedSequence g f}
  {u : M ⟶ P.sphere Z₀ Z₁} {W : ℝ} {Γ : (Fin 3 → ℝ) → Mark D.Label} {R R' : Set (Fin 3 → ℝ)}
  {π π' : M.complex.Space → Fin 3 → ℝ} {φ ζ c S T : ℝ → ℝ}

/-- A framed normal form that shows a band up to a map of the middle and last coordinates is one
in the band along a grid with the times of the sequences at the bottom and at the top. -/
theorem exists_isFrameNormal_band
    (h : IsFramedNormal u (fun x => ((P.sphereChart Z₀ Z₁).toHomeomorph x).1)
      (sphereMark FoldedLabel.glyph Z₀ Z₁) 0 ![1, W, 1] Γ R π)
    (hΓ : IsCellData ![1, W, 1] Γ R π) (hφ : IsPiecewiseAffine φ)
    (hφm : StrictMono φ) (hφs : Surjective φ) (hφ₀ : φ (-1) < 0) (hφ₁ : 3 < φ (W + 1))
    (hζ : IsPiecewiseAffine ζ) (hζm : StrictMono ζ) (hζs : Surjective ζ) (hζ₀ : ζ (-1) < 0)
    (hζ₁ : 1 < ζ 2) (hk : k ∈ Icc (0 : ℝ) 4)
    (e : ∀ r, mateBand X Y k ![r 0, φ (r 1), ζ (r 2)] = Γ r)
    (hR : ∀ r : Fin 3 → ℝ, ![r 0, φ (r 1), ζ (r 2)] ∈ R' ↔ r ∈ R)
    (hπ : ∀ x, ![π x 0, φ (π x 1), ζ (π x 2)] = π' x)
    (hd : IsCellData ![1, 3, 1] (mateBand X Y k) R' π')
    (hη₀ : 0 < η) (hη : η ≤ 1 / 4) (hX : StepSequence.HasMargin FoldedLabel.glyph η X)
    (hY : StepSequence.HasMargin FoldedLabel.glyph η Y) (hc : IsLineCoord 1 c)
    (hc₀ : c (η / 3) ≤ 0) (hc₁ : 1 ≤ c (1 - η / 3))
    (hcm : ∀ x, marginClamp η (c x) = marginClamp η x)
    (S1 : IsPiecewiseAffine S) (S2 : StrictMono S) (S3 : ∀ y ≤ -1 / 4, S y = y)
    (S4 : ∀ y, 5 / 4 ≤ y → S y = y + 2) (S5 : S 0 < 0) (S6 : 3 < S 1)
    (T1 : IsPiecewiseAffine T) (T2 : StrictMono T) (out : ∀ y, y ≤ 0 ∨ 1 ≤ y → T y = S y)
    (bottom : ∀ x y, mateMark X Y ![x, S y, k] = Z₀.drawing FoldedLabel.glyph x y)
    (top : ∀ x y, mateMark X Y ![x, T y, k + 1] = Z₁.drawing FoldedLabel.glyph x y) :
    ∃ (τ : ℝ × ℝ → ℝ) (F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)), IsColumnTime 1 τ ∧
      (∀ y, τ (y, 0) = S y) ∧ (∀ y, τ (y, 1) = T y) ∧
      (∀ q, F q = gridPoint c τ (cellCoord η) q) ∧
      IsFrameNormal u (fun x => ((P.sphereChart Z₀ Z₁).toHomeomorph x).1)
        (sphereMark FoldedLabel.glyph Z₀ Z₁) F 0 ![1, 2 * ((1 : ℕ) : ℝ) + 1, 1]
        (mateBand X Y k) R' π' := by
  have hb := isLineCoord_cellCoord hη₀ hη
  obtain ⟨τ, hτ, τb, τt, y₀, hy₀, hτy⟩ := exists_twoTimes S1 S2 T1 T2 S3 S4 out S5 S6
  have e3 : (![1, 2 * ((1 : ℕ) : ℝ) + 1, 1] : Fin 3 → ℝ) = ![1, 3, 1] := by norm_num
  obtain ⟨F, hF, hFq⟩ := exists_gridFrame one_pos one_pos hc hτ hb
  rw [e3] at hF ⊢
  -- into the band
  obtain ⟨Ψ, hΨ, hΨq⟩ := exists_triangular (a := fun p => p.1) (b := fun p => φ p.1) (c := ζ)
    IsPiecewiseAffine.fst (fun _ _ => strictMono_id) (fun _ _ => surjective_id)
    (hφ.comp IsPiecewiseAffine.fst) (fun _ => hφm) (fun _ => hφs) hζ hζm hζs
  have hplane : ∀ (c r : Fin 3 → ℝ) (i : Fin 3), r i = c i → Ψ r i = Ψ c i := fun c r i hr => by
    fin_cases i <;> simp at hr <;> simp [hΨq, hr]
  have hΨ' : ∀ r, Ψ r = ![r 0, φ (r 1), ζ (r 2)] := fun r => by
    rw [hΨq]
  have hΨπ : (fun x => Ψ (π x)) = π' := funext fun x => (hΨ' _).trans (hπ x)
  have h' := h.transport hΨ (L := fun _ => -1) (U := ![2, W + 1, 2]) (lo' := 0)
    (hi' := ![1, 3, 1]) (G' := mateBand X Y k) (R' := R')
    (fun i => by fin_cases i <;> simp) (fun i => by simp)
    (fun i => by fin_cases i <;> simp) (fun r i hr => hplane _ r i hr)
    (fun r i hr => hplane _ r i hr)
    (fun i => by fin_cases i <;> simp [hΨq, hφ₀, hζ₀])
    (fun i => by fin_cases i <;> simp [hΨq, hφ₁, hζ₁])
    hΓ.cell hΓ.part hΓ.place (fun r => by rw [hΨ', e])
    fun r => by rw [hΨ']; exact hR r
  rw [hΨπ] at h'
  -- in the band along the grid
  obtain ⟨ε, hε, hε'⟩ : ∃ ε, 0 < ε ∧ ε ≤ min (η / 6) (min (y₀ / 2) (1 / 8)) :=
    ⟨_, lt_min (by linarith) (lt_min (by linarith) (by norm_num)), le_rfl⟩
  simp only [le_min_iff] at hε'
  obtain ⟨ε₁, ε₂, ε₃⟩ := hε'
  have hflat : IsFlat ε fun q => mateBand X Y k (F q) := by
    simp only [hFq]
    refine isFlat_gridPoint (A := 1) (C := 1) (n := 1) (by rw [e3]; exact mateBand_clamp hk)
      (by linarith) hc.mono ((hc.mono.monotone (by linarith)).trans hc₀)
      (hc₁.trans (hc.mono.monotone (by linarith))) hb.mono
      (cellCoord_nonpos hη (by linarith)) (one_le_cellCoord hη (by linarith)) hτ.mono
      (fun z => ((hτ.mono z).monotone (by linarith : 2 * ε ≤ y₀)).trans (hτy z).1)
      (fun z => le_trans (by norm_num; exact (hτy z).2)
        ((hτ.mono z).monotone (by linarith : 1 - y₀ ≤ 1 - 2 * ε)))
      fun y z z' hz => ?_
    rcases hz with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [τb y z (by linarith), τb y z' (by linarith)]
    · rw [τt y z (by linarith), τt y z' (by linarith)]
  have hbd : EqOn (fun q => mateBand X Y k (F q)) (sphereMark FoldedLabel.glyph Z₀ Z₁)
      cubeBoundary := by
    have hm : ∀ x y z : ℝ, mateBand X Y k ![c x, y, z] = mateBand X Y k ![x, y, z] :=
      fun x y z => mateBand_congr hX hY (hcm x) y z
    refine eqOn_sphereMark_of_faces FoldedLabel.glyph Z₀ Z₁ (fun q h => ?_) (fun q h => ?_)
      (fun q h => ?_) (fun q h => ?_) (fun q h => ?_) fun q h => ?_ <;>
      simp only [hFq, gridPoint, hm]
    · exact (mateBand_walls _).1 (by simp [h])
    · exact (mateBand_walls _).2.1 (by simp [h])
    · refine ((mateBand_walls _).2.2.1 ?_).trans (by simp)
      simpa [h] using (hτ.zero_lt (q 2)).le
    · refine ((mateBand_walls _).2.2.2 ?_).trans (by simp)
      have := hτ.lt_one (q 2)
      norm_num at this
      simpa [h] using this.le
    · have : max 0 (min 1 (cellCoord η (q 2))) = 0 :=
        max_eq_left ((min_le_right _ _).trans (by rw [h]; exact hb.zero_lt.le))
      simp only [mateBand, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, this,
        add_zero]
      rw [τb _ _ (by rw [h]; norm_num), bottom]
    · have : max 0 (min 1 (cellCoord η (q 2))) = 1 := by
        rw [min_eq_left (by rw [h]; exact hb.lt_one.le), max_eq_right zero_le_one]
      simp only [mateBand, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, this]
      rw [τt _ _ (by rw [h]; norm_num), top]
  refine ⟨τ, F, hτ, fun y => τb y 0 (by norm_num), fun y => τt y 1 (by norm_num), hFq, ?_⟩
  exact h'.reframe hF (mateBand_clamp hk) hd.part hd.place (eqOn_refl _ _) hε (by linarith)
    (isSphereDiagram_of_eqOn FoldedLabel.glyph FoldedLabel.isLineOrTurn_glyph hflat hbd) hbd

end DualPresentation

end DefectTQFT

end
