/-
The ball of the Gray product in normal form.
-/
import Canon.Lemmas.DefectTQFT.Gray.Lanes.BoxFrame
import Canon.Lemmas.DefectTQFT.Gray.Frame.BallNormal
import Canon.Lemmas.DefectTQFT.Gray.Frame.Stretch

/-!
# The ball of the Gray product in normal form

The picture of the ball of a Gray product only sees the nearest point of the core around its two
holes. So, along the frame of two charts followed from a small stretch of the margins, the ball
is in normal form, and outside the cube this frame still shows the cell of the sphere of the
products.

## Main results

* `DefectTQFT.boxMark_boxClamp`.
* `DefectTQFT.IsBoxChart.exists_isFrameNormal`.
-/

noncomputable section

open Set CategoryTheory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}

/-- The picture of the ball of a Gray product only sees the nearest point of its core. -/
theorem boxMark_boxClamp (X X' : StepSequence G f f') (Y Y' : StepSequence G g g')
    (r : Fin 3 → ℝ) :
    boxMark glyph X X' Y Y' (boxClamp ![1 / 4, 1 / 4, 1 / 4] ![7 / 4, 7 / 4, 3 / 4] r) =
      boxMark glyph X X' Y Y' r := by
  set r' := boxClamp ![1 / 4, 1 / 4, 1 / 4] ![7 / 4, 7 / 4, 3 / 4] r
  have e0 : r' 0 = max (1 / 4) (min (7 / 4) (r 0)) := rfl
  have e1 : r' 1 = max (1 / 4) (min (7 / 4) (r 1)) := rfl
  have e2 : r' 2 = max (1 / 4) (min (3 / 4) (r 2)) := rfl
  have hiff : 3 / 2 ≤ innerCoord (r' 0) ↔ 3 / 2 ≤ innerCoord (r 0) := by
    simp only [innerCoord, e0]
    rcases le_total (r 0) (1 / 4) with h | h
    · rw [min_eq_right (by linarith), max_eq_left h]
      constructor <;> intro <;> linarith
    · rcases le_total (r 0) (7 / 4) with h' | h'
      · rw [min_eq_right h', max_eq_right h]
      · rw [min_eq_left h', max_eq_right (by norm_num)]
        constructor <;> intro <;> linarith
  have key : ∀ lo hi a x : ℝ, lo ≤ hi → 2 * lo ≤ a → a + 1 ≤ 2 * hi →
      max 0 (min 1 (2 * max lo (min hi x) - a)) = max 0 (min 1 (2 * x - a)) := by
    intro lo hi a x h₀ h₁ h₂
    rcases le_total x lo with hx | hx
    · rw [max_eq_left ((min_le_right _ _).trans hx),
        max_eq_left ((min_le_right _ _).trans (by linarith)),
        max_eq_left ((min_le_right _ _).trans (by linarith))]
    · rcases le_total x hi with hx' | hx'
      · rw [min_eq_right hx', max_eq_right hx]
      · rw [min_eq_left hx', max_eq_right h₀, min_eq_left (by linarith),
          min_eq_left (by linarith)]
  rw [boxMark_eq_lanes, boxMark_eq_lanes]
  simp only [laneMark_succ, laneMark_zero, Nat.cast_zero, mul_zero, zero_add, one_ne_zero,
    if_true, if_false, hiff]
  split_ifs with h
  · simp only [sphereCell]
    congr 1
    funext i
    fin_cases i <;> simp only [cubeClamp, innerCoord, e0, e1, e2] at h ⊢
    · convert key (1 / 4) (7 / 4) (5 / 2) (r 0) (by norm_num) (by norm_num) (by norm_num)
        using 3 <;> simp <;> ring
    · convert key (1 / 4) (7 / 4) (5 / 2) (r 1) (by norm_num) (by norm_num) (by norm_num)
        using 3 <;> simp <;> ring
    · convert key (1 / 4) (3 / 4) (1 / 2) (r 2) (by norm_num) (by norm_num) (by norm_num)
        using 3 <;> simp
  · simp only [sphereCell]
    congr 1
    funext i
    fin_cases i <;> simp only [cubeClamp, innerCoord, e0, e1, e2] at h ⊢
    · exact key (1 / 4) (7 / 4) (1 / 2) (r 0) (by norm_num) (by norm_num) (by norm_num)
    · exact key (1 / 4) (7 / 4) (1 / 2) (r 1) (by norm_num) (by norm_num) (by norm_num)
    · exact key (1 / 4) (3 / 4) (1 / 2) (r 2) (by norm_num) (by norm_num) (by norm_num)

variable {B : Bands} {X X' : StepSequence G f f'} {Y Y' : StepSequence G g g'} {V V' : ℝ → ℝ}
  {S S' : ℝ × ℝ → ℝ}

/-- Along the frame of two charts after a small stretch, every ball of the Gray product is in
normal form, and the frame shows the cell of the sphere of the products outside the cube. -/
theorem IsBoxChart.exists_isFrameNormal
    (hglyph : glyph.IsLineOrTurn)
    (hB : IsBlockBands B) (h : IsBoxChart glyph B X Y V S)
    (h' : IsBoxChart glyph B X' Y' V' S') :
    ∃ Φ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsTriangular Φ ∧
      (∀ r, Φ r 2 = (r 2 + 1 / 2) / 2) ∧
      (∀ r, Φ r 1 = blend 2 (r 2) (V (r 1)) (V' (r 1))) ∧
      (∀ r, Φ r 0 = (blend 4 (r 2) (S (r 0, Φ r 1)) (S' (r 0, Φ r 1)) + 1 / 2) / 2) ∧
      ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 8 ∧ ∀ c, 0 < c → c ≤ c₀ →
        ∀ σ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsAxisBox σ → (∀ q i, σ q i = stretchCoord c (q i)) →
          (∀ p : Fin 3 → ℝ, (∃ i, p i ≤ 0 ∨ 1 ≤ p i) →
            boxMark glyph X X' Y Y' ((σ.trans Φ) p) = sphereCell glyph (X.box Y) (X'.box Y') p) ∧
          ∀ {N M M' : DefectObj D} {νS νT : (Fin 3 → ℝ) → Mark D.Label}
            {nS nT : (Fin 3 → ℝ) → List (Fin 3 → ℝ)} (W : DefectBordism (M.tensor M') N)
            (ψ : N.complex.PictureIso cubeBoundary (sphereMark glyph (X.box Y) (X'.box Y'))
              fun q => [cubeOutward q])
            (ψS : M.complex.PictureIso cubeBoundary νS nS) (ψT : M'.complex.PictureIso cubeBoundary νT nT),
            W.IsBallWithHoles (boxMark glyph X X' Y Y') ![2, 2, 1] ψ ψS
              (Pi.single 0 1 + Pi.single 1 1) ψT 0 →
            IsFrameNormal W.toHom (fun x => (ψ.toHomeomorph x).1)
              (sphereMark glyph (X.box Y) (X'.box Y')) (σ.trans Φ)
              ![1 / 4, 1 / 4, 1 / 4] ![7 / 4, 7 / 4, 3 / 4] (boxMark glyph X X' Y Y')
              (holesComplement [Pi.single 0 1 + Pi.single 1 1, 0])
              (tensorPlace (fun x => holePlace (Pi.single 0 1 + Pi.single 1 1)
                (ψS.toHomeomorph x).1) fun x => holePlace 0 (ψT.toHomeomorph x).1) := by
  obtain ⟨Φ, hΦ, e2, e1, e0, below, above, hex⟩ := h.exists_frame glyph hB h'
  obtain ⟨c₀, hc₀, hc₈, hm⟩ := exists_stretch_margin glyph (X.box Y) (X'.box Y')
  refine ⟨Φ, hΦ, e2, e1, e0, c₀, hc₀, hc₈, fun c hc hle σ hσA hσ => ?_⟩
  obtain ⟨hF, hd, hbd, hext⟩ := isCellFrame_stretch (lo := ![1 / 4, 1 / 4, 1 / 4])
    (hi := ![7 / 4, 7 / 4, 3 / 4]) glyph hglyph
    (fun i => by fin_cases i <;> norm_num) hΦ below above hex hc (by linarith) hσA hσ
    (hm c hc.le hle)
  refine ⟨hext, fun W ψ ψS ψT hW => hW.isFrameNormal
    (isRegularPicture_boxMark glyph hglyph X X' Y Y' _) hF
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun p hp i => ?_) (boxMark_boxClamp glyph X X' Y Y') (δ := c / 2) (by linarith) (by linarith)
    hd hbd⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> fin_cases i <;> norm_num

end DefectTQFT

end
