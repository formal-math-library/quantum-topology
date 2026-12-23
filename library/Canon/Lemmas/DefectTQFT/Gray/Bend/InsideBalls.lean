/-
A closed ball inside two strips in normal form.
-/
import Canon.Lemmas.DefectTQFT.Gray.Bend.ClosedBalls

/-!
# Closed balls inside strips

Two closed balls side by side are in normal form in their two columns along a grid frame, so they
may be put below a third column: a ball between two strips is in framed normal form in five
columns.

## Main results

* `DefectTQFT.eq_sphereCell_of_margin`: a ball in normal form along margin frames shows its sphere
  off the open cube.
* `DefectTQFT.Presentation.exists_isFrameNormal_hcompBalls`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f g h : SurfaceWord A.data a b}

/-- A ball in normal form along margin frames shows its sphere off the open cube. -/
theorem eq_sphereCell_of_margin (P : Presentation glyph) {X X' : StepSequence G f g} {η : ℝ}
    (hη₀ : 0 < η) (hη : η ≤ 1 / 4) (hX : X.HasMargin glyph η) (hX' : X'.HasMargin glyph η)
    {u : DefectObj.empty D ⟶ P.sphere X X'} {Γu : (Fin 3 → ℝ) → Mark D.Label}
    (cu : ∀ r, Γu (boxClamp 0 1 r) = Γu r)
    (hu : ∀ F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsCellFrame F 0 1 →
      (∀ q i, marginClamp η (F q i) = marginClamp η (q i)) →
        IsFrameNormal u (fun x => ((P.sphereChart X X').toHomeomorph x).1)
          (sphereMark glyph X X') F 0 1 Γu univ fun _ => 0)
    {r : Fin 3 → ℝ} (hr : r ∈ offCube) : Γu r = sphereCell glyph X X' r := by
  classical
  have ha := isLineCoord_cellCoord hη₀ hη
  have hτ₀ := isColumnTime_cellCoord hη₀ hη
  obtain ⟨F₁, hF₁, hF₁q⟩ := exists_gridFrame one_pos one_pos ha hτ₀ ha
  have e1 : (![1, 2 * ((0 : ℕ) : ℝ) + 1, 1] : Fin 3 → ℝ) = 1 := by
    funext i; fin_cases i <;> simp
  rw [e1] at hF₁
  have hF : ∀ q j, F₁ q j = cellCoord η (q j) := fun q j => by
    fin_cases j <;> simp [hF₁q, gridPoint]
  have hmar : ∀ q i, marginClamp η (F₁ q i) = marginClamp η (q i) := fun q i => by
    rw [hF, marginClamp_cellCoord hη₀.le hη]
  have h := hu F₁ hF₁ hmar
  rw [← e1] at h
  have key := fun p (hp : p ∈ offCube) => IsFrameNormal.eq_off_cube hτ₀ ha ha hF₁q h
    (by rw [e1]; exact ⟨cu, fun r hr => absurd (mem_univ r) hr, fun x => isEmpty_empty.elim x⟩)
    (p := p) hp
  obtain ⟨p, rfl⟩ := F₁.surjective r
  obtain ⟨i, hi⟩ := hr
  obtain ⟨c, hc, hclamp⟩ : ∃ c : ℝ, (c ≤ 0 ∧ F₁ p i ≤ 0 ∨ 1 ≤ c ∧ 1 ≤ F₁ p i) ∧
      max 0 (min 1 (cellCoord η c)) = max 0 (min 1 (F₁ p i)) := by
    rcases hi with hi | hi
    · refine ⟨0, .inl ⟨le_rfl, hi⟩, ?_⟩
      have := ha.zero_lt
      grind
    · refine ⟨1, .inr ⟨le_rfl, hi⟩, ?_⟩
      have := ha.lt_one
      grind
  set p' := Function.update p i c with hp'
  have e : Γu (F₁ p) = Γu (F₁ p') := by
    rw [← cu, ← cu (F₁ p')]
    refine congrArg Γu (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simp [boxClamp, hp', hF _ j]
      exact ((hclamp.trans (by rw [hF])).symm)
    · simp [boxClamp, hp', hF _ j, Function.update_of_ne hj]
  rw [e, key p' ⟨i, by simp [hp']; exact hc.imp And.left And.left⟩]
  show sphereMark glyph X X' (cubeClamp p') = sphereMark glyph X X' (cubeClamp (F₁ p))
  rcases hc with ⟨hc, hi⟩ | ⟨hc, hi⟩ <;> fin_cases i
  · rw [sphereMark_behind glyph X X' (by simpa [hp'] using hc),
      sphereMark_behind glyph X X' hi]
  · rw [sphereMark_low glyph X X' (by simpa [hp'] using hc), sphereMark_low glyph X X' hi, hF,
      hX.last_cellCoord hη₀.le hη]
    simp [hp']
  · rw [sphereMark_below glyph X X' (by simpa [hp'] using hc), sphereMark_below glyph X X' hi,
      hF, hF, hX.drawing_cellCoord hη₀.le hη, hX.drawing_cellCoord_right hη₀.le hη]
    simp [hp']
  · rw [sphereMark_front glyph X X' (by simpa [hp'] using hc), sphereMark_front glyph X X' hi]
  · rw [sphereMark_high glyph X X' (by simpa [hp'] using hc), sphereMark_high glyph X X' hi, hF,
      hX.first_cellCoord hη₀.le hη]
    simp [hp']
  · rw [sphereMark_above glyph X X' (by simpa [hp'] using hc), sphereMark_above glyph X X' hi,
      hF, hF, hX'.drawing_cellCoord hη₀.le hη, hX'.drawing_cellCoord_right hη₀.le hη]
    simp [hp']

namespace Presentation

variable (P : Presentation glyph) (hglyph : glyph.IsLineOrTurn)
  {X X' : StepSequence G f g} {Y Y' : StepSequence G g h} {η : ℝ}
  (hη₀ : 0 < η) (hη : η ≤ 1 / 4) (hX : X.HasMargin glyph η) (hX' : X'.HasMargin glyph η)
  (hY : Y.HasMargin glyph η) (hY' : Y'.HasMargin glyph η)

include hglyph hη₀ hη hX hX' hY hY'

/-- Closed balls side by side are in normal form in their two columns along a grid frame. -/
theorem exists_isFrameNormal_hcompBalls {u : DefectObj.empty D ⟶ P.sphere X X'}
    {v : DefectObj.empty D ⟶ P.sphere Y Y'} {Γu Γv : (Fin 3 → ℝ) → Mark D.Label}
    (cu : ∀ r, Γu (boxClamp 0 1 r) = Γu r) (cv : ∀ r, Γv (boxClamp 0 1 r) = Γv r)
    (hu : ∀ F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsCellFrame F 0 1 →
      (∀ q i, marginClamp η (F q i) = marginClamp η (q i)) →
        IsFrameNormal u (fun x => ((P.sphereChart X X').toHomeomorph x).1)
          (sphereMark glyph X X') F 0 1 Γu univ fun _ => 0)
    (hv : ∀ F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsCellFrame F 0 1 →
      (∀ q i, marginClamp η (F q i) = marginClamp η (q i)) →
        IsFrameNormal v (fun x => ((P.sphereChart Y Y').toHomeomorph x).1)
          (sphereMark glyph Y Y') F 0 1 Γv univ fun _ => 0) :
    ∃ (τ : ℝ × ℝ → ℝ) (F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)), IsColumnTime 1 τ ∧
      (∀ q, F q = gridPoint (cellCoord η) τ (cellCoord η) q) ∧
      IsFrameNormal ((λ_ (𝟙_ (DefectObj D))).inv ≫ (u ⊗ₘ v) ≫ (P.hcomp X X' Y Y').toHom)
        (fun x => ((P.sphereChart (X.comp Y) (X'.comp Y')).toHomeomorph x).1)
        (sphereMark glyph (X.comp Y) (X'.comp Y')) F 0 ![1, 3, 1] (besideMark 1 0 Γv Γu) univ
        fun _ => 0 := by
  obtain ⟨τ, hτ, bottom, top, hτz, -, y₀, hy₀, hτy⟩ :=
    StepSequence.exists_hcompTime glyph X X' Y Y'
  have ha := isLineCoord_cellCoord hη₀ hη
  obtain ⟨F, hF, hFq⟩ := exists_gridFrame one_pos one_pos ha hτ ha
  have e3 : (![1, 2 * ((1 : ℕ) : ℝ) + 1, 1] : Fin 3 → ℝ) = ![1, 3, 1] := by norm_num
  rw [e3] at hF
  obtain ⟨-, -, -, -, hbd₀⟩ := exists_flat_hcompCells glyph hη₀ hη hX hX' hY hY' hτ bottom top hτz
    hy₀ hτy hFq
  set Γ := besideMark 1 0 Γv Γu with hΓ
  have hcl : ∀ r, Γ (boxClamp 0 ![1, 3, 1] r) = Γ r := fun r => by
    have data : ∀ Γ : (Fin 3 → ℝ) → Mark D.Label, (∀ r, Γ (boxClamp 0 1 r) = Γ r) →
        IsCellData (1 : Fin 3 → ℝ) Γ univ
          (fun _ : (DefectObj.empty D).complex.Space => (0 : Fin 3 → ℝ)) := fun Γ c =>
      ⟨c, fun r hr => absurd (mem_univ r) hr, fun x => isEmpty_empty.elim x⟩
    exact ((data Γu cu).beside (data Γv cv) (i := 1) (n := 0) (m := 0) (hi := ![1, 3, 1])
      (by simp) (by simp) (by norm_num) (fun j hj => by fin_cases j <;> simp at hj ⊢)
      fun j hj => by fin_cases j <;> simp at hj ⊢).cell r
  have hbd : EqOn (fun q => Γ (F q)) (sphereMark glyph (X.comp Y) (X'.comp Y')) cubeBoundary := by
    intro q hq
    refine Eq.trans ?_ (hbd₀ hq)
    obtain ⟨-, i, hi⟩ := hq
    have out : F q i ≤ 0 ∨ (![1, 3, 1] : Fin 3 → ℝ) i ≤ F q i := hi.imp
      (fun h => (hF.apply_zero q i h).trans_le (hF.zero_lt i).le)
      fun h => (hF.lt_one i).le.trans_eq (hF.apply_one q i h).symm
    simp only [hΓ, besideMark, Nat.cast_zero, mul_zero, zero_add]
    split_ifs with h
    · refine eq_sphereCell_of_margin P hη₀ hη hX hX' cu hu ⟨i, ?_⟩
      fin_cases i <;> simp at out ⊢
      · exact out
      · exact out.elim (fun o => absurd (h.trans o) (by norm_num)) fun o => .inr (by linarith)
      · exact out
    · refine eq_sphereCell_of_margin P hη₀ hη hY hY' cv hv ⟨i, ?_⟩
      fin_cases i <;> simp at out ⊢
      · exact out
      · exact out.imp_right fun o => absurd o (by linarith)
      · exact out
  set δ := min (η / 6) (min (y₀ / 2) (1 / 8)) with hδ
  have hδ₀ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have d₁ : δ ≤ η / 6 := min_le_left _ _
  have d₂ : δ ≤ y₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have d₃ : δ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hflat : IsFlat δ fun q => Γ (F q) := by
    simp only [hFq]
    refine isFlat_gridPoint (A := 1) (C := 1) (n := 1) (by rw [e3]; exact hcl) (by linarith)
      ha.mono (cellCoord_nonpos hη (by linarith)) (one_le_cellCoord hη (by linarith))
      ha.mono (cellCoord_nonpos hη (by linarith)) (one_le_cellCoord hη (by linarith))
      hτ.mono (fun z => ((hτ.mono z).monotone (by linarith : 2 * δ ≤ y₀)).trans (hτy z).1)
      (fun z => le_trans (by norm_num; exact (hτy z).2)
        ((hτ.mono z).monotone (by linarith : 1 - y₀ ≤ 1 - 2 * δ)))
      fun y z z' hz => hτz y z z' ?_
    rcases hz with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr ⟨by linarith, by linarith⟩
  exact ⟨τ, F, hτ, hFq, (P.isFramedNormal_hcompBalls hglyph hη₀ hη hX hX' hY hY' cu cv hu hv
    ).reframe hF hcl (fun r hr => absurd (mem_univ r) hr) (fun x => isEmpty_empty.elim x)
    (eqOn_refl _ _) hδ₀ (by linarith) (isSphereDiagram_of_eqOn glyph hglyph hflat hbd) hbd⟩

end Presentation

end DefectTQFT

end
