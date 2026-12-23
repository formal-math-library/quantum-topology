/-
Two product strips in the exchanged order.
-/
import Canon.Lemmas.DefectTQFT.Gray.Crossing.Laws
import Canon.Lemmas.DefectTQFT.Gray.Crossing.StripCoords
import Canon.Lemmas.DefectTQFT.Gray.Frame.Halves
import Canon.Lemmas.DefectTQFT.Gray.Lanes.Split

/-!
# Strips side by side in the exchanged order

The horizontal composite of a strip on the left and then one on the right is in normal form in
two lanes of cells, the back one higher along the middle axis, and near both ends the frame has
done in each lane the share of the steps that the back-first order has done.

## Main results

* `DefectTQFT.exists_swapGlue`.
* `DefectTQFT.Presentation.exists_isFrameNormal_stripsSwapped`.
-/

noncomputable section

open Set Function CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3}

/-- A normal form along a frame only depends on the marks on its part. -/
theorem IsFrameNormal.congr_part {M N : DefectObj D} {w : M ⟶ N}
    {ψ : N.complex.Space → Fin 3 → ℝ} {ν G G' : (Fin 3 → ℝ) → Mark D.Label}
    {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {lo hi : Fin 3 → ℝ} {R : Set (Fin 3 → ℝ)}
    {π : M.complex.Space → Fin 3 → ℝ} (h : IsFrameNormal w ψ ν F lo hi G R π) (e : EqOn G' G R) :
    IsFrameNormal w ψ ν F lo hi G' R π := by
  obtain ⟨hF, ⟨δ, hn⟩, hb⟩ := h
  refine ⟨hF, ⟨δ, hn.congr_picture fun q hq => e hq.2⟩, fun q hq => ?_⟩
  obtain ⟨hq', hd⟩ := mem_cubeBoundary_iff.1 (mem_cubeFrontier.1
    (mem_cubeBoundary_iff_mem_cubeFrontier.1 hq))
  exact (e (hn.mem_of_depth q hq' (hd.trans_le (by linarith [hn.margin_pos]))).2).trans (hb hq)

variable {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}

/-- The frames of a strip on the left above and one on the right below glue to one in which the
lane of the back sphere is higher by the constant `d`. -/
theorem exists_swapGlue {B : Bands} {X X' : StepSequence G f f'} {Y Y' : StepSequence G g g'}
    {V₁ V₁' V₂ V₂' : ℝ → ℝ} {S₁ S₁' S₂ S₂' : ℝ × ℝ → ℝ}
    (h₁ : IsBoxChart glyph B (.nil (f := f)) Y V₁ S₁)
    (h₁' : IsBoxChart glyph B (.nil (f := f)) Y' V₁' S₁')
    (h₂ : IsBoxChart glyph B X (.nil (f := g')) V₂ S₂)
    (h₂' : IsBoxChart glyph B X' (.nil (f := g')) V₂' S₂') {t : ℝ} (ht0 : 0 < t) (ht8 : t ≤ 1 / 8)
    {σ L F₁ F₂ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hσ : ∀ q i, σ q i = stretchCoord t (q i))
    (hL : ∀ r, L r = ![laneStretch t (r 0), laneStretch t (r 1), stretchCoord t (r 2)])
    (hK₁t : IsTriangular (F₁.trans L)) (hK₂t : IsTriangular (F₂.trans L))
    (a2 : ∀ r, F₁ r 2 = σ r 2)
    (a1 : ∀ r, F₁ r 1 = innerCoord (blend 2 (σ r 2) (V₁ (σ r 1)) (V₁' (σ r 1))))
    (a0 : ∀ r, F₁ r 0 = blend 4 (σ r 2)
      (S₁ (σ r 0, blend 2 (σ r 2) (V₁ (σ r 1)) (V₁' (σ r 1))))
      (S₁' (σ r 0, blend 2 (σ r 2) (V₁ (σ r 1)) (V₁' (σ r 1)))))
    (b2 : ∀ r, F₂ r 2 = σ r 2)
    (b1 : ∀ r, F₂ r 1 = innerCoord (blend 2 (σ r 2) (V₂ (σ r 1)) (V₂' (σ r 1))))
    (b0 : ∀ r, F₂ r 0 = blend 4 (σ r 2)
      (S₂ (σ r 0, blend 2 (σ r 2) (V₂ (σ r 1)) (V₂' (σ r 1))))
      (S₂' (σ r 0, blend 2 (σ r 2) (V₂ (σ r 1)) (V₂' (σ r 1))))) :
    ∃ (d m : ℝ) (T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)), IsTriangular T ∧ m ≤ 0 ∧ 3 ≤ d + m ∧
      (∀ r, 3 / 2 ≤ r 1 → T r = (F₁.trans L) (r - Pi.single 1 2) + Pi.single 1 d ∧
        m ≤ (F₁.trans L) (r - Pi.single 1 2) 1) ∧
      (∀ r, r 1 ≤ 3 / 2 → T r = (F₂.trans L) r ∧ (F₂.trans L) r 1 ≤ d + m) ∧
      (∀ r i, r i < (0 : Fin 3 → ℝ) i →
        T r i = T (fun _ => r i) i ∧ T r i < (0 : Fin 3 → ℝ) i) ∧
      ∀ r i, ![1, 3, 1] i < r i →
        T r i = T (fun _ => r i) i ∧ ![3, d + 3, 1] i < T r i := by
  set K₁ := F₁.trans L with hK₁
  set K₂ := F₂.trans L with hK₂
  set y₁ := stretchCoord t (-1 / 2) with hy₁
  set y₂ := stretchCoord t (3 / 2) with hy₂
  have hy₁0 : y₁ ≤ 0 := stretchCoord_nonpos ht0.le (by norm_num)
  have hy₂1 : 1 ≤ y₂ := le_stretchCoord (by linarith) (by linarith)
  have out := fun x : ℝ => laneStretch_of_outside (x := x) ht0.le ht8
  set m₁ := laneStretch t (innerCoord y₁) with hm₁
  set m₂ := laneStretch t (innerCoord (y₂ + 1)) with hm₂
  have hm₁0 : m₁ ≤ 0 := by
    have hi : innerCoord y₁ ≤ 0 := by simp only [innerCoord]; linarith
    linarith [(out _).1 hi]
  have hm₂3 : 3 ≤ m₂ := by
    have hi : 3 ≤ innerCoord (y₂ + 1) := by simp only [innerCoord]; linarith
    linarith [(out _).2.1 hi]
  set d := m₂ - m₁ with hd
  have v₁ : ∀ p : Fin 3 → ℝ, σ p 1 ≤ 0 → K₁ p 1 = laneStretch t (innerCoord (σ p 1)) ∧
      K₁ p 0 = laneStretch t (B.split f.letters.length g'.letters.length (σ p 0)) := fun p hp => by
    simp only [hK₁, Homeomorph.trans_apply, hL, a1, a0, h₁.middle_of_le _ hp,
      h₁'.middle_of_le _ hp, blend_self, h₁.height_last _ hp, h₁'.height_last _ hp]
    exact ⟨rfl, rfl⟩
  have v₂ : ∀ p : Fin 3 → ℝ, 1 ≤ σ p 1 → K₂ p 1 = laneStretch t (innerCoord (σ p 1 + 1)) ∧
      K₂ p 0 = laneStretch t (B.split f.letters.length g'.letters.length (σ p 0)) := fun p hp => by
    simp only [hK₂, Homeomorph.trans_apply, hL, b1, b0, h₂.middle_of_ge _ hp,
      h₂'.middle_of_ge _ hp, blend_self, h₂.height_first _ (by linarith : 2 ≤ σ p 1 + 1),
      h₂'.height_first _ (by linarith : 2 ≤ σ p 1 + 1)]
    exact ⟨rfl, rfl⟩
  have z₁ : ∀ p, K₁ p 2 = stretchCoord t (σ p 2) := fun p => by simp [hK₁, hL, a2]
  have z₂ : ∀ p, K₂ p 2 = stretchCoord t (σ p 2) := fun p => by simp [hK₂, hL, b2]
  obtain ⟨τ₀, τ₁, τ₂, hτ₀⟩ := exists_axisMap
    (g := fun i x => x - (Pi.single 1 2 : Fin 3 → ℝ) i)
    (fun i => IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const _))
    (fun i x y h => sub_lt_sub_right h _)
    fun i y => ⟨y + (Pi.single 1 2 : Fin 3 → ℝ) i, add_sub_cancel_right y _⟩
  have hτ₀' : ∀ r, τ₀ r = r - Pi.single 1 2 := fun r => funext (hτ₀ r)
  have hτt : IsTriangular τ₀ := .of_axisBox ⟨τ₁, τ₂, fun i x => x - (Pi.single 1 2 : Fin 3 → ℝ) i,
    fun i x y h => sub_lt_sub_right h _, hτ₀⟩
  obtain ⟨U, U₁, U₂, hU⟩ := exists_axisMap
    (g := fun i x => x + (Pi.single 1 d : Fin 3 → ℝ) i)
    (fun i => IsPiecewiseAffine.id.add (IsPiecewiseAffine.const _))
    (fun i x y h => add_lt_add_left h _)
    fun i y => ⟨y - (Pi.single 1 d : Fin 3 → ℝ) i, sub_add_cancel y _⟩
  have hU' : ∀ r, U r = r + Pi.single 1 d := fun r => funext (hU r)
  have hUt : IsTriangular U := .of_axisBox ⟨U₁, U₂, fun i x => x + (Pi.single 1 d : Fin 3 → ℝ) i,
    fun i x y h => add_lt_add_left h _, hU⟩
  have s₁ : ∀ r : Fin 3 → ℝ, r 1 = 3 / 2 → σ (τ₀ r) 1 = y₁ := fun r hr => by
    rw [hσ, hy₁, hτ₀', Pi.sub_apply, hr, Pi.single_eq_same]; norm_num
  have s₂ : ∀ r : Fin 3 → ℝ, r 1 = 3 / 2 → σ r 1 = y₂ := fun r hr => by rw [hσ, hy₂, hr]
  have meet : ∀ r : Fin 3 → ℝ, r 1 = 3 / 2 → K₂ r = ((τ₀.trans K₁).trans U) r := fun r hr => by
    obtain ⟨p₁, p₁'⟩ := v₁ (τ₀ r) ((s₁ r hr).trans_le hy₁0)
    obtain ⟨p₂, p₂'⟩ := v₂ r (hy₂1.trans_eq (s₂ r hr).symm)
    funext i
    simp only [Homeomorph.trans_apply, hU', Pi.add_apply]
    fin_cases i
    · show K₂ r 0 = K₁ (τ₀ r) 0 + (Pi.single 1 d : Fin 3 → ℝ) 0
      rw [p₁', p₂', hσ, hσ, hτ₀', Pi.sub_apply, Pi.single_eq_of_ne (by decide),
        Pi.single_eq_of_ne (by decide), sub_zero, add_zero]
    · show K₂ r 1 = K₁ (τ₀ r) 1 + (Pi.single 1 d : Fin 3 → ℝ) 1
      rw [p₁, p₂, s₁ r hr, s₂ r hr, ← hm₁, ← hm₂, Pi.single_eq_same, hd]
      ring
    · show K₂ r 2 = K₁ (τ₀ r) 2 + (Pi.single 1 d : Fin 3 → ℝ) 2
      rw [z₁, z₂, hσ, hσ, hτ₀', Pi.sub_apply, Pi.single_eq_of_ne (by decide),
        Pi.single_eq_of_ne (by decide), sub_zero, add_zero]
  obtain ⟨T, hT, Tlo, Thi⟩ := hK₂t.exists_glue ((hτt.trans hK₁t).trans hUt) 1 (3 / 2) meet
  have Tup : ∀ r : Fin 3 → ℝ, 3 / 2 ≤ r 1 →
      T r = K₁ (r - Pi.single 1 2) + Pi.single 1 d ∧ m₁ ≤ K₁ (r - Pi.single 1 2) 1 := fun r hr => by
    refine ⟨by rw [Thi r hr, Homeomorph.trans_apply, Homeomorph.trans_apply, hτ₀', hU'], ?_⟩
    obtain ⟨p, -⟩ := v₁ (τ₀ (update r 1 (3 / 2))) ((s₁ _ (update_self ..)).trans_le hy₁0)
    rw [hm₁, ← s₁ _ (update_self 1 (3 / 2 : ℝ) r), ← p, ← hτ₀']
    refine (hK₁t.le_iff 1 _ _ fun j hj => ?_).2 ?_
    · simp [hτ₀, hj.ne']
    · simp [hτ₀, hr]
  have Tdown : ∀ r : Fin 3 → ℝ, r 1 ≤ 3 / 2 → T r = K₂ r ∧ K₂ r 1 ≤ d + m₁ := fun r hr => by
    refine ⟨Tlo r hr, ?_⟩
    obtain ⟨p, -⟩ := v₂ (update r 1 (3 / 2)) (hy₂1.trans_eq (s₂ _ (update_self ..)).symm)
    rw [hd, sub_add_cancel, hm₂, ← s₂ _ (update_self 1 (3 / 2 : ℝ) r), ← p]
    refine (hK₂t.le_iff 1 _ _ fun j hj => ?_).2 ?_
    · simp [hj.ne']
    · simp [hr]
  refine ⟨d, m₁, T, hT, hm₁0, by rw [hd, sub_add_cancel]; exact hm₂3, Tup, Tdown,
    fun r i hr => ?_, fun r i hr => ?_⟩
  · fin_cases i
    · have hr : r 0 < 0 := hr
      have key : ∀ r' : Fin 3 → ℝ, r' 0 = r 0 →
          T r' 0 = laneStretch t (stretchCoord t (r 0) - 1 / 2) := fun r' e' => by
        have hx : stretchCoord t (r 0) ≤ 0 := stretchCoord_nonpos ht0.le hr.le
        rcases le_total (3 / 2) (r' 1) with h | h
        · rw [(Tup r' h).1, Pi.add_apply, Pi.single_eq_of_ne (by decide), add_zero, hK₁,
            Homeomorph.trans_apply, hL, Matrix.cons_val_zero, a0, hσ (r' - _) 0, Pi.sub_apply,
            Pi.single_eq_of_ne (by decide), sub_zero, e', h₁.height_of_le _ _ hx,
            h₁'.height_of_le _ _ hx, blend_self]
        · rw [(Tdown r' h).1, hK₂, Homeomorph.trans_apply, hL, Matrix.cons_val_zero, b0, hσ r' 0,
            e', h₂.height_of_le _ _ hx, h₂'.height_of_le _ _ hx, blend_self]
      refine ⟨(key r rfl).trans (key (fun _ => r 0) rfl).symm, ?_⟩
      show T r 0 < 0
      rw [key r rfl]
      have h3 : stretchCoord t (r 0) - 1 / 2 ≤ 0 := by
        linarith [(stretchCoord_of_outside ht0.le ht8).1 hr]
      linarith [(out _).1 h3, (stretchCoord_of_outside ht0.le ht8).1 hr]
    · have hr : r 1 < 0 := hr
      have hy := (stretchCoord_of_outside ht0.le ht8).1 hr
      have key : ∀ r' : Fin 3 → ℝ, r' 1 = r 1 →
          T r' 1 = laneStretch t (innerCoord (stretchCoord t (r 1))) := fun r' e' => by
        rw [(Tdown r' (by linarith)).1, hK₂, Homeomorph.trans_apply, hL, Matrix.cons_val_one,
          Matrix.cons_val_zero, b1, hσ r' 1, e', h₂.middle_of_le _ hy.le,
          h₂'.middle_of_le _ hy.le, blend_self]
      refine ⟨(key r rfl).trans (key (fun _ => r 1) rfl).symm, ?_⟩
      show T r 1 < 0
      rw [key r rfl]
      have hv : innerCoord (stretchCoord t (r 1)) ≤ 0 := by simp only [innerCoord]; linarith
      have := (out _).1 hv
      simp only [innerCoord] at this ⊢
      linarith
    · have key : ∀ r' : Fin 3 → ℝ, r' 2 = r 2 → T r' 2 = stretchCoord t (stretchCoord t (r 2)) :=
        fun r' e' => by
          rcases le_total (3 / 2) (r' 1) with h | h
          · rw [(Tup r' h).1, Pi.add_apply, Pi.single_eq_of_ne (by decide), add_zero, z₁, hσ,
              Pi.sub_apply, Pi.single_eq_of_ne (by decide), sub_zero, e']
          · rw [(Tdown r' h).1, z₂, hσ, e']
      refine ⟨(key r rfl).trans (key (fun _ => r 2) rfl).symm, ?_⟩
      show T r 2 < 0
      rw [key r rfl]
      exact (stretchCoord_of_outside ht0.le ht8).1 ((stretchCoord_of_outside ht0.le ht8).1 hr)
  · fin_cases i
    · have hr : 1 < r 0 := hr
      have hx := (stretchCoord_of_outside ht0.le ht8).2 hr
      have key : ∀ r' : Fin 3 → ℝ, r' 0 = r 0 →
          T r' 0 = laneStretch t (stretchCoord t (r 0) + 5 / 2) := fun r' e' => by
        rcases le_total (3 / 2) (r' 1) with h | h
        · rw [(Tup r' h).1, Pi.add_apply, Pi.single_eq_of_ne (by decide), add_zero, hK₁,
            Homeomorph.trans_apply, hL, Matrix.cons_val_zero, a0, hσ (r' - _) 0, Pi.sub_apply,
            Pi.single_eq_of_ne (by decide), sub_zero, e', h₁.height_of_ge _ _ hx.le,
            h₁'.height_of_ge _ _ hx.le, blend_self]
        · rw [(Tdown r' h).1, hK₂, Homeomorph.trans_apply, hL, Matrix.cons_val_zero, b0, hσ r' 0,
            e', h₂.height_of_ge _ _ hx.le, h₂'.height_of_ge _ _ hx.le, blend_self]
      refine ⟨(key r rfl).trans (key (fun _ => r 0) rfl).symm, ?_⟩
      show 3 < T r 0
      rw [key r rfl]
      linarith [(out (stretchCoord t (r 0) + 5 / 2)).2.1 (by linarith)]
    · have hr : 3 < r 1 := hr
      have hy := (stretchCoord_of_outside ht0.le ht8).2 (by linarith : 1 < r 1 - 2)
      have key : ∀ r' : Fin 3 → ℝ, r' 1 = r 1 →
          T r' 1 = laneStretch t (innerCoord (stretchCoord t (r 1 - 2) + 1)) + d := fun r' e' => by
        have hy' : σ (r' - Pi.single 1 2) 1 = stretchCoord t (r 1 - 2) := by
          rw [hσ, Pi.sub_apply, Pi.single_eq_same, e']
        rw [(Tup r' (by linarith)).1, Pi.add_apply, Pi.single_eq_same, hK₁,
          Homeomorph.trans_apply, hL, Matrix.cons_val_one, Matrix.cons_val_zero, a1, hy',
          h₁.middle_of_ge _ hy.le, h₁'.middle_of_ge _ hy.le, blend_self]
      refine ⟨(key r rfl).trans (key (fun _ => r 1) rfl).symm, ?_⟩
      show d + 3 < T r 1
      rw [key r rfl]
      have hv : 3 ≤ innerCoord (stretchCoord t (r 1 - 2) + 1) := by
        simp only [innerCoord]; linarith
      have := (out _).2.1 hv
      simp only [innerCoord] at this ⊢
      linarith
    · have hr : 1 < r 2 := hr
      have key : ∀ r' : Fin 3 → ℝ, r' 2 = r 2 → T r' 2 = stretchCoord t (stretchCoord t (r 2)) :=
        fun r' e' => by
          rcases le_total (3 / 2) (r' 1) with h | h
          · rw [(Tup r' h).1, Pi.add_apply, Pi.single_eq_of_ne (by decide), add_zero, z₁, hσ,
              Pi.sub_apply, Pi.single_eq_of_ne (by decide), sub_zero, e']
          · rw [(Tdown r' h).1, z₂, hσ, e']
      refine ⟨(key r rfl).trans (key (fun _ => r 2) rfl).symm, ?_⟩
      show 1 < T r 2
      rw [key r rfl]
      exact (stretchCoord_of_outside ht0.le ht8).2 ((stretchCoord_of_outside ht0.le ht8).2 hr)

/-- Moved up by `d`, the lanes of a strip on the left are those of the two spheres in the
exchanged order. -/
theorem laneCells_swap_up (X X' : StepSequence G f f') (Y Y' : StepSequence G g g')
    {d m : ℝ} (hm : 3 ≤ d + m) {p : Fin 3 → ℝ} (hp : m ≤ p 1) :
    laneCells (fun r => heightSwitch (1 / 2) (diagramCell glyph Y) (diagramCell glyph Y')
          (r - Pi.single 1 d))
        (heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph X')) (p + Pi.single 1 d) =
      laneCells (heightSwitch (1 / 2) (diagramCell glyph Y) (diagramCell glyph Y'))
        (diagramCell glyph (.nil : StepSequence G f f)) p ∧
      (p + Pi.single 1 d ∈ lanePart {r | r - Pi.single 1 d ∈ offCube} offCube ↔
        p ∈ lanePart offCube univ) := by
  have h0 : (p + Pi.single 1 d : Fin 3 → ℝ) 0 = p 0 := by simp
  have h1 : 1 ≤ (p + Pi.single 1 d - laneCorner : Fin 3 → ℝ) 1 := by
    simp [laneCorner]; linarith
  have front : p + Pi.single 1 d - laneCorner ∈ offCube := ⟨1, .inr h1⟩
  constructor
  · simp only [laneCells, h0, add_sub_cancel_right]
    split_ifs with hu
    · rw [(heightSwitch_diagramCell_words X X').2 h1]
      simp only [diagramCell, Pi.sub_apply, h0]
      rfl
    · rfl
  · simp only [lanePart, mem_ofPred_eq, mem_univ, and_true, h0, front, add_sub_cancel_right]

/-- The lanes of a strip on the right are, below, those of the two spheres in the exchanged
order. -/
theorem laneCells_swap_down (X X' : StepSequence G f f') (Y Y' : StepSequence G g g')
    {d m : ℝ} (hm : m ≤ 0) {p : Fin 3 → ℝ} (hp : p 1 ≤ d + m) :
    laneCells (fun r => heightSwitch (1 / 2) (diagramCell glyph Y) (diagramCell glyph Y')
          (r - Pi.single 1 d))
        (heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph X')) p =
      laneCells (diagramCell glyph (.nil : StepSequence G g' g'))
        (heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph X')) p ∧
      (p ∈ lanePart {r | r - Pi.single 1 d ∈ offCube} offCube ↔ p ∈ lanePart univ offCube) := by
  have h1 : (p - Pi.single 1 d : Fin 3 → ℝ) 1 ≤ 0 := by simp; linarith
  have back : p - Pi.single 1 d ∈ offCube := ⟨1, .inl h1⟩
  constructor
  · simp only [laneCells]
    split_ifs with hu
    · rfl
    · rw [(heightSwitch_diagramCell_words Y Y').1 h1]
      simp only [diagramCell, Pi.sub_apply, Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 1 by decide),
        sub_zero]
      rfl
  · simp only [lanePart, mem_ofPred_eq, mem_univ, and_true, back]

variable (P : Presentation glyph) (hglyph : glyph.IsLineOrTurn)

include hglyph in
/-- A strip on the left and then one on the right, side by side, are in normal form in two lanes
of cells in the exchanged order, with the shares of the back-first order near both ends. -/
theorem Presentation.exists_isFrameNormal_stripsSwapped (X X' : StepSequence G f f')
    (Y Y' : StepSequence G g g') :
    ∃ (k₀ k₁ N ε : ℝ) (F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)), 0 < ε ∧ 0 ≤ k₀ ∧ k₀ + 1 ≤ N ∧
      0 ≤ k₁ + 2 ∧ k₁ + 3 ≤ N ∧
      IsFrameNormal
        ((((λ_ _).inv ≫ ((P.idBall (.nil (f := f))).toHom ▷ P.sphere Y Y') ≫
            (P.box (.nil (f := f)) (.nil (f := f)) Y Y').toHom) ⊗ₘ
          ((ρ_ _).inv ≫ (P.sphere X X' ◁ (P.idBall (.nil (f := g'))).toHom) ≫
            (P.box X X' (.nil (f := g')) (.nil (f := g'))).toHom)) ≫
          (P.hcomp (StepSequence.box (.nil (f := f)) Y) (StepSequence.box (.nil (f := f)) Y')
            (X.box (.nil (f := g'))) (X'.box (.nil (f := g')))).toHom)
        (fun x => ((P.sphereChart ((StepSequence.box (.nil (f := f)) Y).comp
            (X.box (.nil (f := g')))) ((StepSequence.box (.nil (f := f)) Y').comp
            (X'.box (.nil (f := g'))))).toHomeomorph x).1)
        (sphereMark glyph ((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g'))))
          ((StepSequence.box (.nil (f := f)) Y').comp (X'.box (.nil (f := g')))))
        F 0 ![3, N, 1]
        (laneCells (fun r => sphereCell glyph Y Y' (r - Pi.single 1 k₀))
          fun r => sphereCell glyph X X' (r - Pi.single 1 k₁))
        (lanePart {r | r - Pi.single 1 k₀ ∈ offCube} {r | r - Pi.single 1 k₁ ∈ offCube})
        (tensorPlace (fun x => ((P.sphereChart Y Y').toHomeomorph x).1 + Pi.single 1 k₀)
          fun x => ((P.sphereChart X X').toHomeomorph x).1 + laneCorner + Pi.single 1 k₁) ∧
      (∀ q : Fin 3 → ℝ, q 2 ≤ ε →
        stepShare X.gens.length ((1 - (F q 1 - 2 - k₁)) * X.gens.length) =
            crossingShare X Y true 1 ((1 - q 1) * (Y.gens.length + X.gens.length)) ∧
          stepShare Y.gens.length ((1 - (F q 1 - k₀)) * Y.gens.length) =
            crossingShare X Y true 0 ((1 - q 1) * (Y.gens.length + X.gens.length))) ∧
      ∀ q : Fin 3 → ℝ, 1 - ε ≤ q 2 →
        stepShare X'.gens.length ((1 - (F q 1 - 2 - k₁)) * X'.gens.length) =
            crossingShare X' Y' true 1 ((1 - q 1) * (Y'.gens.length + X'.gens.length)) ∧
          stepShare Y'.gens.length ((1 - (F q 1 - k₀)) * Y'.gens.length) =
            crossingShare X' Y' true 0 ((1 - q 1) * (Y'.gens.length + X'.gens.length)) := by
  set Zg : StepSequence G g' g' := .nil
  set Zf : StepSequence G f f := .nil
  obtain ⟨B, hB⟩ := exists_isBlockBands
  -- middles that keep the shares
  set M : ℕ := X.gens.length + X'.gens.length + (Y.gens.length + Y'.gens.length)
  set κ : ℝ := 1 / (4 * ((M : ℝ) + 1)) with hκdef
  have hκ : 0 < κ := by positivity
  have hκ4 : κ ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [(M.cast_nonneg : (0 : ℝ) ≤ M)])
  have hκn : ∀ n : ℕ, n ≤ M → κ * (n : ℝ) ≤ 1 / 4 := fun n hn => by
    have h' : (n : ℝ) ≤ M := Nat.cast_le.2 hn
    rw [hκdef, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨V₁, hV₁, hV₁m, hV₁0, hV₁1, hV₁e⟩ := exists_middle hκ hκ4 (e := 0) ⟨le_rfl, zero_le_one⟩
  obtain ⟨V₂, hV₂, hV₂m, hV₂0, hV₂1, hV₂e⟩ := exists_middle hκ hκ4 (e := 1) ⟨zero_le_one, le_rfl⟩
  have mid₁ : Monotone fun y => innerCoord (V₁ y) := fun y y' e => by
    have := hV₁m.monotone e
    simp only [innerCoord]; linarith
  have mid₂ : Monotone fun y => innerCoord (V₂ y - 1) := fun y y' e => by
    have := hV₂m.monotone e
    simp only [innerCoord]; linarith
  have hV₁e' : ∀ y ∈ Icc κ (1 - κ), innerCoord (V₁ y) = y := fun y hy => by
    simpa using hV₁e y hy
  obtain ⟨S₁, h₁⟩ := exists_isBoxChart_nilLeft glyph hB f Y hV₁ hV₁m hV₁0 hV₁1
    (stepShare_eq_of_eqOn_middle (hκn _ (by simp only [M]; omega)) (by linarith) mid₁ hV₁e')
  obtain ⟨S₁', h₁'⟩ := exists_isBoxChart_nilLeft glyph hB f Y' hV₁ hV₁m hV₁0 hV₁1
    (stepShare_eq_of_eqOn_middle (hκn _ (by simp only [M]; omega)) (by linarith) mid₁ hV₁e')
  obtain ⟨S₂, h₂⟩ := exists_isBoxChart_nilRight glyph hB X g' hV₂ hV₂m hV₂0 hV₂1
    (stepShare_eq_of_eqOn_middle (hκn _ (by simp only [M]; omega)) (by linarith) mid₂ hV₂e)
  obtain ⟨S₂', h₂'⟩ := exists_isBoxChart_nilRight glyph hB X' g' hV₂ hV₂m hV₂0 hV₂1
    (stepShare_eq_of_eqOn_middle (hκn _ (by simp only [M]; omega)) (by linarith) mid₂ hV₂e)
  obtain ⟨c₁, hc₁, hc₁', HL⟩ := h₁.exists_leftStrip glyph hglyph P f hB h₁'
  obtain ⟨c₂, hc₂, -, HR⟩ := h₂.exists_rightStrip glyph hglyph P g' hB h₂'
  set t := min (min c₁ c₂) (κ / 2) with ht
  have ht0 : 0 < t := by simp [ht, hc₁, hc₂, hκ]
  obtain ⟨⟨t₁, t₂⟩, tκ⟩ : (t ≤ c₁ ∧ t ≤ c₂) ∧ t ≤ κ / 2 := by simp [ht]
  have ht8 : t ≤ 1 / 8 := t₁.trans hc₁'
  obtain ⟨σ, hσA, hσ⟩ := exists_stretch (c := t) (by linarith)
  obtain ⟨L, hLA, hL⟩ := exists_laneMap ht0.le ht8
  obtain ⟨F₁, a2, a1, a0, ext₁, hn₁⟩ := HL t ht0 t₁ σ hσA hσ L hLA hL
  obtain ⟨F₂, b2, b1, b0, ext₂, hn₂⟩ := HR t ht0 t₂ σ hσA hσ L hLA hL
  set K₁ := F₁.trans L with hK₁
  set K₂ := F₂.trans L with hK₂
  -- the two columns
  obtain ⟨η, hη, hη4, hm⟩ := exists_hasMargin (glyph := glyph) [Zf.box Y, Zf.box Y']
  obtain ⟨η', hη', -, hm'⟩ := exists_hasMargin (glyph := glyph) [X.box Zg, X'.box Zg]
  obtain ⟨τ, hτ, bottom, top, hτz, hτs, y₀, hy₀, hτy⟩ :=
    StepSequence.exists_hcompTime glyph (Zf.box Y) (Zf.box Y') (X.box Zg) (X'.box Zg)
  obtain ⟨Fh, -, hFh⟩ := exists_gridFrame one_pos one_pos
    (isLineCoord_cellCoord (lt_min hη hη') ((min_le_left _ _).trans hη4)) hτ
    (isLineCoord_cellCoord (lt_min hη hη') ((min_le_left _ _).trans hη4))
  have hH := isFrameNormal_hcomp_of_time glyph hglyph P (lt_min hη hη')
    ((min_le_left _ _).trans hη4) (hm _ (min_le_left _ η') (Zf.box Y) (by simp))
    (hm _ (min_le_left _ η') (Zf.box Y') (by simp))
    (hm' _ (min_le_right η _) (X.box Zg) (by simp))
    (hm' _ (min_le_right η _) (X'.box Zg) (by simp)) hτ bottom top hτz hy₀ hτy hFh
  have hsum : besideMark 1 0 (sphereCell glyph (X.box Zg) (X'.box Zg))
      (sphereCell glyph (Zf.box Y) (Zf.box Y')) = fun r => if 3 / 2 ≤ r 1 then
        sphereCell glyph (Zf.box Y) (Zf.box Y') (r - Pi.single 1 2)
        else sphereCell glyph (X.box Zg) (X'.box Zg) r := by
    funext r; simp [besideMark]
  have hpart : besidePart 1 0 offCube offCube = {r : Fin 3 → ℝ |
      (3 / 2 ≤ r 1 ∧ r - Pi.single 1 2 ∈ offCube) ∨ (r 1 < 3 / 2 ∧ r ∈ offCube)} := by
    simp [besidePart]
  rw [hsum, hpart] at hH
  have tame := fun {e e' : D.Label 3} {p q : SurfaceWord A.data e e'}
    (U U' : StepSequence G p q) => isTame_sphereMark glyph hglyph U U'
  have steady := fun {e e' : D.Label 3} {p q : SurfaceWord A.data e e'}
    (U U' : StepSequence G p q) => (isRegularPicture_sphereMark glyph hglyph U U').steady
  have off : ∀ p ∉ offCube, p ∈ Icc (0 : Fin 3 → ℝ) 1 := fun p hp =>
    ⟨fun i => (notMem_offCube.1 hp i).1.le, fun i => (notMem_offCube.1 hp i).2.le⟩
  have hQ₁ : ∀ r ∉ lanePart offCube (univ : Set (Fin 3 → ℝ)), r ∈ Icc (0 : Fin 3 → ℝ) ![3, 3, 1] :=
    fun r hr => mem_Icc_of_notMem_lanePart off (fun p hp => absurd (mem_univ p) hp) hr
  have hQ₂ : ∀ r ∉ lanePart (univ : Set (Fin 3 → ℝ)) offCube, r ∈ Icc (0 : Fin 3 → ℝ) ![3, 3, 1] :=
    fun r hr => mem_Icc_of_notMem_lanePart (fun p hp => absurd (mem_univ p) hp) off hr
  have hfill := hH.fill_halves (tame _ _) (steady _ _) (tame _ _) (steady _ _) (k := 1)
    (o := Pi.single 1 2) (by simp) (fun i => by fin_cases i <;> simp)
    (fun i => by fin_cases i <;> norm_num [Pi.single_apply]) hn₁ ext₁ hQ₁ hn₂ ext₂ hQ₂
  obtain ⟨d, m, T, hT, hm0, hdm, Tup, Tdown, below, above⟩ := exists_swapGlue h₁ h₁' h₂ h₂' ht0 ht8
    hσ hL hn₁.frame.toIsTriangular hn₂.frame.toIsTriangular a2 a1 a0 b2 b1 b0
  have hmap := hfill.map (hH.frame.trans_planes hT below above
      fun i => by (fin_cases i <;> norm_num); linarith)
    (G' := laneCells
      (fun r => heightSwitch (1 / 2) (diagramCell glyph Y) (diagramCell glyph Y')
        (r - Pi.single 1 d))
      (heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph X')))
    (R' := lanePart {r | r - Pi.single 1 d ∈ offCube} offCube) ?marks ?part
  case marks =>
    intro r
    by_cases hr : 3 / 2 ≤ r 1
    · obtain ⟨er, hm⟩ := Tup r hr
      rw [if_pos hr, er]
      exact (laneCells_swap_up X X' Y Y' hdm hm).1
    · obtain ⟨er, hm⟩ := Tdown r (not_le.1 hr).le
      rw [if_neg hr, er]
      exact (laneCells_swap_down X X' Y Y' hm0 hm).1
  case part =>
    intro r
    by_cases hr : 3 / 2 ≤ r 1
    · obtain ⟨er, hm⟩ := Tup r hr
      rw [er, (laneCells_swap_up (glyph := glyph) X X' Y Y' hdm hm).2]
      simp [hr, not_lt.2 hr, hK₁]
    · obtain ⟨er, hm⟩ := Tdown r (not_le.1 hr).le
      rw [er, (laneCells_swap_down (glyph := glyph) X X' Y Y' hm0 hm).2]
      simp [hr, not_le.1 hr, hK₂]
  have cube : ∀ {e e' : D.Label 3} {p q : SurfaceWord A.data e e'}
      (U U' : StepSequence G p q) x,
      ((P.sphereChart U U').toHomeomorph x).1 ∈ Icc (0 : Fin 3 → ℝ) 1 := fun U U' x =>
    ⟨fun i => (((P.sphereChart U U').toHomeomorph x).2.1 i).1,
      fun i => (((P.sphereChart U U').toHomeomorph x).2.1 i).2⟩
  have hπ : (fun z => T (tensorPlace
      (fun x => K₁.symm (((P.sphereChart Y Y').toHomeomorph x).1) + Pi.single 1 2)
      (fun x => K₂.symm (((P.sphereChart X X').toHomeomorph x).1 + laneCorner)) z)) =
      tensorPlace (fun x => ((P.sphereChart Y Y').toHomeomorph x).1 + Pi.single 1 d)
        fun x => ((P.sphereChart X X').toHomeomorph x).1 + laneCorner +
          Pi.single 1 (0 : ℝ) := by
    funext z
    rcases exists_tensor_point _ _ z with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [tensorPlace_left x z hx, tensorPlace_left x z hx]
      set p := ((P.sphereChart Y Y').toHomeomorph x).1
      have hin : K₁ (K₁.symm p) ∈ Icc (0 : Fin 3 → ℝ) ![3, 3, 1] := by
        rw [K₁.apply_symm_apply]
        refine ⟨(cube Y Y' x).1, fun i => ?_⟩
        have := (cube Y Y' x).2 i
        fin_cases i <;> simp at this ⊢ <;> linarith
      rw [(Tup _ (by
        have := (hn₁.frame.mem_Ioo hin 1).1
        simp; linarith)).1, add_sub_cancel_right, K₁.apply_symm_apply]
    · rw [tensorPlace_right x z hx, tensorPlace_right x z hx, Pi.single_zero, add_zero]
      set p := ((P.sphereChart X X').toHomeomorph x).1 + laneCorner with hp
      have hin : K₂ (K₂.symm p) ∈ Icc (0 : Fin 3 → ℝ) ![3, 3, 1] := by
        rw [K₂.apply_symm_apply]
        refine ⟨fun i => ?_, fun i => ?_⟩ <;>
          have h₀ := (cube X X' x).1 i <;> have h₁ := (cube X X' x).2 i <;>
          rw [hp, Pi.add_apply] <;>
          fin_cases i <;> simp [laneCorner] at h₀ h₁ ⊢ <;> linarith
      rw [(Tdown _ (by linarith [(hn₂.frame.mem_Ioo hin 1).2])).1, K₂.apply_symm_apply]
  replace hmap := (congrArg (IsFrameNormal _ _ _ _ _ _ _ _) hπ).mp hmap
  have e0 : (fun r : Fin 3 → ℝ => sphereCell glyph X X' (r - Pi.single 1 (0 : ℝ))) =
      sphereCell glyph X X' := by simp
  have p0 : {r : Fin 3 → ℝ | r - Pi.single 1 (0 : ℝ) ∈ offCube} = offCube := by simp
  have hfinal := hmap.congr_part
      (G' := laneCells (fun r => sphereCell glyph Y Y' (r - Pi.single 1 d))
        fun r => sphereCell glyph X X' (r - Pi.single 1 (0 : ℝ))) fun r hr => by
    rw [e0]
    rcases hr with ⟨h, hr⟩ | ⟨h, hr⟩
    · simp only [laneCells, if_pos h]
      exact (heightSwitch_diagramCell_outside glyph X X' hr).symm
    · simp only [laneCells, if_neg (not_le.2 h)]
      exact (heightSwitch_diagramCell_outside glyph Y Y' hr).symm
  -- the shares near the ends
  obtain ⟨I, hI, hIm, hIs, hIy, -⟩ := exists_unstretch (t := t) (by linarith)
  obtain ⟨v₁, -, -, -, -, hv₁, hv₁'⟩ := exists_laneTime ht0 ht8 (κ := κ) (by linarith)
    hV₁ hV₁m hV₁0 hV₁1 (.inl rfl) hV₁e hI hIm hIy
  obtain ⟨v₂, -, -, -, -, hv₂, hv₂'⟩ := exists_laneTime ht0 ht8 (κ := κ) (by linarith)
    hV₂ hV₂m hV₂0 hV₂1 (.inr rfl) hV₂e hI hIm hIy
  set w₁ : ℝ → ℝ := fun y => laneStretch t (innerCoord (V₁ (stretchCoord t y))) with hw₁
  set w₂ : ℝ → ℝ := fun y => laneStretch t (innerCoord (V₂ (stretchCoord t y))) - 2 with hw₂
  have stid : ∀ y ∈ Icc κ (1 - κ), stretchCoord t y = y := fun y hy =>
    stretchCoord_of_mem ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have w₁e : ∀ y ∈ Icc κ (1 - κ), w₁ y = y := fun y hy => by
    have := congrArg (stretchCoord t) ((hv₁ y).symm.trans (hv₁' y hy))
    simp only [hw₁]
    rw [stid y hy]
    rwa [hIs, mul_zero, sub_zero, stid y hy] at this
  have w₂e : ∀ y ∈ Icc κ (1 - κ), w₂ y = y := fun y hy => by
    have := congrArg (stretchCoord t) ((hv₂ y).symm.trans (hv₂' y hy))
    simp only [hw₂]
    rw [stid y hy]
    rwa [hIs, mul_one, stid y hy] at this
  have minner : ∀ {W : ℝ → ℝ}, StrictMono W →
      Monotone fun y => laneStretch t (innerCoord (W (stretchCoord t y))) := fun {W} hW y y' e =>
    (strictMono_laneStretch t).monotone (by
      have := hW.monotone ((strictMono_stretchCoord t).monotone e)
      simp only [innerCoord]; linarith)
  have share : ∀ {w : ℝ → ℝ} {n : ℕ}, Monotone w → (∀ y ∈ Icc κ (1 - κ), w y = y) → n ≤ M →
      ∀ y, stepShare n ((1 - w y) * n) = stepShare n ((1 - y) * n) := fun hw he hn =>
    stepShare_eq_of_eqOn_middle (hκn _ hn) (by linarith) hw he
  have late : ∀ (n : ℕ) s, 1 ≤ s → stepShare n ((1 - s) * n) = 0 := fun n s hs =>
    stepShare_of_le n (by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have early : ∀ (n : ℕ) s, s ≤ 0 → stepShare n ((1 - s) * n) = n := fun n s hs =>
    stepShare_of_ge (by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have time : ∀ {n n' : ℕ}, n ≤ M → n' ≤ M → ∀ q, stepShare n ((1 - (T (Fh q) 1 - 2 - 0)) * n) =
        stepShare n ((1 - τ (q 1, q 2)) * n) ∧
      stepShare n' ((1 - (T (Fh q) 1 - d)) * n') =
        stepShare n' ((1 - (τ (q 1, q 2) - 2)) * n') := fun {n n'} hn hn' q => by
    set u := τ (q 1, q 2) with hu
    have hFu : Fh q 1 = u := by simp [hFh, gridPoint, hu]
    rcases le_total (3 / 2) u with h | h
    · obtain ⟨eT, hm⟩ := Tup (Fh q) (h.trans_eq hFu.symm)
      have eK : K₁ (Fh q - Pi.single 1 2) 1 = w₁ (u - 2) := by
        simp [hK₁, hL, a1, hσ, hFu, hw₁, blend_self]
      rw [eK] at hm
      rw [eT, Pi.add_apply, Pi.single_eq_same, eK]
      constructor
      · rw [late n u (by linarith), late n _ (by linarith)]
      · rw [add_sub_cancel_right]
        exact share (minner hV₁m) w₁e hn' _
    · obtain ⟨eT, hm⟩ := Tdown (Fh q) (hFu.trans_le h)
      have eK : K₂ (Fh q) 1 = w₂ u + 2 := by
        simp [hK₂, hL, b1, hσ, hFu, hw₂, blend_self]
      rw [eK] at hm
      rw [eT, eK]
      constructor
      · rw [add_sub_cancel_right, sub_zero]
        exact share (fun y y' e => sub_le_sub_right (minner hV₂m e) 2) w₂e hn _
      · rw [early n' _ (by linarith), early n' _ (by linarith)]
  have lenX := fun U : StepSequence G f f' => StepSequence.length_gens_box_nil U g'
  have lenY := fun U : StepSequence G g g' => StepSequence.length_gens_nil_box f U
  refine ⟨d, 0, d + 3, 1 / 4, Fh.trans T, by norm_num, by linarith, by linarith, by norm_num,
    by linarith, ?_, fun q hq => ?_, fun q hq => ?_⟩
  · rw [p0]
    exact hfinal
  · obtain ⟨e₁, e₀⟩ := time (n := X.gens.length) (n' := Y.gens.length) (by simp only [M]; omega)
      (by simp only [M]; omega) q
    obtain ⟨s₁, s₀, -, -⟩ := hτs (q 1)
    rw [lenX, lenY] at s₁ s₀
    rw [hτz (q 1) 0 (q 2) (.inl ⟨by norm_num, hq⟩)] at s₁ s₀
    simp only [crossingShare, if_true, sub_zero, one_ne_zero, if_false, Homeomorph.trans_apply] at *
    exact ⟨e₁.trans s₀, e₀.trans s₁⟩
  · obtain ⟨e₁, e₀⟩ := time (n := X'.gens.length) (n' := Y'.gens.length) (by simp only [M]; omega)
      (by simp only [M]; omega) q
    obtain ⟨-, -, s₁, s₀⟩ := hτs (q 1)
    rw [lenX, lenY] at s₁ s₀
    rw [hτz (q 1) 1 (q 2) (.inr ⟨by norm_num, by linarith⟩)] at s₁ s₀
    simp only [crossingShare, if_true, sub_zero, one_ne_zero, if_false, Homeomorph.trans_apply] at *
    exact ⟨e₁.trans s₀, e₀.trans s₁⟩

end DefectTQFT

end
