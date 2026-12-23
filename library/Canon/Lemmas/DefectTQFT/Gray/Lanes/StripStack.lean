/-
Product strips side by side.
-/
import Canon.Lemmas.DefectTQFT.Gray.Lanes.Split
import Canon.Lemmas.DefectTQFT.Gray.Lanes.ThreeGlue
import Canon.Lemmas.DefectTQFT.Gray.Frame.Glue

/-!
# Product strips side by side along the middle coordinate

The frames of two product strips of the same side, the lower starting with the words the upper
ends with, are squeezed along the middle coordinate to meet at a given level and glue to one map
to two lanes of two columns.

## Main results

* `DefectTQFT.exists_stripsStack`.
-/

noncomputable section

open Function Set

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' f'' : SurfaceWord A.data a b} {g g' g'' : SurfaceWord A.data b c}
  {B : Bands} {X X' : StepSequence G f f'} {Y Y' : StepSequence G g g'}
  {U U' : StepSequence G f' f''} {W W' : StepSequence G g' g''}

/-- The frames of two strips glue, meeting at the level `s` of the middle coordinate, and keep
the upper column from `s + 1/2` on and the lower one up to `s - 1/2`. -/
theorem exists_stripsStack {V₁ V₁' V₂ V₂' : ℝ → ℝ} {S₁ S₁' S₂ S₂' : ℝ × ℝ → ℝ}
    (h₁ : IsBoxChart glyph B X Y V₁ S₁) (h₁' : IsBoxChart glyph B X' Y' V₁' S₁')
    (h₂ : IsBoxChart glyph B U W V₂ S₂) (h₂' : IsBoxChart glyph B U' W' V₂' S₂') {t s : ℝ}
    (ht0 : 0 < t) (ht8 : t ≤ 1 / 8) (hs : 3 / 2 ≤ s) (hs' : s ≤ 7 / 2)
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
    ∃ T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsTriangular T ∧
      (∀ r, T r 2 = stretchCoord t (σ r 2)) ∧ (∀ r, s ≤ T r 1 ↔ 3 / 2 ≤ r 1) ∧
      (∀ r : Fin 3 → ℝ, 3 / 2 ≤ r 1 → T r 0 = (F₁.trans L) (r - Pi.single 1 2) 0 ∧
        max (s + 1 / 2) (T r 1) = max (s + 1 / 2) ((F₁.trans L) (r - Pi.single 1 2) 1 + 2) ∧
        (s + 1 / 2 ≤ (F₁.trans L) (r - Pi.single 1 2) 1 + 2 →
          T r 1 = (F₁.trans L) (r - Pi.single 1 2) 1 + 2)) ∧
      (∀ r : Fin 3 → ℝ, r 1 ≤ 3 / 2 → T r 0 = (F₂.trans L) r 0 ∧
        min (s - 1 / 2) (T r 1) = min (s - 1 / 2) ((F₂.trans L) r 1) ∧
        ((F₂.trans L) r 1 ≤ s - 1 / 2 → T r 1 = (F₂.trans L) r 1)) ∧
      (∀ r i, r i < (0 : Fin 3 → ℝ) i →
        T r i = T (fun _ => r i) i ∧ T r i < (0 : Fin 3 → ℝ) i) ∧
      ∀ (r : Fin 3 → ℝ) (i : Fin 3), ![1, 3, 1] i < r i →
        T r i = T (fun _ => r i) i ∧ ![3, 5, 1] i < T r i := by
  have out := fun x : ℝ => laneStretch_of_outside (x := x) ht0.le ht8
  set K₁ := F₁.trans L with hK₁
  set K₂ := F₂.trans L with hK₂
  set y₁ := stretchCoord t (-1 / 2) with hy₁
  set y₂ := stretchCoord t (3 / 2) with hy₂
  have hy₁0 : y₁ ≤ 0 := stretchCoord_nonpos ht0.le (by norm_num)
  have hy₂1 : 1 ≤ y₂ := le_stretchCoord (by linarith) (by linarith)
  set m₁ := laneStretch t (innerCoord y₁) with hm₁
  set m₂ := laneStretch t (innerCoord (y₂ + 1)) with hm₂
  have hm₁' : m₁ + 2 ≤ 3 / 2 := by
    have hi : innerCoord y₁ ≤ -1 / 2 := by simp only [innerCoord]; linarith
    linarith [(out _).1 (by linarith : innerCoord y₁ ≤ 0)]
  have hm₂' : 7 / 2 ≤ m₂ := by
    have hi : 7 / 2 ≤ innerCoord (y₂ + 1) := by simp only [innerCoord]; linarith
    exact hi.trans ((out _).2.1 (by linarith))
  set d := s - 3 / 2 with hd
  obtain ⟨e, pe, me, se, fix, top⟩ := exists_lineSqueeze (m := m₁ + 2 - d) (by linarith)
  obtain ⟨e', pe', me', se', fix', top'⟩ :=
    exists_lineSqueeze (m := 3 + d - m₂) (by linarith)
  have lift : ∀ g₁ : ℝ → ℝ, IsPiecewiseAffine g₁ → StrictMono g₁ → Surjective g₁ →
      ∃ E : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsTriangular E ∧
        ∀ r, E r 0 = r 0 ∧ E r 1 = g₁ (r 1) ∧ E r 2 = r 2 := fun g₁ hg hm hs => by
    have hm' : ∀ i, StrictMono (![_root_.id, g₁, _root_.id] i) := fun i => by
      fin_cases i
      exacts [strictMono_id, hm, strictMono_id]
    obtain ⟨E, E₁, E₂, hE⟩ := exists_axisMap (g := ![_root_.id, g₁, _root_.id])
      (fun i => by
        fin_cases i
        exacts [IsPiecewiseAffine.id, hg, IsPiecewiseAffine.id]) hm'
      fun i => by
        fin_cases i
        exacts [surjective_id, hs, surjective_id]
    exact ⟨E, .of_axisBox ⟨E₁, E₂, _, hm', hE⟩, fun r => by simp [hE]⟩
  have add : ∀ c : ℝ, IsPiecewiseAffine fun v : ℝ => v + c := fun c =>
    IsPiecewiseAffine.id.add (IsPiecewiseAffine.const c)
  have rev : ∀ c : ℝ, IsPiecewiseAffine fun v : ℝ => c - v := fun c =>
    (IsPiecewiseAffine.const c).sub IsPiecewiseAffine.id
  obtain ⟨E₁, hE₁, e₁⟩ := lift (fun v => e (v + (2 - d)) + d)
    ((pe.comp (add _)).add (IsPiecewiseAffine.const d))
    (fun v w h => by simp only; linarith [me (by linarith : v + (2 - d) < w + (2 - d))])
    fun y => by
      obtain ⟨v, hv⟩ := se (y - d)
      exact ⟨v - (2 - d), by simp only [sub_add_cancel, hv]⟩
  obtain ⟨E₂, hE₂, e₂⟩ := lift (fun v => 3 + d - e' (3 + d - v))
    ((IsPiecewiseAffine.const _).sub (pe'.comp (rev _)))
    (fun v w h => by simp only; linarith [me' (by linarith : 3 + d - w < 3 + d - v)])
    fun y => by
      obtain ⟨v, hv⟩ := se' (3 + d - y)
      exact ⟨3 + d - v, by simp only [sub_sub_cancel, hv]⟩
  obtain ⟨τ₀, τ₁, τ₂, hτ₀⟩ := exists_axisMap
    (g := fun i x => x - (Pi.single 1 2 : Fin 3 → ℝ) i)
    (fun i => IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const _))
    (fun i x y h => sub_lt_sub_right h _)
    fun i y => ⟨y + (Pi.single 1 2 : Fin 3 → ℝ) i, add_sub_cancel_right y _⟩
  have hτ' : ∀ r, τ₀ r = r - Pi.single 1 2 := fun r => funext (hτ₀ r)
  have hτt : IsTriangular τ₀ := .of_axisBox ⟨τ₁, τ₂, fun i x => x - (Pi.single 1 2 : Fin 3 → ℝ) i,
    fun i x y h => sub_lt_sub_right h _, hτ₀⟩
  have s0 : ∀ r : Fin 3 → ℝ, σ (r - Pi.single 1 2) 0 = stretchCoord t (r 0) := fun r => by
    simp [hσ]
  have s1 : ∀ r : Fin 3 → ℝ, σ (r - Pi.single 1 2) 1 = stretchCoord t (r 1 - 2) := fun r => by
    simp [hσ]
  have z₁ : ∀ r, K₁ (r - Pi.single 1 2) 2 = stretchCoord t (σ r 2) := fun r => by
    simp [hK₁, hL, a2, hσ]
  have z₂ : ∀ r, K₂ r 2 = stretchCoord t (σ r 2) := fun r => by simp [hK₂, hL, b2]
  have v₁ : ∀ p : Fin 3 → ℝ, σ p 1 ≤ 0 → K₁ p 1 = laneStretch t (innerCoord (σ p 1)) ∧
      K₁ p 0 = laneStretch t (B.split f'.letters.length g'.letters.length (σ p 0)) := fun p hp => by
    simp only [hK₁, Homeomorph.trans_apply, hL, a1, a0, h₁.middle_of_le _ hp,
      h₁'.middle_of_le _ hp, blend_self, h₁.height_last _ hp, h₁'.height_last _ hp]
    exact ⟨rfl, rfl⟩
  have v₂ : ∀ p : Fin 3 → ℝ, 1 ≤ σ p 1 → K₂ p 1 = laneStretch t (innerCoord (σ p 1 + 1)) ∧
      K₂ p 0 = laneStretch t (B.split f'.letters.length g'.letters.length (σ p 0)) := fun p hp => by
    simp only [hK₂, Homeomorph.trans_apply, hL, b1, b0, h₂.middle_of_ge _ hp,
      h₂'.middle_of_ge _ hp, blend_self, h₂.height_first _ (by linarith : 2 ≤ σ p 1 + 1),
      h₂'.height_first _ (by linarith : 2 ≤ σ p 1 + 1)]
    exact ⟨rfl, rfl⟩
  have meet : ∀ r : Fin 3 → ℝ, r 1 = 3 / 2 →
      (K₂.trans E₂) r = ((τ₀.trans K₁).trans E₁) r := fun r hr => by
    have u₁ : σ (r - Pi.single 1 2) 1 = y₁ := by rw [s1, hr, hy₁]; norm_num
    have u₂ : σ r 1 = y₂ := by rw [hσ, hr, hy₂]
    obtain ⟨p₁, p₁'⟩ := v₁ _ (u₁.trans_le hy₁0)
    obtain ⟨p₂, p₂'⟩ := v₂ r (hy₂1.trans_eq u₂.symm)
    funext i
    simp only [Homeomorph.trans_apply, hτ']
    fin_cases i
    · show E₂ (K₂ r) 0 = E₁ (K₁ _) 0
      rw [(e₂ _).1, (e₁ _).1, p₁', p₂', s0, hσ]
    · show E₂ (K₂ r) 1 = E₁ (K₁ _) 1
      rw [(e₂ _).2.1, (e₁ _).2.1, p₂, p₁, u₁, u₂, ← hm₁, ← hm₂, top',
        show m₁ + (2 - d) = m₁ + 2 - d by ring, top]
      ring
    · show E₂ (K₂ r) 2 = E₁ (K₁ _) 2
      rw [(e₂ _).2.2, (e₁ _).2.2, z₁, z₂]
  obtain ⟨T, hT, Tlo, Thi⟩ :=
    (hK₂t.trans hE₂).exists_glue ((hτt.trans hK₁t).trans hE₁) 1 (3 / 2) meet
  have lo : ∀ r : Fin 3 → ℝ, r 1 ≤ 3 / 2 → T r 0 = K₂ r 0 ∧
      T r 1 = 3 + d - e' (3 + d - K₂ r 1) ∧ T r 2 = stretchCoord t (σ r 2) := fun r hr => by
    rw [Tlo r hr, Homeomorph.trans_apply, (e₂ _).1, (e₂ _).2.1, (e₂ _).2.2, z₂]
    exact ⟨rfl, rfl, rfl⟩
  have hi : ∀ r : Fin 3 → ℝ, 3 / 2 ≤ r 1 → T r 0 = K₁ (r - Pi.single 1 2) 0 ∧
      T r 1 = e (K₁ (r - Pi.single 1 2) 1 + (2 - d)) + d ∧ T r 2 = stretchCoord t (σ r 2) :=
    fun r hr => by
      rw [Thi r hr, Homeomorph.trans_apply, Homeomorph.trans_apply, hτ', (e₁ _).1, (e₁ _).2.1,
        (e₁ _).2.2, z₁]
      exact ⟨rfl, rfl, rfl⟩
  have T2 : ∀ r, T r 2 = stretchCoord t (σ r 2) := fun r =>
    (le_total (r 1) (3 / 2)).elim (fun k => (lo r k).2.2) fun k => (hi r k).2.2
  have side : ∀ r, s ≤ T r 1 ↔ 3 / 2 ≤ r 1 := fun r => by
    set q := update r 1 (3 / 2) with hq
    have hq1 : q 1 = 3 / 2 := update_self ..
    have hTq : T q 1 = s := by
      rw [(lo q hq1.le).2.1, (v₂ q (by rw [hσ, hq1]; exact hy₂1)).1, hσ, hq1, ← hy₂, ← hm₂, top',
        hd]
      ring
    have := hT.le_iff 1 q r fun j hj => by simp [hq, hj.ne']
    rwa [hTq, hq1] at this
  refine ⟨T, hT, T2, side,
    fun r hr => ⟨(hi r hr).1, ?_, fun k => by rw [(hi r hr).2.1, fix _ (by linarith)]; ring⟩,
    fun r hr => ⟨(lo r hr).1, ?_, fun k => by
      rw [(lo r hr).2.1, fix' _ (by linarith), sub_sub_cancel]⟩,
    fun r i hr => ?_, fun r i hr => ?_⟩
  · rw [(hi r hr).2.1]
    rcases le_total 2 (K₁ (r - Pi.single 1 2) 1 + (2 - d)) with k | k
    · rw [fix _ k]; congr 1; ring
    · have := (me.monotone k).trans_eq (fix 2 le_rfl)
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  · rw [(lo r hr).2.1]
    rcases le_total 2 (3 + d - K₂ r 1) with k | k
    · rw [fix' _ k, sub_sub_cancel]
    · have := (me'.monotone k).trans_eq (fix' 2 le_rfl)
      rw [min_eq_left (by linarith), min_eq_left (by linarith)]
  · fin_cases i
    · have hr : r 0 < 0 := hr
      have hk := (stretchCoord_of_outside ht0.le ht8).1 hr
      have key : ∀ r' : Fin 3 → ℝ, r' 0 = r 0 →
          T r' 0 = laneStretch t (stretchCoord t (r 0) - 1 / 2) := fun r' e' => by
        rcases le_total (3 / 2) (r' 1) with k | k
        · rw [(hi r' k).1, hK₁, Homeomorph.trans_apply, hL, Matrix.cons_val_zero, a0, s0, e',
            h₁.height_of_le _ _ hk.le, h₁'.height_of_le _ _ hk.le, blend_self]
        · rw [(lo r' k).1, hK₂, Homeomorph.trans_apply, hL, Matrix.cons_val_zero, b0, hσ r' 0, e',
            h₂.height_of_le _ _ hk.le, h₂'.height_of_le _ _ hk.le, blend_self]
      refine ⟨(key r rfl).trans (key (fun _ => r 0) rfl).symm, ?_⟩
      show T r 0 < 0
      rw [key r rfl]
      linarith [(out (stretchCoord t (r 0) - 1 / 2)).1 (by linarith)]
    · have hr : r 1 < 0 := hr
      have hk := (stretchCoord_of_outside ht0.le ht8).1 hr
      have hv : laneStretch t (innerCoord (stretchCoord t (r 1))) < 0 := by
        have : innerCoord (stretchCoord t (r 1)) < 0 := by simp only [innerCoord]; linarith
        linarith [(out _).1 this.le]
      have key : ∀ r' : Fin 3 → ℝ, r' 1 = r 1 →
          T r' 1 = laneStretch t (innerCoord (stretchCoord t (r 1))) := fun r' e' => by
        have h2 : K₂ r' 1 = laneStretch t (innerCoord (stretchCoord t (r 1))) := by
          simp [hK₂, hL, b1, hσ, e', h₂.middle_of_le _ hk.le, h₂'.middle_of_le _ hk.le, blend_self]
        rw [(lo r' (by linarith)).2.1, h2, fix' _ (by linarith), sub_sub_cancel]
      refine ⟨(key r rfl).trans (key (fun _ => r 1) rfl).symm, ?_⟩
      show T r 1 < 0
      rw [key r rfl]
      exact hv
    · have hr : r 2 < 0 := hr
      show T r 2 = T (fun _ => r 2) 2 ∧ T r 2 < 0
      rw [T2, T2, hσ, hσ]
      exact ⟨rfl,
        (stretchCoord_of_outside ht0.le ht8).1 ((stretchCoord_of_outside ht0.le ht8).1 hr)⟩
  · fin_cases i
    · have hr : 1 < r 0 := hr
      have hk := (stretchCoord_of_outside ht0.le ht8).2 hr
      have key : ∀ r' : Fin 3 → ℝ, r' 0 = r 0 →
          T r' 0 = laneStretch t (stretchCoord t (r 0) + 5 / 2) := fun r' e' => by
        rcases le_total (3 / 2) (r' 1) with k | k
        · rw [(hi r' k).1, hK₁, Homeomorph.trans_apply, hL, Matrix.cons_val_zero, a0, s0, e',
            h₁.height_of_ge _ _ hk.le, h₁'.height_of_ge _ _ hk.le, blend_self]
        · rw [(lo r' k).1, hK₂, Homeomorph.trans_apply, hL, Matrix.cons_val_zero, b0, hσ r' 0, e',
            h₂.height_of_ge _ _ hk.le, h₂'.height_of_ge _ _ hk.le, blend_self]
      refine ⟨(key r rfl).trans (key (fun _ => r 0) rfl).symm, ?_⟩
      show 3 < T r 0
      rw [key r rfl]
      linarith [(out (stretchCoord t (r 0) + 5 / 2)).2.1 (by linarith)]
    · have hr : 3 < r 1 := hr
      have hk := (stretchCoord_of_outside ht0.le ht8).2 (by linarith : 1 < r 1 - 2)
      have hv : 7 / 2 < laneStretch t (innerCoord (stretchCoord t (r 1 - 2) + 1)) := by
        have : 7 / 2 < innerCoord (stretchCoord t (r 1 - 2) + 1) := by
          simp only [innerCoord]; linarith
        linarith [(out _).2.1 (by linarith : 3 ≤ innerCoord (stretchCoord t (r 1 - 2) + 1))]
      have key : ∀ r' : Fin 3 → ℝ, r' 1 = r 1 →
          T r' 1 = laneStretch t (innerCoord (stretchCoord t (r 1 - 2) + 1)) + 2 := fun r' e' => by
        have h2 : K₁ (r' - Pi.single 1 2) 1 =
            laneStretch t (innerCoord (stretchCoord t (r 1 - 2) + 1)) := by
          simp [hK₁, hL, a1, s1, e', h₁.middle_of_ge _ hk.le, h₁'.middle_of_ge _ hk.le, blend_self]
        rw [(hi r' (by linarith)).2.1, h2, fix _ (by linarith)]
        ring
      refine ⟨(key r rfl).trans (key (fun _ => r 1) rfl).symm, ?_⟩
      show 5 < T r 1
      rw [key r rfl]
      linarith
    · have hr : 1 < r 2 := hr
      show T r 2 = T (fun _ => r 2) 2 ∧ 1 < T r 2
      rw [T2, T2, hσ, hσ]
      exact ⟨rfl,
        (stretchCoord_of_outside ht0.le ht8).2 ((stretchCoord_of_outside ht0.le ht8).2 hr)⟩

end DefectTQFT

end
