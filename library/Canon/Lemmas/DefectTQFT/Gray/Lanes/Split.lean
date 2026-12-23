/-
The Gray product split into two strips.
-/
import Canon.Lemmas.DefectTQFT.Gray.Lanes.Units
import Canon.Lemmas.DefectTQFT.Gray.Frame.Glue
import Canon.Lemmas.DefectTQFT.Gray.Frame.HCompForm

/-!
# The Gray product is the horizontal composite of two strips

The strips side by side, each squeezed along the middle coordinate onto its half, show the two
lanes of cells of the Gray product: where they meet both show the same two words in the same
bands.

## Main results

* `DefectTQFT.exists_middleSqueeze`, `DefectTQFT.exists_stripsGlue`.
* `DefectTQFT.Presentation.box_eq`.
-/

noncomputable section

open Function Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

/-- Squeezing the middle coordinate: upwards onto the lane from `2` on, or downwards onto the one
up to `1`, each of which is fixed, with a given value going to `3/2`. -/
theorem exists_middleSqueeze {m m' : ℝ} (hm : m ≤ 3 / 2) (hm' : 3 / 2 ≤ m') :
    ∃ E E' : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ),
      IsAxisBox E ∧ IsAxisBox E' ∧
      (∀ r, E r 0 = r 0 ∧ E r 2 = r 2 ∧ E' r 0 = r 0 ∧ E' r 2 = r 2) ∧
      (∀ r, (2 ≤ r 1 → E r 1 = r 1) ∧ (r 1 ≤ 2 → E r 1 ≤ 2) ∧
        (r 1 = m → E r 1 = 3 / 2) ∧ (m ≤ r 1 → 3 / 2 ≤ E r 1)) ∧
      ∀ r, (r 1 ≤ 1 → E' r 1 = r 1) ∧ (1 ≤ r 1 → 1 ≤ E' r 1) ∧
        (r 1 = m' → E' r 1 = 3 / 2) ∧ (r 1 ≤ m' → E' r 1 ≤ 3 / 2) := by
  set k := 1 / 2 / (2 - m) with hk
  set k' := 1 / 2 / (m' - 1) with hk'
  have k0 : 0 < k := div_pos (by norm_num) (by linarith)
  have k1 : k ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have k0' : 0 < k' := div_pos (by norm_num) (by linarith)
  have k1' : k' ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have key : k * (2 - m) = 1 / 2 := div_mul_cancel₀ _ (by linarith)
  have key' : k' * (m' - 1) = 1 / 2 := div_mul_cancel₀ _ (by linarith)
  set e : ℝ → ℝ := fun v => max v (2 + k * (v - 2)) with he
  set e' : ℝ → ℝ := fun v => min v (1 + k' * (v - 1)) with he'
  have pa : ∀ u w : ℝ, IsPiecewiseAffine fun v : ℝ => w + u * (v - w) := fun u w =>
    (IsPiecewiseAffine.const w).add
      ((IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const w)).const_mul u)
  have hs : StrictMono e := fun v w h => max_lt_max h (by nlinarith)
  have hs' : StrictMono e' := fun v w h => min_lt_min h (by nlinarith)
  have up : ∀ v, 2 ≤ v → e v = v := fun v h => max_eq_left (by nlinarith)
  have down : ∀ v, v ≤ 1 → e' v = v := fun v h => min_eq_left (by nlinarith)
  have pe : IsPiecewiseAffine e := IsPiecewiseAffine.id.max (pa k 2)
  have pe' : IsPiecewiseAffine e' := IsPiecewiseAffine.id.min (pa k' 1)
  have su : Surjective e := fun y => mem_range_of_exists_le_of_exists_ge pe.continuous
    ⟨min 1 (min y (2 + (y - 2) / k)), by
      refine max_le ((min_le_right _ _).trans (min_le_left _ _)) ?_
      have h : min 1 (min y (2 + (y - 2) / k)) - 2 ≤ (y - 2) / k := by
        linarith [(min_le_right 1 (min y (2 + (y - 2) / k))).trans (min_le_right _ _)]
      rw [le_div_iff₀ k0] at h
      linarith⟩
    ⟨max 2 y, (le_max_right _ _).trans (le_max_left _ _)⟩
  have su' : Surjective e' := fun y => mem_range_of_exists_le_of_exists_ge pe'.continuous
    ⟨min 1 y, (min_le_left _ _).trans (min_le_right _ _)⟩
    ⟨max 2 (max y (1 + (y - 1) / k')), by
      refine le_min ((le_max_left _ _).trans (le_max_right _ _)) ?_
      have h : (y - 1) / k' ≤ max 2 (max y (1 + (y - 1) / k')) - 1 := by
        linarith [(le_max_right y (1 + (y - 1) / k')).trans (le_max_right 2 _)]
      rw [div_le_iff₀ k0'] at h
      linarith⟩
  obtain ⟨E, E₁, E₂, hE⟩ := exists_axisMap (g := ![_root_.id, e, _root_.id])
    (fun i => by fin_cases i <;> simp [pe] <;> exact IsPiecewiseAffine.id)
    (fun i => by fin_cases i <;> simp [strictMono_id, hs]) fun i => by
      fin_cases i
      exacts [surjective_id, su, surjective_id]
  obtain ⟨E', E₁', E₂', hE'⟩ := exists_axisMap (g := ![_root_.id, e', _root_.id])
    (fun i => by fin_cases i <;> simp [pe'] <;> exact IsPiecewiseAffine.id)
    (fun i => by fin_cases i <;> simp [strictMono_id, hs']) fun i => by
      fin_cases i
      exacts [surjective_id, su', surjective_id]
  have em : e m = 3 / 2 := (max_eq_right (by nlinarith)).trans (by nlinarith)
  have em' : e' m' = 3 / 2 := (min_eq_right (by nlinarith)).trans (by nlinarith)
  refine ⟨E, E', ⟨E₁, E₂, _, fun i => ?_, hE⟩, ⟨E₁', E₂', _, fun i => ?_, hE'⟩,
    fun r => by simp [hE, hE'], fun r => ?_, fun r => ?_⟩
  · fin_cases i <;> simp [strictMono_id, hs]
  · fin_cases i <;> simp [strictMono_id, hs']
  · rw [hE, show (![_root_.id, e, _root_.id] : Fin 3 → ℝ → ℝ) 1 = e from rfl]
    exact ⟨up _, fun h => (hs.monotone h).trans_eq (up 2 le_rfl),
      fun h => by rw [h, em], fun h => em.symm.trans_le (hs.monotone h)⟩
  · rw [hE', show (![_root_.id, e', _root_.id] : Fin 3 → ℝ → ℝ) 1 = e' from rfl]
    exact ⟨down _, fun h => (down 1 le_rfl).symm.trans_le (hs'.monotone h),
      fun h => by rw [h, em'], fun h => (hs'.monotone h).trans_eq em'⟩

/-- Nothing outside the unit interval is stretched into it. -/
theorem stretchCoord_of_outside {c : ℝ} (h0 : 0 ≤ c) (hc : c ≤ 1 / 8) {y : ℝ} :
    (y < 0 → stretchCoord c y < 0) ∧ (1 < y → 1 < stretchCoord c y) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    (have := strictMono_stretchCoord c h
     simp only [stretchCoord_zero h0 (by linarith : c ≤ 1 / 4),
       stretchCoord_one h0 (by linarith : c ≤ 1 / 4)] at this
     linarith)

section Lanes

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}

/-- The switch between two diagrams is a word before and after the middle coordinate of the
unit interval. -/
theorem heightSwitch_diagramCell_words (X X' : StepSequence G f f') {r : Fin 3 → ℝ} :
    (r 1 ≤ 0 → heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph X') r =
        diagramCell glyph (.nil : StepSequence G f' f') r) ∧
      (1 ≤ r 1 → heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph X') r =
        diagramCell glyph (.nil : StepSequence G f f) r) := by
  simp only [heightSwitch, diagramCell]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [X.drawing_of_nonpos glyph h, X'.drawing_of_nonpos glyph h,
      StepSequence.drawing_of_nonpos (X := (.nil : StepSequence G f' f')) glyph h, ite_self]
  · rw [X.drawing_of_one_le glyph h, X'.drawing_of_one_le glyph h,
      StepSequence.drawing_of_one_le (X := (.nil : StepSequence G f f)) glyph h, ite_self]

/-- The frames of two strips, squeezed along the middle coordinate, glue along the plane where
they meet to a map that carries planes beyond two cells side by side to planes beyond two lanes. -/
theorem exists_stripsGlue {B : Bands} {X X' : StepSequence G f f'} {Y Y' : StepSequence G g g'}
    {V₁ V₁' V₂ V₂' : ℝ → ℝ} {S₁ S₁' S₂ S₂' : ℝ × ℝ → ℝ}
    (h₁ : IsBoxChart glyph B X (.nil (f := g)) V₁ S₁)
    (h₁' : IsBoxChart glyph B X' (.nil (f := g)) V₁' S₁')
    (h₂ : IsBoxChart glyph B (.nil (f := f')) Y V₂ S₂)
    (h₂' : IsBoxChart glyph B (.nil (f := f')) Y' V₂' S₂') {t : ℝ} (ht0 : 0 < t) (ht8 : t ≤ 1 / 8)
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
    ∃ T E₁ E₂ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsTriangular T ∧
      (∀ r, E₁ r 0 = r 0 ∧ E₁ r 2 = r 2 ∧ E₂ r 0 = r 0 ∧ E₂ r 2 = r 2) ∧
      (∀ r, (2 ≤ r 1 → E₁ r 1 = r 1) ∧ (r 1 ≤ 2 → E₁ r 1 ≤ 2)) ∧
      (∀ r, (r 1 ≤ 1 → E₂ r 1 = r 1) ∧ (1 ≤ r 1 → 1 ≤ E₂ r 1)) ∧
      (∀ r, 3 / 2 ≤ r 1 →
        T r = E₁ ((F₁.trans L) (r - Pi.single 1 2)) ∧ 3 / 2 ≤ T r 1) ∧
      (∀ r, r 1 ≤ 3 / 2 → T r = E₂ ((F₂.trans L) r) ∧ T r 1 ≤ 3 / 2) ∧
      (∀ r i, r i < (0 : Fin 3 → ℝ) i →
        T r i = T (fun _ => r i) i ∧ T r i < (0 : Fin 3 → ℝ) i) ∧
      ∀ r i, ![1, 3, 1] i < r i →
        T r i = T (fun _ => r i) i ∧ ![3, 3, 1] i < T r i := by
  set K₁ := F₁.trans L with hK₁
  set K₂ := F₂.trans L with hK₂
  set y₁ := stretchCoord t (-1 / 2) with hy₁
  set y₂ := stretchCoord t (3 / 2) with hy₂
  have hy₁0 : y₁ ≤ 0 := stretchCoord_nonpos ht0.le (by norm_num)
  have hy₂1 : 1 ≤ y₂ := le_stretchCoord (by linarith) (by linarith)
  have v₁ : ∀ p : Fin 3 → ℝ, σ p 1 ≤ 0 → K₁ p 1 = laneStretch t (innerCoord (σ p 1)) ∧
      K₁ p 0 = laneStretch t (B.split f'.letters.length g.letters.length (σ p 0)) := fun p hp => by
    simp only [hK₁, Homeomorph.trans_apply, hL, a1, a0, h₁.middle_of_le _ hp,
      h₁'.middle_of_le _ hp, blend_self, h₁.height_last _ hp, h₁'.height_last _ hp]
    exact ⟨rfl, rfl⟩
  have v₂ : ∀ p : Fin 3 → ℝ, 1 ≤ σ p 1 → K₂ p 1 = laneStretch t (innerCoord (σ p 1 + 1)) ∧
      K₂ p 0 = laneStretch t (B.split f'.letters.length g.letters.length (σ p 0)) := fun p hp => by
    simp only [hK₂, Homeomorph.trans_apply, hL, b1, b0, h₂.middle_of_ge _ hp,
      h₂'.middle_of_ge _ hp, blend_self, h₂.height_first _ (by linarith : 2 ≤ σ p 1 + 1),
      h₂'.height_first _ (by linarith : 2 ≤ σ p 1 + 1)]
    exact ⟨rfl, rfl⟩
  have z₁ : ∀ p, K₁ p 2 = stretchCoord t (σ p 2) := fun p => by simp [hK₁, hL, a2]
  have z₂ : ∀ p, K₂ p 2 = stretchCoord t (σ p 2) := fun p => by simp [hK₂, hL, b2]
  have out := fun x : ℝ => laneStretch_of_outside (x := x) ht0.le ht8
  set m₁ := laneStretch t (innerCoord y₁) with hm₁'
  set m₂ := laneStretch t (innerCoord (y₂ + 1)) with hm₂'
  have hi₁ : innerCoord y₁ ≤ 0 := by simp only [innerCoord]; linarith
  have hi₂ : 3 ≤ innerCoord (y₂ + 1) := by simp only [innerCoord]; linarith
  obtain ⟨E₁, E₂, hE₁, hE₂, hEid, hup, hdown⟩ := exists_middleSqueeze (m := m₁) (m' := m₂)
    (by linarith [(out _).1 hi₁]) (by linarith [(out _).2.1 hi₂])
  obtain ⟨τ₀, τ₁, τ₂, hτ₀⟩ := exists_axisMap
    (g := fun i x => x - (Pi.single 1 2 : Fin 3 → ℝ) i)
    (fun i => IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const _))
    (fun i x y h => sub_lt_sub_right h _)
    fun i y => ⟨y + (Pi.single 1 2 : Fin 3 → ℝ) i, add_sub_cancel_right y _⟩
  have hτ₀' : ∀ r, τ₀ r = r - Pi.single 1 2 := fun r => funext (hτ₀ r)
  have hτt : IsTriangular τ₀ := .of_axisBox ⟨τ₁, τ₂, fun i x => x - (Pi.single 1 2 : Fin 3 → ℝ) i,
    fun i x y h => sub_lt_sub_right h _, hτ₀⟩
  have s₁ : ∀ r : Fin 3 → ℝ, r 1 = 3 / 2 → σ (τ₀ r) 1 = y₁ := fun r hr => by
    rw [hσ, hy₁, hτ₀', Pi.sub_apply, hr, Pi.single_eq_same]; norm_num
  have s₂ : ∀ r : Fin 3 → ℝ, r 1 = 3 / 2 → σ r 1 = y₂ := fun r hr => by rw [hσ, hy₂, hr]
  have meet : ∀ r : Fin 3 → ℝ, r 1 = 3 / 2 →
      (K₂.trans E₂) r = ((τ₀.trans K₁).trans E₁) r := fun r hr => by
    obtain ⟨p₁, p₁'⟩ := v₁ (τ₀ r) ((s₁ r hr).trans_le hy₁0)
    obtain ⟨p₂, p₂'⟩ := v₂ r (hy₂1.trans_eq (s₂ r hr).symm)
    funext i
    fin_cases i
    · show E₂ (K₂ r) 0 = E₁ (K₁ (τ₀ r)) 0
      rw [(hEid _).2.2.1, (hEid _).1, p₁', p₂', hσ, hσ, hτ₀', Pi.sub_apply,
        Pi.single_eq_of_ne (by decide), sub_zero]
    · show E₂ (K₂ r) 1 = E₁ (K₁ (τ₀ r)) 1
      rw [(hdown _).2.2.1 (p₂.trans (by rw [s₂ r hr])),
        (hup _).2.2.1 (p₁.trans (by rw [s₁ r hr]))]
    · show E₂ (K₂ r) 2 = E₁ (K₁ (τ₀ r)) 2
      rw [(hEid _).2.2.2, (hEid _).2.1, z₁, z₂, hσ, hσ, hτ₀', Pi.sub_apply,
        Pi.single_eq_of_ne (by decide), sub_zero]
  obtain ⟨T, hT, Tlo, Thi⟩ := (hK₂t.trans (.of_axisBox hE₂)).exists_glue
    ((hτt.trans hK₁t).trans (.of_axisBox hE₁)) 1 (3 / 2) meet
  have Tup : ∀ r : Fin 3 → ℝ, 3 / 2 ≤ r 1 →
      T r = E₁ (K₁ (r - Pi.single 1 2)) ∧ m₁ ≤ K₁ (r - Pi.single 1 2) 1 := fun r hr => by
    refine ⟨by rw [Thi r hr, Homeomorph.trans_apply, Homeomorph.trans_apply, hτ₀'], ?_⟩
    obtain ⟨p, -⟩ := v₁ (τ₀ (update r 1 (3 / 2)))
      ((s₁ _ (update_self ..)).trans_le hy₁0)
    rw [hm₁', ← s₁ _ (update_self 1 (3 / 2 : ℝ) r), ← p, ← hτ₀']
    refine (hK₁t.le_iff 1 _ _ fun j hj => ?_).2 ?_
    · simp [hτ₀, hj.ne']
    · simp [hτ₀, hr]
  have Tdown : ∀ r : Fin 3 → ℝ, r 1 ≤ 3 / 2 → T r = E₂ (K₂ r) ∧ K₂ r 1 ≤ m₂ := fun r hr => by
    refine ⟨Tlo r hr, ?_⟩
    obtain ⟨p, -⟩ := v₂ (update r 1 (3 / 2)) (hy₂1.trans_eq (s₂ _ (update_self ..)).symm)
    rw [hm₂', ← s₂ _ (update_self 1 (3 / 2 : ℝ) r), ← p]
    refine (hK₂t.le_iff 1 _ _ fun j hj => ?_).2 ?_
    · simp [hj.ne']
    · simp [hr]
  refine ⟨T, E₁, E₂, hT, hEid, fun r => ⟨(hup r).1, (hup r).2.1⟩,
    fun r => ⟨(hdown r).1, (hdown r).2.1⟩,
    fun r hr => ⟨(Tup r hr).1, by rw [(Tup r hr).1]; exact (hup _).2.2.2 (Tup r hr).2⟩,
    fun r hr => ⟨(Tdown r hr).1, by rw [(Tdown r hr).1]; exact (hdown _).2.2.2 (Tdown r hr).2⟩,
    fun r i hr => ?_, fun r i hr => ?_⟩
  · fin_cases i
    · have hr : r 0 < 0 := hr
      have key : ∀ r' : Fin 3 → ℝ, r' 0 = r 0 →
          T r' 0 = laneStretch t (stretchCoord t (r 0) - 1 / 2) := fun r' e' => by
        have hx : stretchCoord t (r 0) ≤ 0 := stretchCoord_nonpos ht0.le hr.le
        rcases le_total (3 / 2) (r' 1) with h | h
        · rw [(Tup r' h).1, (hEid _).1, hK₁, Homeomorph.trans_apply, hL, Matrix.cons_val_zero,
            a0, hσ (r' - _) 0, Pi.sub_apply, Pi.single_eq_of_ne (by decide), sub_zero, e',
            h₁.height_of_le _ _ hx, h₁'.height_of_le _ _ hx, blend_self]
        · rw [(Tdown r' h).1, (hEid _).2.2.1, hK₂, Homeomorph.trans_apply, hL,
            Matrix.cons_val_zero, b0, hσ r' 0, e', h₂.height_of_le _ _ hx,
            h₂'.height_of_le _ _ hx, blend_self]
      refine ⟨(key r rfl).trans (key (fun _ => r 0) rfl).symm, ?_⟩
      show T r 0 < 0
      rw [key r rfl]
      have h3 : stretchCoord t (r 0) - 1 / 2 ≤ 0 := by
        linarith [(stretchCoord_of_outside ht0.le ht8).1 hr]
      linarith [(out _).1 h3, (stretchCoord_of_outside ht0.le ht8).1 hr]
    · have hr : r 1 < 0 := hr
      have hy := (stretchCoord_of_outside ht0.le ht8).1 hr
      have hv : innerCoord (stretchCoord t (r 1)) ≤ 0 := by simp only [innerCoord]; linarith
      have key : ∀ r' : Fin 3 → ℝ, r' 1 = r 1 →
          T r' 1 = laneStretch t (innerCoord (stretchCoord t (r 1))) := fun r' e' => by
        have hy' : V₂ (σ r' 1) = stretchCoord t (r 1) ∧ V₂' (σ r' 1) = stretchCoord t (r 1) := by
          rw [hσ, e', h₂.middle_of_le _ hy.le, h₂'.middle_of_le _ hy.le]; exact ⟨rfl, rfl⟩
        have hK : K₂ r' 1 = laneStretch t (innerCoord (stretchCoord t (r 1))) := by
          simp [hK₂, hL, b1, hy'.1, hy'.2, blend_self]
        rw [(Tdown r' (by linarith)).1,
          (hdown _).1 (by rw [hK]; linarith [(out _).1 hv]), hK]
      refine ⟨(key r rfl).trans (key (fun _ => r 1) rfl).symm, ?_⟩
      show T r 1 < 0
      rw [key r rfl]
      have := (out _).1 hv
      simp only [innerCoord] at this ⊢
      linarith
    · have key : ∀ r' : Fin 3 → ℝ, r' 2 = r 2 → T r' 2 = stretchCoord t (stretchCoord t (r 2)) :=
        fun r' e' => by
          rcases le_total (3 / 2) (r' 1) with h | h
          · rw [(Tup r' h).1, (hEid _).2.1, z₁, hσ, Pi.sub_apply,
              Pi.single_eq_of_ne (by decide), sub_zero, e']
          · rw [(Tdown r' h).1, (hEid _).2.2.2, z₂, hσ, e']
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
        · rw [(Tup r' h).1, (hEid _).1, hK₁, Homeomorph.trans_apply, hL, Matrix.cons_val_zero,
            a0, hσ (r' - _) 0, Pi.sub_apply, Pi.single_eq_of_ne (by decide), sub_zero, e',
            h₁.height_of_ge _ _ hx.le, h₁'.height_of_ge _ _ hx.le, blend_self]
        · rw [(Tdown r' h).1, (hEid _).2.2.1, hK₂, Homeomorph.trans_apply, hL,
            Matrix.cons_val_zero, b0, hσ r' 0, e', h₂.height_of_ge _ _ hx.le,
            h₂'.height_of_ge _ _ hx.le, blend_self]
      refine ⟨(key r rfl).trans (key (fun _ => r 0) rfl).symm, ?_⟩
      show 3 < T r 0
      rw [key r rfl]
      linarith [(out (stretchCoord t (r 0) + 5 / 2)).2.1 (by linarith)]
    · have hr : 3 < r 1 := hr
      have hy := (stretchCoord_of_outside ht0.le ht8).2 (by linarith : 1 < r 1 - 2)
      have hv : 3 ≤ innerCoord (stretchCoord t (r 1 - 2) + 1) := by
        simp only [innerCoord]; linarith
      have key : ∀ r' : Fin 3 → ℝ, r' 1 = r 1 →
          T r' 1 = laneStretch t (innerCoord (stretchCoord t (r 1 - 2) + 1)) := fun r' e' => by
        have hy' : σ (r' - Pi.single 1 2) 1 = stretchCoord t (r 1 - 2) := by
          rw [hσ, Pi.sub_apply, Pi.single_eq_same, e']
        have hK : K₁ (r' - Pi.single 1 2) 1 =
            laneStretch t (innerCoord (stretchCoord t (r 1 - 2) + 1)) := by
          simp [hK₁, hL, a1, hy', h₁.middle_of_ge _ hy.le, h₁'.middle_of_ge _ hy.le, blend_self]
        rw [(Tup r' (by linarith)).1,
          (hup _).1 (by rw [hK]; linarith [(out _).2.1 hv]), hK]
      refine ⟨(key r rfl).trans (key (fun _ => r 1) rfl).symm, ?_⟩
      show 3 < T r 1
      rw [key r rfl]
      have := (out _).2.1 hv
      simp only [innerCoord] at this ⊢
      linarith
    · have hr : 1 < r 2 := hr
      have key : ∀ r' : Fin 3 → ℝ, r' 2 = r 2 → T r' 2 = stretchCoord t (stretchCoord t (r 2)) :=
        fun r' e' => by
          rcases le_total (3 / 2) (r' 1) with h | h
          · rw [(Tup r' h).1, (hEid _).2.1, z₁, hσ, Pi.sub_apply,
              Pi.single_eq_of_ne (by decide), sub_zero, e']
          · rw [(Tdown r' h).1, (hEid _).2.2.2, z₂, hσ, e']
      refine ⟨(key r rfl).trans (key (fun _ => r 2) rfl).symm, ?_⟩
      show 1 < T r 2
      rw [key r rfl]
      exact (stretchCoord_of_outside ht0.le ht8).2 ((stretchCoord_of_outside ht0.le ht8).2 hr)

/-- Squeezed upwards onto the lane of the first sphere, the lanes of a strip on the right are
those of the two spheres. -/
theorem laneCells_squeeze_up (X X' : StepSequence G f f') (Y Y' : StepSequence G g g')
    {u v : Fin 3 → ℝ} (e₀ : v 0 = u 0) (e₂ : v 2 = u 2) (mid : 2 ≤ u 1 → v 1 = u 1)
    (low : u 1 ≤ 2 → v 1 ≤ 2) (hv : 3 / 2 ≤ v 1) :
    laneCells (heightSwitch (1 / 2) (diagramCell glyph Y) (diagramCell glyph Y'))
        (heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph X')) v =
      laneCells (diagramCell glyph (.nil : StepSequence G g g))
        (heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph X')) u ∧
      (v ∈ lanePart offCube offCube ↔ u ∈ lanePart univ offCube) := by
  have back : v ∈ offCube := ⟨1, .inr (by linarith)⟩
  constructor
  · simp only [laneCells, e₀]
    split_ifs with hu
    · rw [← heightSwitch_diagramCell_clamp glyph X X',
        ← heightSwitch_diagramCell_clamp glyph X X' (u - laneCorner)]
      refine congrArg _ (funext fun i => ?_)
      fin_cases i <;> simp [boxClamp, laneCorner, e₀, e₂]
      grind
    · rw [(heightSwitch_diagramCell_words Y Y').2 (by linarith)]
      simp only [diagramCell, e₀]
      rfl
  · have front : v - laneCorner ∈ offCube ↔ u - laneCorner ∈ offCube := by
      simp only [offCube, mem_ofPred_eq, Fin.exists_fin_succ, laneCorner, Pi.sub_apply,
        IsEmpty.exists_iff, or_false]
      simp [e₀, e₂]
      grind
    simp only [lanePart, mem_ofPred_eq, mem_univ, and_true, e₀, front, back]

/-- Squeezed downwards onto the lane of the second sphere, the lanes of a strip on the left are
those of the two spheres. -/
theorem laneCells_squeeze_down (X X' : StepSequence G f f') (Y Y' : StepSequence G g g')
    {u v : Fin 3 → ℝ} (e₀ : v 0 = u 0) (e₂ : v 2 = u 2) (mid : u 1 ≤ 1 → v 1 = u 1)
    (high : 1 ≤ u 1 → 1 ≤ v 1) (hv : v 1 ≤ 3 / 2) :
    laneCells (heightSwitch (1 / 2) (diagramCell glyph Y) (diagramCell glyph Y'))
        (heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph X')) v =
      laneCells (heightSwitch (1 / 2) (diagramCell glyph Y) (diagramCell glyph Y'))
        (diagramCell glyph (.nil : StepSequence G f' f')) u ∧
      (v ∈ lanePart offCube offCube ↔ u ∈ lanePart offCube univ) := by
  have back : v - laneCorner ∈ offCube := ⟨1, .inl (by simp [laneCorner]; linarith)⟩
  constructor
  · simp only [laneCells, e₀]
    split_ifs with hu
    · rw [(heightSwitch_diagramCell_words X X').1 (by simp [laneCorner]; linarith)]
      simp only [diagramCell, Pi.sub_apply, e₀]
      rfl
    · rw [← heightSwitch_diagramCell_clamp glyph Y Y',
        ← heightSwitch_diagramCell_clamp glyph Y Y' u]
      refine congrArg _ (funext fun i => ?_)
      fin_cases i <;> simp [boxClamp, e₀, e₂]
      grind
  · have front : v ∈ offCube ↔ u ∈ offCube := by
      simp only [offCube, mem_ofPred_eq, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
      simp [e₀, e₂]
      grind
    simp only [lanePart, mem_ofPred_eq, mem_univ, and_true, e₀, front, back]

variable (P : Presentation glyph) (hglyph : glyph.IsLineOrTurn)

include hglyph in
/-- The Gray product is the horizontal composite of a right and a left strip. -/
theorem Presentation.box_eq (X X' : StepSequence G f f') (Y Y' : StepSequence G g g')
    (e : P.sphere (X.box Y) (X'.box Y') =
      P.sphere ((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y))
        ((X'.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y'))) :
    (P.box X X' Y Y').toHom ≫ eqToHom e =
      (((ρ_ _).inv ≫ (P.sphere X X' ◁ (P.idBall (.nil (f := g))).toHom) ≫
            (P.box X X' (.nil (f := g)) (.nil (f := g))).toHom) ⊗ₘ
          ((λ_ _).inv ≫ ((P.idBall (.nil (f := f'))).toHom ▷ P.sphere Y Y') ≫
            (P.box (.nil (f := f')) (.nil (f := f')) Y Y').toHom)) ≫
        (P.hcomp (X.box (.nil (f := g))) (X'.box (.nil (f := g)))
          (StepSequence.box (.nil (f := f')) Y) (StepSequence.box (.nil (f := f')) Y')).toHom := by
  set Zg : StepSequence G g g := .nil
  set Zf : StepSequence G f' f' := .nil
  obtain ⟨B, hB⟩ := exists_isBlockBands
  obtain ⟨V, S, h⟩ := exists_isBoxChart glyph hB X Y
  obtain ⟨V', S', h'⟩ := exists_isBoxChart glyph hB X' Y'
  obtain ⟨V₁, S₁, h₁⟩ := exists_isBoxChart glyph hB X Zg
  obtain ⟨V₁', S₁', h₁'⟩ := exists_isBoxChart glyph hB X' Zg
  obtain ⟨V₂, S₂, h₂⟩ := exists_isBoxChart glyph hB Zf Y
  obtain ⟨V₂', S₂', h₂'⟩ := exists_isBoxChart glyph hB Zf Y'
  obtain ⟨k₁, hk₁, hk₁', HR⟩ := h₁.exists_rightStrip glyph hglyph P g hB h₁'
  obtain ⟨k₂, hk₂, -, HL⟩ := h₂.exists_leftStrip glyph hglyph P f' hB h₂'
  obtain ⟨k₃, hk₃, -, HB⟩ := h.exists_isFrameNormal_cells glyph hglyph hB h'
  obtain ⟨k₄, hk₄, -, H₄⟩ := exists_isFrameNormal_id glyph hglyph X X'
  obtain ⟨k₅, hk₅, -, H₅⟩ := exists_isFrameNormal_id glyph hglyph Y Y'
  obtain ⟨k₆, hk₆, -, H₆⟩ := exists_stretch_margin glyph X X'
  obtain ⟨k₇, hk₇, -, H₇⟩ := exists_stretch_margin glyph Y Y'
  set t := min k₁ (min k₂ (min k₃ (min k₄ (min k₅ (min k₆ k₇))))) with ht
  have ht0 : 0 < t := by simp [ht, hk₁, hk₂, hk₃, hk₄, hk₅, hk₆, hk₇]
  obtain ⟨t₁, t₂, t₃, t₄, t₅, t₆, t₇⟩ :
      t ≤ k₁ ∧ t ≤ k₂ ∧ t ≤ k₃ ∧ t ≤ k₄ ∧ t ≤ k₅ ∧ t ≤ k₆ ∧ t ≤ k₇ := by simp [ht]
  have ht8 : t ≤ 1 / 8 := t₁.trans hk₁'
  obtain ⟨σ, hσA, hσ⟩ := exists_stretch (c := t) (by linarith)
  obtain ⟨L, hLA, hL⟩ := exists_laneMap ht0.le ht8
  have tame := fun {d d' : D.Label 3} {p q : SurfaceWord A.data d d'}
    (U U' : StepSequence G p q) => isTame_sphereMark glyph hglyph U U'
  have steady := fun {d d' : D.Label 3} {p q : SurfaceWord A.data d d'}
    (U U' : StepSequence G p q) => (isRegularPicture_sphereMark glyph hglyph U U').steady
  have cube : ∀ {d d' : D.Label 3} {p q : SurfaceWord A.data d d'}
      (U U' : StepSequence G p q) x,
      ((P.sphereChart U U').toHomeomorph x).1 ∈ Icc (0 : Fin 3 → ℝ) 1 := fun U U' x =>
    ⟨fun i => (((P.sphereChart U U').toHomeomorph x).2.1 i).1,
      fun i => (((P.sphereChart U U').toHomeomorph x).2.1 i).2⟩
  have off : ∀ p ∉ offCube, p ∈ Icc (0 : Fin 3 → ℝ) 1 := fun p hp =>
    ⟨fun i => (notMem_offCube.1 hp i).1.le, fun i => (notMem_offCube.1 hp i).2.le⟩
  -- the two lanes
  obtain ⟨F, -, -, -, -, hW⟩ := HB t ht0 t₃ σ hσA hσ
  obtain ⟨hBox, -⟩ := (hW _ _ _ _ (P.box_isBall X X' Y Y')).fill_atoms (tame X X') (steady X X')
    (tame Y Y') (steady Y Y') ht0 ht8 hσ hLA hL (H₄ t ht0 t₄ σ hσA hσ (P.sphereChart X X'))
    (fun p hp => heightSwitch_stretch_eq glyph ht0.le ht8 (H₆ t ht0.le t₆) hσ hp)
    (heightSwitch_diagramCell_clamp glyph X X') off (cube X X')
    (H₅ t ht0 t₅ σ hσA hσ (P.sphereChart Y Y'))
    (fun p hp => heightSwitch_stretch_eq glyph ht0.le ht8 (H₇ t ht0.le t₇) hσ hp)
    (heightSwitch_diagramCell_clamp glyph Y Y') off (cube Y Y')
  rw [id_tensorHom_id, Category.id_comp] at hBox
  have hLeft := hBox.comp_eqToHom P rfl rfl (heq_of_eq (StepSequence.box_eq X Y))
    (heq_of_eq (StepSequence.box_eq X' Y')) e
  -- the strips side by side
  obtain ⟨F₁, a2, a1, a0, ext₁, hn₁⟩ := HR t ht0 t₁ σ hσA hσ L hLA hL
  obtain ⟨F₂, b2, b1, b0, ext₂, hn₂⟩ := HL t ht0 t₂ σ hσA hσ L hLA hL
  set K₁ := F₁.trans L with hK₁
  set K₂ := F₂.trans L with hK₂
  obtain ⟨η₁, hη₁, hη₄, hm₁⟩ := exists_hasMargin (glyph := glyph) [X.box Zg, X'.box Zg]
  obtain ⟨η₂, hη₂, -, hm₂⟩ := exists_hasMargin (glyph := glyph) [Zf.box Y, Zf.box Y']
  obtain ⟨τ, Fh, -, -, -, -, hH⟩ := exists_isFrameNormal_hcomp glyph hglyph P (lt_min hη₁ hη₂)
    ((min_le_left _ _).trans hη₄) (hm₁ _ (min_le_left _ η₂) (X.box Zg) (by simp))
    (hm₁ _ (min_le_left _ η₂) (X'.box Zg) (by simp))
    (hm₂ _ (min_le_right η₁ _) (Zf.box Y) (by simp))
    (hm₂ _ (min_le_right η₁ _) (Zf.box Y') (by simp))
  have hsum : besideMark 1 0 (sphereCell glyph (Zf.box Y) (Zf.box Y'))
      (sphereCell glyph (X.box Zg) (X'.box Zg)) = fun r => if 3 / 2 ≤ r 1 then
        sphereCell glyph (X.box Zg) (X'.box Zg) (r - Pi.single 1 2)
        else sphereCell glyph (Zf.box Y) (Zf.box Y') r := by
    funext r; simp [besideMark]
  have hpart : besidePart 1 0 offCube offCube = {r : Fin 3 → ℝ |
      (3 / 2 ≤ r 1 ∧ r - Pi.single 1 2 ∈ offCube) ∨ (r 1 < 3 / 2 ∧ r ∈ offCube)} := by
    simp [besidePart]
  rw [hsum, hpart] at hH
  have hQ₁ : ∀ r ∉ lanePart (univ : Set (Fin 3 → ℝ)) offCube, r ∈ Icc (0 : Fin 3 → ℝ) ![3, 3, 1] :=
    fun r hr => mem_Icc_of_notMem_lanePart (fun p hp => absurd (mem_univ p) hp) off hr
  have hQ₂ : ∀ r ∉ lanePart offCube (univ : Set (Fin 3 → ℝ)), r ∈ Icc (0 : Fin 3 → ℝ) ![3, 3, 1] :=
    fun r hr => mem_Icc_of_notMem_lanePart off (fun p hp => absurd (mem_univ p) hp) hr
  have hfill := hH.fill_halves (tame _ _) (steady _ _) (tame _ _) (steady _ _) (k := 1)
    (o := Pi.single 1 2) (by simp) (fun i => by fin_cases i <;> simp)
    (fun i => by fin_cases i <;> norm_num [Pi.single_apply]) hn₁ ext₁ hQ₁ hn₂ ext₂ hQ₂
  obtain ⟨T, E₁, E₂, hT, hEid, hup, hdown, Tup, Tdown, below, above⟩ := exists_stripsGlue h₁ h₁'
    h₂ h₂' ht0 ht8 hσ hL hn₁.frame.toIsTriangular hn₂.frame.toIsTriangular a2 a1 a0 b2 b1 b0
  have hmap := hfill.map (hH.frame.trans_planes hT below above
      fun i => by fin_cases i <;> norm_num)
    (G' := laneCells (heightSwitch (1 / 2) (diagramCell glyph Y) (diagramCell glyph Y'))
      (heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph X')))
    (R' := lanePart offCube offCube) ?marks ?part
  case marks =>
    intro r
    by_cases hr : 3 / 2 ≤ r 1
    · obtain ⟨er, hm⟩ := Tup r hr
      rw [er] at hm ⊢
      rw [if_pos hr]
      exact (laneCells_squeeze_up (glyph := glyph) X X' Y Y' (hEid _).1 (hEid _).2.1 (hup _).1
        (hup _).2 hm).1
    · obtain ⟨er, hm⟩ := Tdown r (not_le.1 hr).le
      rw [er] at hm ⊢
      rw [if_neg hr]
      exact (laneCells_squeeze_down (glyph := glyph) X X' Y Y' (hEid _).2.2.1
        (hEid _).2.2.2 (hdown _).1
        (hdown _).2 hm).1
  case part =>
    intro r
    by_cases hr : 3 / 2 ≤ r 1
    · obtain ⟨er, hm⟩ := Tup r hr
      rw [er] at hm ⊢
      rw [(laneCells_squeeze_up (glyph := glyph) X X' Y Y' (hEid _).1 (hEid _).2.1 (hup _).1
        (hup _).2 hm).2]
      simp [hr, not_lt.2 hr, hK₁]
    · obtain ⟨er, hm⟩ := Tdown r (not_le.1 hr).le
      rw [er] at hm ⊢
      rw [(laneCells_squeeze_down (glyph := glyph) X X' Y Y' (hEid _).2.2.1
        (hEid _).2.2.2 (hdown _).1
        (hdown _).2 hm).2]
      simp [hr, not_le.1 hr, hK₂]
  have hπ : (fun z => T (tensorPlace
      (fun x => K₁.symm (((P.sphereChart X X').toHomeomorph x).1 + laneCorner) + Pi.single 1 2)
      (fun x => K₂.symm ((P.sphereChart Y Y').toHomeomorph x).1) z)) =
      tensorPlace (fun x => ((P.sphereChart X X').toHomeomorph x).1 + laneCorner)
        fun x => ((P.sphereChart Y Y').toHomeomorph x).1 := by
    funext z
    rcases exists_tensor_point _ _ z with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [tensorPlace_left x z hx, tensorPlace_left x z hx]
      set p := ((P.sphereChart X X').toHomeomorph x).1 + laneCorner with hp
      have hl : 2 ≤ p 1 := by
        have := (cube X X' x).1 1
        rw [hp, Pi.add_apply]
        simp [laneCorner] at this ⊢; linarith
      have hin : K₁ (K₁.symm p) ∈ Icc (0 : Fin 3 → ℝ) ![3, 3, 1] := by
        rw [K₁.apply_symm_apply]
        refine ⟨fun i => ?_, fun i => ?_⟩ <;>
          have h₀ := (cube X X' x).1 i <;> have h₁ := (cube X X' x).2 i <;>
          rw [hp, Pi.add_apply] <;>
          fin_cases i <;> simp [laneCorner] at h₀ h₁ ⊢ <;> linarith
      rw [(Tup _ (by
        have := (hn₁.frame.mem_Ioo hin 1).1
        simp; linarith)).1, add_sub_cancel_right, K₁.apply_symm_apply]
      funext i
      fin_cases i
      exacts [(hEid p).1, (hup p).1 hl, (hEid p).2.1]
    · rw [tensorPlace_right x z hx, tensorPlace_right x z hx]
      set p := ((P.sphereChart Y Y').toHomeomorph x).1
      have hl : p 1 ≤ 1 := (cube Y Y' x).2 1
      have hin : K₂ (K₂.symm p) ∈ Icc (0 : Fin 3 → ℝ) ![3, 3, 1] := by
        rw [K₂.apply_symm_apply]
        refine ⟨(cube Y Y' x).1, fun i => ?_⟩
        have := (cube Y Y' x).2 i
        fin_cases i <;> simp at this ⊢ <;> linarith
      rw [(Tdown _ (by linarith [(hn₂.frame.mem_Ioo hin 1).2])).1, K₂.apply_symm_apply]
      funext i
      fin_cases i
      exacts [(hEid p).2.2.1, (hdown p).1 hl, (hEid p).2.2.2]
  replace hmap := (congrArg (IsFrameNormal _ _ _ _ _ _ _ _) hπ).mp hmap
  exact IsFramedNormal.unique ⟨_, hLeft⟩ ⟨_, hmap⟩
    (laneCells_boxClamp (heightSwitch_diagramCell_clamp glyph Y Y')
      (heightSwitch_diagramCell_clamp glyph X X'))
    (fun r hr => mem_Icc_of_notMem_lanePart off off hr) fun z => by
      rcases exists_tensor_point _ _ z with ⟨x, hx⟩ | ⟨x, hx⟩
      · rw [tensorPlace_left x z hx]
        refine ⟨fun i => ?_, fun i => ?_⟩ <;>
          have h₀ := (cube X X' x).1 i <;> have h₁ := (cube X X' x).2 i <;>
          rw [Pi.add_apply] <;>
          fin_cases i <;> simp [laneCorner] at h₀ h₁ ⊢ <;> linarith
      · rw [tensorPlace_right x z hx]
        refine ⟨(cube Y Y' x).1, fun i => ?_⟩
        have := (cube Y Y' x).2 i
        fin_cases i <;> simp at this ⊢ <;> linarith

end Lanes

end DefectTQFT

end
