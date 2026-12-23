import Canon.Lemmas.DefectTQFT.Gray.Crossing.LaneBall
import Canon.Lemmas.DefectTQFT.Gray.Crossing.StackNormal

/-!
# Lane balls one above the other

The vertical composite of two lane balls with the same shares in between is a lane ball: between
the two holes height and times are blended, which changes no mark.

## Main results

* `DefectTQFT.IsLaneFrame.exists_stack`, `DefectTQFT.Presentation.IsLaneBall.vcomp`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
  {X : StepSequence G f f'} {Y : StepSequence G g g'}

/-- Two frames of movies that show the same at the adjacent ends are stacked. -/
theorem IsLaneFrame.exists_stack (hglyph : glyph.IsLineOrTurn) {h₁ h₂ : ℝ × ℝ × ℝ → ℝ}
    {σ₁ σ₂ : ℕ → ℝ × ℝ → ℝ} (H₁ : IsLaneFrame X Y h₁ σ₁) (H₂ : IsLaneFrame X Y h₂ σ₂)
    (eσ : ∀ l ≤ 1, ∀ y, stepShare (laneLength X Y l) (σ₁ l (y, 1)) =
      stepShare (laneLength X Y l) (σ₂ l (y, 0)))
    (e : ∀ y ∈ Icc (0 : ℝ) 1, ∀ x,
      laneMovie glyph X Y h₁ σ₁ ![x, y, 1] = laneMovie glyph X Y h₂ σ₂ ![x, y, 0]) :
    ∃ (h : ℝ × ℝ × ℝ → ℝ) (σ : ℕ → ℝ × ℝ → ℝ), IsLaneFrame X Y h σ ∧
      (∀ q : Fin 3 → ℝ, q 1 ∈ Icc (0 : ℝ) 1 → laneMovie glyph X Y h σ q = if q 2 ≤ 1 / 2
        then laneMovie glyph X Y h₁ σ₁ ![q 0, q 1, holeLevel (1 / 8) (q 2)]
        else laneMovie glyph X Y h₂ σ₂ ![q 0, q 1, holeLevel (5 / 8) (q 2)]) ∧
      ∀ l ≤ 1, ∀ y, stepShare (laneLength X Y l) (σ l (y, 0)) =
          stepShare (laneLength X Y l) (σ₁ l (y, 0)) ∧
        stepShare (laneLength X Y l) (σ l (y, 1)) = stepShare (laneLength X Y l) (σ₂ l (y, 1)) := by
  obtain ⟨σ₁', S₁, soft₁, sh₁⟩ := H₁.exists_soft
  obtain ⟨σ₂', S₂, soft₂, sh₂⟩ := H₂.exists_soft
  set g₁ := holeLevel (1 / 8) with hg₁
  set g₂ := holeLevel (5 / 8) with hg₂
  set t : ℝ → ℝ := fun z => ramp (7 / 16) (9 / 16) z with ht
  have hg : ∀ r, IsPiecewiseAffine (holeLevel r) := fun r =>
    (IsPiecewiseAffine.const 0).max ((IsPiecewiseAffine.const 1).min
      ((IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const r)).mul_const 4))
  have htpa : IsPiecewiseAffine t := isPiecewiseAffine_ramp _ _
  set h : ℝ × ℝ × ℝ → ℝ := fun p =>
    blend 4 (t p.2.2) (h₁ (p.1, p.2.1, g₁ p.2.2)) (h₂ (p.1, p.2.1, g₂ p.2.2)) with hdef
  set σ : ℕ → ℝ × ℝ → ℝ := fun l w => blend (laneLength X Y l + 2) (t w.2)
    (σ₁' l (w.1, g₁ w.2)) (σ₂' l (w.1, g₂ w.2)) with σdef
  have hgap : ∀ x y w w', |h₁ (x, y, w) - h₂ (x, y, w')| ≤ 4 := fun x y w w' => by
    have := abs_sub_le_of_bounds (lo := -1 / 2) (hi := 7 / 2) (by norm_num)
      (H₁.height_mono y w).monotone (H₂.height_mono y w').monotone
      (fun x hx => by rw [H₁.height_le y w x hx]; ring)
      (fun x hx => by rw [H₂.height_le y w' x hx]; ring)
      (fun x hx => by rw [H₁.height_ge y w x hx]; norm_num; ring)
      (fun x hx => by rw [H₂.height_ge y w' x hx]; norm_num; ring) x
    norm_num at this ⊢
    exact this
  have σgap : ∀ l ≤ 1, ∀ y w w',
      |σ₁' l (y, w) - σ₂' l (y, w')| ≤ (laneLength X Y l : ℝ) + 2 := fun l hl y w w' => by
    have := abs_sub_le_of_eq_outside (f := fun y => -σ₁' l (y, w)) (g := fun y => -σ₂' l (y, w'))
      zero_le_one (fun y y' hy => neg_le_neg ((S₁.time_anti l hl w).antitone hy))
      (fun y y' hy => neg_le_neg ((S₂.time_anti l hl w').antitone hy))
      (fun y hy => by rw [(soft₁ l hl w).1 y hy, (soft₂ l hl w').1 y hy])
      (fun y hy => by rw [(soft₁ l hl w).2 y hy, (soft₂ l hl w').2 y hy]) y
    simp only [(soft₁ l hl w).1 0 le_rfl, (soft₁ l hl w).2 1 le_rfl] at this
    rw [abs_sub_comm]
    simp only [neg_sub_neg] at this
    linarith
  -- near the two ends one of the frames is read
  have lo : ∀ z, z ≤ 7 / 16 → t z = 0 := fun z hz => ramp_of_le (by norm_num) hz
  have hi : ∀ z, 9 / 16 ≤ z → t z = 1 := fun z hz => ramp_of_ge (by norm_num) hz
  refine ⟨h, σ,
    { height := ?_
      height_mono := fun y z => blend_strictMono (f := fun x => h₁ (x, y, g₁ z))
        (g := fun x => h₂ (x, y, g₂ z)) 4 (t z) (H₁.height_mono _ _) (H₂.height_mono _ _)
      height_le := fun y z x hx => by
        simp only [hdef, H₁.height_le _ _ x hx, H₂.height_le _ _ x hx, blend_self]
      height_ge := fun y z x hx => by
        simp only [hdef, H₁.height_ge _ _ x hx, H₂.height_ge _ _ x hx, blend_self]
      time := fun l hl => ?_
      time_anti := fun l hl z y y' hy =>
        blend_lt_blend (S₁.time_anti l hl _ hy) (S₂.time_anti l hl _ hy)
      time_zero := fun l hl z => (le_min (S₁.time_zero l hl _) (S₂.time_zero l hl _)).trans
        (blend_mem_uIcc _ _ _ _).1
      time_one := fun l hl z => (blend_mem_uIcc _ _ _ _).2.trans
        (max_le (S₁.time_one l hl _) (S₂.time_one l hl _))
      steady := ⟨1 / 16, by norm_num, by norm_num, fun y z => ?_⟩ },
    fun q hq => ?_, fun l hl y => ?_⟩
  · exact IsPiecewiseAffine.blend 4 (htpa.comp (IsPiecewiseAffine.snd.comp IsPiecewiseAffine.snd))
      (H₁.height.comp (IsPiecewiseAffine.fst.prodMk ((IsPiecewiseAffine.fst.comp
        IsPiecewiseAffine.snd).prodMk ((hg _).comp (IsPiecewiseAffine.snd.comp
          IsPiecewiseAffine.snd)))))
      (H₂.height.comp (IsPiecewiseAffine.fst.prodMk ((IsPiecewiseAffine.fst.comp
        IsPiecewiseAffine.snd).prodMk ((hg _).comp (IsPiecewiseAffine.snd.comp
          IsPiecewiseAffine.snd)))))
  · exact IsPiecewiseAffine.blend _ (htpa.comp IsPiecewiseAffine.snd)
      ((S₁.time l hl).comp (IsPiecewiseAffine.fst.prodMk ((hg _).comp IsPiecewiseAffine.snd)))
      ((S₂.time l hl).comp (IsPiecewiseAffine.fst.prodMk ((hg _).comp IsPiecewiseAffine.snd)))
  · set z' := max (1 / 16 : ℝ) (min (1 - 1 / 16) z) with hz'
    have e₁ : g₁ z' = g₁ z := by simp only [hg₁, holeLevel, hz']; grind
    have e₂ : g₂ z' = g₂ z := by simp only [hg₂, holeLevel, hz']; grind
    have et : t z' = t z := by
      simp only [hz']
      rcases le_total z (1 / 16) with h | h
      · rw [lo _ (max_le (by norm_num) ((min_le_right _ _).trans (by linarith))),
          lo z (by linarith)]
      rcases le_total z (15 / 16) with h' | h'
      · rw [min_eq_right (by linarith), max_eq_right h]
      · rw [hi _ (le_max_of_le_right (le_min (by norm_num) (by linarith))), hi z (by linarith)]
    exact ⟨fun x => by simp only [hdef, e₁, e₂, et], fun l _ => by simp only [σdef, e₁, e₂, et]⟩
  · set w := (q 1, q 2) with hw
    have mid : g₁ (q 2) = 1 → g₂ (q 2) = 0 → laneMovie glyph X Y h σ q =
        laneMovie glyph X Y h₁ σ₁ ![q 0, q 1, 1] ∧
          laneMovie glyph X Y h σ q = laneMovie glyph X Y h₂ σ₂ ![q 0, q 1, 0] := fun a₁ a₂ => by
      have hm := laneMovie_eq_of_between hglyph (X := X) (Y := Y) (h := h₁) (h' := h₂) (σ := σ₁)
        (σ' := σ₂) (y := q 1) (z := 1) (y' := q 1) (z' := 0) (H₁.height_mono _ _)
        (H₁.height_surjective _ _) (H₂.height_mono _ _) (fun l hl => (eσ l hl _).symm) (e _ hq)
        (h'' := h) (σ'' := σ) (q := q)
        (by simp only [hdef, a₁, a₂]; exact blend_mem_uIcc _ _ _ _) fun l hl => by
          refine (stepShare_eq_of_mem (t := σ₂' l (q 1, 0)) ?_ ?_).trans (sh₁ l hl (q 1, 1))
          · exact ((sh₁ l hl _).trans (eσ l hl _)).trans (sh₂ l hl _).symm
          · simp only [σdef, a₁, a₂]; exact blend_mem_uIcc _ _ _ _
      exact ⟨hm, hm.trans (e _ hq _)⟩
    by_cases hz : q 2 ≤ 1 / 2
    · rw [if_pos hz]
      by_cases hb : q 2 ≤ 3 / 8
      · refine laneMovie_congr (glyph := glyph) (q := ![q 0, q 1, g₁ (q 2)]) (q' := q) ?_
          fun l hl => ?_
        · simp [hdef, lo _ (by linarith : q 2 ≤ 7 / 16), blend_zero (hgap _ _ _ _)]
        · simp [σdef, lo _ (by linarith : q 2 ≤ 7 / 16), blend_zero (σgap l hl _ _ _)]
          exact sh₁ l hl _
      · have a₁ : g₁ (q 2) = 1 := by simp only [hg₁, holeLevel]; grind
        rw [(mid a₁ (by simp only [hg₂, holeLevel]; grind)).1, a₁]
    · rw [if_neg hz]
      by_cases hb : 5 / 8 ≤ q 2
      · refine laneMovie_congr (glyph := glyph) (q := ![q 0, q 1, g₂ (q 2)]) (q' := q) ?_
          fun l hl => ?_
        · simp [hdef, hi _ (by linarith : (9 : ℝ) / 16 ≤ q 2), blend_one]
        · simp [σdef, hi _ (by linarith : (9 : ℝ) / 16 ≤ q 2), blend_one]
          exact sh₂ l hl _
      · have a₂ : g₂ (q 2) = 0 := by simp only [hg₂, holeLevel]; grind
        rw [(mid (by simp only [hg₁, holeLevel]; grind) a₂).2, a₂]
  · have a₁ : g₁ 0 = 0 := by norm_num [hg₁, holeLevel]
    have a₂ : g₂ 1 = 1 := by norm_num [hg₂, holeLevel]
    simp only [σdef, lo 0 (by norm_num), hi 1 (by norm_num), blend_zero (σgap l hl _ _ _),
      blend_one, a₁, a₂]
    exact ⟨sh₁ l hl _, sh₂ l hl _⟩

namespace Presentation

variable {P : Presentation glyph} {d e : D.Label 3} {F F' : SurfaceWord A.data d e}
  {U V W : StepSequence G F F'} {p r q : ℕ → ℝ → ℝ}

/-- The vertical composite of lane balls with the same shares in between is a lane ball. -/
theorem IsLaneBall.vcomp (hglyph : glyph.IsLineOrTurn) {s₁ : 𝟙_ (DefectObj D) ⟶ P.sphere U V}
    {s₂ : 𝟙_ (DefectObj D) ⟶ P.sphere V W} (H₁ : P.IsLaneBall X Y s₁ p r)
    (H₂ : P.IsLaneBall X Y s₂ r q) :
    P.IsLaneBall X Y ((λ_ _).inv ≫ (s₁ ⊗ₘ s₂) ≫ (P.vcomp U V W).toHom) p q := by
  obtain ⟨δ₁, h₁, σ₁, F₁, hn₁, hb₁, sh₁⟩ := H₁.exists_movie
  obtain ⟨δ₂, h₂, σ₂, F₂, hn₂, hb₂, sh₂⟩ := H₂.exists_movie
  let o : (DefectObj.empty D).complex.Space → Fin 3 → ℝ := fun _ => 0
  set μ₁ := laneMovie glyph X Y h₁ σ₁
  set μ₂ := laneMovie glyph X Y h₂ σ₂
  have outer : ∀ {h : ℝ × ℝ × ℝ → ℝ} {σ : ℕ → ℝ × ℝ → ℝ}, IsLaneFrame X Y h σ → ∀ x y z,
      (x ≤ 0 → laneMovie glyph X Y h σ ![x, y, z] = .bulk c) ∧
        (1 ≤ x → laneMovie glyph X Y h σ ![x, y, z] = .bulk a) := fun {h σ} hF x y z => by
    constructor <;> intro hx <;> simp only [laneMovie_apply, Matrix.cons_val]
    · simp only [hF.height_le _ _ x hx]
      rw [if_neg (by linarith)]
      exact (Y.drawingAt_outside glyph _ _).2 (by linarith)
    · simp only [hF.height_ge _ _ x hx]
      rw [if_pos (by norm_num; linarith)]
      exact (X.drawingAt_outside glyph _ _).1 (by norm_num; linarith)
  have join : ∀ y ∈ Icc (0 : ℝ) 1, ∀ x, μ₁ ![x, y, 1] = μ₂ ![x, y, 0] := fun y hy x => by
    rcases le_or_gt x 0 with hx | hx
    · exact ((outer F₁ x y 1).1 hx).trans ((outer F₂ x y 0).1 hx).symm
    rcases le_or_gt 1 x with hx' | hx'
    · exact ((outer F₁ x y 1).2 hx').trans ((outer F₂ x y 0).2 hx').symm
    · have m : ∀ z : ℝ, z = 0 ∨ z = 1 → (![x, y, z] : Fin 3 → ℝ) ∈ cubeBoundary := fun z hz =>
        ⟨fun i => by
          fin_cases i <;> simp
          exacts [⟨hx.le, hx'.le⟩, hy, by rcases hz with rfl | rfl <;> norm_num],
          2, by simpa using hz⟩
      rw [hb₁ (m 1 (.inr rfl)), hb₂ (m 0 (.inl rfl))]
      simp [sphereMark]
  obtain ⟨h, σ, hF, hmark, hsh⟩ := IsLaneFrame.exists_stack hglyph F₁ F₂
    (fun l hl y => (sh₁ l hl y).2.trans (sh₂ l hl y).1.symm) join
  have hcube : piercedCube (∅ : Set (Fin 3 → ℝ)) = Icc 0 1 := by
    rw [piercedCube_empty]
    exact Set.ext fun q => ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩,
      fun h i => ⟨h.1 i, h.2 i⟩⟩
  obtain ⟨δ, hfill, hbd⟩ := isNormal_vcomp_stack hglyph (hcube ▸ hn₁ o) hb₁ (empty_subset _)
    (hcube ▸ hn₂ o) hb₂ (empty_subset _) hmark
  simp only [image_empty, union_self, hcube] at hfill
  refine ⟨⟨δ, h, σ, hF, fun ρ => ?_, hbd, fun l hl y => ?_⟩, H₁.share_below, H₂.share_above⟩
  · have hempty : ∀ x : (DefectObj.empty D).complex.Space, False := fun x => by
      have := x.2.2.2.1
      simp [DefectObj.empty, StratifiedComplex.empty, StratifiedComplex.faces] at this
    rw [show ρ = fun x => levelPoint (5 / 8) (o x) from funext fun x => (hempty x).elim]
    exact hfill.leftUnitor_inv
  · exact ⟨(hsh l hl y).1.trans (sh₁ l hl y).1, (hsh l hl y).2.trans (sh₂ l hl y).2⟩

end Presentation

end DefectTQFT

end
