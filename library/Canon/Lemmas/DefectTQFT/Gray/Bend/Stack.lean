/-
Two framed balls stacked in one picture.
-/
import Canon.Lemmas.DefectTQFT.Gray.Bend.ClosedBalls

/-!
# Stacking two closed balls that show one picture

A picture on the box of height `7/2` shows in its lowest and in its highest unit of height the
pictures of two closed balls and a product in between. Along one middle coordinate that reads the
three sequences at the three levels, the two balls stacked are in normal form in this picture.

## Main results

* `DefectTQFT.IsFramedNormal.widen`: a picture in columns read along a widened middle coordinate.
* `DefectTQFT.Presentation.exists_isNormal_stack`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3}

/-- A framed normal form of a closed ball in a box over the unit interval, read along another
middle coordinate and the inner level. -/
theorem IsFramedNormal.widen {N : DefectObj D} {u : DefectObj.empty D ⟶ N}
    {ψ : N.complex.Space → Fin 3 → ℝ} {ν Γ Γ' : (Fin 3 → ℝ) → Mark D.Label} {W W' : ℝ}
    (h : IsFramedNormal u ψ ν 0 ![1, W, 1] Γ univ fun _ => 0) {H : ℝ → ℝ}
    (hH : IsPiecewiseAffine H) (hm : StrictMono H) (hs : Function.Surjective H) (hW : 0 < W')
    (hlo : H (-1) < 0) (hhi : W' < H (W + 1)) (hΓ : ∀ r, Γ (boxClamp 0 ![1, W, 1] r) = Γ r)
    (e : ∀ r : Fin 3 → ℝ, Γ' ![r 0, H (r 1), innerCoord (r 2)] = Γ r) :
    IsFramedNormal u ψ ν 0 ![1, W', 1] Γ' univ fun _ => 0 := by
  have hi : IsPiecewiseAffine innerCoord :=
    (IsPiecewiseAffine.id.const_mul (2 : ℝ)).sub (IsPiecewiseAffine.const _)
  have him : StrictMono innerCoord := fun x y hxy => by simp only [innerCoord]; linarith
  obtain ⟨Ψ, hΨ, hΨq⟩ := exists_triangular (a := fun p => p.1) (b := fun p => H p.1)
    (c := innerCoord) IsPiecewiseAffine.fst (fun _ _ => strictMono_id)
    (fun _ _ => Function.surjective_id) (hH.comp IsPiecewiseAffine.fst) (fun _ => hm) (fun _ => hs)
    hi him fun y => ⟨(y + 1 / 2) / 2, by simp only [innerCoord]; ring⟩
  have hplane : ∀ (c r : Fin 3 → ℝ) (i : Fin 3), r i = c i → Ψ r i = Ψ c i := fun c r i hr => by
    fin_cases i <;> simp at hr <;> simp [hΨq, hr]
  have key := h.transport hΨ (L := fun _ => -1) (U := ![2, W + 1, 2]) (lo' := 0)
    (hi' := ![1, W', 1]) (G' := Γ') (R' := univ) (fun i => by fin_cases i <;> simp [hW])
    (fun i => by simp) (fun i => by fin_cases i <;> simp) (fun r i hr => hplane _ r i hr)
    (fun r i hr => hplane _ r i hr)
    (fun i => by fin_cases i <;> simp [hΨq, hlo, innerCoord]; norm_num)
    (fun i => by fin_cases i <;> simp [hΨq, hhi, innerCoord]; norm_num) hΓ
    (fun r hr => absurd (mem_univ r) hr) (fun x => isEmpty_empty.elim x)
    (fun r => by rw [hΨq, e]) fun r => iff_of_true trivial trivial
  rwa [show (fun x : (DefectObj.empty D).complex.Space => Ψ ((fun _ => 0) x)) = fun _ => 0 from
    funext fun x => isEmpty_empty.elim x] at key

variable {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f g : SurfaceWord A.data a b}

/-- Two closed balls that show the lowest and the highest unit of one picture on a box of height
`7/2`, stacked, are in normal form in this picture along a middle coordinate that reads their
sequences at the three levels. -/
theorem Presentation.exists_isNormal_stack (P : Presentation glyph) (hglyph : glyph.IsLineOrTurn)
    {X₀ W X₁ : StepSequence G f g} {u : DefectObj.empty D ⟶ P.sphere X₀ W}
    {v : DefectObj.empty D ⟶ P.sphere W X₁} {n : ℕ} {Γ : (Fin 3 → ℝ) → Mark D.Label}
    {t : ℝ × ℝ → ℝ} {η c₀ c₁ : ℝ} (hη₀ : 0 < η) (hη : η ≤ 1 / 4) (h₀ : X₀.HasMargin glyph η)
    (hW : W.HasMargin glyph η) (h₁ : X₁.HasMargin glyph η)
    (hu : IsFramedNormal u (fun x => ((P.sphereChart X₀ W).toHomeomorph x).1)
      (sphereMark glyph X₀ W) 0 ![1, 2 * n + 1, 1]
      (fun r => Γ ![r 0, r 1, max 0 (min 1 (r 2))]) univ fun _ => 0)
    (hv : IsFramedNormal v (fun x => ((P.sphereChart W X₁).toHomeomorph x).1)
      (sphereMark glyph W X₁) 0 ![1, 2 * n + 1, 1]
      (fun r => Γ ![r 0, r 1, 5 / 2 + max 0 (min 1 (r 2))]) univ fun _ => 0)
    (width : ∀ x Y Z, Γ ![x, max 0 (min (2 * n + 1) Y), Z] = Γ ![x, Y, Z])
    (across : ∀ x x' Y Z, marginClamp η x = marginClamp η x' → Γ ![x, Y, Z] = Γ ![x', Y, Z])
    (behind : ∀ x Y Z, x ≤ 0 → Γ ![x, Y, Z] = .bulk b)
    (front : ∀ x Y Z, 1 ≤ x → Γ ![x, Y, Z] = .bulk a)
    (lowLevel : ∀ x Y Z, Z ≤ 5 / 2 → Γ ![x, Y, max 0 (min 1 Z)] = Γ ![x, Y, Z])
    (highLevel : ∀ x Y Z, -3 / 2 ≤ Z → Γ ![x, Y, 5 / 2 + max 0 (min 1 Z)] = Γ ![x, Y, 5 / 2 + Z])
    (pa : IsPiecewiseAffine t) (mono : ∀ Z, StrictMono fun y => t (y, Z))
    (surj : ∀ Z, Function.Surjective fun y => t (y, Z)) (hc₀ : ∀ Z, t (0, Z) = c₀)
    (hc₁ : ∀ Z, t (1, Z) = c₁) (hlo : ∀ Z, t (η / 4, Z) ≤ 0)
    (hhi : ∀ Z, 2 * n + 1 ≤ t (1 - η / 4, Z))
    (still : ∀ y Z Z', (Z ≤ 0 ∧ Z' ≤ 0) ∨ (Z ∈ Icc 1 (5 / 2) ∧ Z' ∈ Icc 1 (5 / 2)) ∨
      (7 / 2 ≤ Z ∧ 7 / 2 ≤ Z') → t (y, Z) = t (y, Z'))
    (bottom : ∀ x y Z, Z ≤ 0 → Γ ![x, t (y, Z), Z] = X₀.drawing glyph x y)
    (middle : ∀ x y Z, Z ∈ Icc 1 (5 / 2) → Γ ![x, t (y, Z), Z] = W.drawing glyph x y)
    (top : ∀ x y Z, 7 / 2 ≤ Z → Γ ![x, t (y, Z), Z] = X₁.drawing glyph x y)
    (side : ∀ x y Z, y ≤ η ∨ 1 - η ≤ y → Γ ![x, t (y, Z), Z] = X₀.drawing glyph x y) :
    ∃ δ, IsNormal ((λ_ (𝟙_ (DefectObj D))).inv ≫ (u ⊗ₘ v) ≫ (P.vcomp X₀ W X₁).toHom) δ
      (fun x => ((P.sphereChart X₀ X₁).toHomeomorph x).1) {q | ∀ i, q i ∈ Icc (0 : ℝ) 1}
      (fun q => Γ ![q 0, t (q 1, 5 * q 2 - 3 / 4), 5 * q 2 - 3 / 4]) (fun _ => 0) ∧
      EqOn (fun q => Γ ![q 0, t (q 1, 5 * q 2 - 3 / 4), 5 * q 2 - 3 / 4])
        (sphereMark glyph X₀ X₁) cubeBoundary := by
  have hη2 : η ≤ 1 / 2 := by linarith
  have hi : IsLineCoord 1 innerCoord :=
    { pa := (IsPiecewiseAffine.id.const_mul (2 : ℝ)).sub (IsPiecewiseAffine.const _)
      mono := fun x y hxy => by simp only [innerCoord]; linarith
      surj := fun y => ⟨(y + 1 / 2) / 2, by simp only [innerCoord]; ring⟩
      zero_lt := by norm_num [innerCoord]
      lt_one := by norm_num [innerCoord] }
  have ha := isLineCoord_cellCoord hη₀ hη
  have hΓ : ∀ o Z r, Γ ![boxClamp 0 ![1, 2 * (n : ℝ) + 1, 1] r 0,
      boxClamp 0 ![1, 2 * (n : ℝ) + 1, 1] r 1, o + max 0 (min 1 Z)] =
      Γ ![r 0, r 1, o + max 0 (min 1 Z)] := fun o Z r => by
    simp only [boxClamp, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [width]
    exact across _ _ _ _ (by simp only [marginClamp]; grind)
  have hc : c₀ < 0 ∧ 2 * (n : ℝ) + 1 < c₁ :=
    ⟨(hc₀ 0).symm.trans_lt ((mono 0 (by linarith : (0 : ℝ) < η / 4)).trans_le (hlo 0)),
      ((hhi 0).trans_lt (mono 0 (by linarith : 1 - η / 4 < (1 : ℝ)))).trans_eq (hc₁ 0)⟩
  -- one ball in the common frame, with offset `o` of its level
  set cl : ℝ → ℝ := fun z => max 0 (min 1 (innerCoord z)) with hcl
  have ball : ∀ {Y₀ Y₁ : StepSequence G f g} {w : DefectObj.empty D ⟶ P.sphere Y₀ Y₁} (o : ℝ),
      IsFramedNormal w (fun x => ((P.sphereChart Y₀ Y₁).toHomeomorph x).1)
        (sphereMark glyph Y₀ Y₁) 0 ![1, 2 * n + 1, 1]
        (fun r => Γ ![r 0, r 1, o + max 0 (min 1 (r 2))]) univ (fun _ => 0) →
      (∀ x y, Γ ![x, t (y, o + 0), o + 0] = Y₀.drawing glyph x y) →
      (∀ x y, Γ ![x, t (y, o + 1), o + 1] = Y₁.drawing glyph x y) →
      (∀ x y Z, y ≤ η ∨ 1 - η ≤ y → Γ ![x, t (y, Z), Z] = Y₀.drawing glyph x y) →
      ∃ δ, IsNormal w δ (fun x => ((P.sphereChart Y₀ Y₁).toHomeomorph x).1)
        {q | ∀ i, q i ∈ Icc (0 : ℝ) 1}
        (fun q => Γ ![q 0, t (q 1, o + cl (q 2)), o + cl (q 2)]) (fun _ => 0) ∧
      EqOn (fun q => Γ ![q 0, t (q 1, o + cl (q 2)), o + cl (q 2)]) (sphereMark glyph Y₀ Y₁)
        cubeBoundary := by
    intro Y₀ Y₁ w o hw hbot htop hside
    have paτ : IsPiecewiseAffine fun p : ℝ × ℝ => t (p.1, o + cl p.2) :=
      pa.comp (IsPiecewiseAffine.fst.prodMk ((IsPiecewiseAffine.const o).add
        ((IsPiecewiseAffine.const 0).max ((IsPiecewiseAffine.const 1).min
          (hi.pa.comp IsPiecewiseAffine.snd)))))
    obtain ⟨F, hF, hFq⟩ := exists_cellFrame (W := 2 * (n : ℝ) + 1) one_pos (by positivity) one_pos
      ha hi paτ (fun z => mono (o + cl z)) (fun z => surj (o + cl z)) (fun z => hc₀ _)
        (fun z => hc₁ _) hc.1 hc.2
    have hμ : (fun q => Γ ![(F q) 0, (F q) 1, o + max 0 (min 1 ((F q) 2))]) = fun q =>
        Γ ![q 0, t (q 1, o + cl (q 2)), o + cl (q 2)] :=
      funext fun q => by
        simp only [hFq, gridPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact across _ _ _ _ (marginClamp_cellCoord hη₀.le hη _)
    have hclamp : ∀ r : Fin 3 → ℝ, (fun r : Fin 3 → ℝ => Γ ![r 0, r 1, o + max 0 (min 1 (r 2))])
        (boxClamp 0 ![1, 2 * (n : ℝ) + 1, 1] r) =
          Γ ![r 0, r 1, o + max 0 (min 1 (r 2))] := fun r => by
      simp only
      rw [show max 0 (min 1 (boxClamp 0 ![1, 2 * (n : ℝ) + 1, 1] r 2)) =
        max 0 (min 1 (r 2)) by simp [boxClamp], hΓ o (r 2) r]
    have e0 : cl 0 = 0 := by norm_num [hcl, innerCoord]
    have e1 : cl 1 = 1 := by norm_num [hcl, innerCoord]
    have hbd : EqOn (fun q => Γ ![q 0, t (q 1, o + cl (q 2)), o + cl (q 2)])
        (sphereMark glyph Y₀ Y₁) cubeBoundary := by
      refine eqOn_sphereMark_of_faces glyph Y₀ Y₁ (fun q e => behind _ _ _ e.le)
        (fun q e => front _ _ _ e.ge) (fun q e => ?_) (fun q e => ?_) (fun q e => ?_) fun q e => ?_
      · simp only [e]
        exact (hside _ _ _ (.inl hη₀.le)).trans (Y₀.drawing_of_nonpos glyph le_rfl _)
      · simp only [e]
        exact (hside _ _ _ (.inr (by linarith))).trans (Y₀.drawing_of_one_le glyph le_rfl _)
      · simp only [e, e0]
        exact hbot _ _
      · simp only [e, e1]
        exact htop _ _
    have hflat : IsFlat (η / 8) fun q =>
        Γ ![(F q) 0, (F q) 1, o + max 0 (min 1 ((F q) 2))] := by
      have := isFlat_gridPoint (A := 1) (C := 1) (n := n) (δ := η / 8) (a := cellCoord η)
        (b := innerCoord) (τ := fun p => t (p.1, o + cl p.2))
        (G := fun r => Γ ![r 0, r 1, o + max 0 (min 1 (r 2))]) hclamp
        (by linarith) ha.mono (cellCoord_nonpos hη (by linarith))
        (one_le_cellCoord hη (by linarith)) hi.mono (by simp only [innerCoord]; linarith)
        (by simp only [innerCoord]; linarith) (fun z => mono (o + cl z))
        (fun z => by rw [show 2 * (η / 8) = η / 4 by ring]; exact hlo (o + cl z))
        (fun z => by rw [show 2 * (η / 8) = η / 4 by ring]; exact hhi (o + cl z))
        fun y z z' hz => ?_
      · simpa only [hFq] using this
      · simp only [hcl, innerCoord]
        rcases hz with ⟨h, h'⟩ | ⟨h, h'⟩
        · rw [max_eq_left ((min_le_right _ _).trans (by linarith)),
            max_eq_left ((min_le_right _ _).trans (by linarith))]
        · rw [min_eq_left (by linarith), min_eq_left (by linarith)]
    obtain ⟨δ, hδ⟩ := hw.exists_isNormal hglyph hclamp hF (by linarith : 0 < η / 8) (by linarith)
      hflat (by rw [hμ]; exact hbd)
    rw [hμ] at hδ
    exact ⟨δ, hδ, hbd⟩
  obtain ⟨δ₁, hn₁, hb₁⟩ := ball 0 (by simpa using hu)
    (fun x y => bottom x y _ (by norm_num))
    (fun x y => middle x y _ ⟨by norm_num, by norm_num⟩) side
  obtain ⟨δ₂, hn₂, hb₂⟩ := ball (5 / 2) hv
    (fun x y => middle x y _ ⟨by norm_num, by norm_num⟩)
    (fun x y => top x y _ (by norm_num))
    (fun x y Z hy => (side x y Z hy).trans
      (productMark_eq_of_margin (q := ![x, y, 0]) hη₀.le hη2 h₀ hW
        (hy.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr h)))))
  -- the margins of the squeezed boxes
  have squeeze : ∀ x y Z Z' : ℝ, y ∈ Icc (0 : ℝ) 1 →
      (∀ x Y, Γ ![x, Y, Z'] = Γ ![x, Y, Z]) → t (y, Z') = t (y, Z) →
      Γ ![marginSqueeze η (1 / 2) x, t (marginSqueeze η (1 / 2) y, Z), Z] =
        Γ ![x, t (y, Z'), Z'] := fun x y Z Z' hy hΓZ ht => by
    rw [across _ x _ _ (marginClamp_marginSqueeze hη2 (by norm_num) x)]
    by_cases hy' : y ∈ Icc η (1 - η)
    · rw [marginSqueeze_of_mem hy', hΓZ, ht]
    · have hm := strictMono_marginSqueeze (η := η) (show (0 : ℝ) < 1 / 2 by norm_num)
      have e : (y ≤ η ∧ marginSqueeze η (1 / 2) y ≤ η) ∨
          (1 - η ≤ y ∧ 1 - η ≤ marginSqueeze η (1 / 2) y) := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hy'
        refine hy'.imp (fun h => ⟨h.le, ?_⟩) fun h => ⟨h.le, ?_⟩
        · exact (hm.monotone h.le).trans_eq (marginSqueeze_of_mem ⟨le_rfl, by linarith⟩)
        · exact (marginSqueeze_of_mem ⟨by linarith, le_rfl⟩).symm.trans_le (hm.monotone h.le)
      rw [side _ _ _ (e.imp And.right And.right), side _ _ _ (e.imp And.left And.left), h₀ x,
        h₀ x y, marginClamp_marginSqueeze hη2 (by norm_num)]
  have hbd : EqOn (fun q => Γ ![q 0, t (q 1, 5 * q 2 - 3 / 4), 5 * q 2 - 3 / 4])
      (sphereMark glyph X₀ X₁) cubeBoundary := by
    refine eqOn_sphereMark_of_faces glyph X₀ X₁ (fun q e => behind _ _ _ e.le)
      (fun q e => front _ _ _ e.ge) (fun q e => ?_) (fun q e => ?_)
      (fun q e => bottom _ _ _ (by rw [e]; norm_num))
      fun q e => top _ _ _ (by rw [e]; norm_num)
    · simp only [e]
      exact (side _ _ _ (.inl hη₀.le)).trans (X₀.drawing_of_nonpos glyph le_rfl _)
    · simp only [e]
      exact (side _ _ _ (.inr (by linarith))).trans (X₀.drawing_of_one_le glyph le_rfl _)
  refine (Exists.imp fun _ h => ⟨h, hbd⟩) <| P.exists_isNormal_vcompBalls hglyph hη₀ hη h₀ hW h₁ hn₁
    hb₁ hn₂ hb₂ (fun q hq => ?_)
    (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_) fun q hq => ?_
  · exact bottom _ _ _ (by linarith)
  · exact middle _ _ _ ⟨by linarith [hq.1], by linarith [hq.2]⟩
  · exact top _ _ _ (by linarith)
  · rcases hq with h | h | h
    · rw [across _ 0 _ _ (by simp only [marginClamp]; grind), behind _ _ _ le_rfl, productMark,
        h₀, show marginClamp η (q 0) = marginClamp η 0 by simp only [marginClamp]; grind, ← h₀]
      exact ((X₀.drawingAt_outside glyph _ 0).2 le_rfl).symm
    · rw [across _ 1 _ _ (by simp only [marginClamp]; grind), front _ _ _ le_rfl, productMark,
        h₀, show marginClamp η (q 0) = marginClamp η 1 by simp only [marginClamp]; grind, ← h₀]
      exact ((X₀.drawingAt_outside glyph _ 1).1 le_rfl).symm
    · exact side _ _ _ h
  · have hq₂ := hq 2
    simp only [squeezeBox_apply_zero, squeezeBox_apply_one, squeezeBox_apply_two, zero_add]
    rw [show 5 * (1 / 20 + (9 / 20 - 1 / 20) * q 2) - 3 / 4 = innerCoord (q 2) by
      simp only [innerCoord]; ring]
    have hi₂ : innerCoord (q 2) ≤ 3 / 2 := by simp only [innerCoord]; linarith [hq₂.2]
    refine squeeze _ _ _ _ (hq 1) (fun x Y => lowLevel x Y _ (by linarith)) ?_
    simp only [hcl]
    generalize innerCoord (q 2) = Z at hi₂ ⊢
    rcases le_or_gt Z 0 with h | h
    · rw [max_eq_left ((min_le_right _ _).trans h)]
      exact still _ _ _ (.inl ⟨le_rfl, h⟩)
    rcases le_or_gt 1 Z with h' | h'
    · rw [min_eq_left h', max_eq_right zero_le_one]
      exact still _ _ _ (.inr (.inl ⟨⟨le_rfl, by norm_num⟩, h', by linarith⟩))
    · rw [min_eq_right h'.le, max_eq_right h.le]
  · have hq₂ := hq 2
    simp only [squeezeBox_apply_zero, squeezeBox_apply_one, squeezeBox_apply_two]
    rw [show 5 * (11 / 20 + (19 / 20 - 11 / 20) * q 2) - 3 / 4 = 5 / 2 + innerCoord (q 2) by
      simp only [innerCoord]; ring]
    have hi₂ : -1 / 2 ≤ innerCoord (q 2) := by simp only [innerCoord]; linarith [hq₂.1]
    refine squeeze _ _ _ _ (hq 1) (fun x Y => highLevel x Y _ (by linarith)) ?_
    simp only [hcl]
    generalize innerCoord (q 2) = Z at hi₂ ⊢
    rcases le_or_gt Z 0 with h | h
    · rw [max_eq_left ((min_le_right _ _).trans h)]
      exact still _ _ _ (.inr (.inl ⟨⟨by norm_num, by norm_num⟩, by linarith, by linarith⟩))
    rcases le_or_gt 1 Z with h' | h'
    · rw [min_eq_left h', max_eq_right zero_le_one]
      exact still _ _ _ (.inr (.inr ⟨by norm_num, by linarith⟩))
    · rw [min_eq_right h'.le, max_eq_right h.le]

end DefectTQFT

end
