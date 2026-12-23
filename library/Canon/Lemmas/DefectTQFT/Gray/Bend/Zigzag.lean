/-
Both zigzags of the bends are identities.
-/
import Canon.Lemmas.DefectTQFT.Gray.Bend.Stack
import Canon.Lemmas.DefectTQFT.Gray.Bend.ZigzagMap
import Canon.Lemmas.DefectTQFT.Gray.Bend.ZigzagReading
import Canon.Lemmas.DefectTQFT.Gray.Presented

/-!
# The zigzags of the bends

A coevaluation beside a strip, stacked under an evaluation beside a strip, is in normal form in
the picture of a zigzag on the square; a prism fixed on the boundary straightens this picture, so
the composite is the ball of an identity.

## Main results

* `DefectTQFT.DualPresentation.zigzag_eq`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe w uc v u u₀

namespace GrayBordisms

variable {C : Type uc} [Category.{w} C] [MonoidalCategory C] {B : GrayBordisms.{w, uc, v, u, u₀} C}
  {a b : B.Obj} {f g : B.Hom₁ a b}

/-- Rewriting the outer ends of stacked balls. -/
theorem castBall_vcompBalls {X X' Y W W' : B.Hom₂ f g} (hX : X = X') (hW : W = W')
    (p : 𝟙_ C ⟶ B.sphere X Y) (q : 𝟙_ C ⟶ B.sphere Y W) :
    B.castBall hX hW (B.vcompBalls p q) =
      B.vcompBalls (B.castBall hX rfl p) (B.castBall rfl hW q) := by
  subst hX hW
  simp [castBall]

/-- Rewriting twice is rewriting once. -/
theorem castBall_castBall {X X' X'' Y Y' Y'' : B.Hom₂ f g} (hX : X = X') (hY : Y = Y')
    (hX' : X' = X'') (hY' : Y' = Y'') (p : 𝟙_ C ⟶ B.sphere X Y) :
    B.castBall hX' hY' (B.castBall hX hY p) = B.castBall (hX.trans hX') (hY.trans hY') p := by
  subst hX hY hX' hY'
  simp [castBall]

end GrayBordisms

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f g : SurfaceWord A.data a b}

/-- Rewriting the ends of a closed ball keeps its framed normal form. -/
theorem Presentation.isFramedNormal_castBall (P : Presentation glyph)
    {X X' Y Y' : StepSequence G f g}
    (hX : X = X') (hY : Y = Y') {u : DefectObj.empty D ⟶ P.sphere X Y} {lo hi : Fin 3 → ℝ}
    {Γ : (Fin 3 → ℝ) → Mark D.Label}
    (h : IsFramedNormal u (fun x => ((P.sphereChart X Y).toHomeomorph x).1)
      (sphereMark glyph X Y) lo hi Γ univ fun _ => 0) :
    IsFramedNormal (P.grayBordisms.castBall hX hY u)
      (fun x => ((P.sphereChart X' Y').toHomeomorph x).1) (sphereMark glyph X' Y') lo hi Γ univ
      fun _ => 0 := by
  subst hX hY
  rwa [show P.grayBordisms.castBall (rfl : X = X) (rfl : Y = Y) u = u by
    simp [GrayBordisms.castBall]; exact Category.comp_id u]

/-- A product only sees the nearest point of the cube. -/
theorem productMark_boxClamp (X : StepSequence G f g) (r : Fin 3 → ℝ) :
    productMark glyph X (boxClamp 0 1 r) = productMark glyph X r :=
  X.drawing_clamp glyph _ _

/-- Two cells side by side only see the nearest point of their box. -/
theorem besideMark_boxClamp {Γ₀ Γ₁ : (Fin 3 → ℝ) → Mark D.Label}
    (h₀ : ∀ r, Γ₀ (boxClamp 0 1 r) = Γ₀ r) (h₁ : ∀ r, Γ₁ (boxClamp 0 1 r) = Γ₁ r)
    (r : Fin 3 → ℝ) :
    besideMark 1 0 Γ₀ Γ₁ (boxClamp 0 ![1, 3, 1] r) = besideMark 1 0 Γ₀ Γ₁ r := by
  have data : ∀ Γ : (Fin 3 → ℝ) → Mark D.Label, (∀ r, Γ (boxClamp 0 1 r) = Γ r) →
      IsCellData (1 : Fin 3 → ℝ) Γ univ
        (fun _ : (DefectObj.empty D).complex.Space => (0 : Fin 3 → ℝ)) := fun Γ c =>
    ⟨c, fun r hr => absurd (mem_univ r) hr, fun x => isEmpty_empty.elim x⟩
  exact ((data Γ₁ h₁).beside (data Γ₀ h₀) (i := 1) (n := 0) (m := 0) (hi := ![1, 3, 1])
    (by simp) (by simp) (by norm_num) (fun j hj => by fin_cases j <;> simp at hj ⊢)
    fun j hj => by fin_cases j <;> simp at hj ⊢).cell r

/-- A closed ball pictured in a picture to which a prism fixed outside the square carries the
product is the ball of an identity. -/
theorem Presentation.eq_idBall_of_prism (P : Presentation glyph) (hglyph : glyph.IsLineOrTurn)
    {X : StepSequence G f g} {η δ : ℝ} (hη₀ : 0 < η) (hη : η ≤ 1 / 4) (hX : X.HasMargin glyph η)
    {w : DefectObj.empty D ⟶ P.sphere X X} {μ : (Fin 3 → ℝ) → Mark D.Label}
    (hw : IsNormal w δ (fun x => ((P.sphereChart X X).toHomeomorph x).1)
      {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} μ fun _ => 0)
    (hb : EqOn μ (sphereMark glyph X X) cubeBoundary) {Q : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hfix : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → Q p = p)
    (hQ : KeepsMarks (planePrism Q) {q | (q 1, q 2) ∈ {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1}}
      (productMark glyph X) μ) : w = (P.idBall X).toHom := by
  have hn := isNormal_of_idBall hglyph (P.idBall_isBall X) hX hη (δ := η / 2) (half_pos hη₀)
    (by linarith) (fun _ => (0 : Fin 3 → ℝ))
  rw [piercedCube_empty] at hn
  have hstay : ∀ {R : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)},
      (∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → R p = p) →
      IsCubeMap (planePrism R) := fun {R} hR => by
    have face : ∀ q : Fin 3 → ℝ, q 1 ∉ Ioo (0 : ℝ) 1 ∨ q 2 ∉ Ioo (0 : ℝ) 1 →
        planePrism R q = q := fun q hq => by
      show ![q 0, (R (q 1, q 2)).1, (R (q 1, q 2)).2] = q
      rw [hR (q 1, q 2) hq]
      funext i; fin_cases i <;> rfl
    refine ⟨fun q hq => ?_, fun q _ i e => ?_, fun q _ i e => ?_⟩
    · have hsq := (mem_square_of_fixed hR (p := (q 1, q 2))).2
        ⟨⟨hq.1 1, hq.2 1⟩, hq.1 2, hq.2 2⟩
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
      exacts [hq.1 0, hsq.1.1, hsq.2.1, hq.2 0, hsq.1.2, hsq.2.2]
    all_goals fin_cases i
    · exact e
    · exact (congrFun (face q (.inl fun h => h.1.ne' e)) 1).trans e
    · exact (congrFun (face q (.inr fun h => h.1.ne' e)) 2).trans e
    · exact e
    · exact (congrFun (face q (.inl fun h => h.2.ne e)) 1).trans e
    · exact (congrFun (face q (.inr fun h => h.2.ne e)) 2).trans e
  have hfix' : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → Q.symm p = p := fun p hp =>
    Q.symm_apply_eq.2 (hfix p hp).symm
  have hc : IsCubeMap (planePrism Q) := hstay hfix
  have hc' : IsCubeMap (planePrism Q).symm := hstay hfix'
  refine (hn.eq_of_map hw (hQ.mono fun q hq => hq 1) ?_ hc hc' ?_ ?_ fun x => ?_).symm
  · refine subset_antisymm (image_subset_iff.2 fun q hq => ?_) fun q hq =>
      ⟨(planePrism Q).symm q, ?_, (planePrism Q).apply_symm_apply q⟩
    · have := hc.mapsTo ⟨fun i => (hq i).1, fun i => (hq i).2⟩
      exact fun i => ⟨this.1 i, this.2 i⟩
    · have := hc'.mapsTo ⟨fun i => (hq i).1, fun i => (hq i).2⟩
      exact fun i => ⟨this.1 i, this.2 i⟩
  · intro k q _ q' _ e j hj
    have e' : (q' 1, q' 2) = (q 1, q 2) := Prod.ext (e 1 (by decide)) (e 2 (by decide))
    show ![q' 0, (Q (q' 1, q' 2)).1, (Q (q' 1, q' 2)).2] j =
      ![q 0, (Q (q 1, q 2)).1, (Q (q 1, q 2)).2] j
    rw [e']
    fin_cases j <;> simp at hj ⊢
  · intro p hp
    have hp' := mem_cubeBoundary_iff_mem_cubeFrontier.2 hp
    have := eqOn_heightSwitch hX hX hη₀.le (by linarith : η ≤ 1 / 2) (le_refl (0 : ℝ)) one_pos hp'
    rw [heightSwitch_self] at this
    exact congrArg Mark.stratum (this.trans (hb hp').symm)
  · exact isEmpty_empty.elim x

section Readings

variable {X : FoldedSequence f g} {θ η : ℝ} (hX : StepSequence.HasMargin FoldedLabel.glyph θ X)
  (hη : 0 < η) (hηθ : 3 * η ≤ θ) (hθ : θ ≤ 1 / 4)
include hX hη hηθ hθ

/-- The readings of a zigzag and of a mirrored zigzag at the bottom, at the top and at the
sides. -/
theorem zigzagMark_read (x y Z : ℝ) (h : Z ≤ 0 ∨ 7 / 2 ≤ Z ∨ y ≤ η ∨ 1 - η ≤ y) :
    zigzagMark (X.drawing FoldedLabel.glyph) ![x, zigzagCoord (4 / η) θ (y, Z), Z] =
        X.drawing FoldedLabel.glyph x y ∧
      mirrorZigzagMark (X.drawing FoldedLabel.glyph)
          ![x, 3 - zigzagCoord (4 / η) θ (1 - y, Z), Z] =
        StepSequence.drawing FoldedLabel.glyph (FoldedSequence.dagger X) x y := by
  obtain ⟨hc, hrev⟩ := drawing_margin_plain hX (by linarith) (by linarith)
  have key : ∀ u, Z ≤ 0 ∨ 7 / 2 ≤ Z ∨ u ≤ η ∨ 1 - η ≤ u →
      marginClamp θ (zigzagHeight (3 / 2) (zigzagCoord (4 / η) θ (u, Z))
        (max 0 (min (7 / 2) Z))) = marginClamp θ u ∧
      (marginClamp θ u ∈ Ioo θ (1 - θ) → zigzagCoord (4 / η) θ (u, Z) ∉ Icc 1 2) := by
    intro u hu
    rcases hu with hu | hu | hu
    · obtain ⟨e, k⟩ := zigzag_read_bottom hη hηθ hθ (y := u) hu
      exact ⟨e, fun h h' => absurd h'.2 (k h).not_ge⟩
    · obtain ⟨e, k⟩ := zigzag_read_top hη hηθ hθ (y := u) hu
      exact ⟨e, fun h h' => absurd h'.1 (k h).not_ge⟩
    obtain ⟨e, k⟩ := zigzag_read (ρ := fun v => v) (y := u) (Z := Z) hη hηθ hθ
      (fun v hv => by linarith) (fun v hv => by linarith) fun hu' Y hY => by
        subst hY
        rcases hu with hu | hu
        · rw [marginClamp_zigzag_low hη hηθ hθ hu, marginClamp_eq_low (by linarith : u ≤ θ)]
        · rw [marginClamp_zigzag_high hη hηθ hθ hu (by linarith [hu'.2]),
            marginClamp_eq_high hθ (by linarith : 1 - θ ≤ u)]
    refine ⟨e, fun h => absurd h fun h => ?_⟩
    rcases hu with hu | hu
    · exact absurd h.1 (by rw [marginClamp_eq_low (by linarith : u ≤ θ)]; exact lt_irrefl θ)
    · exact absurd h.2 (by
        rw [marginClamp_eq_high hθ (by linarith : 1 - θ ≤ u)]; exact lt_irrefl _)
  constructor
  · refine (levelMark_congr (by linarith) hc hrev (r' := Prod.fst) (up' := univ)
      (q' := ![x, y, 0]) (fun _ => by simp) ?_ fun hm => ?_).trans ?_
    · simpa using (key y h).1
    · have := (key y h).2 (by simpa [(key y h).1] using hm)
      simp only [Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_zero, mem_univ, iff_true,
        mem_ofPred_eq]
      exact fun h' => this (Ioo_subset_Icc_self h')
    · exact levelMark_of_mem (mem_univ _)
  · have h' : Z ≤ 0 ∨ 7 / 2 ≤ Z ∨ 1 - y ≤ η ∨ 1 - η ≤ 1 - y := by
      rcases h with h | h | h | h
      exacts [.inl h, .inr (.inl h), .inr (.inr (.inr (by linarith))),
        .inr (.inr (.inl (by linarith)))]
    refine (levelMark_congr (by linarith) hc hrev (r' := fun p => 1 - p.1) (up' := ∅)
      (q' := ![x, y, 0]) (fun _ => by simp) ?_ fun hm => ?_).trans ?_
    · simpa using (key _ h').1
    · have := (key _ h').2 (by simpa [(key _ h').1] using hm)
      simp only [Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_zero, mem_empty_iff_false,
        iff_false, mem_ofPred_eq]
      exact fun h' => this ⟨by linarith [h'.2], by linarith [h'.1]⟩
    · exact (congrFun (productMark_dagger_eq_levelMark (X := X)) ![x, y, 0]).symm

/-- The readings of a zigzag and of a mirrored zigzag in between. -/
theorem zigzagMark_read_middle (x y Z : ℝ) (hZ : Z ∈ Icc (1 : ℝ) (5 / 2)) :
    zigzagMark (X.drawing FoldedLabel.glyph) ![x, zigzagCoord (4 / η) θ (y, Z), Z] =
        (StepSequence.comp X (StepSequence.comp (FoldedSequence.dagger X) X)).drawing
          FoldedLabel.glyph x y ∧
      mirrorZigzagMark (X.drawing FoldedLabel.glyph)
          ![x, 3 - zigzagCoord (4 / η) θ (1 - y, Z), Z] =
        (StepSequence.comp (FoldedSequence.dagger X)
          (StepSequence.comp X (FoldedSequence.dagger X))).drawing FoldedLabel.glyph x y := by
  obtain ⟨hc, hrev⟩ := drawing_margin_plain hX (by linarith) (by linarith)
  have eZ : max (0 : ℝ) (min (7 / 2) 1) = 1 := by norm_num
  have key := fun u => zigzag_read_middle hη hηθ hθ (y := u) hZ
  rw [drawing_zigzag_middle, drawing_mirrorZigzag_middle]
  constructor
  · refine levelMark_congr (by linarith) hc hrev (fun _ => by simp) ?_ fun hm => ?_
    · simpa [eZ] using (key y).1
    · simp [(key y).2 (by simpa [(key y).1] using hm)]
  · refine levelMark_congr (by linarith) hc hrev (fun _ => by simp) ?_ fun hm => ?_
    · have e : (3 : ℝ) - 3 * y = 3 * (1 - y) := by ring
      simpa [eZ, e] using (key (1 - y)).1
    · have hm' := (key (1 - y)).2 (by simpa [(key (1 - y)).1] using hm)
      simp [hm']
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

end Readings

/-- A zigzag and a mirrored zigzag only see the nearest middle coordinate of their strip, do not
see the margins across, and show bulks beyond them. -/
theorem zigzagMark_properties {X : FoldedSequence f g} {θ : ℝ}
    (hX : StepSequence.HasMargin FoldedLabel.glyph θ X) (hθ₀ : 0 < θ) (hθ : θ ≤ 1 / 4)
    {Γ : (Fin 3 → ℝ) → Mark D.Label}
    (hΓ : Γ = zigzagMark (X.drawing FoldedLabel.glyph) ∨
      Γ = mirrorZigzagMark (X.drawing FoldedLabel.glyph)) :
    (∀ x Y Z, Γ ![x, max 0 (min (2 * ((1 : ℕ) : ℝ) + 1) Y), Z] = Γ ![x, Y, Z]) ∧
    (∀ η ≤ θ, ∀ x x' Y Z, marginClamp η x = marginClamp η x' → Γ ![x, Y, Z] = Γ ![x', Y, Z]) ∧
    (∀ x Y Z, x ≤ 0 → Γ ![x, Y, Z] = .bulk b) ∧ (∀ x Y Z, 1 ≤ x → Γ ![x, Y, Z] = .bulk a) ∧
    (∀ x Y Z, Z ≤ 5 / 2 → Γ ![x, Y, max 0 (min 1 Z)] = Γ ![x, Y, Z]) ∧
    ∀ x Y Z, -3 / 2 ≤ Z → Γ ![x, Y, 5 / 2 + max 0 (min 1 Z)] = Γ ![x, Y, 5 / 2 + Z] := by
  obtain ⟨hc, hrev⟩ := drawing_margin_plain hX hθ₀.le (by linarith)
  have height : ∀ Y Z, marginClamp θ (zigzagHeight (3 / 2) (max 0 (min 3 Y))
      (max 0 (min (7 / 2) Z))) =
      marginClamp θ (zigzagHeight (3 / 2) Y (max 0 (min (7 / 2) Z))) := fun Y Z => by
    have hL : zigzagLevel (3 / 2) (max 0 (min (7 / 2) Z)) ≤ 2 := by
      simp only [zigzagLevel]; grind
    have hL₀ : 0 ≤ zigzagLevel (3 / 2) (max 0 (min (7 / 2) Z)) := by
      simp only [zigzagLevel]; grind
    simp only [zigzagHeight]
    generalize zigzagLevel (3 / 2) (max 0 (min (7 / 2) Z)) = L at hL hL₀
    rcases lt_or_ge Y 0 with h | h
    · rw [max_eq_left ((min_le_right _ _).trans h.le)]
      rw [marginClamp_eq_low, marginClamp_eq_low]
      · exact max_le ((min_le_left _ _).trans (by linarith))
          (by linarith [max_le (zero_le_two (α := ℝ)) (by linarith : L - 1 ≤ 2)])
      · exact max_le ((min_le_left _ _).trans hθ₀.le)
          (by linarith [max_le (zero_le_two (α := ℝ)) (by linarith : L - 1 ≤ 2)])
    rcases le_or_gt Y 3 with h' | h'
    · rw [min_eq_right h', max_eq_right h]
    · rw [min_eq_left h'.le, max_eq_right (by norm_num : (0 : ℝ) ≤ 3),
        marginClamp_eq_high hθ (le_max_of_le_right (by linarith [le_max_left (0 : ℝ) (L - 1)])),
        marginClamp_eq_high hθ (le_max_of_le_right (by linarith [le_max_left (0 : ℝ) (L - 1)]))]
  have e3 : (2 * ((1 : ℕ) : ℝ) + 1) = 3 := by norm_num
  have em : ∀ Y : ℝ, (3 : ℝ) - max 0 (min 3 Y) = max 0 (min 3 (3 - Y)) := fun Y => by grind
  have mem₁ : ∀ Y : ℝ, (max 0 (min 3 Y) ∈ Ioo (1 : ℝ) 2 ↔ Y ∈ Ioo (1 : ℝ) 2) ∧
      (max 0 (min 3 Y) ∈ Icc (1 : ℝ) 2 ↔ Y ∈ Icc (1 : ℝ) 2) := fun Y => by
    simp only [mem_Ioo, mem_Icc]; grind
  refine ⟨fun x Y Z => ?_, fun η hη x x' Y Z e => ?_, fun x Y Z h => ?_, fun x Y Z h => ?_,
    fun x Y Z h => ?_, fun x Y Z h => ?_⟩
  · rw [e3]
    rcases hΓ with rfl | rfl
    · exact levelMark_congr (by linarith) hc hrev (fun _ => by simp) (by simpa using height Y Z)
        fun _ => not_congr (mem₁ Y).1
    · exact levelMark_congr (by linarith) hc hrev (fun _ => by simp)
        (by simpa [em] using height (3 - Y) Z) fun _ => (mem₁ Y).2
  · have hx : ∀ v, X.drawing FoldedLabel.glyph x v = X.drawing FoldedLabel.glyph x' v := fun v => by
      rw [hX x, hX x' v, show marginClamp θ x = marginClamp θ x' by
        simp only [marginClamp] at e ⊢; grind]
    rcases hΓ with rfl | rfl <;> simp [zigzagMark, mirrorZigzagMark, levelMark, hx]
  · have hx : ∀ v, X.drawing FoldedLabel.glyph x v = .bulk b := fun v =>
      (X.drawingAt_outside FoldedLabel.glyph _ x).2 h
    rcases hΓ with rfl | rfl <;>
      simp [zigzagMark, mirrorZigzagMark, levelMark, hx, Mark.reverseLine]
  · have hx : ∀ v, X.drawing FoldedLabel.glyph x v = .bulk a := fun v =>
      (X.drawingAt_outside FoldedLabel.glyph _ x).1 h
    rcases hΓ with rfl | rfl <;>
      simp [zigzagMark, mirrorZigzagMark, levelMark, hx, Mark.reverseLine]
  · have e : ∀ Y, zigzagHeight (3 / 2) Y (max 0 (min (7 / 2) (max 0 (min 1 Z)))) =
        zigzagHeight (3 / 2) Y (max 0 (min (7 / 2) Z)) := fun Y => by
      simp only [zigzagHeight]
      rw [zigzagLevel_clamp_low h, zigzagLevel_clamp_low
        ((max_le zero_le_one (min_le_left _ _)).trans (by norm_num))]
      rw [show max 0 (min 1 (max 0 (min 1 Z))) = max 0 (min 1 Z) by grind]
    rcases hΓ with rfl | rfl <;> simp [zigzagMark, mirrorZigzagMark, levelMark, e]
  · have e : ∀ Y, zigzagHeight (3 / 2) Y (max 0 (min (7 / 2) (5 / 2 + max 0 (min 1 Z)))) =
        zigzagHeight (3 / 2) Y (max 0 (min (7 / 2) (5 / 2 + Z))) := fun Y => by
      simp only [zigzagHeight]
      rw [zigzagLevel_clamp_high h, zigzagLevel_clamp_high
        ((by norm_num : (-3 / 2 : ℝ) ≤ 0).trans (le_max_left _ _))]
      rw [show max 0 (min 1 (max 0 (min 1 Z))) = max 0 (min 1 Z) by grind]
    rcases hΓ with rfl | rfl <;> simp [zigzagMark, mirrorZigzagMark, levelMark, e]

/-- The lines of a diagram in the strip of levels are finitely many points, none at its ends. -/
theorem drawing_strip_lines {X : FoldedSequence f g} {θ : ℝ}
    (hX : StepSequence.HasMargin FoldedLabel.glyph θ X) (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 1 / 2) :
    {p : ℝ × ℝ | (X.drawing FoldedLabel.glyph p.1 p.2).stratum.1 = 1 ∧
        p.2 ∈ Icc θ (1 - θ)}.Finite ∧
      ∀ x, (X.drawing FoldedLabel.glyph x θ).stratum.1 ≠ 1 ∧
        (X.drawing FoldedLabel.glyph x (1 - θ)).stratum.1 ≠ 1 := by
  obtain ⟨hc, -⟩ := drawing_margin_plain hX hθ₀ hθ
  refine ⟨((X.isRegularPicture FoldedLabel.glyph FoldedLabel.isLineOrTurn_glyph).finite_line 0
    |>.image fun q => (q 0, q 1)).subset fun p hp => ⟨![p.1, p.2, 0], ⟨trivial, rfl, hp.1⟩, rfl⟩,
    fun x => ⟨?_, ?_⟩⟩
  · rw [show θ = marginClamp θ 0 by simp only [marginClamp]; grind, hc]
    exact (drawing_plain X (.inr (by simp))).1
  · rw [show 1 - θ = marginClamp θ 1 by simp only [marginClamp]; grind, hc]
    exact (drawing_plain X (.inr (by simp))).1

/-- The middle coordinate of a zigzag has the properties needed to stack. -/
theorem zigzagCoord_properties {θ η : ℝ} (hη : 0 < η) (hηθ : 3 * η ≤ θ) (hθ : θ ≤ 1 / 4) :
    IsPiecewiseAffine (zigzagCoord (4 / η) θ) ∧
    (∀ Z, StrictMono fun y => zigzagCoord (4 / η) θ (y, Z)) ∧
    (∀ Z, Function.Surjective fun y => zigzagCoord (4 / η) θ (y, Z)) ∧
    (∀ Z, zigzagCoord (4 / η) θ (0, Z) = -1 ∧ zigzagCoord (4 / η) θ (1, Z) = 4) ∧
    (∀ Z, zigzagCoord (4 / η) θ (η / 4, Z) ≤ 0 ∧ 3 ≤ zigzagCoord (4 / η) θ (1 - η / 4, Z)) ∧
    ∀ y Z Z', (Z ≤ 0 ∧ Z' ≤ 0) ∨ (Z ∈ Icc 1 (5 / 2) ∧ Z' ∈ Icc 1 (5 / 2)) ∨
      (7 / 2 ≤ Z ∧ 7 / 2 ≤ Z') → zigzagCoord (4 / η) θ (y, Z) = zigzagCoord (4 / η) θ (y, Z') := by
  have hK : (5 : ℝ) ≤ 4 / η := by rw [le_div_iff₀ hη]; linarith
  have hK0 : (0 : ℝ) < 4 / η := by linarith
  have out := fun y Z (h : y ≤ 0 ∨ 1 ≤ y) => (zigzagCoord_outside (θ := θ) (Z := Z) hK h).2
  refine ⟨isPiecewiseAffine_zigzagCoord _ _, strictMono_zigzagCoord hK0 θ, fun Z => ?_,
    fun Z => ⟨?_, ?_⟩, fun Z => ⟨?_, ?_⟩, fun y Z Z' h => ?_⟩
  · refine surjective_of_ramps hK0 ((isPiecewiseAffine_zigzagCoord _ _).continuous.comp
      (continuous_id.prodMk continuous_const : Continuous fun y => (y, Z))) fun y =>
      ⟨fun h => ?_, fun h => ?_⟩
    · simp only [out y Z (.inl h), if_pos h]
    · simp only [out y Z (.inr h), if_neg (by linarith : ¬y ≤ 0)]
  · rw [out 0 Z (.inl le_rfl), if_pos le_rfl]; ring
  · rw [out 1 Z (.inr le_rfl), if_neg (by norm_num)]; ring
  · refine (min_le_left _ _).trans_eq ?_
    field_simp
    ring
  · have e : 4 / η * (η / 4) = 1 := by field_simp
    refine le_min ?_ (le_max_of_le_left ?_) <;> nlinarith
  · have hc : max 0 (min 1 y) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hθ₀ : 0 < θ := by linarith
    simp only [zigzagCoord]
    rcases h with ⟨h, h'⟩ | ⟨⟨h, h₂⟩, h', h₂'⟩ | ⟨h, h'⟩
    · rw [zigzagShift_bottom hc hθ₀ h, zigzagShift_bottom hc hθ₀ h']
    · rw [zigzagShift_middle hc hθ₀ ⟨by linarith, by linarith⟩,
        zigzagShift_middle hc hθ₀ ⟨by linarith, by linarith⟩]
    · rw [zigzagShift_top hc hθ₀ (by linarith) h, zigzagShift_top hc hθ₀ (by linarith) h']

variable (P : DualPresentation A)

/-- A valley beside a strip under a strip beside an arch is the ball of an identity. -/
theorem DualPresentation.zigzag_eq {f g : SurfaceWord A.data a b} (X : FoldedSequence f g)
    (e : StepSequence.comp (StepSequence.comp X (FoldedSequence.dagger X)) X =
      StepSequence.comp X (StepSequence.comp (FoldedSequence.dagger X) X))
    (e₀ : StepSequence.comp X .nil = X) (e₁ : StepSequence.comp .nil X = X) :
    P.dualGrayBordisms.castBall e₀ e₁ (P.dualGrayBordisms.vcompBalls
      (P.dualGrayBordisms.hcompBalls (P.dualGrayBordisms.idBall X) (P.dualGrayBordisms.coevBall X))
      (P.dualGrayBordisms.castBall e rfl (P.dualGrayBordisms.hcompBalls
        (P.dualGrayBordisms.evBall X) (P.dualGrayBordisms.idBall X)))) =
      P.dualGrayBordisms.idBall X := by
  have hg : (FoldedLabel.glyph (A := A)).IsLineOrTurn := FoldedLabel.isLineOrTurn_glyph
  obtain ⟨ξ, hξ, hξ₄, hX⟩ := X.exists_margin FoldedLabel.glyph
  obtain ⟨θ, hθ₀, hθ, hθξ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ θ ≤ ξ := ⟨ξ, hξ, hξ₄, le_rfl⟩
  obtain ⟨η₁, hη₁, -, hcoev⟩ := P.exists_isFrameNormal_coevBall X
  obtain ⟨η₂, hη₂, -, hev⟩ := P.exists_isFrameNormal_evBall X
  obtain ⟨ξ₁, hξ₁, -, hV⟩ :=
    (StepSequence.comp (FoldedSequence.dagger X) X).exists_margin FoldedLabel.glyph
  obtain ⟨ξ₂, hξ₂, -, hA⟩ :=
    (StepSequence.comp X (FoldedSequence.dagger X)).exists_margin FoldedLabel.glyph
  obtain ⟨ξ₃, hξ₃, -, hW⟩ :=
    (StepSequence.comp X (StepSequence.comp (FoldedSequence.dagger X) X)).exists_margin
      FoldedLabel.glyph
  obtain ⟨ξ₄, hξ₄', -, hg₀⟩ := (StepSequence.nil (G := FoldedLabel) (f := g)).exists_margin
    FoldedLabel.glyph
  obtain ⟨ξ₅, hξ₅, -, hf₀⟩ := (StepSequence.nil (G := FoldedLabel) (f := f)).exists_margin
    FoldedLabel.glyph
  obtain ⟨η, hη, hηθ, l₁, l₂, l₃, l₄, l₅, l₆, l₇⟩ : ∃ η : ℝ, 0 < η ∧ 3 * η ≤ θ ∧ η ≤ η₁ ∧
      η ≤ η₂ ∧ η ≤ ξ₁ ∧ η ≤ ξ₂ ∧ η ≤ ξ₃ ∧ η ≤ ξ₄ ∧ η ≤ ξ₅ := by
    refine ⟨min (θ / 3) (min η₁ (min η₂ (min ξ₁ (min ξ₂ (min ξ₃ (min ξ₄ ξ₅)))))),
      by simp only [lt_min_iff]; exact ⟨by linarith, hη₁, hη₂, hξ₁, hξ₂, hξ₃, hξ₄', hξ₅⟩,
      by linarith [min_le_left (θ / 3) (min η₁ (min η₂ (min ξ₁ (min ξ₂ (min ξ₃ (min ξ₄ ξ₅))))))],
      ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [min_le_iff, le_refl, true_or, or_true]
  have hη₄ : η ≤ 1 / 4 := by linarith
  have hXθ := hX θ hθξ
  have hXη := hX η (by linarith)
  have idc := fun F hF hFη => P.toPresentation.isFrameNormal_idBall_margin hg X hη hη₄ hXη
    (F := F) hF hFη fun _ => 0
  have hu := P.toPresentation.isFramedNormal_hcompBalls hg hη hη₄ hXη hXη (hg₀ η l₆) (hV η l₃)
    (productMark_boxClamp X) (coevMark_clamp X) idc
    (fun F hF hFη => hcoev η hη l₁ F hF hFη fun _ => 0)
  have hv := P.toPresentation.isFramedNormal_hcompBalls hg hη hη₄ (hA η l₄) (hf₀ η l₇) hXη hXη
    (evMark_clamp X) (productMark_boxClamp X)
    (fun F hF hFη => hev η hη l₂ F hF hFη fun _ => 0) idc
  have hv' := P.toPresentation.isFramedNormal_castBall e e₁ hv
  have hbw := strictMono_bendWidth hθ₀ hθ
  have hbs : Function.Surjective (bendWidth θ) := fun v => mem_range_of_exists_le_of_exists_ge
    (isPiecewiseAffine_bendWidth θ).continuous
    ⟨min v 0, ((bendWidth_cases hθ₀ hθ _).1 (min_le_right _ _)).trans_le (min_le_left _ _)⟩
    ⟨max v (2 + θ), (le_max_left _ _).trans
      ((bendWidth_cases hθ₀ hθ _).2.2.1 (le_max_right _ _)).ge⟩
  set Γ := zigzagMark (X.drawing FoldedLabel.glyph) with hΓ
  obtain ⟨width, across, behind, front, lowLevel, highLevel⟩ :=
    zigzagMark_properties hXθ hθ₀ hθ (Γ := Γ) (.inl rfl)
  have e4 : bendWidth θ (3 + 1) = 4 :=
    ((bendWidth_cases hθ₀ hθ _).2.2.1 (by linarith)).trans (by ring)
  have e1 : bendWidth θ (-1) = -1 := (bendWidth_cases hθ₀ hθ _).1 (by norm_num)
  have hu' := IsFramedNormal.widen hu (Γ' := fun r => Γ ![r 0, r 1, max 0 (min 1 (r 2))])
    (W' := 2 * ((1 : ℕ) : ℝ) + 1) (isPiecewiseAffine_bendWidth θ) hbw hbs (by norm_num)
    (by rw [e1]; norm_num) (by rw [e4]; norm_num)
    (besideMark_boxClamp (coevMark_clamp X) (productMark_boxClamp X))
    fun r => by simpa [bendRise] using (besideMark_valley_strip hXθ hθ₀ hθ r).symm
  have hv'' := IsFramedNormal.widen hv' (H := fun y => 3 - bendWidth θ (3 - y))
    (Γ' := fun r => Γ ![r 0, r 1, 5 / 2 + max 0 (min 1 (r 2))])
    (W' := 2 * ((1 : ℕ) : ℝ) + 1)
    ((IsPiecewiseAffine.const 3).sub ((isPiecewiseAffine_bendWidth θ).comp
      ((IsPiecewiseAffine.const 3).sub IsPiecewiseAffine.id)))
    (fun x y h => by have := hbw (show 3 - y < 3 - x by linarith); simp only; linarith)
    (fun v => by obtain ⟨u, hu⟩ := hbs (3 - v); exact ⟨3 - u, by simp [hu]⟩) (by norm_num)
    (by rw [show (3 : ℝ) - -1 = 3 + 1 by norm_num, e4]; norm_num)
    (by rw [show (3 : ℝ) - (3 + 1) = -1 by norm_num, e1]; norm_num)
    (besideMark_boxClamp (productMark_boxClamp X) (evMark_clamp X))
    fun r => by simpa [bendRise] using (besideMark_strip_arch hXθ hθ₀ hθ r).symm
  obtain ⟨pa, mono, surj, ends, near, still⟩ := zigzagCoord_properties hη hηθ hθ
  obtain ⟨δ, hn, hb⟩ := P.toPresentation.exists_isNormal_stack hg (t := zigzagCoord (4 / η) θ)
    (η := η) (X₀ := X) (X₁ := X) hη hη₄ hXη (hW η l₅) hXη hu' hv'' width
    (across η (by linarith)) behind front lowLevel highLevel pa mono surj
    (fun Z => (ends Z).1) (fun Z => (ends Z).2) (fun Z => (near Z).1)
    (fun Z => le_of_eq_of_le (by norm_num) (near Z).2) still
    (fun x y Z h => (zigzagMark_read hXθ hη hηθ hθ x y Z (.inl h)).1)
    (fun x y Z h => (zigzagMark_read_middle hXθ hη hηθ hθ x y Z h).1)
    (fun x y Z h => (zigzagMark_read hXθ hη hηθ hθ x y Z (.inr (.inl h))).1)
    fun x y Z h => (zigzagMark_read hXθ hη hηθ hθ x y Z (.inr (.inr h))).1
  obtain ⟨hfin, hedge⟩ := drawing_strip_lines hXθ hθ₀.le (by linarith)
  obtain ⟨Q, hfix, hQ⟩ := exists_keepsMarks_zigzag hη hηθ hθ
    (drawing_margin_plain hXθ hθ₀.le (by linarith)).1 hfin hedge
  rw [← productMark_eq_levelMark] at hQ
  refine (GrayBordisms.castBall_vcompBalls _ _ _ _).trans ((congrArg₂ _ ?_ ?_).trans
    (P.toPresentation.eq_idBall_of_prism hg hη hη₄ hXη hn hb hfix hQ))
  · exact Category.comp_id _
  · exact GrayBordisms.castBall_castBall _ _ _ _ _

end DefectTQFT

end
