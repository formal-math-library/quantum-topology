import Canon.Lemmas.DefectTQFT.Gray.Drawing.SphereFlat

/-!
# Movies with switches

Parallel sequences are shown one above the other by switching the drawing at given heights. As
all of them look alike in the margins of the first two coordinates, such a movie is a regular
flat picture wherever the switches stay inside holes, and shows on the boundary of the cube the
sphere of the first and the last sequence.

## Main definitions and results

* `DefectTQFT.heightSwitch`, `DefectTQFT.StepSequence.HasMargin`.
* `DefectTQFT.productMark_eq_of_margin`: in a margin all parallel sequences look alike.
* `DefectTQFT.productMark_ne_crease_of_margin`: and show no crease there.
* `DefectTQFT.sphereMark_eq_heightSwitch`: a switch shows the sphere of its two sides.
-/

noncomputable section

open Set

namespace DefectTQFT

universe u

/-- The picture `μ` up to the height `s` and `ν` above it. -/
def heightSwitch {α : Type*} (s : ℝ) (μ ν : (Fin 3 → ℝ) → α) (q : Fin 3 → ℝ) : α :=
  if q 2 ≤ s then μ q else ν q

section Switch

variable {α : Type*} {s : ℝ} {μ ν : (Fin 3 → ℝ) → α} {q : Fin 3 → ℝ}

/-- Up to the switch the first picture is shown. -/
theorem heightSwitch_of_le (h : q 2 ≤ s) : heightSwitch s μ ν q = μ q := if_pos h

/-- Above the switch the second picture is shown. -/
theorem heightSwitch_of_lt (h : s < q 2) : heightSwitch s μ ν q = ν q := if_neg h.not_ge

/-- A switch outside the margin keeps flatness. -/
theorem IsFlat.heightSwitch {δ : ℝ} (hμ : IsFlat δ μ) (hν : IsFlat δ ν) (h₀ : 2 * δ ≤ s)
    (h₁ : s < 1 - 2 * δ) : IsFlat δ (heightSwitch s μ ν) := fun q hq => by
  have hiff : flatPoint δ q 2 ≤ s ↔ q 2 ≤ s := by simp only [flatPoint]; grind
  by_cases h : q 2 ≤ s
  · rw [heightSwitch_of_le h, heightSwitch_of_le (hiff.2 h)]; exact hμ q hq
  · rw [heightSwitch_of_lt (not_le.1 h), heightSwitch_of_lt (not_le.1 fun h' => h (hiff.1 h'))]
    exact hν q hq

/-- Regular pictures that agree at the height of the switch and do not turn there give a regular
switch. -/
theorem IsRegularPicture.heightSwitch {L : Fin 4 → Type u} {μ ν : (Fin 3 → ℝ) → Mark L}
    {S : Set (Fin 3 → ℝ)} (hS : IsClosed S) (hμ : IsRegularPicture μ S)
    (hν : IsRegularPicture ν S) (h : ∀ q ∈ S, q 2 = s → μ q = ν q)
    (hplain : ∀ q ∈ S, q 2 = s → ∀ x, μ q ≠ .crease x) :
    IsRegularPicture (heightSwitch s μ ν) S := by
  have hlo : IsClosed (S ∩ {q | q 2 ≤ s}) :=
    hS.inter (isClosed_le (continuous_apply 2) continuous_const)
  have hhi : IsClosed (S ∩ {q | s ≤ q 2}) :=
    hS.inter (isClosed_le continuous_const (continuous_apply 2))
  have h₁ : IsRegularPicture (DefectTQFT.heightSwitch s μ ν) (S ∩ {q | q 2 ≤ s}) :=
    (hμ.mono inter_subset_left).congr fun q hq => heightSwitch_of_le hq.2
  have h₂ : IsRegularPicture (DefectTQFT.heightSwitch s μ ν) (S ∩ {q | s ≤ q 2}) :=
    (hν.mono inter_subset_left).congr fun q hq => by
      rcases (show s ≤ q 2 from hq.2).eq_or_lt with e | hlt
      · rw [heightSwitch_of_le e.ge, h q hq.1 e.symm]
      · rw [heightSwitch_of_lt hlt]
  exact (h₁.union h₂ hlo hhi fun q hq x hm => by
    have e : q 2 = s := le_antisymm hq.1.2 hq.2.2
    rw [heightSwitch_of_le e.le] at hm
    exact absurd hm (hplain q hq.1.1 e x)).mono fun q hq =>
    (le_total (q 2) s).imp (fun hle => ⟨hq, hle⟩) fun hge => ⟨hq, hge⟩

end Switch

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f g : SurfaceWord A.data a b}

/-- The drawing only sees both coordinates clamped to `[η, 1 - η]`. -/
def StepSequence.HasMargin (η : ℝ) (X : StepSequence G f g) : Prop :=
  ∀ x y, X.drawing glyph x y = X.drawing glyph (marginClamp η x) (marginClamp η y)

variable {glyph} {η δ : ℝ} {X Y : StepSequence G f g}

/-- In a margin of the first two coordinates all parallel sequences look alike. -/
theorem productMark_eq_of_margin (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 2) (hX : X.HasMargin glyph η)
    (hY : Y.HasMargin glyph η) {q : Fin 3 → ℝ}
    (h : q 0 ≤ η ∨ 1 - η ≤ q 0 ∨ q 1 ≤ η ∨ 1 - η ≤ q 1) :
    productMark glyph X q = productMark glyph Y q := by
  have lo : ∀ x, x ≤ η → marginClamp η x = marginClamp η 0 := fun x hx => by
    simp only [marginClamp]; grind
  have hi : ∀ x, 1 - η ≤ x → marginClamp η x = marginClamp η 1 := fun x hx => by
    simp only [marginClamp]; grind
  show X.drawing glyph (q 0) (q 1) = Y.drawing glyph (q 0) (q 1)
  rcases h with h | h | h | h
  · rw [hX, hY, lo _ h, ← hX 0 (q 1), ← hY 0 (q 1)]
    exact ((X.drawingAt_outside glyph _ 0).2 le_rfl).trans
      ((Y.drawingAt_outside glyph _ 0).2 le_rfl).symm
  · rw [hX, hY, hi _ h, ← hX 1 (q 1), ← hY 1 (q 1)]
    exact ((X.drawingAt_outside glyph _ 1).1 le_rfl).trans
      ((Y.drawingAt_outside glyph _ 1).1 le_rfl).symm
  · rw [hX, hY, lo _ h, ← hX (q 0) 0, ← hY (q 0) 0, X.drawing_of_nonpos glyph le_rfl,
      Y.drawing_of_nonpos glyph le_rfl]
  · rw [hX, hY, hi _ h, ← hX (q 0) 1, ← hY (q 0) 1, X.drawing_of_one_le glyph le_rfl,
      Y.drawing_of_one_le glyph le_rfl]

/-- In a margin of the first two coordinates no sequence shows a crease. -/
theorem productMark_ne_crease_of_margin (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 2) (hX : X.HasMargin glyph η)
    {q : Fin 3 → ℝ} (h : q 0 ≤ η ∨ 1 - η ≤ q 0 ∨ q 1 ≤ η ∨ 1 - η ≤ q 1) (x : D.Label 2) :
    productMark glyph X q ≠ .crease x := by
  have lo : ∀ x, x ≤ η → marginClamp η x = marginClamp η 0 := fun x hx => by
    simp only [marginClamp]; grind
  have hi : ∀ x, 1 - η ≤ x → marginClamp η x = marginClamp η 1 := fun x hx => by
    simp only [marginClamp]; grind
  show X.drawing glyph (q 0) (q 1) ≠ _
  rcases h with h | h | h | h
  · rw [hX, lo _ h, ← hX 0 (q 1),
      show X.drawing glyph 0 (q 1) = _ from (X.drawingAt_outside glyph _ 0).2 le_rfl]
    exact nofun
  · rw [hX, hi _ h, ← hX 1 (q 1),
      show X.drawing glyph 1 (q 1) = _ from (X.drawingAt_outside glyph _ 1).1 le_rfl]
    exact nofun
  · rw [hX, lo _ h, ← hX (q 0) 0, X.drawing_of_nonpos glyph le_rfl]
    exact stackMark_ne_crease _ _ _ _
  · rw [hX, hi _ h, ← hX (q 0) 1, X.drawing_of_one_le glyph le_rfl]
    exact stackMark_ne_crease _ _ _ _

/-- The product picture only sees the clamped first two coordinates. -/
theorem productMark_congr (hX : X.HasMargin glyph η) {p q : Fin 3 → ℝ}
    (h₀ : marginClamp η (p 0) = marginClamp η (q 0))
    (h₁ : marginClamp η (p 1) = marginClamp η (q 1)) :
    productMark glyph X p = productMark glyph X q := by
  show X.drawing glyph (p 0) (p 1) = X.drawing glyph (q 0) (q 1)
  rw [hX, h₀, h₁, ← hX]

/-- A product picture is flat. -/
theorem StepSequence.HasMargin.isFlat (hX : X.HasMargin glyph η) (hδ : 2 * δ ≤ η) :
    IsFlat δ (productMark glyph X) := fun q _ => by
  refine productMark_congr hX ?_ ?_ <;> simp only [flatPoint, marginClamp] <;> grind

/-- A switch shows the sphere of its two sides on the face or margin that a point of the boundary
stands for. -/
theorem sphereMark_eq_heightSwitch (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 2) (hX : X.HasMargin glyph η)
    (hY : Y.HasMargin glyph η) {p r : Fin 3 → ℝ} {s : ℝ} (hp : p ∈ cubeBoundary)
    (h₀ : marginClamp η (r 0) = marginClamp η (p 0))
    (h₁ : marginClamp η (r 1) = marginClamp η (p 1)) (hlo : p 2 = 0 → r 2 ≤ s)
    (hhi : p 2 = 1 → s < r 2) :
    heightSwitch s (productMark glyph X) (productMark glyph Y) r = sphereMark glyph X Y p := by
  by_cases h2 : p 2 = 1
  · rw [heightSwitch_of_lt (hhi h2), productMark_congr hY h₀ h₁]
    simp [sphereMark, h2, productMark]
  by_cases h0 : p 2 = 0
  · rw [heightSwitch_of_le (hlo h0), productMark_congr hX h₀ h₁]
    simp [sphereMark, h0, productMark]
  have hside : p 0 = 0 ∨ p 0 = 1 ∨ p 1 = 0 ∨ p 1 = 1 := by
    obtain ⟨i, hi⟩ := hp.2
    fin_cases i
    · exact hi.elim .inl fun h => .inr (.inl h)
    · exact .inr (.inr (hi.elim .inl .inr))
    · exact absurd hi (not_or.2 ⟨h0, h2⟩)
  have hmarg : p 0 ≤ η ∨ 1 - η ≤ p 0 ∨ p 1 ≤ η ∨ 1 - η ≤ p 1 := by
    rcases hside with h | h | h | h <;> rw [h] <;> simp [hη₀]
  have hsphere : productMark glyph X p = sphereMark glyph X Y p := by
    conv_rhs => rw [← cubeClamp_of_mem ⟨fun i => (hp.1 i).1, fun i => (hp.1 i).2⟩]
    show X.drawing glyph (p 0) (p 1) = _
    rcases hside with h | h | h | h
    · rw [sphereMark_behind glyph X Y h.le]; exact (X.drawingAt_outside glyph _ _).2 h.le
    · rw [sphereMark_front glyph X Y h.ge]; exact (X.drawingAt_outside glyph _ _).1 h.ge
    · rw [sphereMark_low glyph X Y h.le, X.drawing_of_nonpos glyph h.le]
    · rw [sphereMark_high glyph X Y h.ge, X.drawing_of_one_le glyph h.ge]
  rw [← hsphere]
  by_cases hr : r 2 ≤ s
  · rw [heightSwitch_of_le hr, productMark_congr hX h₀ h₁]
  · rw [heightSwitch_of_lt (not_le.1 hr), productMark_congr hY h₀ h₁,
      productMark_eq_of_margin hη₀ hη hY hX hmarg]

end DefectTQFT

end
