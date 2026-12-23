/-
Holed balls between lane balls.
-/
import Canon.Lemmas.DefectTQFT.Gray.Crossing.HoledBall
import Canon.Lemmas.DefectTQFT.Gray.Crossing.HoledStack
import Canon.Lemmas.DefectTQFT.Gray.Crossing.LaneBall

/-!
# Holed balls between lane balls

A holed ball with a lane ball above or below it, of the same shares in between, is a holed ball.

## Main results

* `DefectTQFT.Presentation.IsHoledBall.after`, `DefectTQFT.Presentation.IsHoledBall.before`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
  {X X' : StepSequence G f f'} {Y Y' : StepSequence G g g'}

/-- Beside the unit interval a movie of two lanes shows the outer bulks. -/
theorem IsMovieHeight.laneMovie_outside {h : ℝ × ℝ × ℝ → ℝ} (hh : IsMovieHeight 1 h)
    (σ : ℕ → ℝ × ℝ → ℝ) (x y z : ℝ) :
    (x ≤ 0 → laneMovie glyph X Y h σ ![x, y, z] = .bulk c) ∧
      (1 ≤ x → laneMovie glyph X Y h σ ![x, y, z] = .bulk a) := by
  constructor <;> intro hx <;> simp only [laneMovie_apply, Matrix.cons_val]
  · simp only [hh.height_le _ _ x hx]
    rw [if_neg (by linarith)]
    exact (Y.drawingAt_outside glyph _ _).2 (by linarith)
  · simp only [hh.height_ge _ _ x hx]
    rw [if_pos (by norm_num; linarith)]
    exact (X.drawingAt_outside glyph _ _).1 (by norm_num; linarith)

/-- Two movies with the same marks on an end of the cube show the same on whole lines. -/
theorem eq_of_cubeBoundary_end {L : Fin 4 → Type u} {μ ν : (Fin 3 → ℝ) → Mark L} {y z z' : ℝ}
    {κ : Mark L} {κ' : Mark L} (hz : z = 0 ∨ z = 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (lo : ∀ x ≤ 0, μ ![x, y, z] = κ ∧ ν ![x, y, z'] = κ)
    (hi : ∀ x, 1 ≤ x → μ ![x, y, z] = κ' ∧ ν ![x, y, z'] = κ')
    (e : ∀ x ∈ Icc (0 : ℝ) 1, (![x, y, z] : Fin 3 → ℝ) ∈ cubeBoundary →
      μ ![x, y, z] = ν ![x, y, z']) (x : ℝ) : μ ![x, y, z] = ν ![x, y, z'] := by
  rcases le_or_gt x 0 with hx | hx
  · exact (lo x hx).1.trans (lo x hx).2.symm
  rcases le_or_gt 1 x with hx' | hx'
  · exact (hi x hx').1.trans (hi x hx').2.symm
  refine e x ⟨hx.le, hx'.le⟩ ⟨fun i => ?_, 2, by simpa using hz⟩
  fin_cases i <;> simp
  exacts [⟨hx.le, hx'.le⟩, hy, by rcases hz with rfl | rfl <;> norm_num]

namespace Presentation

variable {P : Presentation glyph} {d e : D.Label 3} {F F' : SurfaceWord A.data d e}
  {U V W : StepSequence G F F'} {p r q : ℕ → ℝ → ℝ}

/-- The part of a movie with holes is the cube without its holes. -/
theorem piercedCube_diff_holedPart {h : ℝ × ℝ × ℝ → ℝ} {E : ℕ → ℝ × ℝ → ℝ} {k : ℝ → ℝ} :
    piercedCube ({q | ∀ i, q i ∈ Icc (0 : ℝ) 1} \ holedPart h E k) = holedPart h E k :=
  Set.sdiff_sdiff_cancel_left fun _ hq => hq.1

/-- A holed ball with a lane ball above it is a holed ball. -/
theorem IsHoledBall.after (hglyph : glyph.IsLineOrTurn)
    {s : P.sphere X X' ⊗ P.sphere Y Y' ⟶ P.sphere U V} {u : 𝟙_ (DefectObj D) ⟶ P.sphere V W}
    (H : P.IsHoledBall s p r) (Hu : P.IsLaneBall X' Y' u r q) :
    P.IsHoledBall (s ≫ (ρ_ _).inv ≫ (_ ◁ u) ≫ (P.vcomp U V W).toHom) p q := by
  obtain ⟨δ₁, h₁, E₁, k₁, ρ₁, ε, F₁, hn₁, hρ₁, hb₁, hε, hk, sh₁⟩ := H
  obtain ⟨δ₂, h₂, σ₂, F₂, hn₂, hb₂, sh₂⟩ := Hu.exists_movie
  let o : (DefectObj.empty D).complex.Space → Fin 3 → ℝ := fun _ => 0
  have join : ∀ y ∈ Icc (0 : ℝ) 1, ∀ x, holedMovie glyph X X' Y Y' h₁ E₁ k₁ ![x, y, 1] =
      laneMovie glyph X' Y' h₂ σ₂ ![x, y, 0] := fun y hy x => by
    have e₁ : ∀ x, holedMovie glyph X X' Y Y' h₁ E₁ k₁ ![x, y, 1] =
        laneMovie glyph X' Y' h₁ (fun l w => (1 - E₁ l w) * laneLength X' Y' l) ![x, y, 1] :=
      fun x => holedMovie_of_ge glyph X X' Y Y' _ (by simp [F₁.level_ge 1 le_rfl])
    refine eq_of_cubeBoundary_end (κ := .bulk c) (κ' := .bulk a) (.inr rfl) hy
      (fun x hx => ⟨(e₁ x).trans ((F₁.laneMovie_outside _ x y 1).1 hx),
        (F₂.laneMovie_outside _ x y 0).1 hx⟩)
      (fun x hx => ⟨(e₁ x).trans ((F₁.laneMovie_outside _ x y 1).2 hx),
        (F₂.laneMovie_outside _ x y 0).2 hx⟩) (fun x hx hm => ?_) x
    rw [hb₁ hm, hb₂ ⟨fun i => ?_, 2, .inl (by simp)⟩]
    · simp [sphereMark]
    · fin_cases i <;> simp
      exacts [hx, hy]
  obtain ⟨h, E, k, F, hmark, hpart, hpoint, ε', hε', hk', hsh⟩ :=
    F₁.exists_stackAbove glyph hglyph F₂
      (fun l hl y => ((sh₁ l hl y 1).2 (by linarith)).trans ((sh₂ l hl y).1.symm)) join
  set Z₁ : Set (Fin 3 → ℝ) := {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} \ holedPart h₁ E₁ k₁
  have hZ₁ : Z₁ ⊆ {q | ∀ i, q i ∈ Ioo (0 : ℝ) 1} := fun q hq =>
    F₁.mem_Ioo_of_notMem fun h => hq.2 ⟨hq.1, h⟩
  have hcube : piercedCube (∅ : Set (Fin 3 → ℝ)) = Icc 0 1 := by
    rw [piercedCube_empty]
    exact Set.ext fun q => ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩,
      fun h i => ⟨h.1 i, h.2 i⟩⟩
  obtain ⟨δ, hfill, hbd⟩ := isNormal_vcomp_stack hglyph
    (by rw [piercedCube_diff_holedPart]; exact hn₁) hb₁ hZ₁
    (hcube ▸ hn₂ o) hb₂ (empty_subset _) hmark
  simp only [image_empty, union_empty, ← hpart] at hfill
  refine ⟨δ, h, E, k, fun z => levelPoint (1 / 8) (ρ₁ z), ε', F, ?_, fun z => ?_, hbd, hε', hk',
    fun l hl y z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · rw [show s ≫ (ρ_ _).inv ≫ (_ ◁ u) ≫ (P.vcomp U V W).toHom =
        (ρ_ _).inv ≫ (s ⊗ₘ u) ≫ (P.vcomp U V W).toHom from by
      rw [rightUnitor_inv_naturality_assoc, tensorHom_def, Category.assoc]]
    exact hfill.rightUnitor_inv
  · refine (hpoint _ ?_).trans (hρ₁ z)
    have key := congrFun (hρ₁ z) 2
    simp only [holedPoint, Matrix.cons_val] at key
    rw [key]
    rcases exists_tensor_point _ _ z with ⟨w, hw⟩ | ⟨w, hw⟩
    · rw [tensorPlace_left w z hw]
      simpa [laneCorner] using ((P.sphereChart X X').toHomeomorph w).2.1 2
    · rw [tensorPlace_right w z hw]
      exact ((P.sphereChart Y Y').toHomeomorph w).2.1 2
  · rw [(hsh l hl y z).1 hz]
    exact (sh₁ l hl y 0).1 hε.le
  · rw [(hsh l hl y z).2 hz]
    exact (sh₂ l hl y).2

/-- A holed ball with a lane ball below it is a holed ball. -/
theorem IsHoledBall.before (hglyph : glyph.IsLineOrTurn)
    {s : P.sphere X X' ⊗ P.sphere Y Y' ⟶ P.sphere V W} {u : 𝟙_ (DefectObj D) ⟶ P.sphere U V}
    (Hu : P.IsLaneBall X Y u p r) (H : P.IsHoledBall s r q) :
    P.IsHoledBall (s ≫ (λ_ _).inv ≫ (u ▷ _) ≫ (P.vcomp U V W).toHom) p q := by
  obtain ⟨δ₁, h₁, E₁, k₁, ρ₁, ε, F₁, hn₁, hρ₁, hb₁, hε, hk, sh₁⟩ := H
  obtain ⟨δ₂, h₂, σ₂, F₂, hn₂, hb₂, sh₂⟩ := Hu.exists_movie
  let o : (DefectObj.empty D).complex.Space → Fin 3 → ℝ := fun _ => 0
  have join : ∀ y ∈ Icc (0 : ℝ) 1, ∀ x, laneMovie glyph X Y h₂ σ₂ ![x, y, 1] =
      holedMovie glyph X X' Y Y' h₁ E₁ k₁ ![x, y, 0] := fun y hy x => by
    have e₁ : ∀ x, holedMovie glyph X X' Y Y' h₁ E₁ k₁ ![x, y, 0] =
        laneMovie glyph X Y h₁ (fun l w => (1 - E₁ l w) * laneLength X Y l) ![x, y, 0] :=
      fun x => holedMovie_of_le glyph X X' Y Y' _ (by simp [F₁.level_le 0 le_rfl])
    refine eq_of_cubeBoundary_end (κ := .bulk c) (κ' := .bulk a) (.inr rfl) hy
      (fun x hx => ⟨(F₂.laneMovie_outside _ x y 1).1 hx,
        (e₁ x).trans ((F₁.laneMovie_outside _ x y 0).1 hx)⟩)
      (fun x hx => ⟨(F₂.laneMovie_outside _ x y 1).2 hx,
        (e₁ x).trans ((F₁.laneMovie_outside _ x y 0).2 hx)⟩) (fun x hx hm => ?_) x
    rw [hb₂ hm, hb₁ ⟨fun i => ?_, 2, .inl (by simp)⟩]
    · simp [sphereMark]
    · fin_cases i <;> simp
      exacts [hx, hy]
  obtain ⟨h, E, k, F, hmark, hpart, hpoint, ε', hε', hk', hsh⟩ :=
    F₁.exists_stackBelow glyph hglyph F₂
      (fun l hl y => ((sh₁ l hl y 0).1 hε.le).trans ((sh₂ l hl y).2.symm)) join
  set Z₁ : Set (Fin 3 → ℝ) := {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} \ holedPart h₁ E₁ k₁
  have hZ₁ : Z₁ ⊆ {q | ∀ i, q i ∈ Ioo (0 : ℝ) 1} := fun q hq =>
    F₁.mem_Ioo_of_notMem fun h => hq.2 ⟨hq.1, h⟩
  have hcube : piercedCube (∅ : Set (Fin 3 → ℝ)) = Icc 0 1 := by
    rw [piercedCube_empty]
    exact Set.ext fun q => ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩,
      fun h i => ⟨h.1 i, h.2 i⟩⟩
  obtain ⟨δ, hfill, hbd⟩ := isNormal_vcomp_stack hglyph (hcube ▸ hn₂ o) hb₂ (empty_subset _)
    (by rw [piercedCube_diff_holedPart]; exact hn₁) hb₁ hZ₁ hmark
  simp only [image_empty, empty_union, ← hpart] at hfill
  refine ⟨δ, h, E, k, fun z => levelPoint (5 / 8) (ρ₁ z), ε', F, ?_, fun z => ?_, hbd, hε', hk',
    fun l hl y z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · rw [show s ≫ (λ_ _).inv ≫ (u ▷ _) ≫ (P.vcomp U V W).toHom =
        (λ_ _).inv ≫ (u ⊗ₘ s) ≫ (P.vcomp U V W).toHom from by
      rw [leftUnitor_inv_naturality_assoc, tensorHom_def', Category.assoc]]
    exact hfill.leftUnitor_inv
  · refine (hpoint _ ?_).trans (hρ₁ z)
    have key := congrFun (hρ₁ z) 2
    simp only [holedPoint, Matrix.cons_val] at key
    rw [key]
    rcases exists_tensor_point _ _ z with ⟨w, hw⟩ | ⟨w, hw⟩
    · rw [tensorPlace_left w z hw]
      simpa [laneCorner] using ((P.sphereChart X X').toHomeomorph w).2.1 2
    · rw [tensorPlace_right w z hw]
      exact ((P.sphereChart Y Y').toHomeomorph w).2.1 2
  · rw [(hsh l hl y z).1 hz]
    exact (sh₂ l hl y).1
  · rw [(hsh l hl y z).2 hz]
    exact (sh₁ l hl y 1).2 (by linarith)

end Presentation

end DefectTQFT

end
