/-
The ends of the tubes about the lines in the balls about the points of a dual foam.
-/
import Canon.Lemmas.RibbonDiagram.FigureAt
import Canon.Lemmas.RibbonDiagram.SplitFigure
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Cubes

/-!
# The ends of the tubes in the balls

In the cubes about the points and inner lines of a dual foam (`DefectTQFT.AreDualCubes`) a tube
meets the two balls at its ends: in its lower half and in its top quarter.  A figure that shows a
diagram in a ball shows the parts of this diagram at the ends of the tubes there.

## Main results

* `DefectTQFT.AreDualCubes.face_of_tube_eq`: two tubes touch each other at most at their left and
  right faces.
* `DefectTQFT.showsAt_ballEnd_true`, `DefectTQFT.showsAt_ballEnd_false`: the parts of a diagram at
  the ends of the tubes.
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Supplements RibbonDiagramB
open scoped Manifold

noncomputable section

universe v u

namespace DefectTQFT

section Rows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' : Fin 4 → FreeMonoidalCategory (C × Bool)}

/-- Diagrams on the four lines at a point, side by side. -/
def rowDiagram (e : ∀ i, RibbonDiagramB C (R i) (R' i)) : ∀ side : Bool,
    RibbonDiagramB C (rowProduct R side) (rowProduct R' side)
  | true => (e 1).tensor (e 3)
  | false => (e 2).tensor (e 0)

/-- The diagram on one line. -/
theorem inside_rowDiagram (e : ∀ i, RibbonDiagramB C (R i) (R' i)) {side : Bool} {i : Fin 4}
    (hi : side = true ↔ i = 1 ∨ i = 3) {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    inside {lineHalf i p} (rowDiagram e side).figure =
      (inside {p} (e i).figure).map (lineHalf i) := by
  cases side <;> fin_cases i <;> simp at hi
  · exact inside_tensor_right (e 2) (e 0) hp
  · exact inside_tensor_left (e 2) (e 0) hp
  · exact inside_tensor_left (e 1) (e 3) hp
  · exact inside_tensor_right (e 1) (e 3) hp

/-- Every point of the cube belongs to one of the two lines on a side. -/
theorem exists_lineHalf_eq (side : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    ∃ i, (side = true ↔ i = 1 ∨ i = 3) ∧ ∃ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, lineHalf i q = p := by
  obtain ⟨⟨h1, h2, h3⟩, h1', h2', h3'⟩ := hp
  have key (b : ℝ) (q : ℝ × ℝ × ℝ) (hb : b + q.2.1 / 2 = p.2.1) (h1 : q.1 = p.1)
      (h2 : q.2.2 = p.2.2) : Block.tube (fun _ => Block.rect 0 1 b (1 / 2)) q = p := by
    rw [tube_half_apply, hb, h1, h2]
  rcases le_total p.2.1 (1 / 2) with h | h
  · have hq : (p.1, 2 * p.2.1, p.2.2) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
      ⟨⟨h1, by simpa using h2, h3⟩, h1', by simp; linarith, h3'⟩
    cases side
    · exact ⟨2, by decide, _, hq, key 0 _ (by simp) rfl rfl⟩
    · exact ⟨1, by decide, _, hq, key 0 _ (by simp) rfl rfl⟩
  · have hp1 : p.2.1 ≤ 1 := h2'
    have hq : (p.1, 2 * p.2.1 - 1, p.2.2) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
      ⟨⟨h1, by simp; linarith, h3⟩, h1', by simp; linarith, h3'⟩
    cases side
    · exact ⟨0, by decide, _, hq, key (1 / 2) _ (by ring) rfl rfl⟩
    · exact ⟨3, by decide, _, hq, key (1 / 2) _ (by ring) rfl rfl⟩

end Rows

section Shows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y Z : FreeMonoidalCategory (C × Bool)}
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ B H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- At the point `ψ p` the figure `G` shows what the diagram `D` shows at `p`, placed by `ψ`. -/
def ShowsAt (G : ManifoldFigure C I M) (ψ : ℝ × ℝ × ℝ → M) (p : ℝ × ℝ × ℝ)
    (D : RibbonDiagramB C X Y) : Prop :=
  G.part {ψ p} = Figure.image I ψ (inside {p} D.figure)

variable {G : ManifoldFigure C I M} {ψ ψ' : ℝ × ℝ × ℝ → M} {p : ℝ × ℝ × ℝ}

/-- A half of a cube is differentiable. -/
theorem mdifferentiable_squeeze (hψ : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ) (top : Bool) :
    MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I (ψ ∘ squeeze top) :=
  hψ.comp ((contDiff_squeeze top).differentiable (by simp)).mdifferentiable

/-- A left or right half of a cube is differentiable. -/
theorem mdifferentiable_lineHalf (hψ : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ) (i : Fin 4) :
    MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I (ψ ∘ lineHalf i) :=
  hψ.comp ((Block.contDiff_tube_const _).differentiable (by simp)).mdifferentiable

/-- What is shown depends only on the map of the cube. -/
theorem showsAt_congr (hψ : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ)
    (hψ' : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ') (h : EqOn ψ ψ' (Icc 0 1))
    (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) {D : RibbonDiagramB C X Y} :
    ShowsAt G ψ p D ↔ ShowsAt G ψ' p D := by
  rw [ShowsAt, ShowsAt, h hp, Figure.image_eq_of_eqOn (F := inside {p} D.figure) hψ hψ' h
    (fun z hz => D.figure_subset_cube.1 z hz.1) fun w hw => D.figure_subset_cube.2 w hw.1]

/-- A stack in its lower half. -/
theorem showsAt_comp_lower (hψ : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ)
    (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) {D : RibbonDiagramB C X Y} {E : RibbonDiagramB C Y Z} :
    ShowsAt G ψ (squeeze false p) (D.comp E) ↔ ShowsAt G (ψ ∘ squeeze false) p D := by
  rw [ShowsAt, ShowsAt, inside_comp_lower D E hp, Figure.image_map hψ
    ((contDiff_squeeze false).differentiable (by simp))]
  rfl

/-- A stack in its upper half. -/
theorem showsAt_comp_upper (hψ : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ)
    (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) {D : RibbonDiagramB C X Y} {E : RibbonDiagramB C Y Z} :
    ShowsAt G ψ (squeeze true p) (D.comp E) ↔ ShowsAt G (ψ ∘ squeeze true) p E := by
  rw [ShowsAt, ShowsAt, inside_comp_upper D E hp, Figure.image_map hψ
    ((contDiff_squeeze true).differentiable (by simp))]
  rfl

/-- Vertical ribbons in a half of the cube. -/
theorem showsAt_id_squeeze (hψ : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ)
    (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) (top : Bool) :
    ShowsAt G ψ (squeeze top p) (.id X : RibbonDiagramB C X X) ↔
      ShowsAt G (ψ ∘ squeeze top) p (.id X : RibbonDiagramB C X X) := by
  have h : inside {squeeze top p} (RibbonDiagramB.id X : RibbonDiagramB C X X).figure =
    (inside {p} (RibbonDiagramB.id X).figure).map (squeeze top) :=
      Boundary.inside_cylinder_squeeze _ top hp
  rw [ShowsAt, ShowsAt, h, Figure.image_map hψ ((contDiff_squeeze top).differentiable (by simp))]
  rfl

/-- Diagrams side by side on one of the lines. -/
theorem showsAt_rowDiagram (hψ : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ)
    (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) {R R' : Fin 4 → FreeMonoidalCategory (C × Bool)}
    {e : ∀ i, RibbonDiagramB C (R i) (R' i)} {side : Bool} {i : Fin 4}
    (hi : side = true ↔ i = 1 ∨ i = 3) :
    ShowsAt G ψ (lineHalf i p) (rowDiagram e side) ↔ ShowsAt G (ψ ∘ lineHalf i) p (e i) := by
  rw [ShowsAt, ShowsAt, inside_rowDiagram e hi hp, Figure.image_map hψ]
  · rfl
  · exact (Block.contDiff_tube_const _).differentiable (by simp)

/-- Vertical ribbons on one of the lines. -/
theorem showsAt_id_row (hψ : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ)
    (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) {R : Fin 4 → FreeMonoidalCategory (C × Bool)}
    {side : Bool} {i : Fin 4} (hi : side = true ↔ i = 1 ∨ i = 3) :
    ShowsAt G ψ (lineHalf i p) (.id (rowProduct R side)) ↔
      ShowsAt G (ψ ∘ lineHalf i) p (.id (R i)) := by
  refine Iff.trans ?_ (showsAt_rowDiagram hψ hp (e := fun i => .id (R i)) hi)
  have h : (RibbonDiagramB.id (rowProduct R side)).figure =
      (rowDiagram (fun i => .id (R i)) side).figure := by
    cases side <;> exact figure_id_tensor _ _
  rw [ShowsAt, ShowsAt, h]

end Shows

section Ends

variable {p q : ℝ × ℝ × ℝ}

/-- The end of a tube in a ball: its lower half if the line begins there (`true`), its top quarter
if it ends there. -/
def tubeEnd (b : Bool) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  bif b then squeeze false else squeeze true ∘ squeeze true

/-- The place of the end of a tube in a ball: in the top quarter if the line begins there (`true`),
in the lower half if it ends there. -/
def ballEnd (b : Bool) (i : Fin 4) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  (bif b then squeeze true ∘ squeeze true else squeeze false) ∘ lineHalf i

/-- The points of a cube between its lower half and its top quarter. -/
theorem exists_slab_eq (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) (h : p.2.2 ∈ Ioo (1 / 2 : ℝ) (3 / 4)) :
    ∃ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, squeeze true (squeeze false q) = p := by
  obtain ⟨⟨h1, h2, -⟩, h1', h2', -⟩ := hp
  refine ⟨(p.1, p.2.1, 4 * p.2.2 - 2), ⟨⟨h1, h2, ?_⟩, h1', h2', ?_⟩, ?_⟩
  · show (0 : ℝ) ≤ 4 * p.2.2 - 2
    linarith [h.1]
  · show 4 * p.2.2 - 2 ≤ (1 : ℝ)
    linarith [h.2]
  · refine Prod.ext rfl (Prod.ext rfl ?_)
    simp [squeeze, level]
    ring

/-- The other points of a cube. -/
theorem exists_squeeze_eq (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) (h : p.2.2 ∉ Ioo (1 / 2 : ℝ) (3 / 4)) :
    (∃ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, squeeze false q = p) ∨
      ∃ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, squeeze true (squeeze true q) = p := by
  obtain ⟨⟨h1, h2, h3⟩, h1', h2', h3'⟩ := hp
  have h3 : 0 ≤ p.2.2 := h3
  have h3' : p.2.2 ≤ 1 := h3'
  rcases le_or_gt p.2.2 (1 / 2) with h4 | h4
  · refine Or.inl ⟨(p.1, p.2.1, 2 * p.2.2), ⟨⟨h1, h2, ?_⟩, h1', h2', ?_⟩, ?_⟩
    · show (0 : ℝ) ≤ 2 * p.2.2
      linarith
    · show 2 * p.2.2 ≤ (1 : ℝ)
      linarith
    · refine Prod.ext rfl (Prod.ext rfl ?_)
      simp [squeeze, level]
  · have h5 : 3 / 4 ≤ p.2.2 := le_of_not_gt fun h5 => h ⟨h4, h5⟩
    refine Or.inr ⟨(p.1, p.2.1, 4 * p.2.2 - 3), ⟨⟨h1, h2, ?_⟩, h1', h2', ?_⟩, ?_⟩
    · show (0 : ℝ) ≤ 4 * p.2.2 - 3
      linarith
    · show 4 * p.2.2 - 3 ≤ (1 : ℝ)
      linarith
    · refine Prod.ext rfl (Prod.ext rfl ?_)
      simp [squeeze, level]
      ring

/-- The points of the cube lie in its left and right halves. -/
theorem lineHalf_mem_cube (i : Fin 4) (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    lineHalf i p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  obtain ⟨⟨h1, h2, h3⟩, h1', h2', h3'⟩ := hp
  have h2 : 0 ≤ p.2.1 := h2
  have h2' : p.2.1 ≤ 1 := h2'
  have key (b : ℝ) (hb : b ∈ Icc (0 : ℝ) (1 / 2)) :
      Block.tube (fun _ => Block.rect 0 1 b (1 / 2)) p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
    rw [tube_half_apply]
    exact ⟨⟨h1, by simp only [Prod.snd_zero, Prod.fst_zero]; linarith [hb.1], h3⟩, h1',
      by simp only [Prod.snd_one, Prod.fst_one]; linarith [hb.2], h3'⟩
  rw [lineHalf]
  split_ifs
  exacts [key 0 ⟨le_rfl, by norm_num⟩, key (1 / 2) ⟨by norm_num, le_rfl⟩]

/-- The ends of tubes lie in the ball. -/
theorem ballEnd_mem_cube (b : Bool) (i : Fin 4) (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    ballEnd b i p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  have h := lineHalf_mem_cube i hp
  cases b
  exacts [squeeze_mem_cube false h, squeeze_mem_cube true (squeeze_mem_cube true h)]

/-- The ends of a tube lie in the tube. -/
theorem tubeEnd_mem_cube (b : Bool) (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    tubeEnd b p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  cases b
  exacts [squeeze_mem_cube true (squeeze_mem_cube true hp), squeeze_mem_cube false hp]

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} {t : BordismTriangulation W τ τ'}
  {ball : t.toTriangulation.Simplex 3 → ℝ × ℝ × ℝ → W.carrier}
  {tube : t.toTriangulation.Simplex 2 → ℝ × ℝ × ℝ → W.carrier}

/-- The end of a tube in a ball. -/
theorem AreDualCubes.tube_eq (hc : AreDualCubes t ball tube) {s : t.toTriangulation.Simplex 3}
    {i : Fin 4} (hF : IsInnerLine t (s.face i)) {b : Bool} (hb : b = true ↔ LineBegins t s i)
    (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    tube (s.face i) (tubeEnd b p) = ball s (ballEnd b i p) := by
  cases b
  · exact hc.tube_end hF (by simpa using hb) hp
  · exact hc.tube_begin hF (by simpa using hb) hp

/-- The points of a tube that lie in its ends. -/
theorem exists_tubeEnd_eq {F : t.toTriangulation.Simplex 2} (hF : IsInnerLine t F)
    (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) (h : p.2.2 ∉ Ioo (1 / 2 : ℝ) (3 / 4)) :
    ∃ (s : t.toTriangulation.Simplex 3) (i : Fin 4) (b : Bool), s.face i = F ∧
      (b = true ↔ LineBegins t s i) ∧ ∃ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, tubeEnd b q = p := by
  obtain ⟨⟨s, i, hs, hb⟩, s', i', hs', hb'⟩ := hF
  rcases exists_squeeze_eq hp h with h | h
  exacts [⟨s, i, true, hs, by simpa using hb, h⟩, ⟨s', i', false, hs', by simpa using hb', h⟩]

/-- The points of a ball that lie at the ends of tubes. -/
theorem exists_ballEnd_eq (s : t.toTriangulation.Simplex 3) (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1)
    (h : p.2.2 ∉ Ioo (1 / 2 : ℝ) (3 / 4)) :
    ∃ (i : Fin 4) (b : Bool), (b = true ↔ LineBegins t s i) ∧
      ∃ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ballEnd b i q = p := by
  rcases exists_squeeze_eq hp h with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · obtain ⟨i, hi, r, hr, rfl⟩ := exists_lineHalf_eq (!decide (t.sign s = 1)) hq
    refine ⟨i, false, ?_, r, hr, rfl⟩
    rw [LineBegins, ← hi]
    simp
  · obtain ⟨i, hi, r, hr, rfl⟩ := exists_lineHalf_eq (decide (t.sign s = 1)) hq
    refine ⟨i, true, ?_, r, hr, rfl⟩
    rw [LineBegins, ← hi]
    simp

/-- Two tubes touch each other at most at their left and right faces. -/
theorem AreDualCubes.face_of_tube_eq (hc : AreDualCubes t ball tube)
    {F F' : t.toTriangulation.Simplex 2} (hF : IsInnerLine t F) (hF' : IsInnerLine t F')
    (hne : F ≠ F') (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) (hq : q ∈ Icc (0 : ℝ × ℝ × ℝ) 1)
    (h : tube F p = tube F' q) : p.2.1 = 0 ∨ p.2.1 = 1 := by
  by_cases hp3 : p.2.2 ∈ Ioo (1 / 2 : ℝ) (3 / 4)
  · by_cases hq3 : q.2.2 ∈ Ioo (1 / 2 : ℝ) (3 / 4)
    · exact absurd h ((hc.disjoint_tube hF hF' hne).ne_of_mem ⟨p, ⟨hp, hp3⟩, rfl⟩
        ⟨q, ⟨hq, hq3⟩, rfl⟩)
    · obtain ⟨s, i, b, rfl, hb, r, hr, rfl⟩ := exists_tubeEnd_eq hF' hq hq3
      rw [hc.tube_eq hF' hb hr] at h
      exact absurd h.symm ((hc.disjoint_ball_tube hF s).ne_of_mem
        (mem_image_of_mem _ (ballEnd_mem_cube b i hr)) ⟨p, ⟨hp, hp3⟩, rfl⟩)
  obtain ⟨s, i, b, rfl, hb, r, hr, rfl⟩ := exists_tubeEnd_eq hF hp hp3
  rw [hc.tube_eq hF hb hr] at h
  have hs := mem_image_of_mem (ball s) (ballEnd_mem_cube b i hr)
  by_cases hq3 : q.2.2 ∈ Ioo (1 / 2 : ℝ) (3 / 4)
  · exact absurd h ((hc.disjoint_ball_tube hF' s).ne_of_mem hs ⟨q, ⟨hq, hq3⟩, rfl⟩)
  obtain ⟨s', i', b', rfl, hb', r', hr', rfl⟩ := exists_tubeEnd_eq hF' hq hq3
  rw [hc.tube_eq hF' hb' hr'] at h
  obtain rfl : s = s' := by_contra fun hne => (hc.disjoint_ball hne).ne_of_mem hs
    (mem_image_of_mem _ (ballEnd_mem_cube b' i' hr')) h
  have e := (hc.isOrientedCube_ball s).2.2 (ballEnd_mem_cube b i hr) (ballEnd_mem_cube b' i' hr') h
  have hz : b = b' := by
    have e3 : (ballEnd b i r).2.2 = (ballEnd b' i' r').2.2 := congrArg (fun p => p.2.2) e
    have h0 : 0 ≤ r.2.2 := hr.1.2.2
    have h1 : r.2.2 ≤ 1 := hr.2.2.2
    have h0' : 0 ≤ r'.2.2 := hr'.1.2.2
    have h1' : r'.2.2 ≤ 1 := hr'.2.2.2
    cases b <;> cases b' <;> first | rfl | skip
    · have e3 : (0 + r.2.2) / 2 = (1 + (1 + r'.2.2) / 2) / 2 := e3
      linarith
    · have e3 : (1 + (1 + r.2.2) / 2) / 2 = (0 + r'.2.2) / 2 := e3
      linarith
  subst hz
  have hi : (i = 1 ∨ i = 2) ↔ ¬(i' = 1 ∨ i' = 2) := by
    have key : ∀ i i' : Fin 4, i ≠ i' → ((i = 1 ∨ i = 3) ↔ (i' = 1 ∨ i' = 3)) →
        ((i = 1 ∨ i = 2) ↔ ¬(i' = 1 ∨ i' = 2)) := by decide
    refine key i i' (fun h => hne (congrArg s.face h)) ?_
    rw [LineBegins] at hb hb'
    tauto
  have hy (i : Fin 4) (r : ℝ × ℝ × ℝ) : (ballEnd b i r).2.1 =
      (if i = 1 ∨ i = 2 then 0 else 1 / 2) + r.2.1 / 2 := by
    have h : (ballEnd b i r).2.1 = (lineHalf i r).2.1 := by cases b <;> rfl
    rw [h, lineHalf]
    split_ifs
    exacts [congrArg (fun p => p.2.1) (tube_half_apply 0 r),
      congrArg (fun p => p.2.1) (tube_half_apply (1 / 2) r)]
  have e2 : (ballEnd b i r).2.1 = (ballEnd b i' r').2.1 := congrArg (fun p => p.2.1) e
  have h0 : 0 ≤ r.2.1 := hr.1.2.1
  have h1 : r.2.1 ≤ 1 := hr.2.2.1
  have h0' : 0 ≤ r'.2.1 := hr'.1.2.1
  have h1' : r'.2.1 ≤ 1 := hr'.2.2.1
  have hr3 : (tubeEnd b r).2.1 = r.2.1 := by cases b <;> rfl
  rw [hy, hy] at e2
  rw [hr3]
  by_cases h : i = 1 ∨ i = 2
  · rw [if_pos h, if_neg (hi.1 h)] at e2
    exact Or.inr (by linarith)
  · rw [if_neg h, if_pos (not_not.1 (mt hi.2 h))] at e2
    exact Or.inl (by linarith)

end Ends

section DrawnEnds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y Z : FreeMonoidalCategory (C × Bool)} {R R' : Fin 4 → FreeMonoidalCategory (C × Bool)}
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ B H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : ManifoldFigure C I M} {ψ : ℝ × ℝ × ℝ → M} {q : ℝ × ℝ × ℝ} {side : Bool} {i : Fin 4}

/-- The ends of a tube are differentiable. -/
theorem mdifferentiable_tubeEnd (hψ : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ) (b : Bool) :
    MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I (ψ ∘ tubeEnd b) := by
  cases b
  exacts [mdifferentiable_squeeze (mdifferentiable_squeeze hψ true) true,
    mdifferentiable_squeeze hψ false]

/-- The places of the ends of tubes in a ball are differentiable. -/
theorem mdifferentiable_ballEnd (hψ : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ) (b : Bool)
    (i : Fin 4) : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I (ψ ∘ ballEnd b i) := by
  cases b
  exacts [mdifferentiable_lineHalf (mdifferentiable_squeeze hψ false) i, mdifferentiable_lineHalf
    (mdifferentiable_squeeze (mdifferentiable_squeeze hψ true) true) i]

/-- The lines that begin at a ball. -/
theorem showsAt_ballEnd_true (hψ : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ)
    (hq : q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) (hi : side = true ↔ i = 1 ∨ i = 3)
    {A : RibbonDiagramB C X Y} {P : RibbonDiagramB C Y (rowProduct R side)}
    {e : ∀ i, RibbonDiagramB C (R i) (R' i)} :
    ShowsAt G ψ (ballEnd true i q) (A.comp (P.comp (rowDiagram e side))) ↔
      ShowsAt G (ψ ∘ ballEnd true i) q (e i) := by
  have hq' := lineHalf_mem_cube i hq
  have h := mdifferentiable_squeeze hψ true
  exact (showsAt_comp_upper hψ (squeeze_mem_cube true hq')).trans ((showsAt_comp_upper h hq').trans
    (showsAt_rowDiagram (mdifferentiable_squeeze h true) hq hi))

/-- The lines that end at a ball. -/
theorem showsAt_ballEnd_false (hψ : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ)
    (hq : q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) (hi : side = true ↔ i = 1 ∨ i = 3)
    {A : RibbonDiagramB C (rowProduct R' side) X} {e : ∀ i, RibbonDiagramB C (R i) (R' i)} :
    ShowsAt G ψ (ballEnd false i q) ((rowDiagram e side).comp A) ↔
      ShowsAt G (ψ ∘ ballEnd false i) q (e i) :=
  (showsAt_comp_lower hψ (lineHalf_mem_cube i hq)).trans
    (showsAt_rowDiagram (mdifferentiable_squeeze hψ false) hq hi)

/-- A diagram between vertical ribbons shows these ribbons at its ends. -/
theorem showsAt_ballEnd_id (hψ : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ)
    (hq : q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) {b : Bool} (hi : b = true ↔ (side = true ↔ i = 1 ∨ i = 3))
    {P : RibbonDiagramB C (rowProduct R (!side)) (rowProduct R side)} :
    ShowsAt G ψ (ballEnd b i q) ((RibbonDiagramB.id _).comp (P.comp (RibbonDiagramB.id _))) ↔
      ShowsAt G (ψ ∘ ballEnd b i) q (.id (R i)) := by
  have hq' := lineHalf_mem_cube i hq
  cases b
  · exact (showsAt_comp_lower hψ hq').trans
      (showsAt_id_row (mdifferentiable_squeeze hψ false) hq
        (by cases side <;> simp at hi ⊢ <;> tauto))
  · have h := mdifferentiable_squeeze hψ true
    exact (showsAt_comp_upper hψ (squeeze_mem_cube true hq')).trans
      ((showsAt_comp_upper h hq').trans
        (showsAt_id_row (mdifferentiable_squeeze h true) hq (hi.1 rfl)))

/-- The ends of vertical ribbons are vertical ribbons. -/
theorem showsAt_tubeEnd_id (hψ : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ)
    (hq : q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) (b : Bool) :
    ShowsAt G ψ (tubeEnd b q) (.id X : RibbonDiagramB C X X) ↔
      ShowsAt G (ψ ∘ tubeEnd b) q (.id X : RibbonDiagramB C X X) := by
  cases b
  exacts [(showsAt_id_squeeze hψ (squeeze_mem_cube true hq) true).trans
    (showsAt_id_squeeze (mdifferentiable_squeeze hψ true) hq true), showsAt_id_squeeze hψ hq false]

variable {S S' : BordismB.ClosedOrientedManifold 2} {W : BordismB S S'} {τ : OrderedTriangulation S}
  {τ' : OrderedTriangulation S'} {t : BordismTriangulation W τ τ'}
  {ball : t.toTriangulation.Simplex 3 → ℝ × ℝ × ℝ → W.carrier}
  {tube : t.toTriangulation.Simplex 2 → ℝ × ℝ × ℝ → W.carrier}

/-- What a figure shows at the end of a tube. -/
theorem AreDualCubes.showsAt_tubeEnd_iff (hc : AreDualCubes t ball tube)
    {s : t.toTriangulation.Simplex 3} (hF : IsInnerLine t (s.face i)) {b : Bool}
    (hb : b = true ↔ LineBegins t s i) (hq : q ∈ Icc (0 : ℝ × ℝ × ℝ) 1)
    {G : DGGPR.BordismFigure C W.carrier} {D : RibbonDiagramB C X Y} :
    ShowsAt G (tube (s.face i) ∘ tubeEnd b) q D ↔ ShowsAt G (ball s ∘ ballEnd b i) q D :=
  showsAt_congr
    (mdifferentiable_tubeEnd ((hc.isOrientedCube_tube hF).1.mdifferentiable (by simp)) b)
    (mdifferentiable_ballEnd ((hc.isOrientedCube_ball s).1.mdifferentiable (by simp)) b i)
    (fun _ hp => hc.tube_eq hF hb hp) hq

end DrawnEnds

end DefectTQFT

end
