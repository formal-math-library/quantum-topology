import Canon.DefectTQFT.Gray.Category
import Canon.DefectTQFT.Gray.Diagram3d
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Tame
import Canon.Lemmas.DefectTQFT.Gray.RegularProjection
import Canon.Lemmas.FurtherTheory.Gray.BallExistence

/-!
# Composites of 3-morphisms as evaluations of 3d diagrams

Two 3-morphisms that can be composed decorate the vertices of a 3d diagram with two vertices: the
small cubes around them stand on each other or next to each other, and outside of these the diagram
shows the picture of the composition. The diagram evaluates to the composite in the Gray category of
the defect theory.

## Main definitions

* `Supplements.GrayDiagrams.PlacedMorphism A Z`: a 3-morphism at a place.
* `Supplements.GrayDiagrams.vertices Γ`: the vertices of a 3d diagram, with their places and
  decorations.

## Main results

* `Supplements.GrayDiagrams.exists_eval_eq_comp₃`, `Supplements.GrayDiagrams.eval_eq_comp₃`:
  vertical composites.
* `Supplements.GrayDiagrams.exists_eval_eq_hcomp₃`, `Supplements.GrayDiagrams.eval_eq_hcomp₃`:
  horizontal composites.
-/

noncomputable section

open CategoryTheory DefectTQFT

namespace Supplements.GrayDiagrams

universe v u

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {f g h : SurfaceWord A.data a b} {k : Type v} [Field k]
  (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided]

/-- A 3-morphism of the Gray category of `Z` together with the corner of a unit cube, in whose
middle it is placed. -/
structure PlacedMorphism {D : DefectTQFT.DefectData.{u} 3} (A : AdjacencyReading D) {k : Type v}
    [Field k] (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided] where
  /-- The bulk labels in front and behind. -/
  {front back : A.data.D3}
  /-- The words at the high and at the low end of the middle coordinate. -/
  {start finish : SurfaceWord A.data front back}
  /-- The source and the target. -/
  {source target : StepSequence LineLabel start finish}
  /-- The corner. -/
  corner : Fin 3 → ℝ
  /-- The 3-morphism. -/
  deco : threeMorphisms LineLabel.glyph Z source target

variable {Z}

/-- The vertices of a 3d diagram. -/
def vertices {X X' : StepSequence LineLabel f g} (Γ : Diagram3d Z X X') :
    List (PlacedMorphism A Z) :=
  List.ofFn fun ν => ⟨Γ.corner ν, Γ.deco ν⟩

/-- The spheres around the vertices are attached to the boundaries of the small cubes as they are
drawn on the boundary of the unit cube, in half size. -/
def FillsHoles {X X' : StepSequence LineLabel f g} (Γ : Diagram3d Z X X') : Prop :=
  ∀ ν, Γ.chart.FillsHole (Γ.sphere ν).chart (fun w => Γ.cut.inMap (summandVertex ν w)) (Γ.corner ν)

/-- A 3d diagram with two vertices evaluates to the value of the theory on a ball with two holes. -/
theorem exists_isBallWithHoles {X X' : StepSequence LineLabel f g} {Γ : Diagram3d Z X X'}
    {p q : PlacedMorphism A Z} (hv : vertices Γ = [p, q]) (hf : FillsHoles Γ) :
    ∃ (r : SphereDiagram LineLabel.glyph p.source p.target)
      (s : SphereDiagram LineLabel.glyph q.source q.target)
      (V : DefectBordism (r.obj.tensor s.obj) Γ.outer.obj),
      V.IsBallWithHoles Γ.mark Γ.size Γ.outer.chart r.chart p.corner s.chart q.corner ∧
        Γ.eval.1 Γ.outer = TensorValue.bilin Z V.toHom (p.deco.1 r) (q.deco.1 s) := by
  have h₂ : Γ.order = 2 := by simpa [vertices] using congrArg List.length hv
  obtain ⟨order, front, back, start, finish, bottom, top, size, h₁, corner, h₃, h₄, mark, h₅, h₆,
    h₇, h₈, h₉, sphere, outer, cut, chart, ho, hh, deco⟩ := Γ
  obtain rfl : order = 2 := h₂
  obtain ⟨rfl, rfl⟩ : ⟨corner 0, deco 0⟩ = p ∧ ⟨corner 1, deco 1⟩ = q := by
    simpa [vertices] using hv
  refine ⟨sphere 0, sphere 1, cut, ⟨chart, ho, hf 0, hf 1⟩, ?_⟩
  change Z.map (outer.transition outer) _ = _
  rw [← outer.isTransition_id.eq_transition, CategoryTheory.Functor.map_id]
  rfl

/-- A 3-morphism is determined by its vector on one sphere. -/
theorem eq_of_apply_eq {X X' : StepSequence LineLabel f g}
    {φ ψ : threeMorphisms LineLabel.glyph Z X X'} {r : SphereDiagram LineLabel.glyph X X'}
    (e : φ.1 r = ψ.1 r) : φ = ψ :=
  Subtype.ext <| funext fun r' => by
    rw [← φ.2 r r' _ (r.isTransition_transition r'), e, ψ.2 r r' _ (r.isTransition_transition r')]

/-- Every 3d diagram in which the cube of `Ψ` stands on that of `Φ` evaluates to the vertical
composite. -/
theorem eval_eq_comp₃ {X Y W : StepSequence LineLabel f g}
    {Φ : threeMorphisms LineLabel.glyph Z X Y} {Ψ : threeMorphisms LineLabel.glyph Z Y W}
    {Γ : Diagram3d Z X W} (hs : Γ.size = ![1, 1, 2]) (hm : Γ.mark = vcompMark LineLabel.glyph X Y W)
    (hv : vertices Γ = [⟨0, Φ⟩, ⟨Pi.single 2 1, Ψ⟩]) (hf : FillsHoles Γ) :
    Γ.eval = (diagramOperations LineLabel.isLineOrFold_glyph Z).comp₃ Φ Ψ := by
  obtain ⟨r, s, V, hV, e⟩ := exists_isBallWithHoles hv hf
  rw [hs, hm] at hV
  have h := (existsUnique_vcomp LineLabel.isLineOrFold_glyph Z X Y W).choose_spec.1
  exact eq_of_apply_eq (e.trans (h Φ Ψ r s Γ.outer V hV).symm)

/-- Every 3d diagram in which the cube of `Ψ` stands next to that of `Φ` evaluates to the horizontal
composite. -/
theorem eval_eq_hcomp₃ {X X' : StepSequence LineLabel f g} {Y Y' : StepSequence LineLabel g h}
    {Φ : threeMorphisms LineLabel.glyph Z X X'} {Ψ : threeMorphisms LineLabel.glyph Z Y Y'}
    {Γ : Diagram3d Z (X.comp Y) (X'.comp Y')} (hs : Γ.size = ![1, 2, 1])
    (hm : Γ.mark =
      hcompMark (cellPicture LineLabel.glyph X X') (cellPicture LineLabel.glyph Y Y'))
    (hv : vertices Γ = [⟨Pi.single 1 1, Φ⟩, ⟨0, Ψ⟩]) (hf : FillsHoles Γ) :
    Γ.eval = (diagramOperations LineLabel.isLineOrFold_glyph Z).hcomp₃ Φ Ψ := by
  obtain ⟨r, s, V, hV, e⟩ := exists_isBallWithHoles hv hf
  rw [hs, hm] at hV
  have h := (existsUnique_hcomp LineLabel.isLineOrFold_glyph Z X X' Y Y').choose_spec.1
  exact eq_of_apply_eq (e.trans (h Φ Ψ r s Γ.outer V hV).symm)

/-- A drawing of lines shows no crease. -/
theorem drawingAt_ne_crease : ∀ {g : SurfaceWord A.data a b} (X : StepSequence LineLabel f g)
    (τ x : ℝ) (y : D.Label 2), X.drawingAt LineLabel.glyph τ x ≠ .crease y
  | _, .nil, _, _, _ => stackMark_ne_crease _ _ _ _
  | _, .cons p s, τ, x, y => by
    rw [StepSequence.drawingAt]
    split_ifs
    · exact drawingAt_ne_crease p τ x y
    · unfold Step.drawing
      dsimp only
      split_ifs
      exacts [nofun, stackMark_ne_crease _ _ _ _, stackMark_ne_crease _ _ _ _]

/-- The cell between two sequences of lines shows no crease. -/
theorem cellMark_ne_crease (X X' : StepSequence LineLabel f g) (q : Fin 3 → ℝ) (y : D.Label 2) :
    cellMark LineLabel.glyph X X' q ≠ .crease y := by
  unfold cellMark sphereMark
  split_ifs
  exacts [drawingAt_ne_crease _ _ _ _, drawingAt_ne_crease _ _ _ _, stackMark_ne_crease _ _ _ _,
    stackMark_ne_crease _ _ _ _]

/-- A sphere that fills a hole bounds it face by face. -/
theorem isHoleBoundary_of_fillsHole {S : DefectObj D} {W : StratifiedComplex D.Label 0}
    {B : Set (Fin 3 → ℝ)} {μ ν : (Fin 3 → ℝ) → Mark D.Label}
    {n n' : (Fin 3 → ℝ) → List (Fin 3 → ℝ)} {φ : W.PictureIso B μ n}
    {ψ : S.complex.PictureIso cubeBoundary ν n'} {m : ℕ → ℕ} {o : Fin 3 → ℝ}
    (h : φ.FillsHole ψ m o) : φ.IsHoleBoundary ψ m o := by
  have uniq {x : S.complex.Space} {r : Fin 3 → ℝ} (hr : φ.SitsAt m x r) :
      r = holePlace o (ψ.toHomeomorph x).1 := by
    obtain ⟨y, hy, rfl⟩ := hr
    obtain ⟨y', hy', e⟩ := h x
    rw [← e, Subtype.ext (hy.trans hy'.symm)]
  refine ⟨fun x => ⟨_, h x, fun i => ⟨fun e => ?_, fun e => ?_⟩⟩, fun r hr hb => ?_, ?_⟩
  · simp [holePlace, e]
  · simp only [holePlace, e]; ring
  · refine ⟨ψ.toHomeomorph.symm ⟨fun i => 2 * (r i - o i - 1 / 4),
      fun i => ⟨by linarith [(hr i).1], by linarith [(hr i).2]⟩, ?_⟩, ?_⟩
    · obtain ⟨i, e | e⟩ := hb
      exacts [⟨i, .inl (by simp only [e]; ring)⟩, ⟨i, .inr (by simp only [e]; ring)⟩]
    · convert h _ using 1
      funext i
      simp only [holePlace, Homeomorph.apply_symm_apply]
      ring
  · intro x x' r r' hx hx' i _ _ hj j hne
    rw [uniq hx, uniq hx']
    simp only [holePlace, hj j hne]

/-- A ball with two holes, around which 3-morphisms are placed, is a 3d diagram. -/
theorem exists_diagram {X X' : StepSequence LineLabel f g} {p q : PlacedMorphism A Z}
    {r : SphereDiagram LineLabel.glyph p.source p.target}
    {s : SphereDiagram LineLabel.glyph q.source q.target} {t : SphereDiagram LineLabel.glyph X X'}
    {V : DefectBordism (r.obj.tensor s.obj) t.obj} {μ : (Fin 3 → ℝ) → Mark D.Label}
    {size : Fin 3 → ℝ}
    (hV : V.IsBallWithHoles μ size t.chart r.chart p.corner s.chart q.corner)
    (hp : ∀ i, 0 ≤ p.corner i ∧ p.corner i + 1 ≤ size i)
    (hq : ∀ i, 0 ≤ q.corner i ∧ q.corner i + 1 ≤ size i)
    (hd : ∃ i, p.corner i + 1 ≤ q.corner i ∨ q.corner i + 1 ≤ p.corner i)
    (hμ : IsRegularPicture μ (boxWithHoles size [p.corner, q.corner]))
    (hc : ∀ x y, μ x ≠ .crease y) :
    ∃ Γ : Diagram3d Z X X', Γ.size = size ∧ Γ.mark = μ ∧ vertices Γ = [p, q] ∧ FillsHoles Γ := by
  obtain ⟨φ, ho, h₀, h₁⟩ := hV
  let v : Fin 2 → PlacedMorphism A Z := ![p, q]
  have hs : List.ofFn (fun ν => (v ν).corner) = [p.corner, q.corner] := rfl
  let Γ : Diagram3d Z X X' :=
    { order := 2
      front := fun ν => (v ν).front
      back := fun ν => (v ν).back
      start := fun ν => (v ν).start
      finish := fun ν => (v ν).finish
      bottom := fun ν => (v ν).source
      top := fun ν => (v ν).target
      size := size
      size_pos := fun i => by linarith [hp i]
      corner := fun ν => (v ν).corner
      corner_mem := Fin.forall_fin_two.2 ⟨hp, hq⟩
      pairwise_corner := fun ν ν' h => by
        fin_cases ν <;> fin_cases ν'
        exacts [absurd rfl h, hd, hd.imp fun _ => Or.symm, absurd rfl h]
      mark := μ
      no_crease := fun _ _ => hc _
      no_point := fun x hx P σ e => hμ.ne_point x (hs ▸ hx) (by rw [e]; rfl)
      steady := fun x hx => hμ.steady x (hs ▸ hx) (hc x)
      finite_surface := hμ.finite_surface
      finite_line := hμ.finite_line
      sphere := Fin.cons r (Fin.cons s fun ν => ν.elim0)
      outer := t
      cut := V
      chart := φ
      isOuterBoundary := ho
      isHoleBoundary := Fin.cons (isHoleBoundary_of_fillsHole h₀)
        (Fin.cons (isHoleBoundary_of_fillsHole h₁) fun ν => ν.elim0)
      deco := fun ν => (v ν).deco }
  exact ⟨Γ, rfl, rfl, rfl, Fin.forall_fin_two.2 ⟨h₀, h₁⟩⟩

/-- Two 3-morphisms that can be composed vertically decorate a 3d diagram with two vertices, in
which the cube of the second stands on that of the first, and it evaluates to the composite. -/
theorem exists_eval_eq_comp₃ {X Y W : StepSequence LineLabel f g}
    (Φ : threeMorphisms LineLabel.glyph Z X Y) (Ψ : threeMorphisms LineLabel.glyph Z Y W) :
    ∃ Γ : Diagram3d Z X W, Γ.size = ![1, 1, 2] ∧ Γ.mark = vcompMark LineLabel.glyph X Y W ∧
      vertices Γ = [⟨0, Φ⟩, ⟨Pi.single 2 1, Ψ⟩] ∧ FillsHoles Γ ∧
      Γ.eval = (diagramOperations LineLabel.isLineOrFold_glyph Z).comp₃ Φ Ψ := by
  obtain ⟨P⟩ := nonempty_presentation (A := A) LineLabel.isLineOrFold_glyph
  obtain ⟨Γ, hs, hm, hv, hf⟩ := exists_diagram (Z := Z) (p := ⟨0, Φ⟩) (q := ⟨Pi.single 2 1, Ψ⟩)
    (r := P.sphereDiagram X Y) (s := P.sphereDiagram Y W) (t := P.sphereDiagram X W)
    (P.vcomp_isBall X Y W) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num [Pi.single_apply, Fin.ext_iff])
    ⟨2, .inl (by simp)⟩ (isRegularPicture_vcompMark LineLabel.glyph
      LineLabel.isLineOrFold_glyph.isLineOrTurn X Y W _) fun q y => by
        unfold vcompMark
        split_ifs <;> exact cellMark_ne_crease _ _ _ _
  exact ⟨Γ, hs, hm, hv, hf, eval_eq_comp₃ hs hm hv hf⟩

/-- Two 3-morphisms that can be composed horizontally decorate a 3d diagram with two vertices, in
which the cube of the second stands next to that of the first, and it evaluates to the composite. -/
theorem exists_eval_eq_hcomp₃ {X X' : StepSequence LineLabel f g}
    {Y Y' : StepSequence LineLabel g h} (Φ : threeMorphisms LineLabel.glyph Z X X')
    (Ψ : threeMorphisms LineLabel.glyph Z Y Y') :
    ∃ Γ : Diagram3d Z (X.comp Y) (X'.comp Y'), Γ.size = ![1, 2, 1] ∧
      Γ.mark = hcompMark (cellPicture LineLabel.glyph X X') (cellPicture LineLabel.glyph Y Y') ∧
      vertices Γ = [⟨Pi.single 1 1, Φ⟩, ⟨0, Ψ⟩] ∧ FillsHoles Γ ∧
      Γ.eval = (diagramOperations LineLabel.isLineOrFold_glyph Z).hcomp₃ Φ Ψ := by
  obtain ⟨P⟩ := nonempty_presentation (A := A) LineLabel.isLineOrFold_glyph
  obtain ⟨Γ, hs, hm, hv, hf⟩ := exists_diagram (Z := Z) (p := ⟨Pi.single 1 1, Φ⟩) (q := ⟨0, Ψ⟩)
    (r := P.sphereDiagram X X') (s := P.sphereDiagram Y Y') (t := P.sphereDiagram _ _)
    (P.hcomp_isBall X X' Y Y')
    (fun i => by fin_cases i <;> norm_num [Pi.single_apply, Fin.ext_iff])
    (fun i => by fin_cases i <;> norm_num)
    ⟨1, .inr (by simp)⟩ (isRegularPicture_hcompMark LineLabel.glyph
      LineLabel.isLineOrFold_glyph.isLineOrTurn X X' Y Y' _) fun q y => by
        rw [hcompMark_cellPicture]
        split_ifs <;> exact cellMark_ne_crease _ _ _ _
  exact ⟨Γ, hs, hm, hv, hf, eval_eq_hcomp₃ hs hm hv hf⟩

end Supplements.GrayDiagrams
