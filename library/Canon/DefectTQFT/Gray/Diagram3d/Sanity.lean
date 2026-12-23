/-
Tests of 3d diagrams and their evaluation.
-/
import Canon.DefectTQFT.Gray.Diagram3d
import Canon.DefectTQFT.Gray.Evaluation
import Canon.Lemmas.DefectTQFT.Examples.ConstantTheory
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Tame
import Canon.Lemmas.DefectTQFT.Gray.PresentationCoherent
import Canon.Lemmas.DefectTQFT.Gray.RegularProjection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
The cube over a 2-morphism is a diagram without vertices that evaluates to the identity, two cubes
on top of each other are one with two vertices that evaluates to the vertical composite, two next
to each other one that evaluates to the horizontal composite, and in the constant theory every
diagram evaluates to the product of its decorations.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TensorProduct Topology

namespace DefectTQFT.GrayDiagram3dSanity

universe v u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {f g : SurfaceWord A.data a b} {k : Type v} [Field k]

/-- A drawing of lines shows no crease. -/
theorem drawingAt_ne_crease : ∀ {g : SurfaceWord A.data a b} (X : StepSequence LineLabel f g)
    (τ x : ℝ) (y : D.Label 2), X.drawingAt LineLabel.glyph τ x ≠ .crease y
  | _, .nil, _, _, _ => stackMark_ne_crease _ _ _ _
  | _, .cons p s, τ, x, y => by
    rw [StepSequence.drawingAt]
    split_ifs with h
    · exact drawingAt_ne_crease p τ x y
    · unfold Step.drawing
      dsimp only
      split_ifs
      · exact fun e => by cases e
      · exact stackMark_ne_crease _ _ _ _
      · exact stackMark_ne_crease _ _ _ _

/-- A sphere of two sequences of lines shows no crease. -/
theorem sphereMark_ne_crease (X X' : StepSequence LineLabel f g) (q : Fin 3 → ℝ)
    (y : D.Label 2) : sphereMark LineLabel.glyph X X' q ≠ .crease y := by
  unfold sphereMark
  split_ifs
  exacts [drawingAt_ne_crease _ _ _ _, drawingAt_ne_crease _ _ _ _, stackMark_ne_crease _ _ _ _,
    stackMark_ne_crease _ _ _ _]

/-- A stack shows no point stratum. -/
theorem stackMark_ne_point {L : Fin 4 → Type*} {s t : L 2 → L 3} (c : L 3)
    (l : List ((L 2 × ℤˣ) × ℝ)) (x : ℝ) (P : L 0) (σ : ℤˣ) :
    stackMark s t c l x ≠ .point P σ := fun h => by
  rcases stackMark_cases (s := s) (t := t) c l x with ⟨p, -, -, e⟩ | ⟨u, e⟩ <;> rw [e] at h <;>
    cases h

/-- A drawing of lines shows no point stratum. -/
theorem drawingAt_ne_point : ∀ {g : SurfaceWord A.data a b} (X : StepSequence LineLabel f g)
    (τ x : ℝ) (P : D.Label 0) (σ : ℤˣ), X.drawingAt LineLabel.glyph τ x ≠ .point P σ
  | _, .nil, _, _, _, _ => stackMark_ne_point _ _ _ _ _
  | _, .cons p s, τ, x, P, σ => by
    rw [StepSequence.drawingAt]
    split_ifs with h
    · exact drawingAt_ne_point p τ x P σ
    · unfold Step.drawing
      dsimp only
      split_ifs
      · exact fun e => by cases e
      · exact stackMark_ne_point _ _ _ _ _
      · exact stackMark_ne_point _ _ _ _ _

/-- A sphere of two sequences of lines shows no point stratum. -/
theorem sphereMark_ne_point (X X' : StepSequence LineLabel f g) (q : Fin 3 → ℝ)
    (P : D.Label 0) (σ : ℤˣ) : sphereMark LineLabel.glyph X X' q ≠ .point P σ := by
  unfold sphereMark
  split_ifs
  exacts [drawingAt_ne_point _ _ _ _ _, drawingAt_ne_point _ _ _ _ _, stackMark_ne_point _ _ _ _ _,
    stackMark_ne_point _ _ _ _ _]

variable (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided]
  (P : Presentation (LineLabel.glyph (A := A)))

/-- The cube over a 2-morphism is a diagram without vertices, and it evaluates to the identity
3-morphism. -/
theorem exists_identity (X : StepSequence LineLabel f g) :
    ∃ Γ : Diagram3d Z X X, Γ.order = 0 ∧ Γ.size = ![1, 1, 1] ∧
      (Γ.eval).1 (P.sphereDiagram X X) = (P.operations Z).id₃ X := by
  obtain ⟨φ, hφ⟩ := P.idBall_isBall X
  have hs : List.ofFn (Fin.elim0 : Fin 0 → Fin 3 → ℝ) = [] := rfl
  have hreg := (X.isRegularPicture LineLabel.glyph
    LineLabel.isLineOrFold_glyph.isLineOrTurn).mono (Set.subset_univ (boxWithHoles ![1, 1, 1] []))
  let Γ : Diagram3d Z X X :=
    { order := 0
      front := Fin.elim0
      back := Fin.elim0
      start := fun ν => ν.elim0
      finish := fun ν => ν.elim0
      bottom := fun ν => ν.elim0
      top := fun ν => ν.elim0
      size := ![1, 1, 1]
      size_pos := fun i => by fin_cases i <;> norm_num
      corner := Fin.elim0
      corner_mem := fun ν => ν.elim0
      pairwise_corner := fun ν => ν.elim0
      mark := productMark LineLabel.glyph X
      no_crease := fun q _ y => drawingAt_ne_crease _ _ _ _
      no_point := fun q _ P σ => drawingAt_ne_point _ _ _ _ _
      steady := fun q hq => hreg.steady q (hs ▸ hq) fun y => drawingAt_ne_crease _ _ _ _
      finite_surface := hreg.finite_surface
      finite_line := hreg.finite_line
      sphere := fun ν => ν.elim0
      outer := P.sphereDiagram X X
      cut := P.idBall X
      chart := φ
      isOuterBoundary := hφ
      isHoleBoundary := fun ν => ν.elim0
      deco := fun ν => ν.elim0 }
  refine ⟨Γ, rfl, rfl, ?_⟩
  show Z.map ((P.sphereDiagram X X).transition (P.sphereDiagram X X)) _ = _
  rw [← (P.sphereDiagram X X).isTransition_id.eq_transition, CategoryTheory.Functor.map_id]
  rfl

/-- An inner cube of which the sphere fills the hole is its boundary face by face. -/
theorem isHoleBoundary_of_fillsHole {S : DefectObj D} {W : StratifiedComplex D.Label 0}
    {B : Set (Fin 3 → ℝ)} {μ ν : (Fin 3 → ℝ) → Mark D.Label}
    {n n' : (Fin 3 → ℝ) → List (Fin 3 → ℝ)} {φ : W.PictureIso B μ n}
    {ψ : S.complex.PictureIso cubeBoundary ν n'} {m : ℕ → ℕ} {o : Fin 3 → ℝ}
    (h : φ.FillsHole ψ m o) : φ.IsHoleBoundary ψ m o := by
  have uniq : ∀ {x : S.complex.Space} {r r' : Fin 3 → ℝ},
      φ.SitsAt m x r → φ.SitsAt m x r' → r = r' := by
    rintro x r r' ⟨y, hy, hr⟩ ⟨y', hy', hr'⟩
    obtain rfl : y = y' := Subtype.ext (hy.trans hy'.symm)
    exact hr.symm.trans hr'
  refine ⟨fun x => ⟨_, h x, fun i => ⟨fun e => ?_, fun e => ?_⟩⟩, fun r hr hb => ?_, ?_⟩
  · simp only [holePlace, e]; ring
  · simp only [holePlace, e]; ring
  · refine ⟨ψ.toHomeomorph.symm ⟨fun i => 2 * (r i - o i - 1 / 4),
      fun i => ⟨by linarith [(hr i).1], by linarith [(hr i).2]⟩, ?_⟩, ?_⟩
    · obtain ⟨i, e | e⟩ := hb
      · exact ⟨i, .inl (show 2 * (r i - o i - 1 / 4) = 0 by rw [e]; ring)⟩
      · exact ⟨i, .inr (show 2 * (r i - o i - 1 / 4) = 1 by rw [e]; ring)⟩
    · convert h _ using 1
      funext i
      simp only [holePlace, Homeomorph.apply_symm_apply]
      ring
  · intro x x' r r' hx hx' i _ _ hj j hne
    rw [uniq hx (h x), uniq hx' (h x')]
    simp only [holePlace, hj j hne]

/-- Two cubes on top of each other are a diagram with two vertices, the lower first, and it
evaluates to the vertical composite of their decorations. -/
theorem exists_vertical {X Y W : StepSequence LineLabel f g}
    (Φ : threeMorphisms LineLabel.glyph Z X Y) (Ψ : threeMorphisms LineLabel.glyph Z Y W) :
    ∃ Γ : Diagram3d Z X W, Γ.order = 2 ∧ Γ.size = ![1, 1, 2] ∧
      (∀ ν, ν.val = 1 → Γ.corner ν = Pi.single 2 1) ∧
      (Γ.eval).1 (P.sphereDiagram X W) = (P.operations Z).comp₃
        (Φ.1 (P.sphereDiagram X Y)) (Ψ.1 (P.sphereDiagram Y W)) := by
  obtain ⟨φ, hφ, h₀, h₁⟩ := P.vcomp_isBall X Y W
  have hs : List.ofFn (![0, Pi.single 2 1] : Fin 2 → Fin 3 → ℝ) = [0, Pi.single 2 1] := rfl
  have hreg := isRegularPicture_vcompMark LineLabel.glyph
    LineLabel.isLineOrFold_glyph.isLineOrTurn X Y W ![1, 1, 2]
  have hnp : ∀ q R σ, vcompMark LineLabel.glyph X Y W q ≠ .point R σ := fun q R σ => by
    unfold vcompMark cellMark
    split_ifs <;> exact sphereMark_ne_point _ _ _ _ _
  have hnc : ∀ q y, vcompMark LineLabel.glyph X Y W q ≠ .crease y := fun q y => by
    unfold vcompMark cellMark
    split_ifs <;> exact sphereMark_ne_crease _ _ _ _
  let Γ : Diagram3d Z X W :=
    { order := 2
      front := fun _ => a
      back := fun _ => b
      start := fun _ => f
      finish := fun _ => g
      bottom := ![X, Y]
      top := ![Y, W]
      size := ![1, 1, 2]
      size_pos := fun i => by fin_cases i <;> norm_num
      corner := ![0, Pi.single 2 1]
      corner_mem := fun ν i => by
        fin_cases ν <;> fin_cases i <;> norm_num [Pi.single_apply, Fin.ext_iff]
      pairwise_corner := fun ν ν' h => by
        fin_cases ν <;> fin_cases ν'
        · exact absurd rfl h
        · exact ⟨2, .inl (by simp)⟩
        · exact ⟨2, .inr (by simp)⟩
        · exact absurd rfl h
      mark := vcompMark LineLabel.glyph X Y W
      no_crease := fun q _ y => hnc q y
      no_point := fun q _ P σ => hnp q P σ
      steady := fun q hq => hreg.steady q (hs ▸ hq) (hnc q)
      finite_surface := hreg.finite_surface
      finite_line := hreg.finite_line
      sphere := Fin.cons (P.sphereDiagram X Y) (Fin.cons (P.sphereDiagram Y W) fun ν => ν.elim0)
      outer := P.sphereDiagram X W
      cut := P.vcomp X Y W
      chart := φ
      isOuterBoundary := hφ
      isHoleBoundary := Fin.cons (isHoleBoundary_of_fillsHole h₀)
        (Fin.cons (isHoleBoundary_of_fillsHole h₁) fun ν => ν.elim0)
      deco := Fin.cons Φ (Fin.cons Ψ fun ν => ν.elim0) }
  refine ⟨Γ, rfl, rfl, fun ν hν => ?_, ?_⟩
  · rw [show ν = (1 : Fin 2) from Fin.ext hν]
    rfl
  show Z.map ((P.sphereDiagram X W).transition (P.sphereDiagram X W)) _ = _
  rw [← (P.sphereDiagram X W).isTransition_id.eq_transition, CategoryTheory.Functor.map_id]
  rfl

/-- Two cubes next to each other are a diagram with two vertices, the one high in the middle
coordinate first, and it evaluates to the horizontal composite of their decorations. -/
theorem exists_horizontal {h : SurfaceWord A.data a b} {X X' : StepSequence LineLabel f g}
    {Y Y' : StepSequence LineLabel g h} (Φ : threeMorphisms LineLabel.glyph Z X X')
    (Ψ : threeMorphisms LineLabel.glyph Z Y Y') :
    ∃ Γ : Diagram3d Z (X.comp Y) (X'.comp Y'), Γ.order = 2 ∧ Γ.size = ![1, 2, 1] ∧
      (∀ ν, ν.val = 0 → Γ.corner ν = Pi.single 1 1) ∧
      (Γ.eval).1 (P.sphereDiagram (X.comp Y) (X'.comp Y')) = (P.operations Z).hcomp₃
        (Φ.1 (P.sphereDiagram X X')) (Ψ.1 (P.sphereDiagram Y Y')) := by
  obtain ⟨φ, hφ, h₀, h₁⟩ := P.hcomp_isBall X X' Y Y'
  have hs : List.ofFn (![Pi.single 1 1, 0] : Fin 2 → Fin 3 → ℝ) = [Pi.single 1 1, 0] := rfl
  have hreg := isRegularPicture_hcompMark LineLabel.glyph
    LineLabel.isLineOrFold_glyph.isLineOrTurn X X' Y Y' ![1, 2, 1]
  have hnp : ∀ q R σ,
      hcompMark (cellPicture LineLabel.glyph X X') (cellPicture LineLabel.glyph Y Y') q ≠
        .point R σ := fun q R σ => by
    rw [hcompMark_cellPicture]
    unfold cellMark
    split_ifs <;> exact sphereMark_ne_point _ _ _ _ _
  have hnc : ∀ q y,
      hcompMark (cellPicture LineLabel.glyph X X') (cellPicture LineLabel.glyph Y Y') q ≠
        .crease y := fun q y => by
    rw [hcompMark_cellPicture]
    unfold cellMark
    split_ifs <;> exact sphereMark_ne_crease _ _ _ _
  let Γ : Diagram3d Z (X.comp Y) (X'.comp Y') :=
    { order := 2
      front := fun _ => a
      back := fun _ => b
      start := ![f, g]
      finish := ![g, h]
      bottom := Fin.cons X (Fin.cons Y fun ν => ν.elim0)
      top := Fin.cons X' (Fin.cons Y' fun ν => ν.elim0)
      size := ![1, 2, 1]
      size_pos := fun i => by fin_cases i <;> norm_num
      corner := ![Pi.single 1 1, 0]
      corner_mem := fun ν i => by
        fin_cases ν <;> fin_cases i <;> norm_num [Pi.single_apply, Fin.ext_iff]
      pairwise_corner := fun ν ν' h => by
        fin_cases ν <;> fin_cases ν'
        · exact absurd rfl h
        · exact ⟨1, .inr (by simp)⟩
        · exact ⟨1, .inl (by simp)⟩
        · exact absurd rfl h
      mark := hcompMark (cellPicture LineLabel.glyph X X') (cellPicture LineLabel.glyph Y Y')
      no_crease := fun q _ y => hnc q y
      no_point := fun q _ P σ => hnp q P σ
      steady := fun q hq => hreg.steady q (hs ▸ hq) (hnc q)
      finite_surface := hreg.finite_surface
      finite_line := hreg.finite_line
      sphere := Fin.cons (P.sphereDiagram X X') (Fin.cons (P.sphereDiagram Y Y') fun ν => ν.elim0)
      outer := P.sphereDiagram (X.comp Y) (X'.comp Y')
      cut := P.hcomp X X' Y Y'
      chart := φ
      isOuterBoundary := hφ
      isHoleBoundary := Fin.cons (isHoleBoundary_of_fillsHole h₀)
        (Fin.cons (isHoleBoundary_of_fillsHole h₁) fun ν => ν.elim0)
      deco := Fin.cons Φ (Fin.cons Ψ fun ν => ν.elim0) }
  refine ⟨Γ, rfl, rfl, fun ν hν => ?_, ?_⟩
  · rw [show ν = (0 : Fin 2) from Fin.ext hν]
    rfl
  show Z.map ((P.sphereDiagram (X.comp Y) (X'.comp Y')).transition (P.sphereDiagram _ _)) _ = _
  rw [← (P.sphereDiagram (X.comp Y) (X'.comp Y')).isTransition_id.eq_transition,
    CategoryTheory.Functor.map_id]
  rfl

/-- The value of the evaluation on any sphere is got from the value of the cut diagram by every
cylinder to that sphere: one exists and any two are equal, so the choice of a cylinder does not
matter. -/
theorem eval_apply_of_isTransition {X X' : StepSequence LineLabel f g} (Γ : Diagram3d Z X X')
    (r : SphereDiagram LineLabel.glyph X X') :
    (∃! t : Γ.outer.obj ⟶ r.obj, Γ.outer.IsTransition r t) ∧
      ∀ t : Γ.outer.obj ⟶ r.obj, Γ.outer.IsTransition r t →
        (Γ.eval).1 r = Z.map t (Z.map Γ.cut.toHom
          (tensorVector Z (fun ν => (Γ.sphere ν).obj) fun ν => (Γ.deco ν).1 (Γ.sphere ν))) := by
  refine ⟨⟨_, Γ.outer.isTransition_transition r, fun t ht => ht.eq_transition⟩, fun t ht => ?_⟩
  obtain rfl := ht.eq_transition
  rfl

/-- In the constant theory a diagram evaluates on every sphere to the product of its decorations. -/
theorem constant_eval {X X' : StepSequence LineLabel f g}
    (Γ : Diagram3d (ConstantTheory.theory D k) X X') (r : SphereDiagram LineLabel.glyph X X') :
    ((Γ.eval).1 r : k) = ∏ ν, ((Γ.deco ν).1 (Γ.sphere ν) : k) := by
  have key : ∀ {n : ℕ} (S : Fin n → DefectObj D) (x : Fin n → k),
      @Eq k (tensorVector (ConstantTheory.theory D k) S fun i => x i) (∏ i, x i) := by
    intro n
    induction n with
    | zero => intro S x; rw [Fin.prod_univ_zero]; rfl
    | succ n ih =>
      intro S x
      cases n with
      | zero => rw [Fin.prod_univ_one]; rfl
      | succ n =>
        rw [Fin.prod_univ_succ]
        exact congrArg (fun t : k => x 0 * t) (ih (fun i => S i.succ) fun i => x i.succ)
  exact key (fun ν => (Γ.sphere ν).obj) fun ν => (Γ.deco ν).1 (Γ.sphere ν)

/-- A box of the size of one small cube has room for one vertex only. -/
theorem order_le_one {X X' : StepSequence LineLabel f g} (Γ : Diagram3d Z X X')
    (h : Γ.size = ![1, 1, 1]) : Γ.order ≤ 1 := by
  by_contra hc
  have h0 : ∀ ν i, Γ.corner ν i = 0 := fun ν i => by
    have := Γ.corner_mem ν i
    rw [h] at this
    fin_cases i <;> simp at this ⊢ <;> linarith
  obtain ⟨i, hi⟩ := Γ.pairwise_corner
    (i := (⟨0, by omega⟩ : Fin Γ.order)) (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff])
  simp [h0] at hi
  linarith

/-- The vertices of a diagram are different points, the centres of disjoint unit cells. -/
theorem injective_corner {X X' : StepSequence LineLabel f g} (Γ : Diagram3d Z X X') :
    Function.Injective Γ.corner := by
  intro ν ν' e
  by_contra hne
  obtain ⟨i, hi⟩ := Γ.pairwise_corner hne
  simp only [e, add_le_iff_nonpos_right] at hi
  linarith [hi.elim id id]

/-- Outside the small cubes of the vertices no stratum has dimension zero. -/
theorem stratum_ne_zero {X X' : StepSequence LineLabel f g} (Γ : Diagram3d Z X X') :
    ∀ q ∈ boxWithHoles Γ.size (List.ofFn Γ.corner), (Γ.mark q).stratum.1 ≠ 0 := fun q hq h => by
  match hm : Γ.mark q with
  | .point P σ => exact Γ.no_point q hq P σ hm
  | .bulk u | .surface u | .crease u | .line u _ =>
    rw [hm] at h
    simp [Mark.stratum] at h

/-- The lines of a diagram have no caps: near each of its points a line projects injectively to the
last coordinate. -/
theorem exists_injOn_line {X X' : StepSequence LineLabel f g} (Γ : Diagram3d Z X X') :
    ∀ q ∈ boxWithHoles Γ.size (List.ofFn Γ.corner), (Γ.mark q).stratum.1 = 1 →
      ∃ U ∈ 𝓝 q, Set.InjOn (fun r => r 2)
        {r | r ∈ U ∧ r ∈ boxWithHoles Γ.size (List.ofFn Γ.corner) ∧ (Γ.mark r).stratum.1 = 1} :=
  fun q hq => Γ.chart.exists_injOn_line hq (Γ.steady q hq)

/-- The surfaces of a diagram have no folds: near all but finitely many of their points they project
injectively to the last two coordinates. -/
theorem finite_not_injOn_surface {X X' : StepSequence LineLabel f g} (Γ : Diagram3d Z X X') :
    {q | q ∈ boxWithHoles Γ.size (List.ofFn Γ.corner) ∧ (Γ.mark q).stratum.1 = 2 ∧
      ¬ ∃ U ∈ 𝓝 q, Set.InjOn (fun r => (r 1, r 2))
        {r | r ∈ U ∧ r ∈ boxWithHoles Γ.size (List.ofFn Γ.corner) ∧
          (Γ.mark r).stratum.1 = 2}}.Finite :=
  Γ.chart.finite_not_injOn_surface Γ.steady Γ.no_crease

end DefectTQFT.GrayDiagram3dSanity

end
