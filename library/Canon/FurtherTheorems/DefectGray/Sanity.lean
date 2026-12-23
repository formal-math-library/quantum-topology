/-
Tests of the spheres decorated with diagrams of lines and folds.
-/
import Canon.DefectTQFT.Gray.DualEvaluation
import Canon.DefectTQFT.Gray.ThreeMorphisms
import Canon.Lemmas.FurtherTheorems.DefectGray.Lines
import Canon.FurtherTheorems.DefectGray
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
From the centre of the cube one sees on the sphere of `X` and `Y` the diagram of `X` below, that of
`Y` above, their words at the two ends and the two bulks in front and behind. The points of the
sphere are the ends of the lines: a line of `Y` leaves the sphere with its own sign and a line of
`X` enters it with the opposite one. The sphere is the one of every presentation of the diagrams
and, if there are no folds, every sphere of `T'_Z`.
-/

noncomputable section

namespace FurtherTheorems.DefectGray

open CategoryTheory DefectTQFT DefectTQFT.StratifiedComplex FurtherTheory.ChartedSphere

universe v u

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {f g : SurfaceWord A.data a b} (X Y : FoldedSequence f g)

/-- The sphere on the boundary of the cube. -/
def onCube : (decoratedSphere X Y).complex.PictureIso cubeBoundary
    (sphereMark FoldedLabel.glyph X Y) fun q => [cubeOutward q] :=
  (exists_isProjectedCube X Y).choose_spec.choose

/-- A point of the boundary of the cube is the only one on its ray from the centre. -/
theorem eq_of_sameRay {q r p : Fin 3 → ℝ} (hq : q ∈ cubeBoundary) (hr : r ∈ cubeBoundary)
    (hp : p ∈ roundSphere) (h : SameRay ℝ (q - fun _ => 1 / 2) (p - fun _ => 1 / 2))
    (h' : SameRay ℝ (r - fun _ => 1 / 2) (p - fun _ => 1 / 2)) : q = r := by
  have hp0 : p - (fun _ => 1 / 2) ≠ 0 := fun h0 => by
    have hi := fun i => congrFun h0 i
    simp only [Pi.sub_apply, Pi.zero_apply] at hi
    have : ∑ i, (p i - 1 / 2) ^ 2 = 3 / 4 := hp
    norm_num [hi] at this
  exact sub_left_injective ((h.trans h'.symm fun h0 => absurd h0 hp0).eq_of_norm_eq
    ((mem_cubeBoundary_iff_norm.1 hq).trans (mem_cubeBoundary_iff_norm.1 hr).symm))

/-- The strata of the sphere, seen from the centre of the cube: the diagram of `Y` above, that of
`X` below, their words at the two ends, and the two bulks in front and behind. -/
theorem exists_onSphere : ∃ h : (decoratedSphere X Y).complex.Space ≃ₜ roundSphere,
    ∀ q ∈ cubeBoundary, ∀ x, SameRay ℝ (q - fun _ => 1 / 2) ((h x).1 - fun _ => 1 / 2) →
      let σ := (decoratedSphere X Y).complex.labelAt x
      (q 2 = 1 → σ = some (Y.drawing FoldedLabel.glyph (q 0) (q 1)).stratum) ∧
      (q 2 = 0 → σ = some (X.drawing FoldedLabel.glyph (q 0) (q 1)).stratum) ∧
      (q 1 = 1 → σ = some (f.drawing (q 0)).stratum) ∧
      (q 1 = 0 → σ = some (g.drawing (q 0)).stratum) ∧
      (q 0 = 1 → σ = some ⟨3, a⟩) ∧ (q 0 = 0 → σ = some ⟨3, b⟩) := by
  obtain ⟨h, hray⟩ := (exists_isProjectedCube X Y).choose_spec.choose_spec
  refine ⟨h, fun q hq x hx => ?_⟩
  have e : ((onCube X Y).toHomeomorph x).1 = q :=
    eq_of_sameRay ((onCube X Y).toHomeomorph x).2 hq (h x).2 (hray x) hx
  have hc : sphereMark FoldedLabel.glyph X Y q = sphereMark FoldedLabel.glyph X Y (cubeClamp q) :=
    congrArg _ (cubeClamp_of_mem ⟨fun i => (hq.1 i).1, fun i => (hq.1 i).2⟩).symm
  simp only [(onCube X Y).labelAt_eq, e, hc]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  exacts [congrArg _ (congrArg _ (sphereMark_above _ _ _ h.ge)),
    congrArg _ (congrArg _ (sphereMark_below _ _ _ h.le)),
    congrArg _ (congrArg _ (sphereMark_high _ _ _ h.ge)),
    congrArg _ (congrArg _ (sphereMark_low _ _ _ h.le)),
    congrArg _ (congrArg _ (sphereMark_front _ _ _ h.ge)),
    congrArg _ (congrArg _ (sphereMark_behind _ _ _ h.le))]

/-- No choice matters: every surface that is projected from this cube is the sphere. -/
theorem nonempty_iso_of_isProjectedCube {S : DefectObj D} (h : IsProjectedCube X Y S) :
    Nonempty (Iso (decoratedSphere X Y).complex S.complex) :=
  h.elim fun φ _ => ⟨(existsUnique_iso (onCube X Y) φ).choose⟩

/-- The 3-morphisms of `T_Z` are the value of `Z` on this sphere: a presentation of the diagrams
evaluates `Z` on a surface with exactly one isomorphism to the sphere that keeps the places on the
cube. -/
theorem hom₃_eq {k : Type v} [Field k] (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Monoidal]
    (P : DualPresentation A) :
    (P.dualOperations Z).Hom₃ X Y = Z.obj (P.sphere X Y) ∧
      ∃! e : Iso (P.sphere X Y).complex (decoratedSphere X Y).complex, ∀ x,
        (onCube X Y).toHomeomorph (e.toHomeomorph x) = (P.sphereChart X Y).toHomeomorph x :=
  ⟨rfl, existsUnique_iso _ _⟩

/-- A line as a step of a diagram with folds: a vertex of the computad, or the half turn of one if
it points up. -/
def ofLine {c d : A.data.D3} {v w : SurfaceWord A.data c d} (l : LineLabel v w) :
    FoldedLabel v w :=
  .inl (if h : l.sign = 1 then .inr ⟨l.label, l.fold_eq.trans (if_pos h)⟩
    else .inl ⟨l.label, l.fold_eq.trans (if_neg h)⟩)

theorem glyph_ofLine {c d : A.data.D3} {v w : SurfaceWord A.data c d} (l : LineLabel v w) :
    FoldedLabel.glyph (ofLine l) = LineLabel.glyph l := by
  obtain ⟨m, ε, h⟩ := l
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rfl

/-- A sequence of lines as a sequence of lines and folds. -/
def ofLines : ∀ {g : SurfaceWord A.data a b}, StepSequence LineLabel f g → FoldedSequence f g
  | _, .nil => .nil
  | _, .cons p s => .cons (ofLines p) { s with gen := ofLine s.gen }

/-- Lines are drawn alike with and without folds. -/
theorem drawingAt_ofLines : ∀ {g : SurfaceWord A.data a b} (X : StepSequence LineLabel f g)
    (τ x : ℝ), (ofLines X).gens.length = X.gens.length ∧
      (ofLines X).drawingAt FoldedLabel.glyph τ x = X.drawingAt LineLabel.glyph τ x
  | _, .nil, _, _ => ⟨rfl, rfl⟩
  | _, .cons p s, τ, x => by
    have h := fun τ => drawingAt_ofLines p τ x
    simp only [ofLines, StepSequence.gens, StepSequence.drawingAt, List.length_append, (h τ).1,
      (h τ).2, Step.drawing, glyph_ofLine]
    exact ⟨rfl, trivial⟩

/-- Without folds the sphere is every representing sphere of the Gray category `T'_Z`. -/
theorem nonempty_iso_sphereDiagram {X X' : StepSequence LineLabel f g}
    (r : SphereDiagram LineLabel.glyph X X') :
    Nonempty (Iso (decoratedSphere (ofLines X) (ofLines X')).complex r.obj.complex) := by
  have h : ∀ X : StepSequence LineLabel f g, (ofLines X).drawing FoldedLabel.glyph =
      X.drawing LineLabel.glyph := fun X => funext fun x => funext fun y => by
    simp only [StepSequence.drawing, (drawingAt_ofLines X 0 0).1, (drawingAt_ofLines X _ _).2]
  have e : sphereMark FoldedLabel.glyph (ofLines X) (ofLines X') =
      sphereMark LineLabel.glyph X X' := funext fun q => by simp only [sphereMark, h]
  exact ⟨(existsUnique_iso (e ▸ onCube (ofLines X) (ofLines X')) r.chart).choose⟩

variable {X Y}

/-- The points of the sphere are the ends of the lines. A line of `Y` leaves the sphere, so its end
has the sign of the line; a line of `X` enters it, so its end has the opposite sign. -/
theorem exists_point_iff {S : DefectObj D} (hS : IsProjectedCube X Y S) (m : D.Label 1) (ε : ℤˣ) :
    (∃ x, S.complex.labelAt x = some ⟨1, m⟩ ∧ S.complex.orient (S.complex.support x.1) = ε) ↔
      HasLine Y m ε ∨ HasLine X m (-ε) :=
  hS.elim fun φ _ => exists_point_iff_of_chart φ m ε

/-- A fold on the top and at the bottom: its surface is on the sphere, and its tips are no
points. -/
theorem labelAt_of_fold (x : A.data.D2 × ℤˣ)
    (f : SurfaceWord A.data (DefectData₃.signedEnd A.data.target A.data.source x) b) :
    let U : FoldedSequence _ _ := .single (FoldedSequence.birth x f)
    (∃ p, (decoratedSphere U U).complex.labelAt p = some ⟨2, x.1⟩) ∧
      ∀ p m, (decoratedSphere U U).complex.labelAt p ≠ some ⟨1, m⟩ := by
  intro U
  have hl : ∀ m ε, ¬ HasLine U m ε := fun m ε ⟨p, hp, h⟩ => by
    obtain rfl := List.mem_singleton.1 hp
    cases h
  refine ⟨?_, fun p m hp => ?_⟩
  · obtain ⟨s, hs, t, ht, e⟩ := exists_drawing_eq (X := U) (List.mem_singleton_self _)
    let q : cubeBoundary := ⟨![s, t, 1], fun i => by fin_cases i <;> simp [hs.1, hs.2, ht.1, ht.2],
      2, .inr rfl⟩
    refine ⟨(onCube U U).toHomeomorph.symm q, ?_⟩
    rw [(onCube U U).labelAt_eq, Homeomorph.apply_symm_apply]
    exact congrArg some (congrArg Mark.stratum ((if_pos rfl).trans e))
  · exact ((exists_point_iff (exists_isProjectedCube U U).choose_spec m _).1 ⟨p, hp, rfl⟩).elim
      (hl _ _) (hl _ _)

/-- The pictured sphere of the source. The diagram `X` has one line from the surface `α` to the
surfaces `β` and `γ`, and `Y` has three. All four lines end on their sphere, that of `X` negatively
and those of `Y` positively, and it is not the sphere of `Y` and `X`. -/
theorem exists_pictured_sphere :
    ∃ (A : AdjacencyReading (OnePhase.data around)) (f g : SurfaceWord A.data () ())
      (X Y : FoldedSequence f g),
      f.letters = [(Surface.α, 1)] ∧ g.letters = [(Surface.β, 1), (Surface.γ, 1)] ∧
      (∀ (k : Line) ε, HasLine X k ε ↔ k = .x ∧ ε = 1) ∧
      (∀ (k : Line) ε, HasLine Y k ε ↔ k ≠ .x ∧ ε = 1) ∧
      (∀ (k : Line) (ε : ℤˣ), (∃ x, (decoratedSphere X Y).complex.labelAt x = some ⟨1, k⟩ ∧
        (decoratedSphere X Y).complex.orient ((decoratedSphere X Y).complex.support x.1) = ε) ↔
          ε = if k = .x then -1 else 1) ∧
      ¬ IsProjectedCube Y X (decoratedSphere X Y) := by
  obtain ⟨A, f, g, X, Y, hf, hg, hX, hY⟩ := exists_pictured_diagrams
  have hS := (exists_isProjectedCube (A := A) X Y).choose_spec
  have key : ∀ (k : Line) (ε : ℤˣ), (∃ x, (decoratedSphere X Y).complex.labelAt x = some ⟨1, k⟩ ∧
      (decoratedSphere X Y).complex.orient ((decoratedSphere X Y).complex.support x.1) = ε) ↔
        ε = if k = .x then -1 else 1 := fun k ε => by
    refine (exists_point_iff hS k ε).trans ?_
    rw [hX, hY]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> cases k <;> simp
  refine ⟨A, f, g, X, Y, hf, hg, hX, hY, key, fun h => ?_⟩
  exact absurd ((key .x 1).1 ((exists_point_iff h Line.x 1).2 (.inl ((hX _ _).2 ⟨rfl, rfl⟩))))
    (by decide)

end FurtherTheorems.DefectGray

end
