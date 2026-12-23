/-
Tests of the spheres between two parallel diagrams.
-/
import Canon.DefectTQFT.Gray.SphereDiagram
import Canon.Lemmas.DefectTQFT.Gray.Crossing.Mirror
import Canon.Lemmas.DefectTQFT.Gray.Realise.Presentations
import Canon.Lemmas.FurtherTheory.ChartedSphere.LineLabels
import Canon.Lemmas.FurtherTheory.ChartedSphere.Mirror
import Canon.Lemmas.FurtherTheory.ChartedSphere.Points
import Canon.Lemmas.FurtherTheory.ChartedSphere.TwoLines
import Canon.Lemmas.FurtherTheory.ChartedSphere.Uniqueness
import Canon.Lemmas.FurtherNotions.DefectSphere
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
A sphere of `X` and `X'` shows the two diagrams on the bottom and on the top, their words on two
side faces and the outer phases on the other two. It is the round sphere, decorated along the rays
from the centre of the cube and oriented as a boundary. There are such spheres exactly for diagrams
of lines and folds, and any two are isomorphic in one way that keeps the places. The sphere in the
figure of the source is an example; a line drawn against its label has no sphere, and exchanging the
two diagrams gives a different sphere.
-/

noncomputable section

open CategoryTheory FurtherTheory ChartedSphere

namespace DefectTQFT.SphereDiagramSanity

universe u

open StratifiedComplex

variable {D : DefectData.{u} 3} {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {a b : A.data.D3} {f g : SurfaceWord A.data a b} {X X' : StepSequence G f g}

/-- There are spheres exactly for diagrams of lines and folds. -/
theorem nonempty_sphereDiagram_iff (X X' : StepSequence G f g) :
    Nonempty (SphereDiagram glyph X X') ↔ glyph.IsLineOrFold :=
  ⟨fun ⟨r⟩ => r.isLineOrFold, fun h =>
    (nonempty_presentation h).map fun P => ⟨P.sphere X X', P.sphereChart X X', h⟩⟩

/-- The stratum of a sphere at a place on the boundary of the cube. -/
def stratumAt (r : SphereDiagram glyph X X') (q : cubeBoundary) : Option (Σ i, D.Label i) :=
  r.obj.complex.labelAt (r.chart.toHomeomorph.symm q)

theorem stratumAt_eq (r : SphereDiagram glyph X X') (q : cubeBoundary) :
    stratumAt r q = some (sphereMark glyph X X' q).stratum := by
  rw [stratumAt, r.chart.labelAt_eq, Homeomorph.apply_symm_apply]

/-- The top of a sphere shows the second diagram, the bottom the first. -/
theorem stratumAt_top_bottom (r : SphereDiagram glyph X X') (q : cubeBoundary) :
    (q.1 2 = 1 → stratumAt r q = some (X'.drawing glyph (q.1 0) (q.1 1)).stratum) ∧
      (q.1 2 = 0 → stratumAt r q = some (X.drawing glyph (q.1 0) (q.1 1)).stratum) := by
  constructor <;> intro h <;> simp [stratumAt_eq, sphereMark, h]

/-- The side faces of a sphere are those of both diagrams: the words where they begin and end, and
the outer phases in front and at the back. -/
theorem stratumAt_sides (r : SphereDiagram glyph X X') (q : cubeBoundary) :
    (q.1 1 = 1 → stratumAt r q = some (f.drawing (q.1 0)).stratum) ∧
      (q.1 1 = 0 → stratumAt r q = some (g.drawing (q.1 0)).stratum) ∧
      (q.1 0 = 1 → stratumAt r q = some ⟨3, a⟩) ∧ (q.1 0 = 0 → stratumAt r q = some ⟨3, b⟩) := by
  have key : ∀ {m : Mark D.Label}, sphereMark glyph X X' q = m → stratumAt r q = some m.stratum :=
    fun h => h ▸ stratumAt_eq r q
  have hX : ∀ (Y : StepSequence G f g) (τ : ℝ), _ := fun Y τ => Y.drawingAt_outside glyph τ (q.1 0)
  refine ⟨fun h => key ?_, fun h => key ?_, fun h => key (m := .bulk a) ?_,
    fun h => key (m := .bulk b) ?_⟩ <;> unfold sphereMark <;> split_ifs
  exacts [X'.drawing_of_one_le glyph h.ge _, X.drawing_of_one_le glyph h.ge _,
    absurd (‹q.1 1 = 0›.symm.trans h) zero_ne_one, rfl,
    X'.drawing_of_nonpos glyph h.le _, X.drawing_of_nonpos glyph h.le _, rfl,
    (hX X' _).1 h.ge, (hX X _).1 h.ge, (g.drawing_outside _).1 h.ge, (f.drawing_outside _).1 h.ge,
    (hX X' _).2 h.le, (hX X _).2 h.le, (g.drawing_outside _).2 h.le, (f.drawing_outside _).2 h.le]

/-- The empty surface is no sphere, as every place on the boundary of the cube is taken. -/
theorem obj_ne_empty (r : SphereDiagram glyph X X') : r.obj ≠ DefectObj.empty D := by
  intro h
  have x := r.chart.toHomeomorph.symm ⟨0, fun i => by simp, 0, .inl rfl⟩
  rw [h] at x
  have hx := x.2.2.2.1
  simp [DefectObj.empty, StratifiedComplex.empty, StratifiedComplex.faces] at hx

/-- The sphere is determined by its picture, whatever the generators are and however they are drawn:
between two of them there is exactly one isomorphism of decorated surfaces that keeps the places on
the boundary of the cube. -/
theorem existsUnique_iso (r r' : SphereDiagram glyph X X') :
    ∃! e : Iso r.obj.complex r'.obj.complex, ∀ x,
      r'.chart.toHomeomorph (e.toHomeomorph x) = r.chart.toHomeomorph x :=
  ChartedSphere.existsUnique_iso _ _

/-- The surfaces around a line are not at choice: if a surface has the picture of a sphere with the
line on top, the label is folded to the word met by the positive loop around it, for the orientation
that is drawn, or to the bulk if it meets no surface. -/
theorem meetAt_of_pictureIso {src tgt : SurfaceWord A.data a b} {gen : G src tgt}
    {Y : StepSequence G src tgt} {N : DefectObj D} (φ : N.complex.PictureIso cubeBoundary
      (sphereMark glyph Y (.single (alone gen))) fun q => [cubeOutward q]) {l : D.Label 1}
    {σ : ℤˣ} (hl : glyph gen = .line l σ) : src.MeetAt tgt l σ :=
  fold_eq_of_sphere (alone gen) _ φ hl

/-- So for lines the condition on the generators adds nothing to the picture: all diagrams have
spheres if only there are surfaces with the pictures of these spheres. -/
theorem forall_nonempty_sphereDiagram_iff
    (hline : ∀ {c d : A.data.D3} {src tgt : SurfaceWord A.data c d} (gen : G src tgt),
      ∃ l σ, glyph gen = .line l σ) :
    (∀ {c d : A.data.D3} {src tgt : SurfaceWord A.data c d} (Y : StepSequence G src tgt),
        Nonempty (SphereDiagram glyph Y Y)) ↔
      ∀ {c d : A.data.D3} {src tgt : SurfaceWord A.data c d} (Y : StepSequence G src tgt),
        ∃ N : DefectObj D, Nonempty (N.complex.PictureIso cubeBoundary (sphereMark glyph Y Y)
          fun q => [cubeOutward q]) := by
  refine ⟨fun h _ _ _ _ Y => (h Y).elim fun r => ⟨r.obj, ⟨r.chart⟩⟩,
    fun h _ _ _ _ Y => (nonempty_sphereDiagram_iff Y Y).2 fun gen => .inl ?_⟩
  obtain ⟨l, σ, hl⟩ := hline gen
  obtain ⟨N, ⟨φ⟩⟩ := h (.single (alone gen))
  exact ⟨l, σ, hl, meetAt_of_pictureIso φ hl⟩

/-- One phase, one kind of surface and two kinds of lines: one surface ends on a line of the first
kind, two on a line of the second. -/
abbrev oneOrTwo : DefectData.{0} 3 :=
  OnePhase.data fun k : Bool => if k then [((), 1)] else [((), 1), ((), 1)]

/-- A line is shown with its own label and orientation: over the data in which one or two surfaces
end on a line, a line has its sphere, but no surface is the sphere of the line drawn with the other
label, or drawn upside down. -/
theorem isEmpty_sphereDiagram_exchanged : ∃ (A : AdjacencyReading oneOrTwo)
    (g : SurfaceWord A.data () ()) (l : LineLabel (SurfaceWord.id (D := A.data) ()) g),
    let Y : StepSequence LineLabel _ g := .single (alone l)
    Nonempty (SphereDiagram LineLabel.glyph Y Y) ∧
      IsEmpty (SphereDiagram (fun _ _ _ _ l => .line (L := oneOrTwo.Label) (!l.label : Bool) l.sign)
        Y Y) ∧
      IsEmpty (SphereDiagram (fun _ _ _ _ l => .line l.label (-l.sign)) Y Y) := by
  obtain ⟨A, hA⟩ := OnePhase.exists_reading
    (fun k : Bool => if k then [((), (1 : ℤˣ))] else [((), 1), ((), 1)]) fun k => by
      cases k <;> exact List.cons_ne_nil _ _
  let g : SurfaceWord A.data () () := ⟨[((), 1)], rfl, rfl⟩
  let l : LineLabel (SurfaceWord.id (D := A.data) ()) g :=
    ⟨true, -1, (hA true).trans (if_neg (by decide)).symm⟩
  refine ⟨A, g, l, (nonempty_sphereDiagram_iff _ _).2 LineLabel.isLineOrFold_glyph, ⟨fun r => ?_⟩,
    ⟨fun r => ?_⟩⟩
  · have e := congrArg (Sum.elim (fun _ => 0) Cycle.length)
      ((hA false).symm.trans (meetAt_of_pictureIso r.chart rfl))
    exact absurd (show (2 : ℕ) = 1 from e) (by decide)
  · have e := Sum.inr.inj ((hA true).symm.trans (meetAt_of_pictureIso r.chart rfl))
    have e' : [((), 1)] ~r [((), (-1 : ℤˣ))] := Quotient.exact e
    exact absurd (List.isRotated_singleton_iff.1 e') (by decide)

/-- The place of a point of the sphere on the boundary of the cube. -/
def place (r : SphereDiagram glyph X X') (x : r.obj.complex.Space) : Fin 3 → ℝ :=
  (r.chart.toHomeomorph x).1

/-- The sphere of the source: the decorated surface is the round sphere of radius `√3 / 2` around
the centre of the cube, and a point of it carries the stratum that is drawn where its ray from
the centre meets the boundary of the cube. -/
theorem exists_homeomorph_round (r : SphereDiagram glyph X X') :
    ∃ h : r.obj.complex.Space ≃ₜ {p : Fin 3 → ℝ | ∑ i, (p i - 1 / 2) ^ 2 = 3 / 4},
      ∀ x, ∃ q ∈ cubeBoundary, (∃ t : ℝ, 1 ≤ t ∧ ∀ i, (h x).1 i - 1 / 2 = t * (q i - 1 / 2)) ∧
        r.obj.complex.labelAt x = some (sphereMark glyph X X' q).stratum := by
  obtain ⟨h, hh⟩ := exists_radialProjection
  exact ⟨r.chart.toHomeomorph.trans h, fun x =>
    ⟨_, (r.chart.toHomeomorph x).2, hh _, r.chart.labelAt_eq x⟩⟩

open FurtherNotions.DefectSphere in
/-- The surface of the cube between two diagrams of lines and folds, triangulated, is a sphere of
them, placed on the cube linearly on each simplex. -/
theorem exists_place_eq (hglyph : glyph.IsLineOrFold) (X X' : StepSequence G f g) :
    ∃ (r : SphereDiagram glyph X X') (v : ℕ → Fin 3 → ℝ), place r = evalAt r.obj.complex v := by
  obtain ⟨v, hv⟩ := exists_spheres_chart_eq hglyph X X'
  exact ⟨⟨(spheres hglyph).sphere X X', (spheres hglyph).sphereChart X X', hglyph⟩, v, funext hv⟩

/-- The points of the sphere on lines, with last coordinate `z`. -/
def linePoints (r : SphereDiagram glyph X X') (z : ℝ) : Set r.obj.complex.Space :=
  {x | (∃ l, r.obj.complex.labelAt x = some ⟨1, l⟩) ∧ place r x 2 = z}

/-- The points of the sphere are the ends of the lines: as many on top as the second diagram has
lines, as many at the bottom as the first has, and no others. -/
theorem ncard_linePoints {X X' : StepSequence LineLabel f g}
    (r : SphereDiagram LineLabel.glyph X X') :
    (linePoints r 1).ncard = X'.gens.length ∧ (linePoints r 0).ncard = X.gens.length ∧
      ∀ x l, r.obj.complex.labelAt x = some ⟨1, l⟩ → place r x 2 = 0 ∨ place r x 2 = 1 := by
  refine ⟨ncard_lines_face _ X' (.inr rfl) fun q h => if_pos h,
    ncard_lines_face _ X (.inl rfl) fun q h => by simp [sphereMark, h], fun x l h => ?_⟩
  rw [r.chart.labelAt_eq] at h
  by_contra hn
  rw [place, not_or] at hn
  refine absurd (congrArg Sigma.fst (Option.some_inj.1 h)) ?_
  simp only [sphereMark, hn.1, hn.2, if_false]
  split_ifs <;> exact stratum_stackMark_ne_one _ _ _

/-- The sign of the point stratum at `x`. -/
def pointSign {M : DefectObj D} (x : M.complex.Space) : ℤˣ :=
  M.complex.orient (M.complex.support x.1)

/-- The sphere is oriented as a boundary: a line that is oriented upwards leaves through a positive
point on top and enters through a negative point at the bottom. -/
theorem pointSign_eq (r : SphereDiagram glyph X X') (x : r.obj.complex.Space) {l : D.Label 1}
    {σ : ℤˣ} (hx : sphereMark glyph X X' (place r x) = .line l σ) :
    (place r x 2 = 1 → pointSign x = σ) ∧ (place r x 2 = 0 → pointSign x = -σ) := by
  have h := orient_support r.chart x (by rw [← place, hx]; rfl)
  rw [← place, hx] at h
  change 0 < ((pointSign x : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * cubeOutward (place r x) 2) at h
  have key : ∀ ε τ : ℤˣ, 0 < ((ε : ℤ) : ℝ) * ((τ : ℤ) : ℝ) → ε = τ := fun ε τ h => by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl
    all_goals first | rfl | (norm_num at h)
  refine ⟨fun hz => key _ _ ?_, fun hz => key _ _ ?_⟩
  · simpa [cubeOutward, hz] using h
  · simpa [cubeOutward, hz] using h

/-- Exchanging the two diagrams reverses the sphere: reflection in the horizontal middle plane is
an isomorphism, and the only one over it, of a sphere of `X'` and `X` with one of `X` and `X'` with
all orientations reversed. -/
theorem existsUnique_iso_reverse (r : SphereDiagram glyph X X') (r' : SphereDiagram glyph X' X) :
    ∃! e : Iso r'.obj.complex r.obj.complex.reverse, ∀ x,
      place r' x = mirror (r.chart.toHomeomorph (e.toHomeomorph x)).1 := by
  obtain ⟨ψ, hψ⟩ := exists_mirror (S' := cubeBoundary) (μ' := sphereMark glyph X' X)
    (n' := fun q => [cubeOutward q]) r.chart one_pos mirror_mem_cubeBoundary
    (fun q _ => sphereMark_mirror X' X q) fun q _ => congrArg (fun v => [v])
      (cubeOutward_mirror q)
  obtain ⟨e, he, hu⟩ := ChartedSphere.existsUnique_iso r'.chart ψ
  refine ⟨e, fun x => ?_, fun e' he' => hu e' fun x => Subtype.ext ?_⟩
  · rw [place, ← he x]
    exact hψ _
  · exact (hψ _).trans (he' x).symm

/-- The surfaces of the pictured sphere of the source. -/
inductive PictureSurface
  | alpha | beta | gamma

/-- The lines of the pictured sphere of the source, one below and three above. -/
inductive PictureLine
  | x | y₁ | y₂ | y₃

/-- The surfaces around a line of the pictured sphere. -/
def pictureWord : PictureLine → List (PictureSurface × ℤˣ)
  | .x => [(.beta, 1), (.gamma, 1), (.alpha, -1)]
  | .y₁ => [(.beta, 1), (.alpha, -1)]
  | .y₂ => [(.beta, 1), (.beta, -1)]
  | .y₃ => [(.beta, 1), (.gamma, 1), (.beta, -1)]

/-- A sphere like the pictured one of the source: from the surface `α` to the surfaces `β` and `γ`
there are a diagram `X` with one line and a diagram `X'` with the lines `Y₁`, `Y₂` and `Y₃`, there
is a sphere of `X` and `X'`, and every one has one point below, three points above, and points of
all four labels. -/
theorem exists_pictured_sphere : ∃ (A : AdjacencyReading (OnePhase.data pictureWord))
    (f g : SurfaceWord A.data () ()) (X X' : StepSequence LineLabel f g),
    f.letters = [(PictureSurface.alpha, 1)] ∧
    g.letters = [(PictureSurface.beta, 1), (PictureSurface.gamma, 1)] ∧
    Nonempty (SphereDiagram LineLabel.glyph X X') ∧
    ∀ r : SphereDiagram LineLabel.glyph X X',
      (linePoints r 0).ncard = 1 ∧ (linePoints r 1).ncard = 3 ∧
      ∀ k : PictureLine, ∃ x, r.obj.complex.labelAt x = some ⟨1, k⟩ := by
  obtain ⟨A, hA⟩ := OnePhase.exists_reading pictureWord fun k => by
    cases k <;> exact List.cons_ne_nil _ _
  let α : SurfaceWord A.data () () := ⟨[(PictureSurface.alpha, 1)], rfl, rfl⟩
  let β : SurfaceWord A.data () () := ⟨[(PictureSurface.beta, 1)], rfl, rfl⟩
  let βγ : SurfaceWord A.data () () :=
    ⟨[(PictureSurface.beta, 1), (PictureSurface.gamma, 1)], rfl, rfl, rfl⟩
  let line {u v : SurfaceWord A.data () ()} {X : PictureLine}
      (h : A.data.fold X = (v.comp u.reverse).around) : LineLabel u v :=
    ⟨X, -1, h.trans (if_neg (by decide)).symm⟩
  let l₀ : LineLabel α βγ := line (hA .x)
  let l₁ : LineLabel α β := line (hA .y₁)
  let l₂ : LineLabel β β := line (hA .y₂)
  let l₃ : LineLabel β βγ := line (hA .y₃)
  let X : StepSequence LineLabel α βγ := .single (alone (A := A) l₀)
  let X' : StepSequence LineLabel α βγ :=
    ((StepSequence.single (alone (A := A) l₁)).cons (alone (A := A) l₂)).cons (alone (A := A) l₃)
  refine ⟨A, α, βγ, X, X', rfl, rfl,
    (nonempty_sphereDiagram_iff _ _).2 LineLabel.isLineOrFold_glyph,
    fun r => ⟨(ncard_linePoints r).2.1, (ncard_linePoints r).1, fun k => ?_⟩⟩
  have key {u v : SurfaceWord A.data () ()} (l : LineLabel u v) (y z : ℝ) (hy : y ∈ Set.Icc 0 1)
      (hz : z = 0 ∨ z = 1) (h : sphereMark LineLabel.glyph X X' ![1 / 2, y, z] =
        (alone (A := A) l).drawing LineLabel.glyph (1 / 2) (1 / 2)) :
      ∃ x, r.obj.complex.labelAt x = some ⟨1, l.label⟩ :=
    ⟨r.chart.toHomeomorph.symm ⟨![1 / 2, y, z], fun i => by
        fin_cases i
        exacts [⟨by norm_num, by norm_num⟩, hy, hz.elim (by rintro rfl; simp)
          (by rintro rfl; simp)], 2, hz⟩, by
      rw [r.chart.labelAt_eq, Homeomorph.apply_symm_apply, h.trans (drawing_alone (A := A) l)]
      rfl⟩
  cases k
  case' x => refine key l₀ (1 / 2) 0 (by norm_num) (.inl rfl) ?_
  case' y₁ => refine key l₁ (5 / 6) 1 (by norm_num) (.inr rfl) ?_
  case' y₂ => refine key l₂ (1 / 2) 1 (by norm_num) (.inr rfl) ?_
  case' y₃ => refine key l₃ (1 / 6) 1 (by norm_num) (.inr rfl) ?_
  all_goals norm_num [X, X', sphereMark, StepSequence.single, StepSequence.drawing,
    StepSequence.drawingAt, StepSequence.gens, Matrix.cons_val_two]

/-- A strip of surface between two downward lines, with its orientations. The spheres with the strip
on top meet the first line, and negatively; those with the strip at the bottom meet it positively.
So the order of the two diagrams matters: no surface is a sphere of both kinds. -/
theorem exists_strip_sphereDiagram :
    ∃ (A : AdjacencyReading strips) (a : A.data.D3) (g : SurfaceWord A.data a a)
      (l : LineLabel (.id a) g) (l' : LineLabel g (.id a)), l.sign = -1 ∧
      Nonempty (SphereDiagram LineLabel.glyph .nil (strip l l')) ∧
      Nonempty (SphereDiagram LineLabel.glyph (strip l l') .nil) ∧
      (∀ r : SphereDiagram LineLabel.glyph .nil (strip l l'),
        (∃ x, r.obj.complex.labelAt x = some ⟨1, l.label⟩) ∧
          ∀ x, r.obj.complex.labelAt x = some ⟨1, l.label⟩ → pointSign x = -1) ∧
      (∀ r : SphereDiagram LineLabel.glyph (strip l l') .nil,
        ∀ x, r.obj.complex.labelAt x = some ⟨1, l.label⟩ → pointSign x = 1) ∧
      ∀ (r : SphereDiagram LineLabel.glyph .nil (strip l l'))
        (r' : SphereDiagram LineLabel.glyph (strip l l') .nil), r.obj ≠ r'.obj := by
  obtain ⟨A, a, g, l, l', h₁, h₂, h₃, -⟩ := exists_strip
  -- a point of the line of the first kind on the top or at the bottom
  have key : ∀ {x y : ℝ}, ((strip l l').drawing LineLabel.glyph x y).stratum = ⟨1, l.label⟩ →
      (strip l l').drawing LineLabel.glyph x y = Mark.line (L := strips.Label) l.label (-1) := by
    intro x y h
    obtain ⟨p, hp, e⟩ := exists_gen (strip l l') (congrArg Sigma.fst h)
    replace e : (strip l l').drawing (LineLabel.glyph (A := A)) x y = _ := e
    rw [e] at h ⊢
    have hl : p.2.2.2.label = l.label := eq_of_heq (Sigma.mk.inj h).2
    simp only [strip, StepSequence.single, StepSequence.comp, StepSequence.gens, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact congrArg (Mark.line (L := strips.Label) l.label) h₃
    · exact absurd (h₂.symm.trans (hl.trans h₁)) Bool.false_ne_true
  have hw : ∀ x, ((SurfaceWord.id (D := A.data) a).drawing x).stratum ≠ ⟨1, l.label⟩ := fun x h =>
    stratum_stackMark_ne_one _ _ _ (congrArg Sigma.fst h)
  have hb : ∀ q : Fin 3 → ℝ, q 2 = 0 → sphereMark LineLabel.glyph (strip l l') .nil q =
      (strip l l').drawing LineLabel.glyph (q 0) (q 1) := fun q h => by simp [sphereMark, h]
  have hx : ∀ r : SphereDiagram LineLabel.glyph .nil (strip l l'),
      ∃ x, r.obj.complex.labelAt x = some ⟨1, l.label⟩ := fun r => by
    let q : cubeBoundary :=
      ⟨![1 / 2, 3 / 4, 1], fun i => by fin_cases i <;> norm_num, 2, Or.inr rfl⟩
    exact ⟨_, ((stratumAt_top_bottom r q).1 rfl).trans
      (congrArg (some ·.stratum) (drawing_strip l l'))⟩
  have htop : ∀ (r : SphereDiagram LineLabel.glyph .nil (strip l l')) x,
      r.obj.complex.labelAt x = some ⟨1, l.label⟩ → pointSign x = -1 := by
    intro r x hx
    have h := Option.some_inj.1 ((r.chart.labelAt_eq x).symm.trans hx)
    by_cases hz : place r x 2 = 1
    · exact (pointSign_eq r x ((if_pos hz).trans
        (key ((congrArg Mark.stratum (if_pos hz)).symm.trans h)))).1 hz
    · refine absurd h ?_
      unfold sphereMark
      split_ifs
      exacts [absurd ‹_› hz, hw _, hw _, hw _]
  have hbot : ∀ (r : SphereDiagram LineLabel.glyph (strip l l') .nil) x,
      r.obj.complex.labelAt x = some ⟨1, l.label⟩ → pointSign x = 1 := by
    intro r x hx
    have h := Option.some_inj.1 ((r.chart.labelAt_eq x).symm.trans hx)
    by_cases hz : place r x 2 = 0
    · exact (pointSign_eq r x ((hb _ hz).trans
        (key ((congrArg Mark.stratum (hb _ hz)).symm.trans h)))).2 hz
    · refine absurd h ?_
      unfold sphereMark
      split_ifs
      exacts [hw _, absurd ‹_› hz, hw _, hw _]
  refine ⟨A, a, g, l, l', h₃, (nonempty_sphereDiagram_iff _ _).2 LineLabel.isLineOrFold_glyph,
    (nonempty_sphereDiagram_iff _ _).2 LineLabel.isLineOrFold_glyph, fun r => ⟨hx r, htop r⟩, hbot,
    fun r r' e => ?_⟩
  obtain ⟨x, hl⟩ := hx r
  have hs := htop r x hl
  revert x
  rw [e]
  exact fun x hl hs => absurd (hs.symm.trans (hbot r' x hl)) (by decide)

end DefectTQFT.SphereDiagramSanity

end
