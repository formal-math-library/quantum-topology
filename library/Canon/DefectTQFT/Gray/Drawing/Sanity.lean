/-
Tests of the drawings of sequences of lines.
-/
import Canon.DefectTQFT.Gray.Drawing
import Canon.DefectTQFT.Gray.TwoComposition
import Canon.Lemmas.DefectTQFT.Gray.SingleWall
import Canon.Lemmas.DefectTQFT.Gray.ThreeWallsFold
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Margins
import Canon.Lemmas.DefectTQFT.Gray.Realise.StackMark
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Cylinders

/-!
Single lines between two words and their pictures in the cells of the compositions and of the
crossing, steps of marked points in the phase behind a wall and between pieces of the wall, the
drawing of reversed and composed words, and the edges of the sphere of two sequences.
-/

noncomputable section

namespace DefectTQFT.GrayDrawingSanity

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}

/-- The step of a single line between two whole words. -/
def lineStep {f g : SurfaceWord A.data a b} (l : LineLabel f g) : Step LineLabel f g where
  start := a
  finish := b
  left := SurfaceWord.id (D := A.data) a
  src := f
  tgt := g
  right := SurfaceWord.id (D := A.data) b
  gen := l
  src_eq := SurfaceWord.ext' (by simp [SurfaceWord.comp, SurfaceWord.id])
  tgt_eq := SurfaceWord.ext' (by simp [SurfaceWord.comp, SurfaceWord.id])

/-- The sequence of a single line. -/
def lineSeq {f g : SurfaceWord A.data a b} (l : LineLabel f g) : StepSequence LineLabel f g :=
  .single (lineStep l)

variable {f g h : SurfaceWord A.data a b}

/-- An empty sequence is drawn as the straight surfaces of its word. -/
theorem drawing_nil (x y : ℝ) :
    (StepSequence.nil (G := LineLabel) (f := f)).drawing LineLabel.glyph x y = f.drawing x :=
  rfl

/-- Where the middle coordinate is one a sequence shows the word that it starts from. -/
theorem drawing_start (l : LineLabel f g) (x : ℝ) :
    (lineSeq l).drawing LineLabel.glyph x 1 = f.drawing x := by
  simp [lineSeq, StepSequence.single, StepSequence.drawing, StepSequence.drawingAt,
    StepSequence.gens]

/-- Where it is zero the sequence shows the word that it leads to. -/
theorem drawing_finish (l : LineLabel f g) (x : ℝ) :
    (lineSeq l).drawing LineLabel.glyph x 0 = g.drawing x := by
  norm_num [lineSeq, StepSequence.single, StepSequence.drawing, StepSequence.drawingAt,
    StepSequence.gens, Step.drawing, converging, SurfaceWord.drawing, evenlySpaced]

/-- A single line sits in the centre of the square, with its label and orientation. -/
theorem drawing_centre (l : LineLabel f g) :
    (lineSeq l).drawing LineLabel.glyph (1 / 2) (1 / 2) = .line l.label l.sign := by
  norm_num [lineSeq, StepSequence.single, StepSequence.drawing, StepSequence.drawingAt,
    StepSequence.gens, Step.drawing, lineStep, SurfaceWord.id, slot, LineLabel.glyph]

/-- The frame of the upward unit vector is positive on a line of sign `1` and negative on one of
sign `-1`. -/
theorem glyph_rises (l : LineLabel f g) :
    (LineLabel.glyph l).orientValue [Pi.single 2 1] = ((l.sign : ℤ) : ℝ) := by
  simp [LineLabel.glyph, Mark.orientValue]

/-- The mark of a line gives back the cyclic order of the surfaces around it: a line drawn
upwards is folded to its first word followed by the second reversed, one drawn downwards to the
second followed by the first reversed, and no line is drawn without a direction. -/
theorem glyph_cyclic_order (l : LineLabel f g) :
    (0 < (LineLabel.glyph l).orientValue [Pi.single 2 1] →
        A.data.fold l.label = (f.comp g.reverse).around) ∧
      ((LineLabel.glyph l).orientValue [Pi.single 2 1] < 0 →
        A.data.fold l.label = (g.comp f.reverse).around) ∧
      (LineLabel.glyph l).orientValue [Pi.single 2 1] ≠ 0 := by
  have e := l.fold_eq
  rcases Int.units_eq_one_or l.sign with h | h <;>
    simpa [LineLabel.glyph, Mark.orientValue, h] using e

/-- On the data of three walls around a line there is a word `w` of the three walls in the order in
which the loop around the line meets them, and not in the opposite one. Where these walls begin, a
line with this label is drawn downwards, and where they end, one is drawn upwards. -/
theorem glyph_three_walls :
    ∃ (A : AdjacencyReading ThreeWalls.data) (a : A.data.D3) (w : SurfaceWord A.data a a)
      (x : ThreeWalls.data.Label 1), w.letters.length = 3 ∧
        A.data.fold x = w.around ∧ A.data.fold x ≠ w.reverse.around ∧
        (∃ l : LineLabel (SurfaceWord.id (D := A.data) a) w,
          l.label = x ∧ (LineLabel.glyph l).orientValue [Pi.single 2 1] = -1) ∧
        ∃ l : LineLabel w (SurfaceWord.id (D := A.data) a),
          l.label = x ∧ (LineLabel.glyph l).orientValue [Pi.single 2 1] = 1 := by
  obtain ⟨A, hs, ht, hf⟩ := ThreeWalls.exists_reading
  let w : SurfaceWord A.data (2 : Fin 3) (2 : Fin 3) :=
    ⟨ThreeWalls.letters, by
      simp [ThreeWalls.letters, IsChainFrom, DefectData₃.signedEnd, AdjacencyReading.data, hs, ht,
        ThreeWalls.src, ThreeWalls.tgt]
      exact ⟨rfl, rfl, rfl, rfl⟩⟩
  refine ⟨A, (2 : Fin 3), w, (), rfl, hf, fun h => absurd (Sum.inr.inj (hf.symm.trans h)) ?_,
    ⟨⟨(), -1, hf.trans (if_neg (by decide)).symm⟩, rfl, ?_⟩,
    ⟨⟨(), 1, hf.trans (if_pos rfl).symm⟩, rfl, ?_⟩⟩
  · show ¬((↑([((2 : Fin 3), (-1 : ℤˣ)), (1, 1), (0, -1)]) : Cycle (Fin 3 × ℤˣ)) =
      ↑[((0 : Fin 3), (1 : ℤˣ)), (1, -1), (2, 1)])
    decide
  all_goals simp [LineLabel.glyph, Mark.orientValue]

/-- The first of two lines is at the high end of the middle coordinate. -/
theorem drawing_two (l : LineLabel f g) (l' : LineLabel g h) :
    ((lineSeq l).comp (lineSeq l')).drawing LineLabel.glyph (1 / 2) (3 / 4) =
        .line l.label l.sign ∧
      ((lineSeq l).comp (lineSeq l')).drawing LineLabel.glyph (1 / 2) (1 / 4) =
        .line l'.label l'.sign := by
  constructor <;>
    norm_num [lineSeq, StepSequence.single, StepSequence.comp, StepSequence.drawing,
      StepSequence.drawingAt, StepSequence.gens, Step.drawing, lineStep, SurfaceWord.id, slot,
      LineLabel.glyph]

/-- A stack of one surface in the middle of the interval. -/
theorem stackMark_single (s t : D.Label 2 → D.Label 3) (u : D.Label 3) (x : D.Label 2 × ℤˣ) :
    stackMark s t u (evenlySpaced [x]) (1 / 2) = .surface x ∧
      stackMark s t u (evenlySpaced [x]) 1 = .bulk u ∧
      stackMark s t u (evenlySpaced [x]) 0 = .bulk (DefectData₃.signedEnd t s x) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [evenlySpaced, stackMark, slot, List.zipIdx, List.find?, List.countP_cons, bulkAfter]

/-- A word of one surface: the surface in the middle, the bulk where it starts in front and the
bulk where it leads to at the back. -/
theorem drawing_single (x : A.data.D2 × ℤˣ) :
    (SurfaceWord.single x).drawing (1 / 2) = Mark.surface (L := D.Label) x ∧
      (SurfaceWord.single x).drawing 1 =
        Mark.bulk (DefectData₃.signedEnd A.source A.target x) ∧
      (SurfaceWord.single x).drawing 0 =
        Mark.bulk (DefectData₃.signedEnd A.target A.source x) := by
  exact stackMark_single A.source A.target _ x

/-- A stack of two surfaces: the first at the higher position. -/
theorem stackMark_pair (s t : D.Label 2 → D.Label 3) (u : D.Label 3) (x y : D.Label 2 × ℤˣ) :
    stackMark s t u (evenlySpaced [x, y]) (2 / 3) = .surface x ∧
      stackMark s t u (evenlySpaced [x, y]) (1 / 3) = .surface y ∧
      stackMark s t u (evenlySpaced [x, y]) 1 = .bulk u ∧
      stackMark s t u (evenlySpaced [x, y]) 0 = .bulk (DefectData₃.signedEnd t s y) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [evenlySpaced, stackMark, slot, List.zipIdx, List.find?, List.countP_cons, bulkAfter]

/-- Of two planes the one listed first is nearer the front: with the bulk where the word starts
in front of both and that where it ends behind them. -/
theorem drawing_pair (x y : A.data.D2 × ℤˣ)
    (h : DefectData₃.signedEnd A.source A.target y = DefectData₃.signedEnd A.target A.source x) :
    let f : SurfaceWord A.data (DefectData₃.signedEnd A.source A.target x)
      (DefectData₃.signedEnd A.target A.source y) := ⟨[x, y], rfl, h, rfl⟩
    f.drawing (2 / 3) = Mark.surface (L := D.Label) x ∧
      f.drawing (1 / 3) = Mark.surface (L := D.Label) y ∧
      f.drawing 1 = Mark.bulk (DefectData₃.signedEnd A.source A.target x) ∧
      f.drawing 0 = Mark.bulk (DefectData₃.signedEnd A.target A.source y) := by
  exact stackMark_pair A.source A.target _ x y

/-- The surfaces of the block of a step meet at the point of the line while the others spread
over the remaining positions. -/
theorem converging_middle :
    converging 1 1 2 [10, 20, 30, 40] =
      [((10 : ℕ), 3 / 4), (20, 1 / 2), (30, 1 / 2), (40, 1 / 4)] := by
  norm_num [converging, slot, List.zipIdx]

/-- Seen from the other side, the reversed word has at every position the same surface with the
opposite orientation. -/
theorem drawing_reverse_slot (k : ℕ) (hk : k < f.letters.length) :
    f.drawing (slot f.letters.length k) = Mark.surface (L := D.Label) f.letters[k] ∧
      f.reverse.drawing (1 - slot f.letters.length k) =
        Mark.surface (L := D.Label) (f.letters[k].1, -f.letters[k].2) := by
  refine ⟨stackMark_evenlySpaced_slot hk, ?_⟩
  have hl : f.reverse.letters.length = f.letters.length := by simp [SurfaceWord.reverse]
  have hk' : f.letters.length - 1 - k < f.reverse.letters.length := by omega
  have he : 1 - slot f.letters.length k =
      slot f.reverse.letters.length (f.letters.length - 1 - k) := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hk
    have hj' : f.letters.length - 1 - k = j := by omega
    rw [hl, slot, slot, hj', show (f.letters.length : ℝ) = k + j + 1 by exact_mod_cast hj]
    field_simp
    ring
  rw [he]
  refine (stackMark_evenlySpaced_slot hk').trans ?_
  refine congrArg Mark.surface ?_
  show (f.letters.map fun x => (x.1, -x.2)).reverse[f.letters.length - 1 - k]'(by
    simpa [SurfaceWord.reverse] using hk') = _
  rw [List.getElem_reverse, List.getElem_map]
  simp only [List.length_map, show f.letters.length - 1 - (f.letters.length - 1 - k) = k by omega]
  rfl

/-- The reversed word has the end of the word in front and its start at the back. -/
theorem drawing_reverse_ends :
    f.reverse.drawing 1 = Mark.bulk (L := D.Label) b ∧
      f.reverse.drawing 0 = Mark.bulk (L := D.Label) a :=
  ⟨(f.reverse.drawing_outside 1).1 le_rfl, (f.reverse.drawing_outside 0).2 le_rfl⟩

/-- A stack of two surfaces has between them the bulk behind the first. -/
theorem stackMark_pair_between (s t : D.Label 2 → D.Label 3) (u : D.Label 3)
    (x y : D.Label 2 × ℤˣ) :
    stackMark s t u (evenlySpaced [x, y]) (1 / 2) = .bulk (DefectData₃.signedEnd t s x) := by
  norm_num [evenlySpaced, stackMark, slot, List.zipIdx, List.find?, List.countP_cons, bulkAfter]

/-- A word of one surface composed with another has the first in front, the second at the back
and between them the bulk in which they meet. -/
theorem drawing_comp (x : A.data.D2 × ℤˣ)
    (g : SurfaceWord A.data (DefectData₃.signedEnd A.data.target A.data.source x) b)
    (y : A.data.D2 × ℤˣ) (hg : g.letters = [y]) :
    ((SurfaceWord.single x).comp g).drawing (2 / 3) = Mark.surface (L := D.Label) x ∧
      ((SurfaceWord.single x).comp g).drawing (1 / 2) =
        Mark.bulk (DefectData₃.signedEnd A.target A.source x) ∧
      ((SurfaceWord.single x).comp g).drawing (1 / 3) = Mark.surface (L := D.Label) y := by
  simp only [SurfaceWord.drawing, SurfaceWord.comp, SurfaceWord.single, hg, List.singleton_append]
  exact ⟨(stackMark_pair A.source A.target _ x y).1,
    stackMark_pair_between A.source A.target _ x y,
    (stackMark_pair A.source A.target _ x y).2.1⟩

/-- The faces of the sphere of any two parallel sequences, equal or not, fit along the edges: the
top and the bottom show the first word along their edges at the high side and the last along those
at the low side, the first bulk along those at the front and the last along those at the back. -/
theorem sphereMark_edges
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    (glyph : Glyph A G) (Y Y' : StepSequence G f g) (x y z : ℝ) (hz : z = 0 ∨ z = 1) :
    sphereMark glyph Y Y' ![x, 1, z] = sphereMark glyph Y Y' ![x, 1, 1 / 2] ∧
      sphereMark glyph Y Y' ![x, 0, z] = sphereMark glyph Y Y' ![x, 0, 1 / 2] ∧
      sphereMark glyph Y Y' ![1, y, z] = Mark.bulk (L := D.Label) a ∧
      sphereMark glyph Y Y' ![0, y, z] = Mark.bulk (L := D.Label) b := by
  rcases hz with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [sphereMark, StepSequence.drawing_of_one_le, StepSequence.drawing_of_nonpos]
  all_goals first
    | exact (Y.drawingAt_outside glyph _ _).1 le_rfl
    | exact (Y.drawingAt_outside glyph _ _).2 le_rfl
    | exact (Y'.drawingAt_outside glyph _ _).1 le_rfl
    | exact (Y'.drawingAt_outside glyph _ _).2 le_rfl

/-- The marks of a picture are read only at the points of the set on which it is drawn. -/
theorem pictureIso_congr {k : ℕ} {P : StratifiedComplex D.Label k} {S : Set (Fin 3 → ℝ)}
    {μ ν : (Fin 3 → ℝ) → Mark D.Label} {n : (Fin 3 → ℝ) → List (Fin 3 → ℝ)} (h : Set.EqOn μ ν S)
    (φ : P.PictureIso S μ n) : ∃ ψ : P.PictureIso S ν n, ψ.toHomeomorph = φ.toHomeomorph := by
  obtain ⟨Q, g, e, hQ, he⟩ := φ.exists_iso
  refine ⟨⟨φ.toHomeomorph, Q, g, e, fun x q hq => ?_, he⟩, rfl⟩
  have hS : μ q = ν q := h <| by
    have := he (e.toHomeomorph.symm x)
    rw [Homeomorph.apply_symm_apply, ← hq] at this
    exact this ▸ (φ.toHomeomorph _).2
  exact hS ▸ hQ x q hq

/-- The default values of the sphere of two sequences, inside the cube and off it, are harmless:
with any others in their place the same stratified manifolds are this sphere, by the same
homeomorphisms. -/
theorem sphereMark_default_harmless
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    (glyph : Glyph A G) (Y Y' : StepSequence G f g) {μ : (Fin 3 → ℝ) → Mark D.Label}
    (h : Set.EqOn μ (sphereMark glyph Y Y') cubeBoundary) {k : ℕ} {P : StratifiedComplex D.Label k}
    {n : (Fin 3 → ℝ) → List (Fin 3 → ℝ)} (e : P.Space ≃ₜ cubeBoundary) :
    (∃ φ : P.PictureIso cubeBoundary μ n, φ.toHomeomorph = e) ↔
      ∃ φ : P.PictureIso cubeBoundary (sphereMark glyph Y Y') n, φ.toHomeomorph = e :=
  ⟨fun ⟨φ, hφ⟩ => (pictureIso_congr h φ).imp fun _ hψ => hψ.trans hφ,
    fun ⟨φ, hφ⟩ => (pictureIso_congr h.symm φ).imp fun _ hψ => hψ.trans hφ⟩

/-- The picture of an identity leads from the diagram to itself: on the boundary of the cube it is
the sphere of the diagram and itself. -/
theorem productMark_eqOn_boundary
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    (glyph : Glyph A G) (Y : StepSequence G f g) :
    Set.EqOn (productMark glyph Y) (sphereMark glyph Y Y) cubeBoundary := by
  intro q hq
  have e (i : Fin 3) : innerCoord (1 / 4 + q i / 2) = q i := by unfold innerCoord; ring
  have h := Supplements.GrayDiagrams.cellMark_self glyph Y (q := fun i => 1 / 4 + q i / 2)
    (hq.2.imp fun i hi => hi.imp (fun h => by simp [h]) fun h => by norm_num [h])
  simp only [cellMark_eq, e, cubeClamp_of_mem ⟨fun i => (hq.1 i).1, fun i => (hq.1 i).2⟩] at h
  exact h.symm

/-- Below the lower vertex of a vertical composite the picture is the first diagram in half the
size, at every height alike, between the vertices the second and above the upper vertex the third;
towards the ends of the middle coordinate it is the two words. -/
theorem vcomp_layers
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    (glyph : Glyph A G) (X Y W : StepSequence G f g) (x y z : ℝ) :
    let P := vcompMark glyph X Y W ![1 / 4 + x / 2, 1 / 4 + y / 2, z]
    (z ≤ 1 / 4 → P = X.drawing glyph x y) ∧ (3 / 4 ≤ z → z ≤ 5 / 4 → P = Y.drawing glyph x y) ∧
      (7 / 4 ≤ z → P = W.drawing glyph x y) ∧
      (1 ≤ y → P = f.drawing x) ∧ (y ≤ 0 → P = g.drawing x) := by
  have lo : z ≤ 1 → vcompMark glyph X Y W ![1 / 4 + x / 2, 1 / 4 + y / 2, z] =
      sphereMark glyph X Y (cubeClamp ![x, y, innerCoord z]) := fun hz => by
    refine (if_pos hz).trans ((cellMark_eq glyph X Y _).trans ?_)
    congr 2
    funext i
    fin_cases i <;> simp [innerCoord] <;> ring
  have hi : ¬z ≤ 1 → vcompMark glyph X Y W ![1 / 4 + x / 2, 1 / 4 + y / 2, z] =
      sphereMark glyph Y W (cubeClamp ![x, y, innerCoord (z - 1)]) := fun hz => by
    refine (if_neg hz).trans ((cellMark_eq glyph Y W _).trans ?_)
    congr 2
    funext i
    fin_cases i <;> simp [innerCoord] <;> ring
  intro P
  refine ⟨fun h₁ => ?_, fun h₁ h₂ => ?_, fun h₁ => ?_, fun h₁ => ?_, fun h₁ => ?_⟩
  · exact (lo (by linarith)).trans (sphereMark_below glyph X Y (by simp [innerCoord]; linarith))
  · by_cases hz : z ≤ 1
    · exact (lo hz).trans (sphereMark_above glyph X Y (by simp [innerCoord]; linarith))
    · exact (hi hz).trans (sphereMark_below glyph Y W (by simp [innerCoord]; linarith))
  · exact (hi (by linarith)).trans (sphereMark_above glyph Y W (by simp [innerCoord]; linarith))
  · by_cases hz : z ≤ 1
    · exact (lo hz).trans (sphereMark_high glyph X Y h₁)
    · exact (hi hz).trans (sphereMark_high glyph Y W h₁)
  · by_cases hz : z ≤ 1
    · exact (lo hz).trans (sphereMark_low glyph X Y h₁)
    · exact (hi hz).trans (sphereMark_low glyph Y W h₁)

/-- Of a horizontal composite the half at the high end of the middle coordinate is, in half the
size, the first diagram below its vertex and the second above it, at every height alike; the half at
the low end is the third and the fourth, and between the vertices is the common word. -/
theorem hcomp_layers
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    (glyph : Glyph A G) (X X' : StepSequence G f g) (Y Y' : StepSequence G g h) (x y z : ℝ) :
    let P := fun t =>
      hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y') ![1 / 4 + x / 2, t, z]
    (0 ≤ y → (z ≤ 1 / 4 → P (5 / 4 + y / 2) = X.drawing glyph x y) ∧
        (3 / 4 ≤ z → P (5 / 4 + y / 2) = X'.drawing glyph x y)) ∧
      (y ≤ 1 → (z ≤ 1 / 4 → P (1 / 4 + y / 2) = Y.drawing glyph x y) ∧
        (3 / 4 ≤ z → P (1 / 4 + y / 2) = Y'.drawing glyph x y)) ∧
      ∀ t, 3 / 4 ≤ t → t ≤ 5 / 4 → P t = g.drawing x := by
  have hi (t : ℝ) (ht : 1 ≤ t) :
      hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y') ![1 / 4 + x / 2, t, z] =
      sphereMark glyph X X' (cubeClamp ![x, innerCoord (t - 1), innerCoord z]) := by
    refine (if_pos ht).trans ((cellMark_eq glyph X X' _).trans ?_)
    congr 2
    funext i
    fin_cases i <;> simp [innerCoord]
    ring
  have lo (t : ℝ) (ht : ¬1 ≤ t) :
      hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y') ![1 / 4 + x / 2, t, z] =
      sphereMark glyph Y Y' (cubeClamp ![x, innerCoord t, innerCoord z]) := by
    refine (if_neg ht).trans ((cellMark_eq glyph Y Y' _).trans ?_)
    congr 2
    funext i
    fin_cases i <;> simp [innerCoord]
    ring
  have e₀ : innerCoord (1 / 4 + y / 2) = y := by unfold innerCoord; ring
  have e₁ : innerCoord (5 / 4 + y / 2 - 1) = y := by unfold innerCoord; ring
  intro P
  refine ⟨fun hy => ⟨fun hz => ?_, fun hz => ?_⟩, fun hy => ⟨fun hz => ?_, fun hz => ?_⟩,
    fun t h₁ h₂ => ?_⟩
  · refine (hi _ (by linarith)).trans
      ((sphereMark_below glyph X X' (by simp [innerCoord]; linarith)).trans ?_)
    exact congrArg (X.drawing glyph x) e₁
  · refine (hi _ (by linarith)).trans
      ((sphereMark_above glyph X X' (by simp [innerCoord]; linarith)).trans ?_)
    exact congrArg (X'.drawing glyph x) e₁
  · refine (lo _ (by linarith)).trans
      ((sphereMark_below glyph Y Y' (by simp [innerCoord]; linarith)).trans ?_)
    exact congrArg (Y.drawing glyph x) e₀
  · refine (lo _ (by linarith)).trans
      ((sphereMark_above glyph Y Y' (by simp [innerCoord]; linarith)).trans ?_)
    exact congrArg (Y'.drawing glyph x) e₀
  · by_cases ht : 1 ≤ t
    · exact (hi t ht).trans (sphereMark_low glyph X X' (by simp [innerCoord]; linarith))
    · exact (lo t ht).trans (sphereMark_high glyph Y Y' (by simp [innerCoord]; linarith))

/-- From its vertices the lines of a vertical composite run straight down, from one to the other
and straight up. -/
theorem vcomp_three_lines (l l' l'' : LineLabel f g) :
    let P := vcompMark LineLabel.glyph (lineSeq l) (lineSeq l') (lineSeq l'')
    P ![1 / 2, 1 / 2, 1 / 8] = .line l.label l.sign ∧
      P ![1 / 2, 1 / 2, 7 / 8] = .line l'.label l'.sign ∧
      P ![1 / 2, 1 / 2, 9 / 8] = .line l'.label l'.sign ∧
      P ![1 / 2, 1 / 2, 15 / 8] = .line l''.label l''.sign := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [vcompMark, cellMark, sphereMark, innerClamp, innerCoord, drawing_centre,
      Pi.single_apply, Fin.ext_iff, Matrix.cons_val_two]

/-- Of four lines the first two are one above the other at the high end of the middle coordinate
of a horizontal composite, and the other two at the low end. -/
theorem hcomp_four_lines (l l' : LineLabel f g) (m m' : LineLabel g h) :
    let P := hcompMark (cellPicture LineLabel.glyph (lineSeq l) (lineSeq l'))
      (cellPicture LineLabel.glyph (lineSeq m) (lineSeq m'))
    P ![1 / 2, 3 / 2, 1 / 8] = .line l.label l.sign ∧
      P ![1 / 2, 3 / 2, 7 / 8] = .line l'.label l'.sign ∧
      P ![1 / 2, 1 / 2, 1 / 8] = .line m.label m.sign ∧
      P ![1 / 2, 1 / 2, 7 / 8] = .line m'.label m'.sign := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [hcompMark_cellPicture, cellMark, sphereMark, innerClamp, innerCoord, drawing_centre,
      Pi.single_apply, Fin.ext_iff, Matrix.cons_val_two]

variable (X X' : StepSequence LineLabel f g)

/-- The sphere carries `X` on the bottom and `X'` on the top. -/
theorem sphereMark_faces (x y : ℝ) :
    sphereMark LineLabel.glyph X X' ![x, y, 0] = X.drawing LineLabel.glyph x y ∧
      sphereMark LineLabel.glyph X X' ![x, y, 1] = X'.drawing LineLabel.glyph x y := by
  simp [sphereMark]

/-- Its sides carry the two words. -/
theorem sphereMark_sides (x : ℝ) :
    sphereMark LineLabel.glyph X X' ![x, 1, 1 / 2] = f.drawing x ∧
      sphereMark LineLabel.glyph X X' ![x, 0, 1 / 2] = g.drawing x := by
  simp [sphereMark]

/-- A line of sign `1` leaves the cube upwards: its point is positive on the top and negative on
the bottom. -/
theorem sphere_line_signs (l : LineLabel f g) (hl : l.sign = 1) :
    (sphereMark LineLabel.glyph (lineSeq l) (lineSeq l) ![1 / 2, 1 / 2, 1]).orientValue
        [cubeOutward ![1 / 2, 1 / 2, 1]] = 1 ∧
      (sphereMark LineLabel.glyph (lineSeq l) (lineSeq l) ![1 / 2, 1 / 2, 0]).orientValue
        [cubeOutward ![1 / 2, 1 / 2, 0]] = -1 := by
  constructor <;>
    norm_num [sphereMark, Mark.orientValue, cubeOutward,
      drawing_centre, hl, Matrix.cons_val_two]

/-- The lower cell has the first sphere around its hole and the upper cell the second. -/
theorem vcomp_marks (l l' l'' : LineLabel f g) :
    let P := vcompMark LineLabel.glyph (lineSeq l) (lineSeq l') (lineSeq l'')
    (P ![1 / 2, 1 / 2, 0]).stratum = ⟨1, l.label⟩ ∧ (P ![1 / 2, 1 / 2, 1]).stratum = ⟨1, l'.label⟩ ∧
      (P ![1 / 2, 1 / 2, 2]).stratum = ⟨1, l''.label⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [vcompMark, cellMark, sphereMark, innerClamp, innerCoord,
      Mark.stratum, drawing_centre, Pi.single_apply, Fin.ext_iff, Matrix.cons_val_two]

/-- Two holes, one above the other, and nothing removed between them. -/
theorem vcomp_carrier :
    let C := boxWithHoles ![1, 1, 2] [0, Pi.single 2 1]
    ![1 / 2, 1 / 2, 1 / 2] ∉ C ∧ ![1 / 2, 1 / 2, 3 / 2] ∉ C ∧ ![1 / 2, 1 / 2, 1] ∈ C := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [boxWithHoles, Fin.forall_fin_succ, Fin.exists_fin_succ, Pi.single_apply, Fin.ext_iff,
      Matrix.cons_val_two]

/-- The horizontal composite has the first factor at the high end of the middle coordinate. -/
theorem hcomp_marks (l : LineLabel f g) (l' : LineLabel g h) :
    let P := hcompMark (cellPicture LineLabel.glyph (lineSeq l) (lineSeq l))
      (cellPicture LineLabel.glyph (lineSeq l') (lineSeq l'))
    let C := boxWithHoles ![1, 2, 1] [Pi.single 1 1, 0]
    (P ![1 / 2, 3 / 2, 0]).stratum = ⟨1, l.label⟩ ∧ (P ![1 / 2, 1 / 2, 0]).stratum = ⟨1, l'.label⟩ ∧
      ![1 / 2, 3 / 2, 1 / 2] ∉ C ∧ ![1 / 2, 1 / 2, 1 / 2] ∉ C := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [hcompMark_cellPicture, cellMark, sphereMark, innerClamp, innerCoord,
      Mark.stratum, drawing_centre, boxWithHoles, Fin.forall_fin_succ, Fin.exists_fin_succ,
      Pi.single_apply, Fin.ext_iff, Matrix.cons_val_two]

section Box

variable {v w : SurfaceWord A.data b c}

/-- The Gray product has the first factor in front and high, the second at the back and low. -/
theorem box_marks (l : LineLabel f g) (l' : LineLabel v w) :
    let P := boxMark LineLabel.glyph (lineSeq l) (lineSeq l) (lineSeq l') (lineSeq l')
    let C := boxWithHoles ![2, 2, 1] [Pi.single 0 1 + Pi.single 1 1, 0]
    (P ![3 / 2, 3 / 2, 0]).stratum = ⟨1, l.label⟩ ∧ (P ![1 / 2, 1 / 2, 0]).stratum = ⟨1, l'.label⟩ ∧
      (P ![3 / 2, 1 / 2, 0]).stratum = (g.drawing (1 / 2)).stratum ∧
      (P ![1 / 2, 3 / 2, 0]).stratum = (v.drawing (1 / 2)).stratum ∧
      ![3 / 2, 3 / 2, 1 / 2] ∉ C ∧ ![1 / 2, 1 / 2, 1 / 2] ∉ C := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [boxMark, cellMark, sphereMark, innerClamp, innerCoord,
      Mark.stratum, drawing_centre, boxWithHoles, Fin.forall_fin_succ, Fin.exists_fin_succ,
      Pi.single_apply, Fin.ext_iff, Matrix.cons_val_two]

/-- In the crossing the front line starts high and ends low, the back line the reverse, and
half way up they are side by side. -/
theorem crossing_marks (l : LineLabel f g) (l' : LineLabel v w) :
    let P := crossingMark LineLabel.glyph (lineSeq l) (lineSeq l')
    (P ![3 / 2, 3 / 2, 0]).stratum = ⟨1, l.label⟩ ∧ (P ![1 / 2, 1 / 2, 0]).stratum = ⟨1, l'.label⟩ ∧
      (P ![3 / 2, 1 / 2, 1]).stratum = ⟨1, l.label⟩ ∧
        (P ![1 / 2, 3 / 2, 1]).stratum = ⟨1, l'.label⟩ ∧
      (P ![3 / 2, 1, 1 / 2]).stratum = ⟨1, l.label⟩ ∧
        (P ![1 / 2, 1, 1 / 2]).stratum = ⟨1, l'.label⟩ ∧
      (P ![3 / 2, 1, 1 / 2]).orientValue [![0, -1, 1]] = (l.sign : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [crossingMark, innerCoord, Mark.stratum, Mark.orientValue,
      drawing_centre, Matrix.cons_val_two]

/-- At every height the crossing is in front the first diagram and at the back the second, both in
half the size; with the height the first moves down the middle coordinate and the second up. -/
theorem crossing_layers
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    (glyph : Glyph A G) (X : StepSequence G f g) (Y : StepSequence G v w) (x y z : ℝ)
    (hx : x ∈ Set.Icc 0 1) :
    crossingMark glyph X Y ![5 / 4 + x / 2, 5 / 4 + y / 2 - z, z] = X.drawing glyph x y ∧
      crossingMark glyph X Y ![1 / 4 + x / 2, 1 / 4 + y / 2 + z, z] = Y.drawing glyph x y := by
  obtain ⟨h₀, h₁⟩ := hx
  constructor
  · refine (if_pos (show (1 : ℝ) ≤ 5 / 4 + x / 2 by linarith)).trans ?_
    congr 1 <;> simp [innerCoord] <;> ring
  · refine (if_neg (show ¬ (1 : ℝ) ≤ 1 / 4 + x / 2 by linarith)).trans ?_
    congr 1 <;> simp [innerCoord] <;> ring

/-- The crossing leads from the source to the target of the tensorator `σ_{X,Y}` of (3.5) and
(3.21), here written as there, with `Y` in front and `X` behind. The bottom shows, from the high to
the low end of the middle coordinate, the lines of `(X □ 1) ⊗ (1 □ Y)` in their order, and the top
those of `(1 □ Y) ⊗ (X □ 1)`. -/
theorem crossing_direction (Y : LineLabel f g) (X : LineLabel v w) :
    let P := crossingMark LineLabel.glyph (lineSeq Y) (lineSeq X)
    let lines := fun {p q : SurfaceWord A.data a c} (S : StepSequence LineLabel p q) =>
      S.gens.map fun t => (⟨1, t.2.2.2.label⟩ : Σ i, D.Label i)
    lines (((lineSeq X).grayProduct (.nil (f := g))).horizontalTensor
        (StepSequence.grayProduct (.nil (f := v)) (lineSeq Y))) =
        [(P ![3 / 2, 3 / 2, 0]).stratum, (P ![1 / 2, 1 / 2, 0]).stratum] ∧
      lines ((StepSequence.grayProduct (.nil (f := w)) (lineSeq Y)).horizontalTensor
        ((lineSeq X).grayProduct (.nil (f := f)))) =
        [(P ![1 / 2, 3 / 2, 1]).stratum, (P ![3 / 2, 1 / 2, 1]).stratum] := by
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := crossing_marks Y X
  intro P lines
  rw [h₁, h₂, h₃, h₄]
  exact ⟨rfl, rfl⟩

end Box

section Wall

open SingleWall (wall)

variable (A : AdjacencyReading wall)

/-- A family with a generator between any two words. -/
abbrev Points : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type :=
  fun _ _ => PUnit

/-- Every generator of `Points` is drawn as a crease of the wall. -/
def pointGlyph : Glyph A (Points A) :=
  fun _ _ _ _ _ => .crease ()

/-- The step of one generator between empty words in the phase `true`. -/
def pointStep : Step (Points A) (SurfaceWord.id (D := A.data) true)
    (SurfaceWord.id (D := A.data) true) :=
  ⟨true, true, SurfaceWord.id (D := A.data) true, SurfaceWord.id (D := A.data) true,
    SurfaceWord.id (D := A.data) true, SurfaceWord.id (D := A.data) true, ⟨⟩, rfl, rfl⟩

/-- A single generator is in the middle of the square. -/
theorem point_centre :
    (StepSequence.single (pointStep A)).drawing (pointGlyph A) (1 / 2) (1 / 2) = .crease () := by
  norm_num [StepSequence.single, StepSequence.drawing, StepSequence.drawingAt, StepSequence.gens,
    Step.drawing, pointStep, pointGlyph, SurfaceWord.id, slot]

/-- The first of two generators is high in the middle coordinate, and there is bulk between
them. -/
theorem point_two :
    let X := StepSequence.single (pointStep A)
    (X.comp X).drawing (pointGlyph A) (1 / 2) (3 / 4) = .crease () ∧
      (X.comp X).drawing (pointGlyph A) (1 / 2) (1 / 2) = .bulk true := by
  constructor <;>
    norm_num [StepSequence.single, StepSequence.comp, StepSequence.drawing, StepSequence.drawingAt,
      StepSequence.gens, Step.drawing, pointStep, pointGlyph, SurfaceWord.id, slot, converging,
      stackMark, bulkAfter]
  rfl

/-- On a sphere the generator of the upper diagram is on the top. -/
theorem point_sphere :
    sphereMark (pointGlyph A) (StepSequence.nil (f := SurfaceWord.id (D := A.data) true))
      (StepSequence.single (pointStep A)) ![1 / 2, 1 / 2, 1] = .crease () := by
  norm_num [sphereMark, point_centre, Matrix.cons_val_two]

/-- In the crossing the generator of the factor in front starts high in the middle coordinate. -/
theorem point_crossing :
    crossingMark (pointGlyph A) (StepSequence.single (pointStep A))
      (StepSequence.nil (f := SurfaceWord.id (D := A.data) true)) ![3 / 2, 3 / 2, 0] =
        .crease () := by
  norm_num [crossingMark, innerCoord, point_centre, Matrix.cons_val_two]

/-- The first of the stacked diagrams is at the bottom. -/
theorem point_vcomp :
    let N := StepSequence.nil (G := Points A) (f := SurfaceWord.id (D := A.data) true)
    vcompMark (pointGlyph A) (StepSequence.single (pointStep A)) N N ![1 / 2, 1 / 2, 0] =
      .crease () := by
  norm_num [vcompMark, cellMark, sphereMark, innerClamp, innerCoord, point_centre,
    Matrix.cons_val_two]

/-- The last of the stacked diagrams is at the top. -/
theorem point_vcomp_top :
    let N := StepSequence.nil (G := Points A) (f := SurfaceWord.id (D := A.data) true)
    vcompMark (pointGlyph A) N N (StepSequence.single (pointStep A)) ![1 / 2, 1 / 2, 2] =
      .crease () := by
  norm_num [vcompMark, cellMark, sphereMark, innerClamp, innerCoord, point_centre,
    Pi.single_apply, Fin.ext_iff, Matrix.cons_val_two]

/-- The first of two diagrams side by side is high in the middle coordinate. -/
theorem point_hcomp :
    let N := StepSequence.nil (G := Points A) (f := SurfaceWord.id (D := A.data) true)
    let X := StepSequence.single (pointStep A)
    hcompMark (cellPicture (pointGlyph A) X X) (cellPicture (pointGlyph A) N N)
      ![1 / 2, 3 / 2, 0] = .crease () := by
  intro N X
  refine (hcompMark_cellPicture (pointGlyph A) X X N N _).trans ?_
  norm_num [X, cellMark, sphereMark, innerClamp, innerCoord, point_centre, Pi.single_apply,
    Fin.ext_iff, Matrix.cons_val_two]

/-- Two pieces of the wall, the first pointing backwards, in the phase `true`. -/
def birthWord (hs : A.source () = false) (ht : A.target () = true) :
    SurfaceWord A.data true true :=
  ⟨[(((), -1) : A.data.D2 × ℤˣ), ((), 1)], by
    simp [IsChainFrom, DefectData₃.signedEnd, AdjacencyReading.data, hs, ht]; exact ⟨rfl, rfl, rfl⟩⟩

/-- The step in which the two pieces are born. -/
def birthStep (hs : A.source () = false) (ht : A.target () = true) :
    Step (Points A) (SurfaceWord.id (D := A.data) true) (birthWord A hs ht) :=
  ⟨true, true, SurfaceWord.id (D := A.data) true, SurfaceWord.id (D := A.data) true,
    birthWord A hs ht, SurfaceWord.id (D := A.data) true, ⟨⟩, rfl,
    SurfaceWord.ext' (by simp [SurfaceWord.comp, SurfaceWord.id, birthWord])⟩

/-- Surfaces born at a generator are absent before its time. -/
theorem birth_early (hs : A.source () = false) (ht : A.target () = true) :
    (birthStep A hs ht).drawing (pointGlyph A) (5 / 12) (5 / 9) = .bulk true := by
  unfold Step.drawing
  dsimp only
  rw [if_neg (by norm_num), if_pos (by norm_num)]
  rfl

/-- Time starts at the high end of the middle coordinate: before the birth there is bulk. -/
theorem birth_start (hs : A.source () = false) (ht : A.target () = true) :
    (StepSequence.single (birthStep A hs ht)).drawing (pointGlyph A) (2 / 3) 1 = .bulk true := by
  norm_num [StepSequence.single, StepSequence.drawing, StepSequence.drawingAt, StepSequence.gens]
  rfl

/-- A piece of the wall, then two pieces of opposite orientations. -/
def threePieces (hs : A.source () = false) (ht : A.target () = true) :
    SurfaceWord A.data false true :=
  ⟨[(((), 1) : A.data.D2 × ℤˣ), ((), -1), ((), 1)], by
    simp [IsChainFrom, DefectData₃.signedEnd, AdjacencyReading.data, hs, ht]
    exact ⟨rfl, rfl, rfl, rfl⟩⟩

/-- A piece of the wall, a birth of two pieces behind it and two pieces behind the birth. -/
def besideStep (hs : A.source () = false) (ht : A.target () = true) :
    Step (Points A) (threePieces A hs ht)
      (SurfaceWord.comp (D := A.data)
        (⟨[((), 1)], by simp [IsChainFrom, DefectData₃.signedEnd, AdjacencyReading.data, hs, ht]
                        exact ⟨rfl, rfl⟩⟩ : SurfaceWord A.data false true)
        ((birthWord A hs ht).comp (birthWord A hs ht))) :=
  ⟨true, true,
    ⟨[((), 1)], by simp [IsChainFrom, DefectData₃.signedEnd, AdjacencyReading.data, hs, ht]
                   exact ⟨rfl, rfl⟩⟩,
    SurfaceWord.id (D := A.data) true, birthWord A hs ht, birthWord A hs ht, ⟨⟩,
    SurfaceWord.ext' rfl, rfl⟩

/-- Three surfaces, the first in front of the point where nothing is yet born, and five, of which
the second and third are born there. -/
theorem converging_beside {D : DefectData.{0} 3} (s t : D.Label 2 → D.Label 3) (u : D.Label 3)
    (x y z v w : D.Label 2 × ℤˣ) :
    stackMark s t u (converging 1 1 0 [x, y, z]) (4 / 5) = .surface x ∧
      stackMark s t u (converging 1 1 0 [x, y, z]) (2 / 5) = .surface y ∧
      stackMark s t u (converging 1 1 0 [x, y, z]) (1 / 5) = .surface z ∧
      stackMark s t u (converging (1 / 2) 1 2 [x, y, z, v, w]) (19 / 30) = .surface y ∧
      stackMark s t u (converging (1 / 2) 1 2 [x, y, z, v, w]) (11 / 20) = .surface z := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [converging, slot, stackMark, List.zipIdx, List.find?]

/-- With one piece in front and two at the back the birth is at the second of four positions, the
piece in front nearer the front than the birth and the two others behind it. -/
theorem birth_beside (hs : A.source () = false) (ht : A.target () = true) :
    (besideStep A hs ht).drawing (pointGlyph A) (1 / 2) (3 / 5) = .crease () ∧
      (besideStep A hs ht).drawing (pointGlyph A) (1 / 2) (4 / 5) = .surface ((), 1) ∧
      (besideStep A hs ht).drawing (pointGlyph A) (1 / 2) (2 / 5) = .surface ((), -1) ∧
      (besideStep A hs ht).drawing (pointGlyph A) (1 / 2) (1 / 5) = .surface ((), 1) := by
  have hp : max (0 : ℝ) (1 - |4 * (1 / 2) - 2|) = 1 := by norm_num
  have h := converging_beside A.source A.target false ((), 1) ((), -1) ((), 1) ((), -1) ((), 1)
  have hg : slot (1 + 1 + 2) 1 = 3 / 5 := by norm_num [slot]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold Step.drawing <;> dsimp only <;> rw [hp]
  · exact if_pos ⟨rfl, hg.symm⟩
  · exact (if_neg fun e => absurd (e.2.trans hg) (by norm_num)).trans
      ((if_pos le_rfl).trans h.1)
  · exact (if_neg fun e => absurd (e.2.trans hg) (by norm_num)).trans
      ((if_pos le_rfl).trans h.2.1)
  · exact (if_neg fun e => absurd (e.2.trans hg) (by norm_num)).trans
      ((if_pos le_rfl).trans h.2.2.1)

/-- Shortly after, the two new pieces are apart about the position of the birth. -/
theorem birth_beside_after (hs : A.source () = false) (ht : A.target () = true) :
    (besideStep A hs ht).drawing (pointGlyph A) (5 / 8) (19 / 30) = .surface ((), -1) ∧
      (besideStep A hs ht).drawing (pointGlyph A) (5 / 8) (11 / 20) = .surface ((), 1) := by
  have hp : max (0 : ℝ) (1 - |4 * (5 / 8) - 2|) = 1 / 2 := by norm_num
  have h := converging_beside A.source A.target false ((), 1) ((), -1) ((), 1) ((), -1) ((), 1)
  refine ⟨?_, ?_⟩ <;> unfold Step.drawing <;> dsimp only <;> rw [hp]
  · exact (if_neg fun e => absurd e.1 (by norm_num)).trans
      ((if_neg (by norm_num)).trans h.2.2.2.1)
  · exact (if_neg fun e => absurd e.1 (by norm_num)).trans
      ((if_neg (by norm_num)).trans h.2.2.2.2)

/-- The square of a single step shows it at the time given by the distance from the upper side. -/
theorem drawing_single_step {c d : A.data.D3} {v w : SurfaceWord A.data c d}
    (s : Step (Points A) v w) (x y : ℝ) (hy : y < 1) :
    (StepSequence.single s).drawing (pointGlyph A) x y = s.drawing (pointGlyph A) (1 - y) x := by
  norm_num [StepSequence.single, StepSequence.drawing, StepSequence.drawingAt, StepSequence.gens,
    not_le.mpr hy]

/-- In the square of a birth there is bulk above the point where the pieces are born. -/
theorem drawing_birth_early (hs : A.source () = false) (ht : A.target () = true) :
    (StepSequence.single (birthStep A hs ht)).drawing (pointGlyph A) (5 / 9) (7 / 12) =
      .bulk true := by
  refine (drawing_single_step A _ _ _ (by norm_num)).trans ?_
  norm_num
  exact birth_early A hs ht

/-- In the square of a birth with one piece in front and two at the back the birth is at the
second of four positions, and below it the new pieces part about this position. -/
theorem drawing_beside (hs : A.source () = false) (ht : A.target () = true) :
    let X := (StepSequence.single (besideStep A hs ht)).drawing (pointGlyph A)
    X (3 / 5) (1 / 2) = .crease () ∧ X (4 / 5) (1 / 2) = .surface ((), 1) ∧
      X (2 / 5) (1 / 2) = .surface ((), -1) ∧ X (1 / 5) (1 / 2) = .surface ((), 1) ∧
      X (19 / 30) (3 / 8) = .surface ((), -1) ∧ X (11 / 20) (3 / 8) = .surface ((), 1) := by
  have e (x y : ℝ) (hy : y < 1) := drawing_single_step A (besideStep A hs ht) x y hy
  obtain ⟨h₁, h₂, h₃, h₄⟩ := birth_beside A hs ht
  obtain ⟨h₅, h₆⟩ := birth_beside_after A hs ht
  refine ⟨(e _ _ (by norm_num)).trans ?_, (e _ _ (by norm_num)).trans ?_,
    (e _ _ (by norm_num)).trans ?_, (e _ _ (by norm_num)).trans ?_,
    (e _ _ (by norm_num)).trans ?_, (e _ _ (by norm_num)).trans ?_⟩ <;> norm_num <;> assumption

/-- The square of two steps shows the first in its upper and the second in its lower half. -/
theorem drawing_two_steps {c d : A.data.D3} {v w z : SurfaceWord A.data c d}
    (s : Step (Points A) v w) (s' : Step (Points A) w z) (x y : ℝ) (hy : y < 1) :
    ((StepSequence.single s).comp (StepSequence.single s')).drawing (pointGlyph A) x y =
      if (1 - y) * 2 ≤ 1 then s.drawing (pointGlyph A) ((1 - y) * 2) x
      else s'.drawing (pointGlyph A) ((1 - y) * 2 - 1) x := by
  have h : ¬(1 - y) * 2 ≤ 0 := by linarith
  norm_num [StepSequence.single, StepSequence.comp, StepSequence.drawing, StepSequence.drawingAt,
    StepSequence.gens, h]

/-- Two pieces beside the point of a step in which nothing is yet born. -/
theorem converging_pair {D : DefectData.{0} 3} (s t : D.Label 2 → D.Label 3) (u : D.Label 3)
    (x y : D.Label 2 × ℤˣ) :
    stackMark s t u (converging 1 2 0 [x, y]) (3 / 4) = .surface x ∧
      stackMark s t u (converging 1 0 0 [x, y]) (1 / 4) = .surface y := by
  constructor <;> norm_num [converging, slot, stackMark, List.zipIdx, List.find?]

/-- A second birth behind the pieces of a first. -/
def behindStep (hs : A.source () = false) (ht : A.target () = true) :
    Step (Points A) (birthWord A hs ht) ((birthWord A hs ht).comp (birthWord A hs ht)) :=
  ⟨true, true, birthWord A hs ht, SurfaceWord.id (D := A.data) true,
    birthWord A hs ht, SurfaceWord.id (D := A.data) true, ⟨⟩,
    SurfaceWord.ext' rfl, SurfaceWord.ext' rfl⟩

/-- A second birth in front of the pieces of a first. -/
def inFrontStep (hs : A.source () = false) (ht : A.target () = true) :
    Step (Points A) (birthWord A hs ht) ((birthWord A hs ht).comp (birthWord A hs ht)) :=
  ⟨true, true, SurfaceWord.id (D := A.data) true, SurfaceWord.id (D := A.data) true,
    birthWord A hs ht, birthWord A hs ht, ⟨⟩, SurfaceWord.ext' rfl, SurfaceWord.ext' rfl⟩

/-- The two orders of two births side by side, the two sides of the interchange law, are drawn as
different diagrams with the same ends: the later point is at the back in one and in front in the
other, beside the pieces of the earlier one. -/
theorem drawing_interchange (hs : A.source () = false) (ht : A.target () = true) :
    let B := StepSequence.single (birthStep A hs ht)
    let X := (B.comp (StepSequence.single (behindStep A hs ht))).drawing (pointGlyph A)
    let Y := (B.comp (StepSequence.single (inFrontStep A hs ht))).drawing (pointGlyph A)
    X (1 / 2) (3 / 4) = .crease () ∧ X (1 / 4) (1 / 4) = .crease () ∧
      X (3 / 4) (1 / 4) = .surface ((), -1) ∧
      Y (1 / 2) (3 / 4) = .crease () ∧ Y (3 / 4) (1 / 4) = .crease () ∧
      Y (1 / 4) (1 / 4) = .surface ((), 1) ∧ ∀ x, X x 0 = Y x 0 := by
  intro B X Y
  have eX (x y : ℝ) (hy : y < 1) :=
    drawing_two_steps A (birthStep A hs ht) (behindStep A hs ht) x y hy
  have eY (x y : ℝ) (hy : y < 1) :=
    drawing_two_steps A (birthStep A hs ht) (inFrontStep A hs ht) x y hy
  have hp : max (0 : ℝ) (1 - |4 * ((1 - 1 / 4) * 2 - 1) - 2|) = 1 := by norm_num
  have hc := converging_pair A.source A.target true ((), -1) ((), 1)
  have hb : slot (2 + 1 + 0) 2 = 1 / 4 := by norm_num [slot]
  have hf : slot (0 + 1 + 2) 0 = 3 / 4 := by norm_num [slot]
  have ho : slot (0 + 1 + 0) 0 = 1 / 2 := by norm_num [slot]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun x => ?_⟩
  · refine (eX _ _ (by norm_num)).trans ((if_pos (by norm_num)).trans ?_)
    exact if_pos ⟨by norm_num, ho.symm⟩
  · refine (eX _ _ (by norm_num)).trans ((if_neg (by norm_num)).trans ?_)
    exact if_pos ⟨by norm_num, hb.symm⟩
  · refine (eX _ _ (by norm_num)).trans ((if_neg (by norm_num)).trans ?_)
    unfold Step.drawing
    dsimp only
    rw [hp]
    exact (if_neg fun e => absurd (e.2.trans hb) (by norm_num)).trans
      ((if_pos (by norm_num)).trans hc.1)
  · refine (eY _ _ (by norm_num)).trans ((if_pos (by norm_num)).trans ?_)
    exact if_pos ⟨by norm_num, ho.symm⟩
  · refine (eY _ _ (by norm_num)).trans ((if_neg (by norm_num)).trans ?_)
    exact if_pos ⟨by norm_num, hf.symm⟩
  · refine (eY _ _ (by norm_num)).trans ((if_neg (by norm_num)).trans ?_)
    unfold Step.drawing
    dsimp only
    rw [hp]
    exact (if_neg fun e => absurd (e.2.trans hf) (by norm_num)).trans
      ((if_pos (by norm_num)).trans hc.2)
  · exact (StepSequence.drawing_of_nonpos (pointGlyph A) _ le_rfl x).trans
      (StepSequence.drawing_of_nonpos (pointGlyph A) _ le_rfl x).symm

end Wall

end DefectTQFT.GrayDrawingSanity

namespace Supplements.GrayDrawing

open DefectTQFT DefectTQFT.GrayDrawingSanity GrayDiagrams

universe u

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {f g h : SurfaceWord A.data a b}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}

/-- Beside its inner cube every cell between diagrams of the same two words looks alike. -/
theorem sphereMark_beside (glyph : Glyph A G) (X X' Y Y' : StepSequence G f g) {q r : Fin 3 → ℝ}
    (h₀ : q 0 = r 0) (h₁ : q 1 = r 1) (hq : (q 0 ≤ 0 ∨ 1 ≤ q 0) ∨ q 1 ≤ 0 ∨ 1 ≤ q 1) :
    sphereMark glyph X X' (cubeClamp q) = sphereMark glyph Y Y' (cubeClamp r) := by
  rcases hq with (h | h) | h | h
  · rw [sphereMark_behind glyph X X' h, sphereMark_behind glyph Y Y' (h₀ ▸ h)]
  · rw [sphereMark_front glyph X X' h, sphereMark_front glyph Y Y' (h₀ ▸ h)]
  · rw [sphereMark_low glyph X X' h, sphereMark_low glyph Y Y' (h₁ ▸ h), h₀]
  · rw [sphereMark_high glyph X X' h, sphereMark_high glyph Y Y' (h₁ ▸ h), h₀]

/-- Rescaled to the unit cube, the diagram of a vertical composite is one of a 3-morphism from the
first sequence to the last: on the faces of the cube it shows what the cube with one vertex shows
there. -/
theorem vcomp_source_target (glyph : Glyph A G) (X Y W : StepSequence G f g) {q : Fin 3 → ℝ}
    (hq : ∃ i, q i = 0 ∨ q i = 1) :
    vcompMark glyph X Y W ![q 0, q 1, 2 * q 2] = cellMark glyph X W q := by
  have lo {x : ℝ} (hx : x = 0) : innerCoord x ≤ 0 := by norm_num [innerCoord, hx]
  have hi {x : ℝ} (hx : x = 1) : 1 ≤ innerCoord x := by norm_num [innerCoord, hx]
  obtain ⟨i, e⟩ := hq
  by_cases hz : 2 * q 2 ≤ 1
  · refine (if_pos hz).trans ?_
    rw [cellMark_eq, cellMark_eq]
    match i, e with
    | 0, e => exact sphereMark_beside glyph X Y X W rfl rfl (.inl (e.imp lo hi))
    | 1, e => exact sphereMark_beside glyph X Y X W rfl rfl (.inr (e.imp lo hi))
    | 2, e =>
      have e : q 2 = 0 := e.resolve_right fun e => by norm_num [e] at hz
      exact (sphereMark_below glyph X Y (lo (mul_eq_zero_of_right 2 e))).trans
        (sphereMark_below (q := fun i => innerCoord (q i)) glyph X W (lo e)).symm
  · refine (if_neg hz).trans ?_
    rw [cellMark_eq, cellMark_eq]
    match i, e with
    | 0, e =>
      exact sphereMark_beside glyph Y W X W (by simp) (by simp) (.inl (by simpa using e.imp lo hi))
    | 1, e =>
      exact sphereMark_beside glyph Y W X W (by simp) (by simp) (.inr (by simpa using e.imp lo hi))
    | 2, e =>
      have e : q 2 = 1 := e.resolve_left fun e => by norm_num [e] at hz
      refine (sphereMark_above glyph Y W (hi ?_)).trans (Eq.trans ?_
        (sphereMark_above (q := fun i => innerCoord (q i)) glyph X W (hi e)).symm)
      · show 2 * q 2 - (Pi.single 2 1 : Fin 3 → ℝ) 2 = 1
        norm_num [e]
      · simp

/-- With the identity of `X` in both cubes, the picture is the cylinder over `X`, in half the size,
outside of the small cubes. -/
theorem vcomp_cylinder (glyph : Glyph A G) (X : StepSequence G f g) {q : Fin 3 → ℝ}
    (hq : q ∈ boxWithHoles ![1, 1, 2] [0, Pi.single 2 1]) :
    vcompMark glyph X X X q = X.drawing glyph (innerCoord (q 0)) (innerCoord (q 1)) := by
  by_cases hz : q 2 ≤ 1
  · exact (if_pos hz).trans (cellMark_self glyph X (by simpa using hq.2 0 (by simp)))
  · have ho := hq.2 (Pi.single 2 1) (by simp)
    exact (if_neg hz).trans ((cellMark_self glyph X (by simpa using ho)).trans (by simp))

/-- A face of the unit cube lies outside of the small cube in its middle. -/
theorem mem_boxWithHoles_of_face {q : Fin 3 → ℝ} (hq : ∀ i, q i ∈ Set.Icc 0 1) {i : Fin 3}
    (hi : q i = 0 ∨ q i = 1) : q ∈ boxWithHoles ![1, 1, 1] [0] := by
  refine ⟨fun j => ?_, fun o ho => ⟨i, ?_⟩⟩
  · fin_cases j <;> exact hq _
  · obtain rfl := List.mem_singleton.1 ho
    rcases hi with e | e <;> norm_num [e]

/-- The picture of a horizontal composite is one cube wide, two cubes deep and one cube high: what
is left of its box without the two small cubes reaches from the origin to the opposite corner. -/
theorem hcomp_extent :
    let C := boxWithHoles ![1, 2, 1] [Pi.single 1 1, 0]
    IsLeast C 0 ∧ IsGreatest C ![1, 2, 1] := by
  refine ⟨⟨?_, fun q hq i => (hq.1 i).1⟩, ?_, fun q hq i => (hq.1 i).2⟩
  · refine ⟨fun i => ⟨le_rfl, by fin_cases i <;> norm_num⟩, fun o ho => ⟨0, .inl ?_⟩⟩
    obtain rfl | rfl : o = Pi.single 1 1 ∨ o = 0 := by simpa using ho
    all_goals norm_num
  · refine ⟨fun i => ⟨by fin_cases i <;> norm_num, le_rfl⟩, fun o ho => ⟨0, .inr ?_⟩⟩
    obtain rfl | rfl : o = Pi.single 1 1 ∨ o = 0 := by simpa using ho
    all_goals norm_num

/-- Whatever is drawn in their small cubes, two diagrams next to each other fit: on the common face
both show the word between them. -/
theorem hcomp_fits {glyph : Glyph A G} {X X' : StepSequence G f g} {Y Y' : StepSequence G g h}
    (Φ : CubePicture glyph X X') (Ψ : CubePicture glyph Y Y') {x z : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hz : z ∈ Set.Icc 0 1) :
    Φ.1 ![x, 0, z] = g.drawing (innerCoord x) ∧ Ψ.1 ![x, 1, z] = g.drawing (innerCoord x) := by
  have hb (y : ℝ) (hy : y = 0 ∨ y = 1) : ![x, y, z] ∈ boxWithHoles ![1, 1, 1] [0] :=
    mem_boxWithHoles_of_face (i := 1)
      (by intro i; fin_cases i <;> rcases hy with rfl | rfl <;> simp [hx.1, hx.2, hz.1, hz.2])
      (by simpa using hy)
  constructor
  · rw [Φ.2 (hb 0 (.inl rfl)), cellMark_eq]
    exact sphereMark_low glyph X X' (by norm_num [innerCoord])
  · rw [Ψ.2 (hb 1 (.inr rfl)), cellMark_eq]
    exact sphereMark_high glyph Y Y' (by norm_num [innerCoord])

/-- What the two diagrams show in their small cubes matters only there: outside of them their
horizontal composite is that of the diagrams with one vertex. -/
theorem hcomp_eqOn {glyph : Glyph A G} {X X' : StepSequence G f g} {Y Y' : StepSequence G g h}
    (Φ : CubePicture glyph X X') (Ψ : CubePicture glyph Y Y') :
    Set.EqOn (hcompMark Φ Ψ) (hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y'))
      (boxWithHoles ![1, 2, 1] [Pi.single 1 1, 0]) := by
  rintro q ⟨hq, ho⟩
  have h₀ := hq 0
  have h₁ := hq 1
  have h₂ := hq 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Set.mem_Icc] at h₀ h₁ h₂
  by_cases h : 1 ≤ q 1
  · refine (if_pos h).trans (Eq.trans (Φ.2 ⟨fun i => ?_, fun o e => ?_⟩) (if_pos h).symm)
    · fin_cases i <;> simp <;> constructor <;> linarith
    · obtain rfl := List.mem_singleton.1 e
      simpa using ho (Pi.single 1 1) (by simp)
  · refine (if_neg h).trans (Eq.trans (Ψ.2 ⟨fun i => ?_, fun o e => ?_⟩) (if_neg h).symm)
    · fin_cases i <;> simp <;> constructor <;> linarith
    · obtain rfl := List.mem_singleton.1 e
      exact ho 0 (by simp)

/-- Whatever is drawn in the small cubes, the horizontal composite leads from `X` followed by `Y`,
shown at the bottom in half the size, to `X'` followed by `Y'`, shown at the top. -/
theorem hcomp_source_target {glyph : Glyph A G} {X X' : StepSequence G f g}
    {Y Y' : StepSequence G g h} (Φ : CubePicture glyph X X') (Ψ : CubePicture glyph Y Y') {x y : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    let P := fun t z => hcompMark Φ Ψ ![1 / 4 + x / 2, t, z]
    P (5 / 4 + y / 2) 0 = X.drawing glyph x y ∧ P (1 / 4 + y / 2) 0 = Y.drawing glyph x y ∧
      P (5 / 4 + y / 2) 1 = X'.drawing glyph x y ∧ P (1 / 4 + y / 2) 1 = Y'.drawing glyph x y := by
  obtain ⟨h₁, h₂⟩ := hx
  obtain ⟨h₃, h₄⟩ := hy
  have hb (t z : ℝ) (ht : t ∈ Set.Icc 0 2) (hz : z = 0 ∨ z = 1) :
      hcompMark Φ Ψ ![1 / 4 + x / 2, t, z] =
        hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y') ![1 / 4 + x / 2, t, z] := by
    refine hcomp_eqOn Φ Ψ ⟨fun i => ?_, fun o ho => ⟨2, ?_⟩⟩
    · fin_cases i <;> rcases hz with rfl | rfl <;> simp <;> constructor <;> linarith [ht.1, ht.2]
    · have ho : o 2 = 0 := by
        rcases List.mem_pair.1 ho with rfl | rfl <;> simp
      show z - o 2 ≤ 1 / 4 ∨ 3 / 4 ≤ z - o 2
      rcases hz with rfl | rfl <;> norm_num [ho]
  obtain ⟨hi, lo, -⟩ := hcomp_layers glyph X X' Y Y' x y 0
  obtain ⟨hi', lo', -⟩ := hcomp_layers glyph X X' Y Y' x y 1
  have m₀ : 1 / 4 + y / 2 ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have m₁ : 5 / 4 + y / 2 ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
  exact ⟨(hb _ 0 m₁ (.inl rfl)).trans ((hi h₃).1 (by norm_num)),
    (hb _ 0 m₀ (.inl rfl)).trans ((lo h₄).1 (by norm_num)),
    (hb _ 1 m₁ (.inr rfl)).trans ((hi' h₃).2 (by norm_num)),
    (hb _ 1 m₀ (.inr rfl)).trans ((lo' h₄).2 (by norm_num))⟩

/-- The horizontal composite shows the first diagram at the high end of the middle coordinate and
the second at the low end, and each may show anything in its small cube and outside of its unit
cube. -/
theorem exists_hcomp_free (glyph : Glyph A G) (X X' : StepSequence G f g)
    (Y Y' : StepSequence G g h) (m m' : Mark D.Label) :
    ∃ (Φ : CubePicture glyph X X') (Ψ : CubePicture glyph Y Y'),
      let P := hcompMark Φ Ψ
      P ![1 / 2, 3 / 2, 1 / 2] = m ∧ P ![3 / 2, 3 / 2, 1 / 2] = m ∧
        P ![1 / 2, 1 / 2, 1 / 2] = m' ∧ P ![3 / 2, 1 / 2, 1 / 2] = m' := by
  classical
  have hc : (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) ∉ boxWithHoles ![1, 1, 1] [0] := by
    rintro ⟨-, h⟩
    obtain ⟨i, hi⟩ := h 0 (by simp)
    fin_cases i <;> norm_num at hi
  have ho : (![3 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) ∉ boxWithHoles ![1, 1, 1] [0] := fun h => by
    have := (h.1 0).2
    norm_num at this
  let free {f g : SurfaceWord A.data a b} (X X' : StepSequence G f g) (m : Mark D.Label) :
      CubePicture glyph X X' :=
    ⟨fun q => if q ∈ boxWithHoles ![1, 1, 1] [0] then cellMark glyph X X' q else m,
      fun _ hq => if_pos hq⟩
  have e (t : ℝ) : (![t, 3 / 2, 1 / 2] : Fin 3 → ℝ) - Pi.single 1 1 = ![t, 1 / 2, 1 / 2] := by
    funext i
    fin_cases i <;> norm_num
  refine ⟨free X X' m, free Y Y' m', (if_pos (by norm_num)).trans ?_,
    (if_pos (by norm_num)).trans ?_, (if_neg (by norm_num)).trans (if_neg hc),
    (if_neg (by norm_num)).trans (if_neg ho)⟩
  · exact (congrArg (free X X' m).1 (e _)).trans (if_neg hc)
  · exact (congrArg (free X X' m).1 (e _)).trans (if_neg ho)

/-- Two cylinders next to each other are the cylinder over the composite diagram, in half the size,
after a rescaling of the middle coordinate. -/
theorem hcomp_cylinder {glyph : Glyph A G} {X : StepSequence G f g} {Y : StepSequence G g h}
    (Φ : CubePicture glyph X X) (Ψ : CubePicture glyph Y Y) :
    ∃ V : ℝ → ℝ, StrictMono V ∧ V 0 = 0 ∧ V 1 = 2 ∧ ∀ x y z,
      ![x, V y, z] ∈ boxWithHoles ![1, 2, 1] [Pi.single 1 1, 0] →
        hcompMark Φ Ψ ![x, V y, z] = (X.comp Y).drawing glyph (innerCoord x) y := by
  obtain ⟨V, -, h₁, h₂, h₃, hV⟩ := exists_rescaled_drawing_comp glyph X Y
  refine ⟨V, h₁, h₂, h₃, fun x y z hq => (hcomp_eqOn Φ Ψ hq).trans ?_⟩
  rw [hcompMark_cellPicture, hV]
  refine if_congr Iff.rfl ?_ ?_
  · exact (cellMark_self glyph X (by simpa using hq.2 (Pi.single 1 1) (by simp))).trans (by simp)
  · exact cellMark_self glyph Y (by simpa using hq.2 0 (by simp))

/-- In a stack the bulk between a surface and the next one below it is the one below the first. -/
theorem stackMark_next (s t : D.Label 2 → D.Label 3) (a : D.Label 3) (l : List (D.Label 2 × ℤˣ))
    {k : ℕ} (hk : k < l.length) {x : ℝ} (h₁ : slot l.length (k + 1) < x)
    (h₂ : x < slot l.length k) :
    stackMark s t a (evenlySpaced l) x = .bulk (DefectData₃.signedEnd t s l[k]) := by
  have hN : (0 : ℝ) < (l.length : ℝ) + 1 := by positivity
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hk
  have hc' : (l.length : ℝ) = k + c + 1 := by exact_mod_cast hc
  have e (m : ℝ) :
      1 - m / ((l.length : ℝ) + 1) = ((l.length : ℝ) + 1 - m) / ((l.length : ℝ) + 1) := by
    field_simp
  rw [slot, e, div_lt_iff₀ hN] at h₁
  rw [slot, e, lt_div_iff₀ hN] at h₂
  push_cast at h₁
  have key := stackMark_evenlySpaced_between (s := s) (t := t) (a := a) (l := l) (x := x) (c := c)
    fun m _ _ => ⟨fun hm => ?_, fun hm => ?_⟩
  · rw [key, show l.length - c = k + 1 by omega]
    simp [bulkAfter, hk]
  · have : (m : ℝ) ≤ c := by exact_mod_cast hm
    linarith
  · have : (c : ℝ) + 1 ≤ m := by exact_mod_cast hm
    linarith

/-- The cube of a word without planes is filled with its bulk, and between a plane of a word and the
next one behind it is the bulk behind the first. -/
theorem drawing_bulk (x : ℝ) : (SurfaceWord.id (D := A.data) a).drawing x = .bulk a ∧
    ∀ k (hk : k < f.letters.length), slot f.letters.length (k + 1) < x →
      x < slot f.letters.length k →
        f.drawing x = .bulk (DefectData₃.signedEnd A.target A.source f.letters[k]) :=
  ⟨rfl, fun _ hk h₁ h₂ => stackMark_next A.source A.target a f.letters hk h₁ h₂⟩

/-- The interchange law is drawn as in `drawing_interchange` for the data of a single wall. -/
theorem exists_interchange :
    ∃ (A : AdjacencyReading SingleWall.wall) (hs : A.source () = false) (ht : A.target () = true),
      let B := StepSequence.single (birthStep A hs ht)
      let X := (B.comp (StepSequence.single (behindStep A hs ht))).drawing (pointGlyph A)
      let Y := (B.comp (StepSequence.single (inFrontStep A hs ht))).drawing (pointGlyph A)
      X (1 / 4) (1 / 4) = .crease () ∧ Y (1 / 4) (1 / 4) = .surface ((), 1) ∧
        ∀ x, X x 0 = Y x 0 := by
  obtain ⟨A, hs, ht⟩ := SingleWall.exists_reading
  obtain ⟨-, h₁, -, -, -, h₂, h₃⟩ := drawing_interchange A hs ht
  exact ⟨A, hs, ht, h₁, h₂, h₃⟩

/-- On the data of three walls around a line there are a line where the walls begin and one where
they end, and these are drawn, downwards and upwards, in the composites and in the crossing. -/
theorem exists_composites_of_lines :
    ∃ (A : AdjacencyReading ThreeWalls.data) (a : A.data.D3) (w : SurfaceWord A.data a a)
      (l : LineLabel (SurfaceWord.id (D := A.data) a) w)
      (m : LineLabel w (SurfaceWord.id (D := A.data) a)), w.letters.length = 3 ∧
      vcompMark LineLabel.glyph (lineSeq l) (lineSeq l) (lineSeq l) ![1 / 2, 1 / 2, 9 / 8] =
        .line l.label (-1) ∧
      hcompMark (cellPicture LineLabel.glyph (lineSeq l) (lineSeq l))
        (cellPicture LineLabel.glyph (lineSeq m) (lineSeq m)) ![1 / 2, 1 / 2, 7 / 8] =
          .line m.label 1 ∧
      crossingMark (A := A) LineLabel.glyph (lineSeq l) (lineSeq (A := A) (a := a) (b := a) m)
        ![3 / 2, 3 / 2, 0] = .line l.label (-1) := by
  obtain ⟨A, a, w, x, h₁, -, -, ⟨l, -, hl⟩, m, -, hm⟩ := glyph_three_walls
  have el : l.sign = -1 := by
    rcases Int.units_eq_one_or l.sign with h | h
    · norm_num [LineLabel.glyph, Mark.orientValue, h] at hl
    · exact h
  have em : m.sign = 1 := by
    rcases Int.units_eq_one_or m.sign with h | h
    · exact h
    · norm_num [LineLabel.glyph, Mark.orientValue, h] at hm
  refine ⟨A, a, w, l, m, h₁, el ▸ (vcomp_three_lines (A := A) (a := a) (b := a) l l l).2.2.1,
    em ▸ (hcomp_four_lines (A := A) (a := a) (b := a) l l m m).2.2.2, ?_⟩
  norm_num [crossingMark, innerCoord, Matrix.cons_val_two]
  exact el ▸ drawing_centre (A := A) (a := a) (b := a) l

/-- The labels of the lines of a sequence, in their order. -/
def lineStrata (S : StepSequence LineLabel f g) : List (Σ i, D.Label i) :=
  S.gens.map fun t => ⟨1, t.2.2.2.label⟩

section Crossing

variable {c : D.Label 3} {v w : SurfaceWord A.data b c}

/-- The crossing, with `Y` in front and `X` behind, starts from the source `(X □ 1) ⊗ (1 □ Y)` of the
tensorator `σ_{X,Y}` of (3.5): the lines of this diagram in their order are those on the bottom, from
the high to the low end of the middle coordinate. -/
theorem crossing_source (Y : LineLabel f g) (X : LineLabel v w) :
    lineStrata (((lineSeq X).grayProduct (.nil (f := g))).horizontalTensor
        (StepSequence.grayProduct (.nil (f := v)) (lineSeq Y))) =
      [![3 / 2, 3 / 2, 0], ![1 / 2, 1 / 2, 0]].map fun q =>
        (crossingMark LineLabel.glyph (lineSeq Y) (lineSeq X) q).stratum :=
  (crossing_direction Y X).1

/-- It ends at the target `(1 □ Y) ⊗ (X □ 1)` of the tensorator: the lines of this diagram in their
order are those on the top. -/
theorem crossing_target (Y : LineLabel f g) (X : LineLabel v w) :
    lineStrata ((StepSequence.grayProduct (.nil (f := w)) (lineSeq Y)).horizontalTensor
        ((lineSeq X).grayProduct (.nil (f := f)))) =
      [![1 / 2, 3 / 2, 1], ![3 / 2, 1 / 2, 1]].map fun q =>
        (crossingMark LineLabel.glyph (lineSeq Y) (lineSeq X) q).stratum :=
  (crossing_direction Y X).2

/-- Half way up both lines of the crossing keep their orientations. -/
theorem crossing_upright (Y : LineLabel f g) (X : LineLabel v w) :
    crossingMark LineLabel.glyph (lineSeq Y) (lineSeq X) ![3 / 2, 1, 1 / 2] = .line Y.label Y.sign ∧
      crossingMark LineLabel.glyph (lineSeq Y) (lineSeq X) ![1 / 2, 1, 1 / 2] =
        .line X.label X.sign := by
  constructor <;> norm_num [crossingMark, innerCoord, Matrix.cons_val_two] <;>
    exact drawing_centre (A := A) _

end Crossing

end Supplements.GrayDrawing

end
