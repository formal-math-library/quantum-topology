/-
Tests of presented spheres and balls.
-/
import Canon.DefectTQFT.Gray.Presentation
import Canon.DefectTQFT.Gray.Diagram3d.Sanity
import Canon.DefectTQFT.Gray.DualPresentation.Sanity
import Canon.Lemmas.DefectTQFT.Gray.Realise.Presentations
import Canon.Lemmas.DefectTQFT.Gray.Realise.PresentationIndependence
import Canon.Lemmas.DefectTQFT.Gray.ThreeWallsLine
import Canon.Lemmas.DefectTQFT.Gray.Crossing.Mirror
import Canon.Lemmas.FurtherTheory.ChartedSphere.LineLabels
import Canon.Lemmas.FurtherTheory.ChartedSphere.Mirror
import Canon.Lemmas.FurtherTheory.ChartedSphere.Points
import Canon.Lemmas.FurtherTheory.ChartedSphere.Round
import Canon.Lemmas.FurtherTheory.ChartedSphere.TwoLines
import Canon.Lemmas.FurtherTheory.ChartedSphere.Uniqueness
import Canon.Lemmas.FurtherNotions.DefectSphere
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
Points of presented spheres and their places in the balls of the compositions.
-/

noncomputable section

namespace DefectTQFT.GrayPresentationSanity

universe u

open StratifiedComplex

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}

/-- A nonempty object fills the hole at one corner only. -/
theorem fillsHole_corner {S : DefectObj D} {W : StratifiedComplex D.Label 0}
    {X : Set (Fin 3 → ℝ)} {μ ν : (Fin 3 → ℝ) → Mark D.Label}
    {n n' : (Fin 3 → ℝ) → List (Fin 3 → ℝ)} (φ : W.PictureIso X μ n)
    (ψ : S.complex.PictureIso cubeBoundary ν n') {m : ℕ → ℕ}
    {o o' : Fin 3 → ℝ} (x : S.complex.Space) (h : φ.FillsHole ψ m o) (h' : φ.FillsHole ψ m o') :
    o = o' := by
  funext i
  simpa [holePlace] using congrFun ((h x).unique (h' x)) i

/-- The object around a hole covers it: each point of the boundary of the inner cube is the place of
one of its points. -/
theorem fillsHole_covers {S : DefectObj D} {W : StratifiedComplex D.Label 0}
    {X : Set (Fin 3 → ℝ)} {μ ν : (Fin 3 → ℝ) → Mark D.Label}
    {n n' : (Fin 3 → ℝ) → List (Fin 3 → ℝ)} (φ : W.PictureIso X μ n)
    (ψ : S.complex.PictureIso cubeBoundary ν n') {m : ℕ → ℕ} {o : Fin 3 → ℝ} (h : φ.FillsHole ψ m o)
    (q : cubeBoundary) : ∃ x : S.complex.Space, φ.SitsAt m x (holePlace o q) :=
  ⟨ψ.toHomeomorph.symm q, by simpa using h (ψ.toHomeomorph.symm q)⟩

/-- The corners of the inner cube at the corner `(1, 0, 2)` stand for those of the unit cube. -/
theorem holePlace_corners :
    holePlace ![1, 0, 2] ![0, 0, 0] = ![5 / 4, 1 / 4, 9 / 4] ∧
      holePlace ![1, 0, 2] ![1, 1, 1] = ![7 / 4, 3 / 4, 11 / 4] := by
  constructor <;> funext i <;> fin_cases i <;> norm_num [holePlace, Matrix.cons_val_two]

/-- The incoming end of a composition is the disjoint union of the two spheres around its holes: the
vertices of the first become `firstSummand v`, those of the second `secondSummand v`, no number is
of both kinds, and every number is of one. -/
theorem summands_partition
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    {glyph : Glyph A G} :
    (∀ v w, firstSummand v ≠ secondSummand w) ∧
      (∀ u, ∃ v, firstSummand v = u ∨ secondSummand v = u) ∧
      ∀ (S : FurtherTheory.SphereChoice glyph) {a b : A.data.D3} {f g : SurfaceWord A.data a b}
        (X Y W : StepSequence G f g), ((S.sphere X Y).tensor (S.sphere Y W)).complex =
          ((S.sphere X Y).complex.map firstSummand).union
            ((S.sphere Y W).complex.map secondSummand) := by
  refine ⟨fun v w => by unfold firstSummand secondSummand; omega, fun u => ⟨u / 2, ?_⟩,
    fun _ _ _ _ _ _ _ _ => rfl⟩
  unfold firstSummand secondSummand
  omega

/-- The top centre of the boundary of the unit cube. -/
def topCentre : cubeBoundary :=
  ⟨![1 / 2, 1 / 2, 1], fun i => by fin_cases i <;> norm_num, 2, Or.inr rfl⟩

/-- The bottom centre of the boundary of the unit cube. -/
def bottomCentre : cubeBoundary :=
  ⟨![1 / 2, 1 / 2, 0], fun i => by fin_cases i <;> norm_num, 2, Or.inl rfl⟩

variable {f g : SurfaceWord A.data a b} (P : Presentation (LineLabel.glyph (A := A)))

/-- The point of the sphere of `X` and `X'` at the top centre. -/
def topPoint (X X' : StepSequence LineLabel f g) : (P.sphere X X').complex.Space :=
  (P.sphereChart X X').toHomeomorph.symm topCentre

/-- A presented sphere shows the second diagram on the top and the first on the bottom. -/
theorem sphere_centres (X X' : StepSequence LineLabel f g) :
    (P.sphere X X').complex.labelAt
        ((P.sphereChart X X').toHomeomorph.symm topCentre) =
      some (X'.drawing LineLabel.glyph (1 / 2) (1 / 2)).stratum ∧
    (P.sphere X X').complex.labelAt
        ((P.sphereChart X X').toHomeomorph.symm bottomCentre) =
      some (X.drawing LineLabel.glyph (1 / 2) (1 / 2)).stratum := by
  constructor <;> rw [(P.sphereChart X X').labelAt_eq, Homeomorph.apply_symm_apply] <;>
    simp [sphereMark, topCentre, bottomCentre]

/-- In the vertical composite the top of the first sphere lies below the middle level and the
bottom of the second above it. -/
theorem vcomp_levels (X Y W : StepSequence LineLabel f g) :
    ∃ φ : (P.vcomp X Y W).complex.PictureIso
      (boxWithHoles ![1, 1, 2] [0, Pi.single 2 1])
      (vcompMark LineLabel.glyph X Y W) fun _ => [],
      φ.SitsAt (fun v => (P.vcomp X Y W).inMap (2 * v))
          ((P.sphereChart X Y).toHomeomorph.symm topCentre)
          ![1 / 2, 1 / 2, 3 / 4] ∧
        φ.SitsAt (fun v => (P.vcomp X Y W).inMap (2 * v + 1))
          ((P.sphereChart Y W).toHomeomorph.symm bottomCentre)
          ![1 / 2, 1 / 2, 5 / 4] := by
  obtain ⟨φ, -, h₁, h₂⟩ := P.vcomp_isBall X Y W
  refine ⟨φ, ?_, ?_⟩
  · convert h₁ _ using 1
    · rfl
    · funext i
      simp only [holePlace, Homeomorph.apply_symm_apply]
      fin_cases i <;> norm_num [topCentre, Matrix.cons_val_two]
  · convert h₂ _ using 1
    · rfl
    · funext i
      simp only [holePlace, Homeomorph.apply_symm_apply]
      fin_cases i <;> norm_num [bottomCentre, Pi.single_apply, Fin.ext_iff, Matrix.cons_val_two]

/-- The outer sphere of the vertical composite has its top on the top of the box, at height
two. -/
theorem vcomp_top (X Y W : StepSequence LineLabel f g) :
    ∃ (φ : (P.vcomp X Y W).complex.PictureIso
      (boxWithHoles ![1, 1, 2] [0, Pi.single 2 1])
      (vcompMark LineLabel.glyph X Y W) fun _ => []) (r : Fin 3 → ℝ),
      φ.SitsAt (P.vcomp X Y W).outMap
          ((P.sphereChart X W).toHomeomorph.symm topCentre) r ∧ r 2 = 2 := by
  obtain ⟨φ, hout, -, -⟩ := P.vcomp_isBall X Y W
  obtain ⟨r, hr, hf⟩ := hout.exists_sitsAt ((P.sphereChart X W).toHomeomorph.symm topCentre)
  refine ⟨φ, r, hr, ?_⟩
  have h := (hf 2).2
  rw [Homeomorph.apply_symm_apply] at h
  simpa [topCentre, Matrix.cons_val_two] using h (by simp [topCentre, Matrix.cons_val_two])

variable {c : D.Label 3} {h : SurfaceWord A.data a b} {v w : SurfaceWord A.data b c}

/-- In the horizontal composite the first sphere is around the hole at high, the second around
the one at low middle coordinate. -/
theorem hcomp_sides (X X' : StepSequence LineLabel f g) (Y Y' : StepSequence LineLabel g h) :
    ∃ φ : (P.hcomp X X' Y Y').complex.PictureIso
      (boxWithHoles ![1, 2, 1] [Pi.single 1 1, 0])
      (hcompMark (cellPicture LineLabel.glyph X X') (cellPicture LineLabel.glyph Y Y')) fun _ => [],
      φ.SitsAt (fun v => (P.hcomp X X' Y Y').inMap (2 * v)) (topPoint P X X')
          ![1 / 2, 3 / 2, 3 / 4] ∧
        φ.SitsAt (fun v => (P.hcomp X X' Y Y').inMap (2 * v + 1)) (topPoint P Y Y')
          ![1 / 2, 1 / 2, 3 / 4] := by
  obtain ⟨φ, -, h₁, h₂⟩ := P.hcomp_isBall X X' Y Y'
  refine ⟨φ, ?_, ?_⟩
  · convert h₁ _ using 1
    · rfl
    · funext i
      simp only [holePlace, topPoint, Homeomorph.apply_symm_apply]
      fin_cases i <;> norm_num [topCentre, Pi.single_apply, Fin.ext_iff, Matrix.cons_val_two]
  · convert h₂ _ using 1
    · rfl
    · funext i
      simp only [holePlace, topPoint, Homeomorph.apply_symm_apply]
      fin_cases i <;> norm_num [topCentre, Matrix.cons_val_two]

/-- In the Gray product the first sphere is in front and high, the second at the back and low. -/
theorem box_corners (X X' : StepSequence LineLabel f g) (Y Y' : StepSequence LineLabel v w) :
    ∃ φ : (P.box X X' Y Y').complex.PictureIso
      (boxWithHoles ![2, 2, 1] [Pi.single 0 1 + Pi.single 1 1, 0])
      (boxMark LineLabel.glyph X X' Y Y') fun _ => [],
      φ.SitsAt (fun v => (P.box X X' Y Y').inMap (2 * v)) (topPoint P X X')
          ![3 / 2, 3 / 2, 3 / 4] ∧
        φ.SitsAt (fun v => (P.box X X' Y Y').inMap (2 * v + 1)) (topPoint P Y Y')
          ![1 / 2, 1 / 2, 3 / 4] := by
  obtain ⟨φ, -, h₁, h₂⟩ := P.box_isBall X X' Y Y'
  refine ⟨φ, ?_, ?_⟩
  · convert h₁ _ using 1
    · rfl
    · funext i
      simp only [holePlace, topPoint, Homeomorph.apply_symm_apply]
      fin_cases i <;> norm_num [topCentre, Pi.single_apply, Fin.ext_iff, Matrix.cons_val_two]
  · convert h₂ _ using 1
    · rfl
    · funext i
      simp only [holePlace, topPoint, Homeomorph.apply_symm_apply]
      fin_cases i <;> norm_num [topCentre, Matrix.cons_val_two]

/-- The ball of an identity has the stratum of the diagram at the centre of the cube. -/
theorem idBall_centre (X : StepSequence LineLabel f g) :
    ∃ x : (P.idBall X).complex.Space, (P.idBall X).complex.labelAt x =
      some (X.drawing LineLabel.glyph (1 / 2) (1 / 2)).stratum := by
  obtain ⟨φ, -⟩ := P.idBall_isBall X
  have hc : ![1 / 2, 1 / 2, 1 / 2] ∈ boxWithHoles ![1, 1, 1] [] :=
    ⟨fun i => by fin_cases i <;> norm_num, fun o h => absurd h List.not_mem_nil⟩
  refine ⟨φ.toHomeomorph.symm ⟨_, hc⟩, ?_⟩
  rw [φ.labelAt_eq, Homeomorph.apply_symm_apply]
  rfl

/-- In the crossing the factor in front is high in the middle coordinate at the bottom and low
at the top. -/
theorem crossing_levels (X : StepSequence LineLabel f g) (Y : StepSequence LineLabel v w) :
    ∃ x y : (P.crossing X Y).complex.Space,
      (P.crossing X Y).complex.labelAt x =
          some (crossingMark LineLabel.glyph X Y ![3 / 2, 3 / 2, 0]).stratum ∧
        (P.crossing X Y).complex.labelAt y =
          some (crossingMark LineLabel.glyph X Y ![3 / 2, 1 / 2, 1]).stratum := by
  obtain ⟨φ, -⟩ := P.crossing_isBall X Y
  have hx : ![3 / 2, 3 / 2, 0] ∈ boxWithHoles ![2, 2, 1] [] :=
    ⟨fun i => by fin_cases i <;> norm_num, fun o h => absurd h List.not_mem_nil⟩
  have hy : ![3 / 2, 1 / 2, 1] ∈ boxWithHoles ![2, 2, 1] [] :=
    ⟨fun i => by fin_cases i <;> norm_num, fun o h => absurd h List.not_mem_nil⟩
  refine ⟨φ.toHomeomorph.symm ⟨_, hx⟩, φ.toHomeomorph.symm ⟨_, hy⟩, ?_, ?_⟩ <;>
    rw [φ.labelAt_eq, Homeomorph.apply_symm_apply]

/-- A bordism into the empty surface is no ball: the boundary of the box must be covered. -/
theorem not_isBall_empty {M : DefectObj D} (W : DefectBordism M (DefectObj.empty D))
    (μ : (Fin 3 → ℝ) → Mark D.Label) {ν : (Fin 3 → ℝ) → Mark D.Label}
    {n : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}
    (ψ : (DefectObj.empty D).complex.PictureIso cubeBoundary ν n) : ¬ W.IsBall μ ![1, 1, 1] ψ := by
  rintro ⟨φ, hφ⟩
  obtain ⟨x, -⟩ := hφ.exists_point (r := 0) (fun i => by fin_cases i <;> simp) ⟨0, Or.inl rfl⟩
  have h := x.2.2.2.1
  simp [DefectObj.empty, StratifiedComplex.empty, StratifiedComplex.faces] at h

/-- The choice of a ball is harmless: two bordisms with the picture of the vertical composition on
the same three spheres, the inner ones filling the holes, are the same morphism, so every theory
gives them one map. -/
theorem vcomp_ball_unique
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    {glyph : Glyph A G} (hglyph : glyph.IsLineOrFold) {f g : SurfaceWord A.data a b}
    (P : Presentation glyph) (X Y W : StepSequence G f g)
    {V : DefectBordism ((P.sphere X Y).tensor (P.sphere Y W)) (P.sphere X W)}
    (hV : V.IsBallWithHoles (vcompMark glyph X Y W) ![1, 1, 2] (P.sphereChart X W)
      (P.sphereChart X Y) 0 (P.sphereChart Y W) (Pi.single 2 1)) :
    V.toHom = (P.vcomp X Y W).toHom := by
  replace hglyph : glyph.IsLineOrTurn := hglyph.isLineOrTurn
  obtain ⟨η, hη₀, hη, hX⟩ := X.exists_margin glyph
  obtain ⟨η', hη'₀, -, hW⟩ := W.exists_margin glyph
  have h₀ : 0 < min η η' := lt_min hη₀ hη'₀
  have h₄ : min η η' ≤ 1 / 4 := (min_le_left _ _).trans hη
  obtain ⟨F₀, hF, hFq⟩ := exists_gridFrame (n := 0) one_pos three_pos
    (isLineCoord_cellCoord h₀ h₄) (isColumnTime_cellCoord h₀ h₄) isLineCoord_rows
  obtain ⟨δ, hδ₀, hδ, hflat, hbd⟩ := exists_flat_vcompCells (Y := Y) glyph h₀ h₄
    (hX _ (min_le_left _ _)) (hW _ (min_le_right _ _)) hFq
  obtain ⟨κ, hκA, hκ⟩ := exists_cellScale
  have hFκ := hF.trans_axisBox hκA (lo' := fun _ => 1 / 4) (hi' := ![3 / 4, 3 / 4, 7 / 4])
    (funext fun i => by simp [hκ]; norm_num)
    (funext fun i => by fin_cases i <;> simp [hκ] <;> norm_num)
  have hmark := vcompMark_cellScale glyph X Y W hκ
  have hholes : ∀ p ∈ [(0 : Fin 3 → ℝ), Pi.single 2 1], ∀ i,
      (1 / 4 : ℝ) ≤ p i + 1 / 4 ∧ p i + 3 / 4 ≤ (![3 / 4, 3 / 4, 7 / 4] : Fin 3 → ℝ) i := by
    intro p hp i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> fin_cases i <;> simp <;> norm_num
  have key := fun {U : DefectBordism ((P.sphere X Y).tensor (P.sphere Y W)) (P.sphere X W)}
      (h : U.IsBallWithHoles (vcompMark glyph X Y W) ![1, 1, 2] (P.sphereChart X W)
        (P.sphereChart X Y) 0 (P.sphereChart Y W) (Pi.single 2 1)) =>
    h.isFrameNormal (isRegularPicture_vcompMark glyph hglyph X Y W _) hFκ (fun i => by norm_num)
      (fun i => by fin_cases i <;> norm_num) hholes (vcompMark_boxClamp glyph X Y W) hδ₀
      (by linarith) (isSphereDiagram_of_eqOn glyph hglyph
        (by simpa only [Homeomorph.trans_apply, hmark] using hflat)
        (by simpa only [Homeomorph.trans_apply, hmark] using hbd))
      (by simpa only [Homeomorph.trans_apply, hmark] using hbd)
  refine IsFramedNormal.unique ⟨_, key hV⟩ ⟨_, key (P.vcomp_isBall X Y W)⟩
    (vcompMark_boxClamp glyph X Y W) (fun r hr => ?_) fun x => ?_
  · simp only [holesComplement, Set.mem_ofPred_eq, not_forall, not_exists, not_or, not_le] at hr
    obtain ⟨p, hp, hr⟩ := hr
    exact ⟨fun i => by linarith [(hholes p hp i).1, (hr i).1],
      fun i => by linarith [(hholes p hp i).2, (hr i).2]⟩
  · have key' : ∀ p ∈ [(0 : Fin 3 → ℝ), Pi.single 2 1], ∀ q : Fin 3 → ℝ,
        (∀ i, q i ∈ Set.Icc (0 : ℝ) 1) →
          holePlace p q ∈ Set.Icc (fun _ => (1 / 4 : ℝ)) ![3 / 4, 3 / 4, 7 / 4] := fun p hp q hq =>
      ⟨fun i => by simp only [holePlace]; linarith [(hholes p hp i).1, (hq i).1],
        fun i => by simp only [holePlace]; linarith [(hholes p hp i).2, (hq i).2]⟩
    rcases exists_tensor_point (P.sphere X Y) (P.sphere Y W) x with ⟨y, hy⟩ | ⟨y, hy⟩
    · rw [tensorPlace_left y x hy]
      exact key' 0 (by simp) _ ((P.sphereChart X Y).toHomeomorph y).2.1
    · rw [tensorPlace_right y x hy]
      exact key' (Pi.single 2 1) (by simp) _ ((P.sphereChart Y W).toHomeomorph y).2.1

/-- The place of the first of two lines on the top face. -/
def topFirst : cubeBoundary :=
  ⟨![1 / 2, 3 / 4, 1], fun i => by fin_cases i <;> norm_num, 2, Or.inr rfl⟩

/-- The point below it on the bottom face. -/
def bottomFirst : cubeBoundary :=
  ⟨![1 / 2, 3 / 4, 0], fun i => by fin_cases i <;> norm_num, 2, Or.inl rfl⟩

/-- The stratum of the sphere of `X` and `X'` at a place on the boundary of the cube. -/
def stratumAt (S : FurtherTheory.SphereChoice (LineLabel.glyph (A := A)))
    (X X' : StepSequence LineLabel f g) (q : cubeBoundary) : Option (Σ i, D.Label i) :=
  (S.sphere X X').complex.labelAt ((S.sphereChart X X').toHomeomorph.symm q)

/-- In a choice of spheres alone the centre of the top already shows the target and that of the
bottom the source, and the faces of the middle coordinate show the two words: the first at high, the
second at low. -/
theorem sphereChoice_faces (S : FurtherTheory.SphereChoice (LineLabel.glyph (A := A)))
    (X X' : StepSequence LineLabel f g) :
    stratumAt S X X' topCentre = some (X'.drawing LineLabel.glyph (1 / 2) (1 / 2)).stratum ∧
      stratumAt S X X' bottomCentre = some (X.drawing LineLabel.glyph (1 / 2) (1 / 2)).stratum ∧
      ∀ q : cubeBoundary, q.1 2 ≠ 0 → q.1 2 ≠ 1 →
        (q.1 1 = 1 → stratumAt S X X' q = some (f.drawing (q.1 0)).stratum) ∧
        (q.1 1 = 0 → stratumAt S X X' q = some (g.drawing (q.1 0)).stratum) := by
  refine ⟨?_, ?_, fun q h₀ h₁ => ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
    rw [stratumAt, (S.sphereChart X X').labelAt_eq, Homeomorph.apply_symm_apply]
  · simp [sphereMark, topCentre]
  · simp [sphereMark, bottomCentre]
  · simp [sphereMark, h₀, h₁, h]
  · simp [sphereMark, h₀, h₁, h]

/-- The empty surface is no sphere: every point of the boundary of the cube is a point of it. -/
theorem sphereChoice_ne_empty (S : FurtherTheory.SphereChoice (LineLabel.glyph (A := A)))
    (X X' : StepSequence LineLabel f g) : S.sphere X X' ≠ DefectObj.empty D := by
  intro h
  have x := (S.sphereChart X X').toHomeomorph.symm topCentre
  rw [h] at x
  have hx := x.2.2.2.1
  simp [DefectObj.empty, StratifiedComplex.empty, StratifiedComplex.faces] at hx

open FurtherTheory.ChartedSphere in
/-- A real example: for a surface that ends on lines of two kinds there is a choice of spheres, and
in every one the sphere whose top shows a strip of the surface between two lines, over an empty
bottom, has the first line on top and only the phase opposite to it. -/
theorem exists_sphereChoice :
    ∃ (A : AdjacencyReading strips) (a : A.data.D3) (g : SurfaceWord A.data a a)
      (l : LineLabel (SurfaceWord.id (D := A.data) a) g)
      (l' : LineLabel g (SurfaceWord.id (D := A.data) a)),
      Nonempty (FurtherTheory.SphereChoice (LineLabel.glyph (A := A))) ∧
      ∀ S : FurtherTheory.SphereChoice (LineLabel.glyph (A := A)),
        let w := SurfaceWord.id (D := A.data) a
        let s : Step LineLabel w g := ⟨a, a, w, w, g, w, l, rfl, (SurfaceWord.comp_id g).symm⟩
        let s' : Step LineLabel g w := ⟨a, a, w, g, w, w, l', (SurfaceWord.comp_id g).symm, rfl⟩
        (S.sphere .nil ((StepSequence.single s).comp (.single s'))).complex.labelAt
            ((S.sphereChart .nil ((StepSequence.single s).comp (.single s'))).toHomeomorph.symm
              topFirst) = some ⟨1, l.label⟩ ∧
          (S.sphere .nil ((StepSequence.single s).comp (.single s'))).complex.labelAt
            ((S.sphereChart .nil ((StepSequence.single s).comp (.single s'))).toHomeomorph.symm
              bottomFirst) = some ⟨3, a⟩ := by
  obtain ⟨A, a, g, l, l', -⟩ := exists_strip
  refine ⟨A, a, g, l, l', (nonempty_presentation (LineLabel.isLineOrFold_glyph (A := A))).map
    (·.toSphereChoice), fun S => ?_⟩
  constructor <;>
    refine ((S.sphereChart _ _).labelAt_eq _).trans ?_ <;>
    rw [Homeomorph.apply_symm_apply] <;>
    norm_num [sphereMark, topFirst, bottomFirst, StepSequence.single, StepSequence.comp,
      StepSequence.drawing, StepSequence.drawingAt, StepSequence.gens, Step.drawing,
      SurfaceWord.id, SurfaceWord.drawing, stackMark, slot, LineLabel.glyph, Mark.stratum,
      Matrix.cons_val_two, evenlySpaced, bulkAfter, List.find?_nil, List.zipIdx_nil,
      AdjacencyReading.data]
  rfl

open FurtherTheory.ChartedSphere in
/-- A real example: for a surface that ends on lines of two kinds the lines have a presentation, and
in every one the sphere from the empty diagram to a strip of the surface carries the first line on
its top and the phase on its bottom. -/
theorem exists_line_presentation :
    ∃ (A : AdjacencyReading strips) (a : A.data.D3) (g : SurfaceWord A.data a a)
      (l : LineLabel (SurfaceWord.id (D := A.data) a) g)
      (l' : LineLabel g (SurfaceWord.id (D := A.data) a)),
      Nonempty (Presentation (LineLabel.glyph (A := A))) ∧
      ∀ (P : Presentation (LineLabel.glyph (A := A))),
        let w := SurfaceWord.id (D := A.data) a
        let s : Step LineLabel w g := ⟨a, a, w, w, g, w, l, rfl, (SurfaceWord.comp_id g).symm⟩
        let s' : Step LineLabel g w := ⟨a, a, w, g, w, w, l', (SurfaceWord.comp_id g).symm, rfl⟩
        let X := (StepSequence.single s).comp (.single s')
        (P.sphere .nil X).complex.labelAt
            ((P.sphereChart .nil X).toHomeomorph.symm topFirst) = some ⟨1, l.label⟩ ∧
          (P.sphere .nil X).complex.labelAt
            ((P.sphereChart .nil X).toHomeomorph.symm bottomFirst) = some ⟨3, a⟩ := by
  obtain ⟨A, a, g, l, l', -, h⟩ := exists_sphereChoice
  exact ⟨A, a, g, l, l', nonempty_presentation (LineLabel.isLineOrFold_glyph (A := A)),
    fun P => h P.toSphereChoice⟩

/-- Isomorphisms between the spheres of two presentations. -/
abbrev SphereIsos
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    {glyph : Glyph A G} (P P' : Presentation glyph) : Type _ :=
  ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X X' : StepSequence G f g),
    P.sphere X X' ≅ P'.sphere X X'

open CategoryTheory MonoidalCategory in
/-- The isomorphisms of the spheres carry the balls of identities, of the three compositions and of
crossings of the first presentation to those of the second. -/
def CarriesBalls
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    {glyph : Glyph A G} (P P' : Presentation glyph) (e : SphereIsos P P') : Prop :=
  (∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : StepSequence G f g),
    (P.idBall X).toHom ≫ (e X X).hom = (P'.idBall X).toHom) ∧
  (∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X Y W : StepSequence G f g),
    (P.vcomp X Y W).toHom ≫ (e X W).hom =
      ((e X Y).hom ⊗ₘ (e Y W).hom) ≫ (P'.vcomp X Y W).toHom) ∧
  (∀ {a b : A.data.D3} {f g h : SurfaceWord A.data a b} (X X' : StepSequence G f g)
      (Y Y' : StepSequence G g h),
    (P.hcomp X X' Y Y').toHom ≫ (e (X.comp Y) (X'.comp Y')).hom =
      ((e X X').hom ⊗ₘ (e Y Y').hom) ≫ (P'.hcomp X X' Y Y').toHom) ∧
  (∀ {a b c : A.data.D3} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
      (X X' : StepSequence G f f') (Y Y' : StepSequence G g g'),
    (P.box X X' Y Y').toHom ≫ (e (X.box Y) (X'.box Y')).hom =
      ((e X X').hom ⊗ₘ (e Y Y').hom) ≫ (P'.box X X' Y Y').toHom) ∧
  ∀ {a b c : A.data.D3} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
      (X : StepSequence G f f') (Y : StepSequence G g g'),
    (P.crossing X Y).toHom ≫ (e _ _).hom = (P'.crossing X Y).toHom

/-- The spheres and balls exist for every reading and every glyph of lines and folds and are
independent of the choices: two presentations have isomorphic spheres, and the isomorphisms carry
the balls of identities, of the three compositions and of crossings to one another. -/
theorem presentations_exist_unique
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    {glyph : Glyph A G} (hglyph : glyph.IsLineOrFold) :
    Nonempty (Presentation glyph) ∧
      ∀ P P' : Presentation glyph, ∃ e : SphereIsos P P', CarriesBalls P P' e :=
  ⟨nonempty_presentation hglyph, fun P P' => P.exists_sphereIso P' hglyph⟩

/-- The lines of `T'` and the lines and folds of `T` are glyphs of this kind in every reading, so
each has presentations, and with them choices of spheres. -/
theorem nonempty_presentation_lines_folds (A : AdjacencyReading D) :
    Nonempty (Presentation (LineLabel.glyph (A := A))) ∧
      Nonempty (Presentation (FoldedLabel.glyph (A := A))) :=
  ⟨(presentations_exist_unique LineLabel.isLineOrFold_glyph).1,
    (presentations_exist_unique FoldedLabel.isLineOrFold_glyph).1⟩

open DualPresentationSanity in
/-- The picture of the identity ball is no formality: a bordism over the sphere of the empty
diagram with a loop of surface inside belongs to no presentation. -/
theorem exists_not_idBall :
    ∃ (A : AdjacencyReading SingleWall.wall) (P : Presentation (FoldedLabel.glyph (A := A)))
      (idB : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
        DefectBordism (DefectObj.empty SingleWall.wall) (P.sphere X X)),
      ¬ ∃ Q : Presentation (FoldedLabel.glyph (A := A)), Q.toSphereChoice = P.toSphereChoice ∧
        ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
          HEq (Q.idBall X) (idB X) := by
  classical
  obtain ⟨A, -, -⟩ := SingleWall.exists_reading
  obtain ⟨P₀⟩ := nonempty_dualPresentation A
  let x : A.data.D2 × ℤˣ := ((), 1)
  let e := SurfaceWord.id (D := A.data) (DefectData₃.signedEnd A.data.target A.data.source x)
  let w := e.reverse.comp e
  let s := FoldedSequence.birth x e
  let Y : FoldedSequence w w :=
    StepSequence.comp (StepSequence.single s) (FoldedSequence.dagger (StepSequence.single s))
  let below : DefectBordism (DefectObj.empty SingleWall.wall)
      (P₀.sphere (StepSequence.nil (f := w)) Y) := P₀.coevBall (StepSequence.single s.dagger)
  let above : DefectBordism (DefectObj.empty SingleWall.wall)
      (P₀.sphere Y (StepSequence.nil (f := w))) := P₀.evBall (StepSequence.single s)
  let bad : DefectBordism (DefectObj.empty SingleWall.wall)
      (P₀.sphere (StepSequence.nil (f := w)) .nil) :=
    (ofEmpty (below.tensor above) (vertices_empty_tensor_empty _)).comp
      (P₀.vcomp .nil Y .nil)
  refine ⟨A, P₀.toPresentation, fun {a b f g} X =>
    if h : DefectBordism (DefectObj.empty SingleWall.wall)
        (P₀.sphere (StepSequence.nil (f := w)) .nil) =
      DefectBordism (DefectObj.empty SingleWall.wall) (P₀.sphere X X)
    then cast h bad else P₀.idBall X, ?_⟩
  rintro ⟨Q, hQ, hid⟩
  have hW : HEq (Q.idBall (StepSequence.nil (f := w))) bad :=
    (hid _).trans (heq_of_eq (dif_pos rfl))
  -- every point of an identity ball over the empty diagram is bulk
  have hbulk : ∀ y : bad.complex.Space,
      (bad.complex.labelAt y).map (fun p => p.1.val) = some 3 := by
    have key : ∀ {S : FurtherTheory.SphereChoice (FoldedLabel.glyph (A := A))},
        Q.toSphereChoice = S →
        ∀ {W : DefectBordism (DefectObj.empty SingleWall.wall)
          (S.sphere (StepSequence.nil (f := w)) .nil)},
        HEq (Q.idBall (StepSequence.nil (f := w))) W → ∀ y : W.complex.Space,
          (W.complex.labelAt y).map (fun p => p.1.val) = some 3 := by
      intro S hS W hW y
      subst hS
      obtain rfl := eq_of_heq hW
      obtain ⟨φ, -⟩ := Q.idBall_isBall (StepSequence.nil (f := w))
      rw [φ.labelAt_eq]
      simp only [productMark, StepSequence.drawing, StepSequence.drawingAt, SurfaceWord.drawing,
        stackMark, evenlySpaced]
      rfl
    exact key hQ hW
  -- a point of the sphere between the empty diagram and the loop, on the surface
  let p : cubeBoundary :=
    ⟨![1 / 3, 1 / 2, 1], fun i => by fin_cases i <;> norm_num, 2, Or.inr rfl⟩
  let ψ := P₀.sphereChart (StepSequence.nil (f := w)) Y
  let q := ψ.toHomeomorph.symm p
  have hp : (((P₀.sphere (StepSequence.nil (f := w)) Y).complex.labelAt q).map
      fun o => o.1.val) = some 2 := by
    rw [ψ.labelAt_eq, Homeomorph.apply_symm_apply]
    have hY : (Y.gens.length : ℝ) = 2 := by
      rw [show Y.gens.length = 2 from rfl]; norm_num
    have hτ : (1 - 1 / 2 : ℝ) * Y.gens.length =
        ((StepSequence.single s).gens.length : ℕ) := by
      rw [hY, show (StepSequence.single s).gens.length = 1 from rfl]; norm_num
    have d : Y.drawing FoldedLabel.glyph (1 / 3) (1 / 2) = .surface ((), 1) := by
      unfold StepSequence.drawing
      refine (congrArg (fun τ : ℝ => Y.drawingAt FoldedLabel.glyph τ (1 / 3)) hτ).trans ?_
      refine (StepSequence.drawingAt_comp _ _ _ _ _).trans ((if_pos le_rfl).trans ?_)
      refine (StepSequence.drawingAt_of_quarter_le _ _ (sub_le_self _ (by norm_num)) _).trans ?_
      change stackMark A.source A.target _ (evenlySpaced [(((), -1) : SingleWall.wall.Label 2 × ℤˣ),
        ((), 1)]) (1 / 3) = _
      norm_num [stackMark, evenlySpaced, slot, bulkAfter, List.zipIdx]
    exact congrArg (fun m : Mark SingleWall.wall.Label => some m.stratum.1.val)
      ((if_pos rfl).trans d :
        sphereMark FoldedLabel.glyph (StepSequence.nil (f := w)) Y p.1 = .surface ((), 1))
  set S := (P₀.sphere (StepSequence.nil (f := w)) Y).complex.support q.1 with hS
  have hi : Set.InjOn (2 * ·) (P₀.sphere (StepSequence.nil (f := w)) Y).complex.vertices :=
    fun _ _ _ _ h => by simpa using h
  have h₁ : (below.tensor above).complex.label ((S.image (2 * ·)).image
      (below.tensor above).outMap) =
      (P₀.sphere (StepSequence.nil (f := w)) Y).complex.label S := by
    have hl : ((P₀.sphere (StepSequence.nil (f := w)) Y).tensor
        (P₀.sphere Y (StepSequence.nil (f := w)))).complex.label (S.image (2 * ·)) =
          (P₀.sphere (StepSequence.nil (f := w)) Y).complex.label S := by
      have hq : ((P₀.sphere (StepSequence.nil (f := w)) Y).complex.label S).isSome := q.2.2.2.1
      have hm := label_map_image (P := (P₀.sphere (StepSequence.nil (f := w)) Y).complex)
        hi (subset_vertexFinset hq)
      exact (Option.or_of_isSome (by rw [hm]; exact hq)).trans hm
    refine ((below.tensor above).label_out _ ?_).trans hl
    rw [mem_faces, hl]
    exact q.2.2.2.1
  set T := ((S.image (2 * ·)).image (below.tensor above).outMap).image (3 * ·) with hT
  have h₂ : bad.complex.label T = (below.tensor above).complex.label
      ((S.image (2 * ·)).image (below.tensor above).outMap) := by
    have hsome : ((below.tensor above).complex.label
        ((S.image (2 * ·)).image (below.tensor above).outMap)).isSome := h₁ ▸ q.2.2.2.1
    have hm := label_map_image (P := (below.tensor above).complex) (f := (3 * ·))
      (fun _ _ _ _ h => by simpa using h) (subset_vertexFinset hsome)
    exact or_or_eq hm hsome
  have hTf : T ∈ bad.complex.faces := by
    rw [mem_faces, h₂, h₁]
    exact q.2.2.2.1
  obtain ⟨y, hy⟩ := exists_support_eq bad.complex hTf
  have h3 := hbulk y
  rw [labelAt, hy, h₂, h₁] at h3
  exact absurd (hp.symm.trans h3) (by decide)

section Spheres

open FurtherTheory ChartedSphere

variable {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G}

/-- A choice of spheres for lines is the choice of one representing sphere, as they enter the
3-morphisms, for every two parallel sequences. -/
def sphereChoiceEquiv : SphereChoice (LineLabel.glyph (A := A)) ≃
    ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X X' : StepSequence LineLabel f g),
      SphereDiagram LineLabel.glyph X X' where
  toFun S _ _ _ _ X X' := ⟨S.sphere X X', S.sphereChart X X', LineLabel.isLineOrFold_glyph⟩
  invFun r := ⟨fun X X' => (r X X').obj, fun X X' => (r X X').chart⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The sphere is determined by its picture, whatever the generators are and however they are
drawn: between the spheres of two choices there is exactly one isomorphism of decorated surfaces
that keeps the places on the boundary of the cube. -/
theorem sphereChoice_unique (S S' : SphereChoice glyph) (X X' : StepSequence G f g) :
    ∃! e : Iso (S.sphere X X').complex (S'.sphere X X').complex, ∀ x,
      (S'.sphereChart X X').toHomeomorph (e.toHomeomorph x) =
        (S.sphereChart X X').toHomeomorph x :=
  existsUnique_iso _ _

open CategoryTheory in
/-- No theory sees the choice: the spheres of two choices are isomorphic objects of the bordism
category. -/
theorem sphereChoice_objectIso (hglyph : glyph.IsLineOrFold) (S S' : SphereChoice glyph)
    (X X' : StepSequence G f g) : Nonempty (S.sphere X X' ≅ S'.sphere X X') := by
  obtain ⟨t, ht⟩ := exists_sphereTransfer hglyph (S.sphereChart X X') (S'.sphereChart X X')
  obtain ⟨t', ht'⟩ := exists_sphereTransfer hglyph (S'.sphereChart X X') (S.sphereChart X X')
  refine ⟨⟨t, t', ?_, ?_⟩⟩
  · obtain ⟨δ, Z, μ, ρ, hn, hb⟩ :=
      exists_isNormal_id_sphere hglyph.isLineOrTurn X X' (S.sphereChart X X')
    exact (ht.trans ht').unique (.refl _ _) hn hb
  · obtain ⟨δ, Z, μ, ρ, hn, hb⟩ :=
      exists_isNormal_id_sphere hglyph.isLineOrTurn X X' (S'.sphereChart X X')
    exact (ht'.trans ht).unique (.refl _ _) hn hb

/-- On each of the four faces with a diagram the map `F` increases with every coordinate. -/
def IncreasesOnFaces (F : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  ∀ i ≠ 0, ∀ q ∈ cubeBoundary, q i = 0 ∨ q i = 1 → ∀ q' ∈ cubeBoundary, q' i = q i →
    ∀ j, (∀ l ≠ j, q' l = q l) → q j < q' j → F q j < F q' j

/-- The outer end is put on the boundary of a box by a rescaling: each of its points has one place,
which on the four faces with a diagram increases with every coordinate. -/
theorem outerEnd_rescaled (S : SphereChoice glyph) (X X' : StepSequence G f g) {M : DefectObj D}
    {V : DefectBordism M (S.sphere X X')} {size : Fin 3 → ℝ} (hs : ∀ i, 0 < size i)
    {holes : List (Fin 3 → ℝ)} {μ : (Fin 3 → ℝ) → Mark D.Label}
    {n : (Fin 3 → ℝ) → List (Fin 3 → ℝ)} {φ : V.complex.PictureIso (boxWithHoles size holes) μ n}
    (h : φ.IsOuterBoundary (S.sphereChart X X') V.outMap size) :
    ∃ F : (Fin 3 → ℝ) → Fin 3 → ℝ,
      (∀ x r, φ.SitsAt V.outMap x r ↔ r = F ((S.sphereChart X X').toHomeomorph x).1) ∧
      IncreasesOnFaces F := by
  obtain ⟨e, e', he, -, huniq⟩ := h.exists_seat hs
  refine ⟨fun q i => size i * e q i, fun x r => ⟨huniq x r, ?_⟩, ?_⟩
  · rintro rfl
    obtain ⟨r, hr, -⟩ := h.exists_sitsAt x
    exact (congrArg (φ.SitsAt V.outMap x) (huniq x r hr)).mp hr
  · intro i hi q hq hc q' hq' hqi j hl hlt
    obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hi
    obtain ⟨c, hc⟩ : ∃ c : Bool, q i.succ = if c then 1 else 0 := by
      rcases hc with h | h
      exacts [⟨false, h⟩, ⟨true, h⟩]
    have hmem : ∀ {p : Fin 3 → ℝ}, p ∈ cubeBoundary → p i.succ = q i.succ →
        p ∈ cubeFacet (i.succ, c) := fun hp e =>
      ⟨⟨fun l => (hp.1 l).1, fun l => (hp.1 l).2⟩, e.trans hc⟩
    obtain ⟨α, β, hst, hαβ⟩ := he.exists_stripSymmetry (i, c)
      (lab := fun _ => (⟨3, a⟩ : Σ i, D.Label i)) (fun _ _ => rfl) fun _ _ _ => rfl
    have h₁ := hαβ q (hmem hq rfl)
    have h₂ := hαβ q' (hmem hq' hqi)
    refine mul_lt_mul_of_pos_left ?_ (hs j)
    by_cases hj0 : j = 0
    · subst hj0
      rw [h₁.1, h₂.1, hl _ (levelCoord_ne_zero _)]
      exact hst.strictMono_fst _ hlt
    · have hj : j = levelCoord (i, c) := by
        by_contra hne
        have : j = i.succ := by
          revert hj0 hne
          fin_cases i <;> fin_cases j <;> simp [levelCoord]
        subst this
        exact hlt.ne hqi.symm
      subst hj
      rw [h₁.2, h₂.2]
      exact hst.strictMono_snd hlt

/-- The surfaces around a line are not at choice: if there are spheres at all, the label of a line
is folded to the word met by the positive loop around it, for the orientation that is drawn, or to
the bulk if it meets no surface. -/
theorem meetAt_of_sphereChoice (S : SphereChoice glyph) {c d : A.data.D3}
    {src tgt : SurfaceWord A.data c d} (gen : G src tgt) {l : D.Label 1} {σ : ℤˣ}
    (hl : glyph gen = .line l σ) : src.MeetAt tgt l σ :=
  fold_eq_of_sphere (alone gen) _ (S.sphereChart (.single (alone gen)) _) hl

/-- Lines have spheres exactly if each of them, with the label and the orientation that are drawn,
can separate its two words. -/
theorem nonempty_sphereChoice_iff
    (hline : ∀ {c d : A.data.D3} {src tgt : SurfaceWord A.data c d} (gen : G src tgt),
      ∃ l σ, glyph gen = .line l σ) :
    Nonempty (SphereChoice glyph) ↔
      ∀ {c d : A.data.D3} {src tgt : SurfaceWord A.data c d} (gen : G src tgt),
        ∃ l σ, glyph gen = .line l σ ∧ src.MeetAt tgt l σ := by
  refine ⟨fun ⟨S⟩ _ _ _ _ gen => ?_, fun h =>
    (nonempty_presentation fun gen => .inl (h gen)).map (·.toSphereChoice)⟩
  obtain ⟨l, σ, hl⟩ := hline gen
  exact ⟨l, σ, hl, meetAt_of_sphereChoice S gen hl⟩

/-- One phase, one kind of surface and two kinds of lines: one surface ends on a line of the first
kind, two on a line of the second. -/
abbrev oneOrTwo : DefectData.{0} 3 :=
  OnePhase.data fun k : Bool => if k then [((), 1)] else [((), 1), ((), 1)]

/-- A line is shown with its own label and orientation: over the data in which one or two surfaces
end on a line, the lines have spheres, but not if they are drawn with the labels exchanged, nor if
they are drawn upside down. -/
theorem isEmpty_sphereChoice_exchanged : ∃ A : AdjacencyReading oneOrTwo,
    Nonempty (SphereChoice (LineLabel.glyph (A := A))) ∧
      IsEmpty (SphereChoice (A := A) (G := LineLabel)
        fun _ _ _ _ l => .line (L := oneOrTwo.Label) (!l.label : Bool) l.sign) ∧
      IsEmpty (SphereChoice (A := A) (G := LineLabel)
        fun _ _ _ _ l => .line l.label (-l.sign)) := by
  obtain ⟨A, hA⟩ := OnePhase.exists_reading
    (fun k : Bool => if k then [((), (1 : ℤˣ))] else [((), 1), ((), 1)]) fun k => by
      cases k <;> exact List.cons_ne_nil _ _
  let g : SurfaceWord A.data () () := ⟨[((), 1)], rfl, rfl⟩
  let l : LineLabel (SurfaceWord.id (D := A.data) ()) g :=
    ⟨true, -1, (hA true).trans (if_neg (by decide)).symm⟩
  refine ⟨A, (nonempty_presentation LineLabel.isLineOrFold_glyph).map (·.toSphereChoice),
    ⟨fun S => ?_⟩, ⟨fun S => ?_⟩⟩
  · have e := congrArg (Sum.elim (fun _ => 0) Cycle.length)
      ((hA false).symm.trans (meetAt_of_sphereChoice S l rfl))
    exact absurd (show (2 : ℕ) = 1 from e) (by decide)
  · have e := Sum.inr.inj ((hA true).symm.trans (meetAt_of_sphereChoice S l rfl))
    have e' : [((), 1)] ~r [((), (-1 : ℤˣ))] := Quotient.exact e
    exact absurd (List.isRotated_singleton_iff.1 e') (by decide)

/-- Over the data in which one or two surfaces end on a line, the orientation of a line is tied to
its label: if every downward line could be drawn upwards as well, with the same surfaces around it,
there would be no spheres, as no decorated surface has the line that is drawn against its label. -/
theorem isEmpty_sphereChoice_freeLine : ∃ A : AdjacencyReading oneOrTwo,
    IsEmpty (SphereChoice (A := A)
      (G := fun src tgt => {l : LineLabel src tgt // l.sign = -1} × ℤˣ)
      fun _ _ _ _ l => .line l.1.1.label l.2) := by
  obtain ⟨A, hA⟩ := OnePhase.exists_reading
    (fun k : Bool => if k then [((), (1 : ℤˣ))] else [((), 1), ((), 1)]) fun k => by
      cases k <;> exact List.cons_ne_nil _ _
  let g : SurfaceWord A.data () () := ⟨[((), 1)], rfl, rfl⟩
  let l : {l : LineLabel (SurfaceWord.id (D := A.data) ()) g // l.sign = -1} × ℤˣ :=
    (⟨⟨true, -1, (hA true).trans (if_neg (by decide)).symm⟩, rfl⟩, 1)
  refine ⟨A, ⟨fun S => ?_⟩⟩
  have e := Sum.inr.inj ((hA true).symm.trans (meetAt_of_sphereChoice S l rfl))
  have e' : [((), 1)] ~r [((), (-1 : ℤˣ))] := Quotient.exact e
  exact absurd (List.isRotated_singleton_iff.1 e') (by decide)

/-- The sphere of the source: the decorated surface is the round sphere of radius `√3 / 2` around
the centre of the cube, and a point of it carries the stratum that is drawn where its ray from
the centre meets the boundary of the cube. -/
theorem sphereChoice_round (S : SphereChoice glyph) (X X' : StepSequence G f g) :
    ∃ h : (S.sphere X X').complex.Space ≃ₜ {p : Fin 3 → ℝ | ∑ i, (p i - 1 / 2) ^ 2 = 3 / 4},
      ∀ x, ∃ q ∈ cubeBoundary, (∃ t : ℝ, 1 ≤ t ∧ ∀ i, (h x).1 i - 1 / 2 = t * (q i - 1 / 2)) ∧
        (S.sphere X X').complex.labelAt x = some (sphereMark glyph X X' q).stratum := by
  obtain ⟨h, hh⟩ := exists_radialProjection
  exact ⟨(S.sphereChart X X').toHomeomorph.trans h, fun x =>
    ⟨_, ((S.sphereChart X X').toHomeomorph x).2, hh _, (S.sphereChart X X').labelAt_eq x⟩⟩

/-- The place on the boundary of the cube of a point of the sphere of `X` and `X'`. -/
def placeOf (S : SphereChoice glyph) (X X' : StepSequence G f g)
    (x : (S.sphere X X').complex.Space) : Fin 3 → ℝ :=
  ((S.sphereChart X X').toHomeomorph x).1

/-- The sphere of `X` and `X'` goes onto the round sphere along the rays from the centre of the
cube. -/
def IsRadial (S : SphereChoice glyph) (X X' : StepSequence G f g)
    (h : (S.sphere X X').complex.Space ≃ₜ roundSphere) : Prop :=
  ∀ x, ∃ t : ℝ, 1 ≤ t ∧ ∀ i, (h x).1 i - 1 / 2 = t * (placeOf S X X' x i - 1 / 2)

open FurtherNotions.DefectSphere in
/-- The spheres are constructed, whatever lines and folds are drawn: the surface of the cube between
the two diagrams, triangulated, is a decorated surface, placed on the cube linearly on each simplex,
and its projection from the centre carries it onto the round sphere with the strata seen along the
rays. Every other choice is this one, by a single isomorphism that keeps the places. -/
theorem exists_projected_spheres (hglyph : glyph.IsLineOrFold) :
    ∃ S : SphereChoice glyph, ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b}
      (X X' : StepSequence G f g),
      (∃ place : ℕ → Fin 3 → ℝ, placeOf S X X' = evalAt (S.sphere X X').complex place) ∧
      (∃ h, IsRadial S X X' h ∧
        ∀ p, (S.sphere X X').complex.labelAt (h.symm p) = some (roundMark glyph X X' p).stratum) ∧
      ∀ S' : SphereChoice glyph, ∃! e : Iso (S.sphere X X').complex (S'.sphere X X').complex,
        ∀ x, placeOf S' X X' (e.toHomeomorph x) = placeOf S X X' x :=
  ⟨spheres hglyph, fun X X' => ⟨(exists_spheres_chart_eq hglyph X X').imp fun _ => funext,
    ⟨toRound _ X X', fun _ => exists_radialProjection_eq _, labelAt_toRound_symm _ X X'⟩,
    fun _ => by simpa only [placeOf, Subtype.coe_inj] using existsUnique_iso _ _⟩⟩

/-- The points of the sphere of `X` and `X'` on lines, with last coordinate `z`. -/
def linePoints (S : SphereChoice glyph) (X X' : StepSequence G f g) (z : ℝ) :
    Set (S.sphere X X').complex.Space :=
  {x | (∃ l, (S.sphere X X').complex.labelAt x = some ⟨1, l⟩) ∧ placeOf S X X' x 2 = z}

/-- The points of the sphere are the ends of the lines: as many on top as the target has lines, as
many at the bottom as the source has, and no others. -/
theorem sphereChoice_points (S : SphereChoice (LineLabel.glyph (A := A)))
    (X X' : StepSequence LineLabel f g) :
    (linePoints S X X' 1).ncard = X'.gens.length ∧ (linePoints S X X' 0).ncard = X.gens.length ∧
      ∀ x l, (S.sphere X X').complex.labelAt x = some ⟨1, l⟩ →
        placeOf S X X' x 2 = 0 ∨ placeOf S X X' x 2 = 1 := by
  refine ⟨ncard_lines_face _ X' (.inr rfl) fun q h => if_pos h,
    ncard_lines_face _ X (.inl rfl) fun q h => by simp [sphereMark, h], fun x l h => ?_⟩
  rw [(S.sphereChart X X').labelAt_eq] at h
  by_contra hn
  rw [placeOf, not_or] at hn
  refine absurd (congrArg Sigma.fst (Option.some_inj.1 h)) ?_
  simp only [sphereMark, hn.1, hn.2, if_false]
  split_ifs <;> exact stratum_stackMark_ne_one _ _ _

/-- In the ball of the vertical composite the two removed balls are joined by the lines of the
middle 2-morphism: half way up there is one point for each of them, and no other. -/
theorem vcomp_lines (P : Presentation (LineLabel.glyph (A := A)))
    (X Y W : StepSequence LineLabel f g) :
    ∃ φ : (P.vcomp X Y W).complex.PictureIso (boxWithHoles ![1, 1, 2] [0, Pi.single 2 1])
        (vcompMark LineLabel.glyph X Y W) fun _ => [],
      {x | (∃ l, (P.vcomp X Y W).complex.labelAt x = some ⟨1, l⟩) ∧
        (φ.toHomeomorph x).1 ∈ {q | q 2 = 1}}.ncard = Y.gens.length := by
  obtain ⟨φ, -⟩ := P.vcomp_isBall X Y W
  refine ⟨φ, (ncard_lines_chart φ _).trans ?_⟩
  obtain ⟨hcard, hin⟩ := ncard_lines_drawing Y
  have hmark : ∀ q : Fin 3 → ℝ, q 2 = 1 → vcompMark LineLabel.glyph X Y W q =
      Y.drawing LineLabel.glyph (innerClamp q 0) (innerClamp q 1) := fun q h => by
    have h2 : innerClamp q 2 = 1 := by norm_num [innerClamp, innerCoord, h]
    simp [vcompMark, cellMark, sphereMark, h, h2]
  have hclamp : ∀ (q : Fin 3 → ℝ) (i : Fin 3) {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
      (innerClamp q i = t ↔ q i = 1 / 4 + t / 2) := fun q i t ht => by
    simp only [innerClamp, innerCoord]
    constructor
    · intro h
      rcases max_choice (0 : ℝ) (min 1 (2 * q i - 1 / 2)) with e | e <;> rw [e] at h
      · exact absurd h ht.1.ne
      rcases min_choice (1 : ℝ) (2 * q i - 1 / 2) with e | e <;> rw [e] at h
      · exact absurd h ht.2.ne'
      · linarith
    · intro h
      rw [h, show 2 * (1 / 4 + t / 2) - 1 / 2 = t by ring, min_eq_right ht.2.le,
        max_eq_right ht.1.le]
  rw [← hcard]
  refine (Set.ncard_congr (fun p _ => ![1 / 4 + p.1 / 2, 1 / 4 + p.2 / 2, 1]) (fun p hp => ?_)
    (fun p p' _ _ e => ?_) fun q hq => ?_).symm
  · obtain ⟨h0, h1⟩ := hin p hp
    refine ⟨⟨fun i => ?_, fun o ho => ?_⟩, rfl, ?_⟩
    · fin_cases i <;> constructor <;> norm_num <;> linarith [h0.1, h0.2, h1.1, h1.2]
    · refine ⟨2, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> norm_num [Matrix.cons_val_two]
    · rw [hmark _ rfl, (hclamp _ 0 h0).2 rfl, (hclamp _ 1 h1).2 rfl]
      exact hp
  · have e0 := congrFun e 0
    have e1 := congrFun e 1
    norm_num at e0 e1
    exact Prod.ext e0 e1
  · obtain ⟨-, h2, hq⟩ := hq
    rw [hmark q h2] at hq
    obtain ⟨h0, h1⟩ := hin (innerClamp q 0, innerClamp q 1) hq
    refine ⟨(innerClamp q 0, innerClamp q 1), hq, funext fun i => ?_⟩
    fin_cases i
    exacts [((hclamp q 0 h0).1 rfl).symm, ((hclamp q 1 h1).1 rfl).symm, h2.symm]

/-- The sign of the point stratum at `x`. -/
def pointSign {M : DefectObj D} (x : M.complex.Space) : ℤˣ :=
  M.complex.orient (M.complex.support x.1)

/-- The sphere is oriented as a boundary: a line of the target that is oriented upwards leaves
through a positive point on top, one of the source enters through a negative point at the
bottom. -/
theorem sphereChoice_sign (S : SphereChoice glyph) (X X' : StepSequence G f g)
    (x : (S.sphere X X').complex.Space) {l : D.Label 1} {σ : ℤˣ}
    (hx : sphereMark glyph X X' ((S.sphereChart X X').toHomeomorph x).1 = .line l σ) :
    (((S.sphereChart X X').toHomeomorph x).1 2 = 1 → pointSign x = σ) ∧
      (((S.sphereChart X X').toHomeomorph x).1 2 = 0 → pointSign x = -σ) := by
  have h := orient_support (S.sphereChart X X') x (by rw [hx]; rfl)
  rw [hx] at h
  change 0 < ((pointSign x : ℤ) : ℝ) *
    (((σ : ℤ) : ℝ) * cubeOutward ((S.sphereChart X X').toHomeomorph x).1 2) at h
  have key : ∀ ε τ : ℤˣ, 0 < ((ε : ℤ) : ℝ) * ((τ : ℤ) : ℝ) → ε = τ := fun ε τ h => by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl
    all_goals first | rfl | (norm_num at h)
  refine ⟨fun hz => key _ _ ?_, fun hz => key _ _ ?_⟩
  · simpa [cubeOutward, hz] using h
  · simpa [cubeOutward, hz] using h

/-- Exchanging the two diagrams reverses the sphere: reflection in the horizontal middle plane is
an isomorphism, and the only one over it, of `S_{X',X}` with `S_{X,X'}` with all orientations
reversed. -/
theorem sphereChoice_exchange (S : SphereChoice glyph) (X X' : StepSequence G f g) :
    ∃! e : Iso (S.sphere X' X).complex (S.sphere X X').complex.reverse, ∀ x,
      ((S.sphereChart X' X).toHomeomorph x).1 = mirror
        ((S.sphereChart X X').toHomeomorph (e.toHomeomorph x)).1 := by
  obtain ⟨ψ, hψ⟩ := exists_mirror (S' := cubeBoundary) (μ' := sphereMark glyph X' X)
    (n' := fun q => [cubeOutward q]) (S.sphereChart X X') one_pos mirror_mem_cubeBoundary
    (fun q _ => sphereMark_mirror X' X q) fun q _ => congrArg (fun v => [v])
      (cubeOutward_mirror q)
  obtain ⟨e, he, hu⟩ := existsUnique_iso (S.sphereChart X' X) ψ
  refine ⟨e, fun x => ?_, fun e' he' => hu e' fun x => Subtype.ext ?_⟩
  · rw [← he x]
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
are spheres for their data, and every sphere of `X` and `X'` has one point below, three points
above, and points of all four labels. -/
theorem exists_pictured_sphere : ∃ (A : AdjacencyReading (OnePhase.data pictureWord))
    (f g : SurfaceWord A.data () ()) (X X' : StepSequence LineLabel f g),
    f.letters = [(PictureSurface.alpha, 1)] ∧
    g.letters = [(PictureSurface.beta, 1), (PictureSurface.gamma, 1)] ∧
    Nonempty (SphereChoice (LineLabel.glyph (A := A))) ∧
    ∀ S : SphereChoice (LineLabel.glyph (A := A)),
      (linePoints S X X' 0).ncard = 1 ∧ (linePoints S X X' 1).ncard = 3 ∧
      ∀ k : PictureLine, ∃ x, (S.sphere X X').complex.labelAt x = some ⟨1, k⟩ := by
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
  refine ⟨A, α, βγ, X, X', rfl, rfl, (nonempty_presentation
    LineLabel.isLineOrFold_glyph).map (·.toSphereChoice), fun S =>
    ⟨(sphereChoice_points S X X').2.1, (sphereChoice_points S X X').1, fun k => ?_⟩⟩
  have key {u v : SurfaceWord A.data () ()} (l : LineLabel u v) (y z : ℝ) (hy : y ∈ Set.Icc 0 1)
      (hz : z = 0 ∨ z = 1) (h : sphereMark LineLabel.glyph X X' ![1 / 2, y, z] =
        (alone (A := A) l).drawing LineLabel.glyph (1 / 2) (1 / 2)) :
      ∃ x, (S.sphere X X').complex.labelAt x = some ⟨1, l.label⟩ :=
    ⟨(S.sphereChart X X').toHomeomorph.symm ⟨![1 / 2, y, z], fun i => by
        fin_cases i
        exacts [⟨by norm_num, by norm_num⟩, hy, hz.elim (by rintro rfl; simp)
          (by rintro rfl; simp)], 2, hz⟩, by
      rw [(S.sphereChart X X').labelAt_eq, Homeomorph.apply_symm_apply,
        h.trans (drawing_alone (A := A) l)]
      rfl⟩
  cases k
  case' x => refine key l₀ (1 / 2) 0 (by norm_num) (.inl rfl) ?_
  case' y₁ => refine key l₁ (5 / 6) 1 (by norm_num) (.inr rfl) ?_
  case' y₂ => refine key l₂ (1 / 2) 1 (by norm_num) (.inr rfl) ?_
  case' y₃ => refine key l₃ (1 / 6) 1 (by norm_num) (.inr rfl) ?_
  all_goals norm_num [X, X', sphereMark, StepSequence.single, StepSequence.drawing,
    StepSequence.drawingAt, StepSequence.gens, Matrix.cons_val_two]

/-- A real example with its orientations: a strip of surface between two downward lines. There are
spheres for its data, and in every choice the sphere with the strip on top meets the first line
negatively, the one with the strip at the bottom positively. -/
theorem exists_sphereChoice_sign :
    ∃ (A : AdjacencyReading strips) (a : A.data.D3) (g : SurfaceWord A.data a a)
      (l : LineLabel (.id a) g) (l' : LineLabel g (.id a)), l.sign = -1 ∧
      Nonempty (SphereChoice (LineLabel.glyph (A := A))) ∧
      ∀ S : SphereChoice (LineLabel.glyph (A := A)),
        (∃ x, (S.sphere .nil (strip l l')).complex.labelAt x = some ⟨1, l.label⟩) ∧
        (∀ x, (S.sphere .nil (strip l l')).complex.labelAt x = some ⟨1, l.label⟩ →
          pointSign x = -1) ∧
        ∀ x, (S.sphere (strip l l') .nil).complex.labelAt x = some ⟨1, l.label⟩ →
          pointSign x = 1 := by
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
  refine ⟨A, a, g, l, l', h₃, (nonempty_presentation (LineLabel.isLineOrFold_glyph (A := A))).map
    (·.toSphereChoice), fun S => ⟨⟨(S.sphereChart _ _).toHomeomorph.symm topFirst, ?_⟩,
      fun x hx => ?_, fun x hx => ?_⟩⟩
  · rw [(S.sphereChart _ _).labelAt_eq, Homeomorph.apply_symm_apply,
      show sphereMark LineLabel.glyph .nil (strip l l') topFirst.1 = _ from
        (if_pos rfl : sphereMark LineLabel.glyph .nil (strip l l') topFirst.1 = _).trans
          (drawing_strip l l')]
    rfl
  · have h := Option.some_inj.1 (((S.sphereChart _ _).labelAt_eq x).symm.trans hx)
    by_cases hz : ((S.sphereChart _ _).toHomeomorph x).1 2 = 1
    · exact (sphereChoice_sign S _ _ x ((if_pos hz).trans
        (key ((congrArg Mark.stratum (if_pos hz)).symm.trans h)))).1 hz
    · refine absurd h ?_
      unfold sphereMark
      split_ifs with h₁
      exacts [absurd h₁ hz, hw _, hw _, hw _]
  · have h := Option.some_inj.1 (((S.sphereChart _ _).labelAt_eq x).symm.trans hx)
    by_cases hz : ((S.sphereChart _ _).toHomeomorph x).1 2 = 0
    · exact (sphereChoice_sign S _ _ x ((hb _ hz).trans
        (key ((congrArg Mark.stratum (hb _ hz)).symm.trans h)))).2 hz
    · refine absurd h ?_
      unfold sphereMark
      split_ifs <;> exact hw _

end Spheres

section Diagrams

open CategoryTheory TensorValue GrayDiagram3dSanity

universe v

variable {k : Type v} [Field k] (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided]

/-- The marks `μ` draw surfaces and lines, without folds, in the box of the given size outside the
cubes at the corners `o` and `o'`, and the unit cubes there lie in the box side by side. -/
def IsTwoHoledPicture (μ : (Fin 3 → ℝ) → Mark D.Label) (size o o' : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 ≤ o i ∧ o i + 1 ≤ size i) ∧ (∀ i, 0 ≤ o' i ∧ o' i + 1 ≤ size i) ∧
    (∃ i, o i + 1 ≤ o' i ∨ o' i + 1 ≤ o i) ∧
    IsRegularPicture μ (boxWithHoles size [o, o']) ∧ ∀ q y, μ q ≠ .crease y

/-- A ball with two holes is what a diagram with two vertices leaves when the small cubes around
them are removed, and the value of a theory on the ball is the evaluation of the diagram. -/
theorem exists_diagram_ballWithHoles {a₀ b₀ a₁ b₁ : A.data.D3} {f₀ g₀ : SurfaceWord A.data a₀ b₀}
    {f₁ g₁ : SurfaceWord A.data a₁ b₁} {X X' : StepSequence LineLabel f g}
    {Y Y' : StepSequence LineLabel f₀ g₀} {W W' : StepSequence LineLabel f₁ g₁}
    (r : SphereDiagram LineLabel.glyph X X') (s : SphereDiagram LineLabel.glyph Y Y')
    (t : SphereDiagram LineLabel.glyph W W')
    {l o o' : Fin 3 → ℝ} {μ : (Fin 3 → ℝ) → Mark D.Label} (hμ : IsTwoHoledPicture μ l o o')
    {V : DefectBordism (s.obj.tensor t.obj) r.obj}
    (hV : V.IsBallWithHoles μ l r.chart s.chart o t.chart o')
    (Φ : threeMorphisms LineLabel.glyph Z Y Y') (Ψ : threeMorphisms LineLabel.glyph Z W W') :
    ∃ Γ : Diagram3d Z X X', Γ.order = 2 ∧ HEq Γ.cut V ∧
      Γ.eval.1 r = bilin Z V.toHom (Φ.1 s) (Ψ.1 t) := by
  obtain ⟨ho, ho', hoo', hreg, hnc⟩ := hμ
  obtain ⟨φ, hφ, h₀, h₁⟩ := hV
  have hs : List.ofFn (![o, o'] : Fin 2 → Fin 3 → ℝ) = [o, o'] := rfl
  let Γ : Diagram3d Z X X' :=
    { order := 2
      front := ![a₀, a₁]
      back := ![b₀, b₁]
      start := Fin.cons f₀ (Fin.cons f₁ fun ν => ν.elim0)
      finish := Fin.cons g₀ (Fin.cons g₁ fun ν => ν.elim0)
      bottom := Fin.cons Y (Fin.cons W fun ν => ν.elim0)
      top := Fin.cons Y' (Fin.cons W' fun ν => ν.elim0)
      size := l
      size_pos := fun i => by linarith [(ho i).1, (ho i).2]
      corner := ![o, o']
      corner_mem := Fin.cons ho (Fin.cons ho' fun ν => ν.elim0)
      pairwise_corner := fun ν ν' h => by
        fin_cases ν <;> fin_cases ν'
        · exact absurd rfl h
        · exact hoo'
        · exact hoo'.imp fun i h => h.symm
        · exact absurd rfl h
      mark := μ
      no_crease := fun q _ y => hnc q y
      no_point := fun q hq P σ h => hreg.ne_point q (hs ▸ hq) (by rw [h]; rfl)
      steady := fun q hq => hreg.steady q (hs ▸ hq) (hnc q)
      finite_surface := hreg.finite_surface
      finite_line := hreg.finite_line
      sphere := Fin.cons s (Fin.cons t fun ν => ν.elim0)
      outer := r
      cut := V
      chart := φ
      isOuterBoundary := hφ
      isHoleBoundary := Fin.cons (isHoleBoundary_of_fillsHole h₀)
        (Fin.cons (isHoleBoundary_of_fillsHole h₁) fun ν => ν.elim0)
      deco := Fin.cons Φ (Fin.cons Ψ fun ν => ν.elim0) }
  refine ⟨Γ, rfl, HEq.rfl, ?_⟩
  change Z.map (r.transition r) _ = _
  rw [← r.isTransition_id.eq_transition, CategoryTheory.Functor.map_id]
  rfl

/-- A ball without holes is a diagram without vertices, and the value of a theory on the ball is the
evaluation of the diagram. -/
theorem exists_diagram_ball {X X' : StepSequence LineLabel f g}
    (r : SphereDiagram LineLabel.glyph X X')
    {size : Fin 3 → ℝ} {μ : (Fin 3 → ℝ) → Mark D.Label} (hs : ∀ i, 0 < size i)
    (hreg : IsRegularPicture μ (boxWithHoles size [])) (hnc : ∀ q y, μ q ≠ .crease y)
    {V : DefectBordism (DefectObj.empty D) r.obj} (hV : V.IsBall μ size r.chart) :
    ∃ Γ : Diagram3d Z X X', Γ.order = 0 ∧ Γ.size = size ∧ HEq Γ.cut V ∧
      Γ.eval.1 r = vec Z V.toHom := by
  obtain ⟨φ, hφ⟩ := hV
  have hl : List.ofFn (Fin.elim0 : Fin 0 → Fin 3 → ℝ) = [] := rfl
  let Γ : Diagram3d Z X X' :=
    { order := 0
      front := Fin.elim0
      back := Fin.elim0
      start := fun ν => ν.elim0
      finish := fun ν => ν.elim0
      bottom := fun ν => ν.elim0
      top := fun ν => ν.elim0
      size := size
      size_pos := hs
      corner := Fin.elim0
      corner_mem := fun ν => ν.elim0
      pairwise_corner := fun ν => ν.elim0
      mark := μ
      no_crease := fun q _ y => hnc q y
      no_point := fun q hq P σ h => hreg.ne_point q (hl ▸ hq) (by rw [h]; rfl)
      steady := fun q hq => hreg.steady q (hl ▸ hq) (hnc q)
      finite_surface := hreg.finite_surface
      finite_line := hreg.finite_line
      sphere := fun ν => ν.elim0
      outer := r
      cut := V
      chart := φ
      isOuterBoundary := hφ
      isHoleBoundary := fun ν => ν.elim0
      deco := fun ν => ν.elim0 }
  refine ⟨Γ, rfl, rfl, HEq.rfl, ?_⟩
  change Z.map (r.transition r) _ = _
  rw [← r.isTransition_id.eq_transition, CategoryTheory.Functor.map_id]
  rfl

/-- The ball of the identity is the diagram of the 2-morphism, with no vertex, and the identity of
`T'_Z` is its evaluation. -/
theorem idBall_eq_eval (X : StepSequence LineLabel f g) :
    ∃ Γ : Diagram3d Z X X, Γ.order = 0 ∧ HEq Γ.cut (P.idBall X) ∧
      Γ.eval.1 (P.sphereDiagram X X) = (P.operations Z).id₃ X := by
  obtain ⟨Γ, h₀, -, hc, he⟩ := exists_diagram_ball Z (P.sphereDiagram X X)
    (fun i => by fin_cases i <;> norm_num)
    ((X.isRegularPicture LineLabel.glyph LineLabel.isLineOrFold_glyph.isLineOrTurn).mono
      (Set.subset_univ _)) (fun q y => drawingAt_ne_crease _ _ _ _) (P.idBall_isBall X)
  exact ⟨Γ, h₀, hc, he⟩

/-- The ball of the vertical composition is what two cubes on top of each other leave when the
small cubes in them are removed, and the composite of `T'_Z` is the evaluation of that diagram. -/
theorem vcomp_eq_eval {X Y W : StepSequence LineLabel f g}
    (Φ : threeMorphisms LineLabel.glyph Z X Y) (Ψ : threeMorphisms LineLabel.glyph Z Y W) :
    ∃ Γ : Diagram3d Z X W, Γ.order = 2 ∧ HEq Γ.cut (P.vcomp X Y W) ∧
      Γ.eval.1 (P.sphereDiagram X W) =
        (P.operations Z).comp₃ (Φ.1 (P.sphereDiagram X Y)) (Ψ.1 (P.sphereDiagram Y W)) := by
  obtain ⟨Γ, h₀, hc, he⟩ := exists_diagram_ballWithHoles Z (P.sphereDiagram X W)
    (P.sphereDiagram X Y) (P.sphereDiagram Y W)
    ⟨fun i => by fin_cases i <;> norm_num,
      fun i => by fin_cases i <;> norm_num [Pi.single_apply, Fin.ext_iff], ⟨2, .inl (by simp)⟩,
      isRegularPicture_vcompMark LineLabel.glyph LineLabel.isLineOrFold_glyph.isLineOrTurn X Y W
        ![1, 1, 2], fun q y => by
        unfold vcompMark cellMark
        split_ifs <;> exact sphereMark_ne_crease _ _ _ _⟩ (P.vcomp_isBall X Y W) Φ Ψ
  exact ⟨Γ, h₀, hc, he⟩

/-- The ball of the horizontal composition is what two cubes next to each other leave, and the
horizontal composite of `T'_Z` is the evaluation of that diagram. -/
theorem hcomp_eq_eval {X X' : StepSequence LineLabel f g}
    {Y Y' : StepSequence LineLabel g h} (Φ : threeMorphisms LineLabel.glyph Z X X')
    (Ψ : threeMorphisms LineLabel.glyph Z Y Y') :
    ∃ Γ : Diagram3d Z (X.comp Y) (X'.comp Y'), Γ.order = 2 ∧ HEq Γ.cut (P.hcomp X X' Y Y') ∧
      Γ.eval.1 (P.sphereDiagram (X.comp Y) (X'.comp Y')) =
        (P.operations Z).hcomp₃ (Φ.1 (P.sphereDiagram X X')) (Ψ.1 (P.sphereDiagram Y Y')) := by
  obtain ⟨Γ, h₀, hc, he⟩ := exists_diagram_ballWithHoles Z
    (P.sphereDiagram (X.comp Y) (X'.comp Y')) (P.sphereDiagram X X') (P.sphereDiagram Y Y')
    ⟨fun i => by fin_cases i <;> norm_num [Pi.single_apply, Fin.ext_iff],
      fun i => by fin_cases i <;> norm_num, ⟨1, .inr (by simp)⟩,
      isRegularPicture_hcompMark LineLabel.glyph LineLabel.isLineOrFold_glyph.isLineOrTurn X X' Y Y'
        ![1, 2, 1], fun q y => by
        rw [hcompMark_cellPicture]
        unfold cellMark
        split_ifs <;> exact sphereMark_ne_crease _ _ _ _⟩ (P.hcomp_isBall X X' Y Y') Φ Ψ
  exact ⟨Γ, h₀, hc, he⟩

/-- The ball of the Gray product is what the two cubes in opposite quarters of a box leave, and
the Gray product of `T'_Z` is the evaluation of that diagram. -/
theorem box_eq_eval {X X' : StepSequence LineLabel f g} {Y Y' : StepSequence LineLabel v w}
    (Φ : threeMorphisms LineLabel.glyph Z X X') (Ψ : threeMorphisms LineLabel.glyph Z Y Y') :
    ∃ Γ : Diagram3d Z (X.box Y) (X'.box Y'), Γ.order = 2 ∧ HEq Γ.cut (P.box X X' Y Y') ∧
      Γ.eval.1 (P.sphereDiagram (X.box Y) (X'.box Y')) =
        (P.operations Z).box₃ (Φ.1 (P.sphereDiagram X X')) (Ψ.1 (P.sphereDiagram Y Y')) := by
  obtain ⟨Γ, h₀, hc, he⟩ := exists_diagram_ballWithHoles Z
    (P.sphereDiagram (X.box Y) (X'.box Y')) (P.sphereDiagram X X') (P.sphereDiagram Y Y')
    ⟨fun i => by fin_cases i <;> norm_num [Pi.single_apply, Fin.ext_iff],
      fun i => by fin_cases i <;> norm_num, ⟨1, .inr (by simp)⟩,
      isRegularPicture_boxMark LineLabel.glyph LineLabel.isLineOrFold_glyph.isLineOrTurn X X' Y Y'
        ![2, 2, 1], fun q y => by
        unfold boxMark cellMark
        split_ifs
        exacts [sphereMark_ne_crease _ _ _ _, stackMark_ne_crease _ _ _ _,
          stackMark_ne_crease _ _ _ _, sphereMark_ne_crease _ _ _ _]⟩ (P.box_isBall X X' Y Y') Φ Ψ
  exact ⟨Γ, h₀, hc, he⟩

/-- The cube of the crossing is a diagram without vertices, and the tensorator of `T'_Z` is its
evaluation. -/
theorem crossing_eq_eval (X : StepSequence LineLabel f g) (Y : StepSequence LineLabel v w) :
    ∃ Γ : Diagram3d Z ((X.box (.nil (f := v))).comp (StepSequence.box (.nil (f := g)) Y))
        ((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := w)))),
      Γ.order = 0 ∧ HEq Γ.cut (P.crossing X Y) ∧
        Γ.eval.1 (P.sphereDiagram _ _) = (P.operations Z).tensorator X Y := by
  obtain ⟨Γ, h₀, -, hc, he⟩ := exists_diagram_ball Z (P.sphereDiagram _ _)
    (fun i => by fin_cases i <;> norm_num)
    (isRegularPicture_crossingMark LineLabel.glyph LineLabel.isLineOrFold_glyph.isLineOrTurn X Y _)
    (fun q y => by
      unfold crossingMark
      split_ifs <;> exact drawingAt_ne_crease _ _ _ _) (P.crossing_isBall X Y)
  exact ⟨Γ, h₀, hc, he⟩

end Diagrams

end DefectTQFT.GrayPresentationSanity

end
