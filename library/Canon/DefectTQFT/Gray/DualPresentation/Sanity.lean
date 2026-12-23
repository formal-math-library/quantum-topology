/-
Tests of the presented balls of the duals.
-/
import Canon.DefectTQFT.Gray.DualPresentation
import Canon.DefectTQFT.Gray.BendPictures.Sanity
import Canon.Lemmas.DefectTQFT.Bord.Invariants
import Canon.Lemmas.DefectTQFT.Gray.Realise.Presentations
import Canon.Lemmas.DefectTQFT.Gray.ThreeWallsLine
import Canon.Lemmas.DefectTQFT.Gray.Bend.CoevComp
import Canon.Lemmas.DefectTQFT.Gray.Bend.CoevId
import Canon.Lemmas.DefectTQFT.Gray.Bend.ZigzagDagger
import Canon.Lemmas.DefectTQFT.Gray.DualSequenceLaws
import Canon.Lemmas.DefectTQFT.Gray.LineDirections
import Canon.Lemmas.DefectTQFT.Gray.SingleLine
import Canon.Lemmas.DefectTQFT.Gray.Rigid.StraightCells
import Canon.Lemmas.DefectTQFT.Gray.Cells.TurnedBall
import Canon.Lemmas.DefectTQFT.Gray.PresentationCoherent
import Canon.DefectTQFT.Bord.Category
import Canon.Lemmas.DefectTQFT.Bord.Map
import Canon.Lemmas.DefectTQFT.Gray.SingleWall
import Canon.Lemmas.DefectTQFT.Gray.BottomLines
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
Where the boundary points of the balls of the duals sit, that such balls exist for every
reading and are unique as morphisms of bordisms, and a ball that is no straightening ball. The
arches and valleys obey the Zorro moves and the laws for composites, and a dagger that kept the
directions of lines would have no arches.
-/

noncomputable section

namespace DefectTQFT.DualPresentationSanity

universe u

open StratifiedComplex

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}

/-- The centre of the top of the boundary of the unit cube. -/
def top : cubeBoundary :=
  ⟨![1 / 2, 1 / 2, 1], fun i => by fin_cases i <;> norm_num, 2, Or.inr rfl⟩

/-- The centre of the bottom of the boundary of the unit cube. -/
def bottom : cubeBoundary :=
  ⟨![1 / 2, 1 / 2, 0], fun i => by fin_cases i <;> norm_num, 2, Or.inl rfl⟩

variable {M : DefectObj D} {W : StratifiedComplex D.Label 0} {X : Set (Fin 3 → ℝ)}
  {μ ν : (Fin 3 → ℝ) → Mark D.Label} {n n' : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}

/-- A boundary of the unit cube that keeps all its lines across the surfaces is in particular a
straightening one. -/
theorem straightening_of_outer (φ : W.PictureIso X μ n) (ψ : M.complex.PictureIso cubeBoundary ν n')
    (m : ℕ → ℕ) (h : φ.IsOuterBoundary ψ m ![1, 1, 1]) :
    φ.IsStraighteningBoundary ψ m := by
  obtain ⟨ρ, hf, hl, hs⟩ := h
  refine ⟨ρ, hf, fun q q' e => hl q q' ?_, hs⟩
  rcases e with e | e | e
  exacts [⟨1, by simp, .inl e⟩, ⟨1, by simp, .inr e⟩, ⟨2, by simp, .inr e⟩]

/-- The lines are kept on the top and at the two ends, not on the bottom or at the front. -/
theorem onTopOrEnds_top : OnTopOrEnds ![1 / 2, 1 / 2, 1] := by
  simp [OnTopOrEnds]

theorem onTopOrEnds_end : OnTopOrEnds ![1 / 2, 0, 1 / 2] ∧ OnTopOrEnds ![1 / 2, 1, 1 / 2] := by
  simp [OnTopOrEnds]

theorem not_onTopOrEnds_bottom : ¬ OnTopOrEnds ![1 / 2, 1 / 2, 0] := by
  simp [OnTopOrEnds]

theorem not_onTopOrEnds_front : ¬ OnTopOrEnds ![1, 1 / 2, 1 / 2] := by
  simp [OnTopOrEnds]

/-- A straightening keeps top and bottom apart. -/
theorem straightening_levels (φ : W.PictureIso X μ n) (ψ : M.complex.PictureIso cubeBoundary ν n')
    (m : ℕ → ℕ)
    (h : φ.IsStraighteningBoundary ψ m) (x : M.complex.Space) :
    ∃ r, φ.SitsAt m x r ∧ ((ψ.toHomeomorph x).1 2 = 1 → r 2 = 1) ∧
      ((ψ.toHomeomorph x).1 2 = 0 → r 2 = 0) :=
  (h.exists_sitsAt x).imp fun _ hr => ⟨hr.1, (hr.2 2).2, (hr.2 2).1⟩

/-- Two points of one line across the top land on one line across the cube. -/
theorem straightening_top_line (φ : W.PictureIso X μ n) (ψ : M.complex.PictureIso cubeBoundary ν n')
    (m : ℕ → ℕ) (h : φ.IsStraighteningBoundary ψ m) (x x' : M.complex.Space) (r r' : Fin 3 → ℝ)
    (hr : φ.SitsAt m x r) (hr' : φ.SitsAt m x' r') (htop : (ψ.toHomeomorph x).1 2 = 1)
    (hy : (ψ.toHomeomorph x').1 1 = (ψ.toHomeomorph x).1 1)
    (hz : (ψ.toHomeomorph x').1 2 = (ψ.toHomeomorph x).1 2) : r' 1 = r 1 ∧ r' 2 = r 2 := by
  have := h.lines hr hr' (Or.inr (Or.inr htop)) fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    · exact hy
    · exact hz
  exact ⟨this 1 (by decide), this 2 (by decide)⟩

/-- A ball with a point on a line is no straightening ball: its strata are surfaces and bulk. -/
theorem not_isStraighteningBall_of_line (f : SurfaceWord A.data a b)
    (V : DefectBordism (DefectObj.empty D) M)
    (ψ : M.complex.PictureIso cubeBoundary
      (sphereMark FoldedLabel.glyph (FoldedSequence.zorro f) (FoldedSequence.straight f))
      fun q => [cubeOutward q]) (y : V.complex.Space) (X : D.Label 1)
    (hy : V.complex.labelAt y = some ⟨1, X⟩) : ¬ V.IsStraighteningBall f ψ := by
  rintro ⟨φ, -⟩
  have h : ∀ x : ℝ, (f.drawing x).stratum.1 ≠ 1 := fun x => by
    simp only [SurfaceWord.drawing, stackMark]
    split <;> simp [Mark.stratum]
  have e := Option.some.inj ((φ.labelAt_eq y).symm.trans hy)
  have e' := (congrArg Mark.stratum (FoldedSequence.drawing_straight f _ _)).symm.trans e
  exact h _ (congrArg Sigma.fst e')

variable {f g : SurfaceWord A.data a b} (B : DualPresentation A)

/-- The sphere of an evaluation has its bottom, with `X` and its dagger, at the foot of the arch
and its top above it. -/
theorem evBall_feet (X : FoldedSequence f g) :
    ∃ r r' : Fin 3 → ℝ,
      (B.evBall_isBall X).choose.SitsAt (B.evBall X).outMap
          ((B.sphereChart (X.comp (FoldedSequence.dagger X)) .nil).toHomeomorph.symm
          bottom) r ∧ r 2 = 0 ∧
      (B.evBall_isBall X).choose.SitsAt (B.evBall X).outMap
          ((B.sphereChart (X.comp (FoldedSequence.dagger X)) .nil).toHomeomorph.symm
          top) r' ∧ r' 2 = 1 := by
  have hout := (B.evBall_isBall X).choose_spec
  obtain ⟨r, hr, h⟩ := hout.exists_sitsAt
    ((B.sphereChart (X.comp (FoldedSequence.dagger X)) .nil).toHomeomorph.symm
    bottom)
  obtain ⟨r', hr', h'⟩ := hout.exists_sitsAt
    ((B.sphereChart (X.comp (FoldedSequence.dagger X)) .nil).toHomeomorph.symm
    top)
  refine ⟨r, r', hr, ?_, hr', ?_⟩
  · exact (h 2).1 (by rw [Homeomorph.apply_symm_apply]; simp [bottom, Matrix.cons_val_two])
  · have := (h' 2).2 (by rw [Homeomorph.apply_symm_apply]; simp [top, Matrix.cons_val_two])
    simpa [Matrix.cons_val_two] using this

/-- The sphere of a coevaluation has its top, with the dagger and `X`, at the rim of the
valley. -/
theorem coevBall_rim (X : FoldedSequence f g) :
    ∃ r : Fin 3 → ℝ,
      (B.coevBall_isBall X).choose.SitsAt (B.coevBall X).outMap
          ((B.sphereChart .nil (StepSequence.comp (FoldedSequence.dagger X) X)).toHomeomorph.symm
            top) r ∧ r 2 = 1 := by
  have hout := (B.coevBall_isBall X).choose_spec
  obtain ⟨r, hr, h⟩ := hout.exists_sitsAt
    ((B.sphereChart .nil (StepSequence.comp (FoldedSequence.dagger X) X)).toHomeomorph.symm
    top)
  refine ⟨r, hr, ?_⟩
  have := (h 2).2 (by rw [Homeomorph.apply_symm_apply]; simp [top, Matrix.cons_val_two])
  simpa [Matrix.cons_val_two] using this

/-- The Z of a triangulator is on the bottom of the straight cube and the straight surfaces on
its top. -/
theorem triangulatorBall_sides (f : SurfaceWord A.data a b) :
    ∃ r r' : Fin 3 → ℝ,
      (B.triangulatorBall_isBall f).choose.SitsAt (B.triangulatorBall f).outMap
          ((B.sphereChart (FoldedSequence.zorro f) (FoldedSequence.straight f)).toHomeomorph.symm
            bottom) r ∧ r 2 = 0 ∧
      (B.triangulatorBall_isBall f).choose.SitsAt (B.triangulatorBall f).outMap
          ((B.sphereChart (FoldedSequence.zorro f) (FoldedSequence.straight f)).toHomeomorph.symm
            top) r' ∧ r' 2 = 1 := by
  have hout := (B.triangulatorBall_isBall f).choose_spec
  obtain ⟨r, hr, -, h⟩ := straightening_levels _ _ _ hout
    ((B.sphereChart (FoldedSequence.zorro f) (FoldedSequence.straight f)).toHomeomorph.symm
      bottom)
  obtain ⟨r', hr', h', -⟩ := straightening_levels _ _ _ hout
    ((B.sphereChart (FoldedSequence.zorro f) (FoldedSequence.straight f)).toHomeomorph.symm
      top)
  refine ⟨_, _, hr, ?_, hr', ?_⟩
  · exact h (by rw [Homeomorph.apply_symm_apply]; simp [bottom, Matrix.cons_val_two])
  · exact h' (by rw [Homeomorph.apply_symm_apply]; simp [top, Matrix.cons_val_two])

/-- The chart of an evaluation ball reads its strata off the arch. -/
theorem evBall_labelAt (X : FoldedSequence f g) (y : (B.evBall X).complex.Space) :
    (B.evBall X).complex.labelAt y =
      some (evMark X
        (((B.evBall_isBall X).choose : (B.evBall X).complex.PictureIso (boxWithHoles ![1, 1, 1] [])
          (evMark X) fun _ => []).toHomeomorph y).1).stratum :=
  (B.evBall_isBall X).choose.labelAt_eq y

/-- The chart of a coevaluation ball reads its strata off the valley. -/
theorem coevBall_labelAt (X : FoldedSequence f g) (y : (B.coevBall X).complex.Space) :
    (B.coevBall X).complex.labelAt y =
      some (coevMark X
        (((B.coevBall_isBall X).choose : (B.coevBall X).complex.PictureIso (boxWithHoles ![1, 1, 1] [])
          (coevMark X) fun _ => []).toHomeomorph y).1).stratum :=
  (B.coevBall_isBall X).choose.labelAt_eq y

/-- The ball of a triangulator contains the straight surfaces and no bend. -/
theorem triangulatorBall_labelAt (f : SurfaceWord A.data a b)
    (y : (B.triangulatorBall f).complex.Space) :
    (B.triangulatorBall f).complex.labelAt y =
      some (productMark FoldedLabel.glyph (FoldedSequence.straight f)
        (((B.triangulatorBall_isBall f).choose : (B.triangulatorBall f).complex.PictureIso
          (boxWithHoles ![1, 1, 1] []) (productMark FoldedLabel.glyph (FoldedSequence.straight f))
            fun _ => []).toHomeomorph y).1).stratum :=
  (B.triangulatorBall_isBall f).choose.labelAt_eq y

theorem slot_mem (N i : ℕ) (h : i < N) : slot N i ∈ Set.Icc (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < N + 1 := by positivity
  have h₁ : ((i : ℝ) + 1) / (N + 1) ≤ 1 := by
    rw [div_le_one hN]; exact_mod_cast (by omega : i + 1 ≤ N + 1)
  have h₂ : (0 : ℝ) ≤ ((i : ℝ) + 1) / (N + 1) := by positivity
  exact ⟨by unfold slot; linarith, by unfold slot; linarith⟩

theorem mem_box {x y z : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) : ![x, y, z] ∈ boxWithHoles ![1, 1, 1] [] :=
  ⟨fun i => by fin_cases i <;> simpa, fun o ho => absurd ho (by simp)⟩

/-- A line of `X` reaches the bottom of the ball of its evaluation. -/
theorem evBall_line (s : Step FoldedLabel f g) {X : D.Label 1} {σ : ℤˣ}
    (hl : FoldedLabel.glyph s.gen = .line X σ) :
    ∃ y : (B.evBall (StepSequence.single s)).complex.Space,
      ((B.evBall_isBall (StepSequence.single s)).choose.toHomeomorph y).1 =
          ![BendPicturesSanity.tipHeight s, 3 / 4, 0] ∧
        (B.evBall (StepSequence.single s)).complex.labelAt y = some ⟨1, X⟩ := by
  set φ := (B.evBall_isBall (StepSequence.single s)).choose
  refine ⟨φ.toHomeomorph.symm ⟨![BendPicturesSanity.tipHeight s, 3 / 4, 0],
    mem_box (slot_mem _ _ (by omega)) (by constructor <;> norm_num)
      (by constructor <;> norm_num)⟩, by simp, ?_⟩
  rw [φ.labelAt_eq, Homeomorph.apply_symm_apply, (BendPicturesSanity.ev_line s hl).1]
  rfl

/-- The line also reaches the top of the coevaluation ball on the leg of the dagger. -/
theorem coevBall_line (s : Step FoldedLabel f g) {X : D.Label 1} {σ : ℤˣ}
    (hl : FoldedLabel.glyph s.gen = .line X σ) :
    ∃ y : (B.coevBall (StepSequence.single s)).complex.Space,
      ((B.coevBall_isBall (StepSequence.single s)).choose.toHomeomorph y).1 =
          ![BendPicturesSanity.tipHeight s, 3 / 4, 1] ∧
        (B.coevBall (StepSequence.single s)).complex.labelAt y = some ⟨1, X⟩ := by
  set φ := (B.coevBall_isBall (StepSequence.single s)).choose
  refine ⟨φ.toHomeomorph.symm ⟨![BendPicturesSanity.tipHeight s, 3 / 4, 1],
    mem_box (slot_mem _ _ (by omega)) (by constructor <;> norm_num)
      (by constructor <;> norm_num)⟩, by simp, ?_⟩
  rw [φ.labelAt_eq, Homeomorph.apply_symm_apply, (BendPicturesSanity.coev_line s hl).2]
  rfl

/-- In the chart of the triangulator ball of one surface the point `(1/4, 1/2, 0)` of the bottom of
the straight cube is bulk. -/
theorem triangulatorBall_line (f : SurfaceWord A.data a b) (x : A.data.D2 × ℤˣ)
    (hf : f.letters = [x]) :
    ∃ y : (B.triangulatorBall f).complex.Space,
      ((B.triangulatorBall_isBall f).choose.toHomeomorph y).1 = ![1 / 4, 1 / 2, 0] ∧
        (B.triangulatorBall f).complex.labelAt y = some ⟨3, b⟩ := by
  set φ := (B.triangulatorBall_isBall f).choose
  refine ⟨φ.toHomeomorph.symm ⟨![1 / 4, 1 / 2, 0], mem_box (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num)⟩, by simp, ?_⟩
  rw [φ.labelAt_eq, Homeomorph.apply_symm_apply]
  refine (congrArg (fun m : Mark D.Label => some m.stratum)
    (FoldedSequence.drawing_straight f _ _)).trans ?_
  have hc := f.isChain
  rw [hf] at hc
  have e : ∀ (L : Fin 4 → Type u) (s t : L 2 → L 3) (u : L 3) (z : L 2 × ℤˣ),
      stackMark s t u (evenlySpaced [z]) (1 / 4) = .bulk (DefectData₃.signedEnd t s z) := by
    intro L s t u z
    norm_num [stackMark, evenlySpaced, slot, bulkAfter, List.zipIdx]
  simp only [SurfaceWord.drawing, Matrix.cons_val_zero, hf]
  exact congrArg (fun m => some m.stratum)
    ((e D.Label A.source A.target a x).trans (congrArg Mark.bulk hc.2))

section Choices

open Set CategoryTheory

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  {f g : SurfaceWord A.data a b}

/-- Two balls with one picture that does not see the margins are equal. -/
theorem toHom_eq_of_isBall {X Y : FoldedSequence f g} {M : DefectObj D}
    {V W : DefectBordism (DefectObj.empty D) M}
    {ψ : M.complex.PictureIso cubeBoundary (sphereMark FoldedLabel.glyph X Y) fun q => [cubeOutward q]}
    {μ : (Fin 3 → ℝ) → Mark D.Label} (hV : V.IsBall μ ![1, 1, 1] ψ)
    (hW : W.IsBall μ ![1, 1, 1] ψ) (hbent : IsBentPicture μ {q | ∀ i, q i ∈ Icc (0 : ℝ) 1})
    (hbd : EqOn μ (sphereMark FoldedLabel.glyph X Y) cubeBoundary) {η : ℝ} (h0 : 0 < η)
    (hη : η ≤ 1 / 4) (hμ : ∀ r, μ (fun i => marginClamp η (r i)) = μ r) :
    V.toHom = W.toHom := by
  obtain ⟨F, hF, hFη⟩ := exists_marginFrame h0 hη
  have hf := hV.isFrameNormal FoldedLabel.isLineOrTurn_glyph hbent hbd h0 hη hμ hF hFη fun _ => 0
  have hg := hW.isFrameNormal FoldedLabel.isLineOrTurn_glyph hbent hbd h0 hη hμ hF hFη fun _ => 0
  refine IsFramedNormal.unique ⟨F, hf⟩ ⟨F, hg⟩ (fun r => ?_)
    (fun r hr => absurd (mem_univ r) hr) fun x => isEmpty_empty.elim x
  rw [← hμ, ← hμ r]
  refine congrArg μ (funext fun i => ?_)
  simp only [boxClamp, marginClamp, Pi.zero_apply, Pi.one_apply]
  grind

variable (P : DualPresentation A)

/-- The evaluation does not depend on the chosen ball: every ball with the arch over `X` on the
sphere of `P` is the ball of `P` in the category of bordisms. -/
theorem evBall_unique (X : FoldedSequence f g)
    {W : DefectBordism (DefectObj.empty D) (P.sphere (X.comp (FoldedSequence.dagger X)) .nil)}
    (hW : W.IsBall (evMark X) ![1, 1, 1] (P.sphereChart (X.comp (FoldedSequence.dagger X)) .nil)) :
    W.toHom = (P.evBall X).toHom := by
  obtain ⟨ξ, hξ, -, hX⟩ := X.exists_margin FoldedLabel.glyph
  exact toHom_eq_of_isBall hW (P.evBall_isBall X) (isBentPicture_evMark X) (eqOn_evMark X)
    (η := min (1 / 8) (ξ / 2)) (lt_min (by norm_num) (half_pos hξ))
    ((min_le_left _ _).trans (by norm_num))
    (evMark_marginClamp X (hX _ (by linarith [min_le_right (1 / 8 : ℝ) (ξ / 2)]))
      (le_min (by norm_num) (half_pos hξ).le) (min_le_left _ _))

/-- Nor does the coevaluation depend on it. -/
theorem coevBall_unique (X : FoldedSequence f g)
    {W : DefectBordism (DefectObj.empty D)
      (P.sphere .nil (StepSequence.comp (FoldedSequence.dagger X) X))}
    (hW : W.IsBall (coevMark X) ![1, 1, 1]
      (P.sphereChart .nil (StepSequence.comp (FoldedSequence.dagger X) X))) :
    W.toHom = (P.coevBall X).toHom := by
  obtain ⟨ξ, hξ, -, hX⟩ := X.exists_margin FoldedLabel.glyph
  exact toHom_eq_of_isBall hW (P.coevBall_isBall X) (isBentPicture_coevMark X) (eqOn_coevMark X)
    (η := min (1 / 8) (ξ / 2)) (lt_min (by norm_num) (half_pos hξ))
    ((min_le_left _ _).trans (by norm_num))
    (coevMark_marginClamp X (hX _ (by linarith [min_le_right (1 / 8 : ℝ) (ξ / 2)]))
      (le_min (by norm_num) (half_pos hξ).le) (min_le_left _ _))

/-- All straightening balls on one sphere are one morphism: the triangulator does not depend on
the choice. -/
theorem straighteningBall_unique (f : SurfaceWord A.data a b)
    {W : DefectBordism (DefectObj.empty D)
      (P.sphere (FoldedSequence.zorro f) (FoldedSequence.straight f))}
    (hW : W.IsStraighteningBall f
      (P.sphereChart (FoldedSequence.zorro f) (FoldedSequence.straight f))) :
    W.toHom = (P.triangulatorBall f).toHom := by
  obtain ⟨θ, hθ, hθ', hd⟩ := exists_isDiagramMap_zorro_straight f
  have hs : productMark FoldedLabel.glyph (FoldedSequence.straight f) = fun q => f.drawing (q 0) :=
    funext fun q => FoldedSequence.drawing_straight f _ _
  have hm : ∀ p ∈ cubeBoundary, (f.drawing (turnFace false θ p 0)).stratum =
      (sphereMark FoldedLabel.glyph (FoldedSequence.zorro f) (FoldedSequence.straight f)
        p).stratum := fun p _ => by
    have hz := hd.keeps.stratum_eq ![p 0, p 1, 0] (mem_univ _)
    simp only [sphereMark]
    by_cases h2 : p 2 = 0
    · rw [if_neg (by rw [h2]; norm_num), if_pos h2]
      rw [hs] at hz
      simpa [turnFace, h2, prismMap, productMark] using hz
    · rw [show turnFace false θ p = p by simp [turnFace, h2], if_neg h2]
      split_ifs
      · rw [FoldedSequence.drawing_straight]
      · rw [SurfaceWord.id_comp]
      · rw [SurfaceWord.comp_id]
  rw [DefectBordism.IsStraighteningBall, hs] at hW
  have h' := P.triangulatorBall_isBall f
  rw [DefectBordism.IsStraighteningBall, hs] at h'
  exact IsPicturedHom.unique
    ⟨W, rfl, DefectBordism.isPictured_of_straightening f hW hθ hθ' hd.outside hm fun _ => 0⟩
    ⟨_, rfl, DefectBordism.isPictured_of_straightening f h' hθ hθ' hd.outside hm fun _ => 0⟩

/-- The triangulator of a unit word is the ball of its identity, so `τ` of a unit is an identity. -/
theorem triangulatorBall_id (a : A.data.D3) :
    (P.triangulatorBall (SurfaceWord.id (D := A.data) a)).toHom =
      (P.idBall (FoldedSequence.straight (SurfaceWord.id (D := A.data) a))).toHom := by
  let w := FoldedSequence.straight (SurfaceWord.id (D := A.data) a)
  obtain ⟨φ, hφ⟩ := P.idBall_isBall w
  exact (straighteningBall_unique P (SurfaceWord.id (D := A.data) a) (W := P.idBall w)
    ⟨φ, straightening_of_outer φ _ _ hφ⟩).symm

/-- The triangulator has an inverse ball: stacked on either side the two give the identity cubes
over the Z and over the straight surfaces. -/
theorem triangulatorBall_invertible (f : SurfaceWord A.data a b) :
    ∃ t, P.dualGrayBordisms.vcompBalls (P.triangulatorBall f).toHom t =
        P.dualGrayBordisms.idBall (FoldedSequence.zorro f) ∧
      P.dualGrayBordisms.vcompBalls t (P.triangulatorBall f).toHom =
        P.dualGrayBordisms.idBall (FoldedSequence.straight f) := by
  obtain ⟨θ, hθ, hθ', hd⟩ := exists_isDiagramMap_zorro_straight f
  have hs := P.isCell_triangulatorBall f hθ hθ' hd
    (StepSequence.isRegularPicture FoldedLabel.glyph FoldedLabel.isLineOrTurn_glyph
      (FoldedSequence.zorro f)).isTame
  obtain ⟨t, -, h₁, h₂⟩ :=
    hs.exists_inverse (P.toPresentation.isCoherent FoldedLabel.isLineOrFold_glyph)
  exact ⟨t, h₁, h₂⟩

end Choices

section Duals

open CategoryTheory

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : A.data.D3}
  {f g h : SurfaceWord A.data a b} (P : DualPresentation A)

/-- The first Zorro move of a 2-morphism `X`: the cube over `X` beside the valley, below the arch
beside that cube, is the identity cube over `X`. -/
theorem ev_coev_zorro (X : FoldedSequence f g) :
    let B := P.dualGrayBordisms
    B.castBall (StepSequence.comp_nil X) (StepSequence.nil_comp X)
      (B.vcompBalls (B.hcompBalls (P.idBall X).toHom (P.coevBall X).toHom)
        (B.castBall (StepSequence.comp_assoc X (FoldedSequence.dagger X) X) rfl
          (B.hcompBalls (P.evBall X).toHom (P.idBall X).toHom))) = (P.idBall X).toHom :=
  P.zigzag_eq X _ _ _

/-- The second Zorro move, which pulls the dagger of `X` straight. -/
theorem coev_ev_zorro (X : FoldedSequence f g) :
    let B := P.dualGrayBordisms
    let X' := FoldedSequence.dagger X
    B.castBall (StepSequence.nil_comp X') (StepSequence.comp_nil X')
      (B.vcompBalls (B.hcompBalls (P.coevBall X).toHom (P.idBall X').toHom)
        (B.castBall (StepSequence.comp_assoc X' X X').symm rfl
          (B.hcompBalls (P.idBall X').toHom (P.evBall X).toHom))) = (P.idBall X').toHom :=
  P.zigzag_dagger_eq X _ _ _

/-- The dagger is an involution and reverses composites. -/
theorem dagger_laws (X : FoldedSequence f g) (Y : FoldedSequence g h) :
    FoldedSequence.dagger (FoldedSequence.dagger X) = X ∧ FoldedSequence.dagger (X.comp Y) =
      StepSequence.comp (FoldedSequence.dagger Y) (FoldedSequence.dagger X) :=
  ⟨FoldedSequence.dagger_dagger X, FoldedSequence.dagger_comp X Y⟩

/-- The valley over a composite is the valley over the second 2-morphism below that over the first,
which lies between the second and its dagger. -/
theorem coevBall_comp (X : FoldedSequence f g) (Y : FoldedSequence g h) :
    let B := P.dualGrayBordisms
    let Y' := FoldedSequence.dagger Y
    ∀ (e : StepSequence.comp Y' (StepSequence.comp .nil Y) = StepSequence.comp Y' Y) e',
      (P.coevBall (X.comp Y)).toHom ≫ eqToHom e' =
        B.vcompBalls (P.coevBall Y).toHom (B.castBall e rfl
          (B.insideBalls Y' (P.coevBall X).toHom Y)) :=
  P.coevBall_comp X Y

/-- The fold of a composite of 1-morphisms is the fold of the last factor followed by that of the
first between the last and its dual. -/
theorem fold_comp (k : SurfaceWord A.data a b) (l : SurfaceWord A.data b c) :
    HEq (FoldedSequence.coev (k.comp l))
      (StepSequence.comp (FoldedSequence.coev l) (StepSequence.comp
        ((StepSequence.nil (f := l.reverse.comp l) : FoldedSequence _ _).copy rfl
          (by rw [SurfaceWord.id_comp]))
        ((StepSequence.nil (f := l.reverse) : FoldedSequence _ _).box
          (StepSequence.box (FoldedSequence.coev k) (StepSequence.nil (f := l)))))) :=
  FoldedSequence.coev_comp k l _

/-- The dagger turns lines round: for a line alone in a bulk region `P` has an arch with the line
and its dagger at the bottom, but no ball is an arch with the line at the bottom twice. -/
theorem exists_not_isBall_comp_self (A : AdjacencyReading SingleLine.line)
    (P : DualPresentation A) :
    ∃ (a : A.data.D3) (X : FoldedSequence (SurfaceWord.id a) (SurfaceWord.id a)),
      ∀ W : DefectBordism (DefectObj.empty SingleLine.line) (P.sphere (X.comp X) .nil),
        ¬ W.IsBall (evMark X) ![1, 1, 1] (P.sphereChart (X.comp X) .nil) := by
  obtain ⟨S, -, a, l, hf, -⟩ := A.line_sphere ()
  obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun x _ => (x.1 : Empty).elim
  exact ⟨a, .ofList [.inl (.inl ⟨(), hf⟩)], not_isBall_evMark_comp_self _ _⟩

end Duals

/-- Every reading has a presentation with duals. -/
theorem exists_dualPresentation (A : AdjacencyReading D) : Nonempty (DualPresentation A) :=
  nonempty_dualPresentation A

/-- Over every reading every word has a straightening ball, on the sphere that a presentation
gives to its Z and its straight surfaces. -/
theorem exists_isStraighteningBall {A : AdjacencyReading D} {a b : A.data.D3}
    (f : SurfaceWord A.data a b) :
    ∃ (B : DualPresentation A) (V : DefectBordism (DefectObj.empty D)
        (B.sphere (FoldedSequence.zorro f) (FoldedSequence.straight f))),
      V.IsStraighteningBall f (B.sphereChart _ _) :=
  (exists_dualPresentation A).elim fun B => ⟨B, B.triangulatorBall f, B.triangulatorBall_isBall f⟩

/-- The ball of the straight word `1` with three walls ending on a circle of their line inside
bounds the sphere of that word but is no straightening ball. -/
theorem exists_not_isStraighteningBall :
    ∃ (A : AdjacencyReading ThreeWalls.data) (B : DualPresentation A) (a : A.data.D3)
      (V : DefectBordism (DefectObj.empty ThreeWalls.data)
        (B.sphere (FoldedSequence.zorro (SurfaceWord.id (D := A.data) a))
          (FoldedSequence.straight (SurfaceWord.id (D := A.data) a)))),
      ¬ V.IsStraighteningBall (SurfaceWord.id (D := A.data) a) (B.sphereChart _ _) := by
  obtain ⟨A, a, g, l, hl⟩ := ThreeWalls.exists_lineLabel
  obtain ⟨B⟩ := exists_dualPresentation A
  let w := SurfaceWord.id (D := A.data) a
  let v : LineVertex w g := ⟨l.label, l.fold_eq.trans (if_neg (by rw [hl]; decide))⟩
  let s : Step FoldedLabel w g :=
    ⟨a, a, w, w, g, w, .inl (.inl v), rfl, (SurfaceWord.comp_id g).symm⟩
  let X : FoldedSequence w g := StepSequence.single s
  let Y : FoldedSequence w w := X.comp (FoldedSequence.dagger X)
  have hY : StepSequence.comp (FoldedSequence.dagger (FoldedSequence.dagger X))
      (FoldedSequence.dagger X) = Y :=
    congrArg (fun Z : FoldedSequence w g => Z.comp (FoldedSequence.dagger X))
      (FoldedSequence.dagger_dagger X)
  let R : DefectBordism (DefectObj.empty ThreeWalls.data)
      ((DefectObj.empty ThreeWalls.data).tensor (DefectObj.empty ThreeWalls.data)) :=
    DefectBordism.renumber id (Set.injOn_id _) (by
      simp [DefectObj.tensor, DefectObj.empty, StratifiedComplex.map_empty,
        StratifiedComplex.union_empty, StratifiedComplex.map_id])
  let W₁ : DefectBordism (DefectObj.empty ThreeWalls.data) (B.sphere .nil Y) :=
    hY ▸ B.coevBall (FoldedSequence.dagger X)
  obtain ⟨y, -, hy⟩ := evBall_line B s (X := l.label) (σ := -1) rfl
  have hf : (B.evBall X).complex.support y.1 ∈ (B.evBall X).complex.faces := by
    rw [mem_faces]
    exact (congrArg Option.isSome hy).trans rfl
  let U := W₁.tensor (B.evBall X)
  have hU : U.complex.label (((B.evBall X).complex.support y.1).image (2 * · + 1)) =
      some ⟨1, l.label⟩ := by
    refine Eq.trans ?_ hy
    exact ((Sub.union_right_of_disjoint (disjoint_map_two _ _)).label_eq _
      ((mem_faces_map (injOn_two_mul_add_one _)).2 ⟨_, hf, rfl⟩)).trans
      (label_map_image (injOn_two_mul_add_one _) (subset_vertexFinset hf))
  let V := (R.comp U).comp (B.vcomp (FoldedSequence.zorro w) Y (FoldedSequence.straight w))
  have hfU := mem_faces.2 ((congrArg Option.isSome hU).trans rfl)
  have hRU := Prebordism.label_comp_right R.hasEnds U.hasEnds hfU
  have hfRU := mem_faces.2 ((congrArg Option.isSome (hRU.trans hU)).trans rfl)
  have hV := Prebordism.label_comp_left (R.comp U).hasEnds
    (B.vcomp (FoldedSequence.zorro w) Y (FoldedSequence.straight w)).hasEnds hfRU
  have hfV := mem_faces.2 ((congrArg Option.isSome (hV.trans (hRU.trans hU))).trans rfl)
  obtain ⟨x, hx⟩ := exists_support_eq hfV
  exact ⟨A, B, a, V, not_isStraighteningBall_of_line w V _ x l.label
    ((congrArg V.complex.label hx).trans (hV.trans (hRU.trans hU)))⟩

/-- The Z on the bottom is really pulled straight: whatever chart exhibits a straightening ball of
a wall, some line across the bottom of the cube does not stay one. -/
theorem straightening_bends_bottom (A : AdjacencyReading SingleWall.wall)
    {N : DefectObj SingleWall.wall} (V : DefectBordism (DefectObj.empty SingleWall.wall) N)
    (φ : V.complex.PictureIso (boxWithHoles ![1, 1, 1] [])
      (productMark FoldedLabel.glyph (FoldedSequence.straight
        (SurfaceWord.single (D := A.data) ((), 1)))) (fun _ => []))
    (ψ : N.complex.PictureIso cubeBoundary
      (sphereMark FoldedLabel.glyph (FoldedSequence.zorro (SurfaceWord.single (D := A.data) ((), 1)))
        (FoldedSequence.straight (SurfaceWord.single (D := A.data) ((), 1))))
      fun q => [cubeOutward q])
    (h : φ.IsStraighteningBoundary ψ V.outMap) :
    ∃ x x' r r', φ.SitsAt V.outMap x r ∧ φ.SitsAt V.outMap x' r' ∧
      (ψ.toHomeomorph x).1 2 = 0 ∧
      (∀ j, j ≠ 0 → (ψ.toHomeomorph x').1 j = (ψ.toHomeomorph x).1 j) ∧
      ∃ j, j ≠ 0 ∧ r' j ≠ r j := by
  by_contra hn
  push Not at hn
  exact BottomLines.not_keeps_bottom_line A φ ψ (fun x => (h.exists_sitsAt x).imp fun r hr =>
    ⟨hr.1, fun i => ⟨(hr.2 i).1, fun e => ((hr.2 i).2 e).trans (by fin_cases i <;> rfl)⟩⟩)
    fun x x' r r' hr hr' _ h2 hj => hn x x' r r' hr hr' h2 hj

/-- A bordism out of a surface without vertices, read as one out of the empty surface. -/
def ofEmpty {D : DefectData.{u} 3} {M N : DefectObj D} (W : DefectBordism M N)
    (hM : M.complex.vertices = ∅) : DefectBordism (DefectObj.empty D) N where
  complex := W.complex
  inMap := W.inMap
  outMap := W.outMap
  injOn_in := fun v hv => absurd hv (by simp [vertices, faces, DefectObj.empty, empty])
  injOn_out := W.injOn_out
  label_in := fun s hs => absurd hs (by simp [faces, DefectObj.empty, empty])
  label_out := W.label_out
  disjoint_ends := by
    rw [show (DefectObj.empty D).complex.vertices = ∅ by
      simp [vertices, faces, DefectObj.empty, empty]]
    simp
  isModelled := fun v hv _ ho => W.isModelled v hv (by simp [hM]) ho
  cone_in := fun v hv => absurd hv (by simp [vertices, faces, DefectObj.empty, empty])
  cone_out := W.cone_out

/-- Two empty surfaces side by side have no vertices. -/
theorem vertices_empty_tensor_empty (D : DefectData.{u} 3) :
    ((DefectObj.empty D).tensor (DefectObj.empty D)).complex.vertices = ∅ := by
  have he : (DefectObj.empty D).complex.vertices = ∅ := by
    simp [vertices, faces, DefectObj.empty, empty]
  rw [DefectObj.tensor, vertices_union, vertices_map (injOn_two_mul _),
    vertices_map (injOn_two_mul_add_one _), he]
  simp

/-- The arch over the empty diagram shows bulk alone. -/
theorem evBall_nil_labelAt {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
    {w : SurfaceWord A.data a b} (hw : w.letters = [])
    {P : Presentation (FoldedLabel.glyph (A := A))}
    (B : DualPresentation A) (hP : B.toPresentation = P)
    {W : DefectBordism (DefectObj.empty D)
      (P.sphere ((StepSequence.nil (f := w)).comp (FoldedSequence.dagger .nil)) .nil)}
    (hW : HEq (B.evBall (StepSequence.nil (f := w))) W) (y : W.complex.Space) :
    (W.complex.labelAt y).map (fun p => p.1.val) = some 3 := by
  subst hP
  obtain rfl := eq_of_heq hW
  obtain ⟨φ, -⟩ := B.evBall_isBall (StepSequence.nil (f := w))
  have hd : ∀ u v : ℝ, ∃ c, (StepSequence.nil (f := w)).drawing FoldedLabel.glyph u v = .bulk c :=
    fun u v => ⟨a, by
      simp only [StepSequence.drawing, StepSequence.drawingAt, SurfaceWord.drawing, stackMark,
        evenlySpaced, hw]
      rfl⟩
  rw [φ.labelAt_eq]
  simp only [evMark, archMark]
  split_ifs <;>
  · obtain ⟨c, hc⟩ := hd ((φ.toHomeomorph y).1 0)
      (|2 * (φ.toHomeomorph y).1 1 - 1| + innerClamp (φ.toHomeomorph y).1 2)
    rw [hc]
    rfl

/-- The valley under the empty diagram shows bulk alone. -/
theorem coevBall_nil_labelAt {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
    {w : SurfaceWord A.data a b} (hw : w.letters = [])
    {P : Presentation (FoldedLabel.glyph (A := A))}
    (B : DualPresentation A) (hP : B.toPresentation = P)
    {W : DefectBordism (DefectObj.empty D)
      (P.sphere .nil (StepSequence.comp (FoldedSequence.dagger .nil) (StepSequence.nil (f := w))))}
    (hW : HEq (B.coevBall (StepSequence.nil (f := w))) W) (y : W.complex.Space) :
    (W.complex.labelAt y).map (fun p => p.1.val) = some 3 := by
  subst hP
  obtain rfl := eq_of_heq hW
  obtain ⟨φ, -⟩ := B.coevBall_isBall (StepSequence.nil (f := w))
  have hd : ∀ u v : ℝ, ∃ c, (StepSequence.nil (f := w)).drawing FoldedLabel.glyph u v = .bulk c :=
    fun u v => ⟨a, by
      simp only [StepSequence.drawing, StepSequence.drawingAt, SurfaceWord.drawing, stackMark,
        evenlySpaced, hw]
      rfl⟩
  rw [φ.labelAt_eq]
  simp only [coevMark, valleyMark]
  split_ifs <;>
  · obtain ⟨c, hc⟩ := hd ((φ.toHomeomorph y).1 0)
      (innerClamp (φ.toHomeomorph y).1 2 - |2 * (φ.toHomeomorph y).1 1 - 1|)
    rw [hc]
    rfl

/-- A bordism that is the triangulator ball of a presentation with duals is a straightening
ball. -/
theorem isStraighteningBall_of_heq {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
    {f : SurfaceWord A.data a b} {P : Presentation (FoldedLabel.glyph (A := A))}
    (B : DualPresentation A) (hP : B.toPresentation = P)
    {W : DefectBordism (DefectObj.empty D)
      (P.sphere (FoldedSequence.zorro f) (FoldedSequence.straight f))}
    (hW : HEq (B.triangulatorBall f) W) :
    W.IsStraighteningBall f
      (P.sphereChart (FoldedSequence.zorro f) (FoldedSequence.straight f)) := by
  subst hP
  obtain rfl := eq_of_heq hW
  exact B.triangulatorBall_isBall f

/-- A point with a given support. -/
theorem exists_support_eq {L : Fin 4 → Type u} {c : ℕ} (K : StratifiedComplex L c) {s : Finset ℕ}
    (hs : s ∈ K.faces) : ∃ y : K.Space, K.support y.1 = s := by
  classical
  have hne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, mem_faces, K.label_empty] at hs
    simp at hs
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
  refine ⟨⟨fun v => if v ∈ s then 1 / s.card else 0, mem_points_of_mem_faces hs
    (fun v => by by_cases h : v ∈ s <;> simp [h]) (fun v hv => by simp [hv]) ?_⟩, ?_⟩
  · simp [hc.ne']
  · ext v
    rw [StratifiedComplex.support, Finset.mem_filter]
    by_cases h : v ∈ s
    · simp [h, hc.ne', subset_vertexFinset hs h]
    · simp [h]

/-- The first of three labels, where it is defined. -/
theorem or_or_eq {α : Type*} {o o' o'' v : Option α} (h : o = v) (hv : v.isSome) :
    (o.or o').or o'' = v := by
  subst h
  cases o <;> simp_all

/-- Over the empty diagram of a word without letters there is a bordism which bounds the right
sphere and has a loop of surface inside. -/
theorem exists_loopBall :
    ∃ (A : AdjacencyReading SingleWall.wall) (P₀ : DualPresentation A) (a b : A.data.D3)
      (w : SurfaceWord A.data a b), w.letters = [] ∧
      ∃ (W : DefectBordism (DefectObj.empty SingleWall.wall)
          (P₀.sphere (StepSequence.nil (f := w)) (StepSequence.nil (f := w))))
        (y : W.complex.Space), (W.complex.labelAt y).map (fun p => p.1.val) = some 2 := by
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
      (P₀.sphere (StepSequence.nil (f := w)) (StepSequence.nil (f := w))) :=
    (ofEmpty (below.tensor above) (vertices_empty_tensor_empty _)).comp
      (P₀.vcomp .nil Y .nil)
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
    have hs : sphereMark FoldedLabel.glyph (StepSequence.nil (f := w)) Y p.1 =
        .surface ((), 1) := by
      refine (if_pos rfl).trans ?_
      exact d
    exact congrArg (fun m : Mark SingleWall.wall.Label => some m.stratum.1.val) hs
  set S := (P₀.sphere (StepSequence.nil (f := w)) Y).complex.support q.1 with hS
  have h₁ : (below.tensor above).complex.label ((S.image (2 * ·)).image
      (below.tensor above).outMap) =
      (P₀.sphere (StepSequence.nil (f := w)) Y).complex.label S := by
    have hl : ((P₀.sphere (StepSequence.nil (f := w)) Y).tensor
        (P₀.sphere Y (StepSequence.nil (f := w)))).complex.label (S.image (2 * ·)) =
          (P₀.sphere (StepSequence.nil (f := w)) Y).complex.label S := by
      have hq : ((P₀.sphere (StepSequence.nil (f := w)) Y).complex.label S).isSome := q.2.2.2.1
      have hm := label_map_image (P := (P₀.sphere (StepSequence.nil (f := w)) Y).complex)
        (injOn_two_mul _) (subset_vertexFinset hq)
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
  exact ⟨A, P₀, _, _, w, rfl, bad, y, by rw [labelAt, hy, h₂, h₁]; exact hp⟩

/-- The picture of an evaluation ball is no formality: a bordism over the sphere of the arch over
the empty diagram with a loop of surface inside extends no presentation with duals. -/
theorem exists_not_evBall :
    ∃ (A : AdjacencyReading SingleWall.wall) (P : Presentation (FoldedLabel.glyph (A := A)))
      (evB : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
        DefectBordism (DefectObj.empty SingleWall.wall)
          (P.sphere (X.comp (FoldedSequence.dagger X)) .nil)),
      (∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
        ∃ W : DefectBordism (DefectObj.empty SingleWall.wall)
            (P.sphere .nil (StepSequence.comp (FoldedSequence.dagger X) X)),
          W.IsBall (coevMark X) ![1, 1, 1]
            (P.sphereChart .nil (StepSequence.comp (FoldedSequence.dagger X) X))) ∧
      (∀ {a b : A.data.D3} (f : SurfaceWord A.data a b),
        ∃ W : DefectBordism (DefectObj.empty SingleWall.wall)
            (P.sphere (FoldedSequence.zorro f) (FoldedSequence.straight f)),
          W.IsStraighteningBall f
            (P.sphereChart (FoldedSequence.zorro f) (FoldedSequence.straight f))) ∧
      ¬ ∃ B : DualPresentation A, B.toPresentation = P ∧
        ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
          HEq (B.evBall X) (evB X) := by
  classical
  obtain ⟨A, P₀, _, _, w, hw, bad, y, hy⟩ := exists_loopBall
  refine ⟨A, P₀.toPresentation, fun {a b f g} X =>
    if h : DefectBordism (DefectObj.empty SingleWall.wall)
        (P₀.sphere ((StepSequence.nil (f := w)).comp (FoldedSequence.dagger .nil)) .nil) =
      DefectBordism (DefectObj.empty SingleWall.wall)
        (P₀.sphere (X.comp (FoldedSequence.dagger X)) .nil) then cast h bad else P₀.evBall X,
    fun X => ⟨_, P₀.coevBall_isBall X⟩, fun f => ⟨_, P₀.triangulatorBall_isBall f⟩, ?_⟩
  rintro ⟨B, hB, hev⟩
  have h3 := evBall_nil_labelAt (w := w) hw B hB ((hev _).trans (heq_of_eq (dif_pos rfl))) y
  exact absurd (hy.symm.trans h3) (by decide)

/-- Nor is the picture of a coevaluation ball: the same bordism, over the sphere of the valley under
the empty diagram, extends no presentation with duals. -/
theorem exists_not_coevBall :
    ∃ (A : AdjacencyReading SingleWall.wall) (P : Presentation (FoldedLabel.glyph (A := A)))
      (coevB : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
        DefectBordism (DefectObj.empty SingleWall.wall)
          (P.sphere .nil (StepSequence.comp (FoldedSequence.dagger X) X))),
      (∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
        ∃ W : DefectBordism (DefectObj.empty SingleWall.wall)
            (P.sphere (X.comp (FoldedSequence.dagger X)) .nil),
          W.IsBall (evMark X) ![1, 1, 1]
            (P.sphereChart (X.comp (FoldedSequence.dagger X)) .nil)) ∧
      (∀ {a b : A.data.D3} (f : SurfaceWord A.data a b),
        ∃ W : DefectBordism (DefectObj.empty SingleWall.wall)
            (P.sphere (FoldedSequence.zorro f) (FoldedSequence.straight f)),
          W.IsStraighteningBall f
            (P.sphereChart (FoldedSequence.zorro f) (FoldedSequence.straight f))) ∧
      ¬ ∃ B : DualPresentation A, B.toPresentation = P ∧
        ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
          HEq (B.coevBall X) (coevB X) := by
  classical
  obtain ⟨A, P₀, _, _, w, hw, bad, y, hy⟩ := exists_loopBall
  refine ⟨A, P₀.toPresentation, fun {a b f g} X =>
    if h : DefectBordism (DefectObj.empty SingleWall.wall)
        (P₀.sphere .nil (StepSequence.comp (FoldedSequence.dagger .nil)
          (StepSequence.nil (f := w)))) =
      DefectBordism (DefectObj.empty SingleWall.wall)
        (P₀.sphere .nil (StepSequence.comp (FoldedSequence.dagger X) X)) then cast h bad
      else P₀.coevBall X,
    fun X => ⟨_, P₀.evBall_isBall X⟩, fun f => ⟨_, P₀.triangulatorBall_isBall f⟩, ?_⟩
  rintro ⟨B, hB, hev⟩
  have h3 := coevBall_nil_labelAt (w := w) hw B hB ((hev _).trans (heq_of_eq (dif_pos rfl))) y
  exact absurd (hy.symm.trans h3) (by decide)

/-- Nor is the straightness of a triangulator ball: a bordism over the sphere of a word with a
circle of lines inside extends no presentation with duals. -/
theorem exists_not_triangulatorBall :
    ∃ (A : AdjacencyReading ThreeWalls.data) (P : Presentation (FoldedLabel.glyph (A := A)))
      (triB : ∀ {a b : A.data.D3} (f : SurfaceWord A.data a b),
        DefectBordism (DefectObj.empty ThreeWalls.data)
          (P.sphere (FoldedSequence.zorro f) (FoldedSequence.straight f))),
      (∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
        ∃ W : DefectBordism (DefectObj.empty ThreeWalls.data)
            (P.sphere (X.comp (FoldedSequence.dagger X)) .nil),
          W.IsBall (evMark X) ![1, 1, 1]
            (P.sphereChart (X.comp (FoldedSequence.dagger X)) .nil)) ∧
      (∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
        ∃ W : DefectBordism (DefectObj.empty ThreeWalls.data)
            (P.sphere .nil (StepSequence.comp (FoldedSequence.dagger X) X)),
          W.IsBall (coevMark X) ![1, 1, 1]
            (P.sphereChart .nil (StepSequence.comp (FoldedSequence.dagger X) X))) ∧
      ¬ ∃ B : DualPresentation A, B.toPresentation = P ∧
        ∀ {a b : A.data.D3} (f : SurfaceWord A.data a b), HEq (B.triangulatorBall f) (triB f) := by
  classical
  obtain ⟨A, P₀, a, V, hV⟩ := exists_not_isStraighteningBall
  let w := SurfaceWord.id (D := A.data) a
  refine ⟨A, P₀.toPresentation, fun {a b} f =>
    if h : DefectBordism (DefectObj.empty ThreeWalls.data)
        (P₀.sphere (FoldedSequence.zorro w) (FoldedSequence.straight w)) =
      DefectBordism (DefectObj.empty ThreeWalls.data)
        (P₀.sphere (FoldedSequence.zorro f) (FoldedSequence.straight f)) then cast h V
      else P₀.triangulatorBall f,
    fun X => ⟨_, P₀.evBall_isBall X⟩, fun X => ⟨_, P₀.coevBall_isBall X⟩, ?_⟩
  rintro ⟨B, hB, ht⟩
  exact hV (isStraighteningBall_of_heq B hB ((ht w).trans (heq_of_eq (dif_pos rfl))))

end DefectTQFT.DualPresentationSanity

end
