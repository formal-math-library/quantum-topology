/-
Every adjacency reading has presentations of its diagrams.
-/
import Canon.DefectTQFT.Gray.DualPresentation
import Canon.Lemmas.DefectTQFT.Gray.Realise.BallCharts
import Canon.Lemmas.DefectTQFT.Gray.Realise.PicturedBall
import Canon.Lemmas.DefectTQFT.Gray.Realise.PicturedHoles
import Canon.Lemmas.DefectTQFT.Gray.Realise.BallMarks
import Canon.Lemmas.DefectTQFT.Gray.Realise.BendModels
import Canon.Lemmas.DefectTQFT.Gray.Realise.HoleMarks

/-!
# Presentations exist

For every family of generators drawn by lines and folds there are decorated spheres between all
parallel sequences and balls of identities, compositions and crossings drawn by their pictures;
for the diagrams with folds there are the balls of the bends and of the triangulators as well.

## Main results

* `DefectTQFT.nonempty_presentation`.
* `DefectTQFT.nonempty_dualPresentation`.
-/

noncomputable section

open Set

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G}

/-- Presentations exist for generators drawn by lines and folds. -/
theorem nonempty_presentation (hglyph : glyph.IsLineOrFold) : Nonempty (Presentation glyph) := by
  have h0 : (0 : Fin 3 → ℝ) ∈ cubeBoundary := ⟨fun i => by simp, 0, .inl rfl⟩
  have hlt : glyph.IsLineOrTurn := hglyph.isLineOrTurn
  have spheres : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X X' : StepSequence G f g),
      Nonempty (Σ N : DefectObj D,
        N.complex.PictureIso cubeBoundary (sphereMark glyph X X') fun q => [cubeOutward q]) := by
    intro a b f g X X'
    obtain ⟨N, φ, -⟩ := exists_sphere hglyph X X' h0
    exact ⟨⟨N, φ⟩⟩
  let S {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X X' : StepSequence G f g) :=
    Classical.choice (spheres X X')
  have id_ : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : StepSequence G f g),
      ∃ W : DefectBordism (DefectObj.empty D) (S X X).1,
        W.IsBall (productMark glyph X) ![1, 1, 1] (S X X).2 := by
    intro a b f g X
    obtain ⟨δ, hF⟩ := exists_isBallFrame_idBall hlt X
    have hreg := (X.isRegularPicture glyph hlt).mono (S := boxWithHoles ![1, 1, 1] [])
      (subset_univ _)
    obtain ⟨W, hW⟩ := exists_pictured_ball hglyph (S X X).2 hF.toIsCollarFrame hreg.isBent
      (isSemilinear_productMark glyph X)
      (fun p _ => hasLocalModel_of_product hglyph X (R := Homeomorph.refl _)
        ⟨IsPiecewiseAffine.id, IsPiecewiseAffine.id, fun _ _ _ _ => Iff.rfl⟩
        (.of_forall fun _ => rfl)) fun _ => 0
    exact ⟨W, isBall_of_isPictured hF _ hreg.isTame hW⟩
  choose idB hid using @id_
  have vcomp_ : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X Y W' : StepSequence G f g),
      ∃ W : DefectBordism ((S X Y).1.tensor (S Y W').1) (S X W').1,
        W.IsBallWithHoles (vcompMark glyph X Y W') ![1, 1, 2] (S X W').2 (S X Y).2 0 (S Y W').2
          (Pi.single 2 1) := by
    intro a b f g X Y W'
    obtain ⟨F, δ, hF⟩ := exists_isBallFrame_vcomp hlt X Y W'
    have hreg := isRegularPicture_vcompMark glyph hlt X Y W' ![1, 1, 2]
    obtain ⟨W, hW⟩ := exists_pictured_ballWithHoles hglyph (S X W').2 (S X Y).2 (S Y W').2
      hF.toIsCollarFrame (o := 0) (o' := Pi.single 2 1) (fun i => by fin_cases i <;> norm_num)
      (fun i => by fin_cases i <;> simp <;> norm_num) ⟨2, .inl (by simp)⟩
      (fun p hp _ => (vcompMark_holePlace glyph X Y W' hp).1)
      (fun p hp _ => (vcompMark_holePlace glyph X Y W' hp).2) hreg.isBent
      (isSemilinear_vcompMark glyph X Y W') fun p hp =>
        hasLocalModel_vcompMark glyph hglyph X Y W' hp
    exact ⟨W, isBallWithHoles_of_isPictured hF _ _ _ _ _ hreg.isTame hW⟩
  choose vcB hvc using @vcomp_
  have hcomp_ : ∀ {a b : A.data.D3} {f g h : SurfaceWord A.data a b} (X X' : StepSequence G f g)
      (Y Y' : StepSequence G g h),
      ∃ W : DefectBordism ((S X X').1.tensor (S Y Y').1) (S (X.comp Y) (X'.comp Y')).1,
        W.IsBallWithHoles (hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y'))
          ![1, 2, 1] (S (X.comp Y) (X'.comp Y')).2 (S X X').2 (Pi.single 1 1) (S Y Y').2 0 := by
    intro a b f g h X X' Y Y'
    obtain ⟨F, δ, hF⟩ := exists_isBallFrame_hcomp hlt X X' Y Y'
    have hreg := isRegularPicture_hcompMark glyph hlt X X' Y Y' ![1, 2, 1]
    obtain ⟨W, hW⟩ := exists_pictured_ballWithHoles hglyph (S (X.comp Y) (X'.comp Y')).2
      (S X X').2 (S Y Y').2 hF.toIsCollarFrame (o := Pi.single 1 1) (o' := 0)
      (fun i => by fin_cases i <;> simp <;> norm_num) (fun i => by fin_cases i <;> norm_num)
      ⟨1, .inr (by simp)⟩
      (fun p hp _ => (hcompMark_holePlace glyph X X' Y Y' hp).1)
      (fun p hp _ => (hcompMark_holePlace glyph X X' Y Y' hp).2) hreg.isBent
      (isSemilinear_hcompMark glyph X X' Y Y') fun p hp =>
        hasLocalModel_hcompMark glyph hglyph X X' Y Y' hp
    exact ⟨W, isBallWithHoles_of_isPictured hF _ _ _ _ _ hreg.isTame hW⟩
  choose hcB hhc using @hcomp_
  have box_ : ∀ {a b c : A.data.D3} {f f' : SurfaceWord A.data a b}
      {g g' : SurfaceWord A.data b c} (X X' : StepSequence G f f') (Y Y' : StepSequence G g g'),
      ∃ W : DefectBordism ((S X X').1.tensor (S Y Y').1) (S (X.box Y) (X'.box Y')).1,
        W.IsBallWithHoles (boxMark glyph X X' Y Y') ![2, 2, 1] (S (X.box Y) (X'.box Y')).2
          (S X X').2 (Pi.single 0 1 + Pi.single 1 1) (S Y Y').2 0 := by
    intro a b c f f' g g' X X' Y Y'
    obtain ⟨F, δ, hF⟩ := exists_isBallFrame_box hlt X X' Y Y'
    have hreg := isRegularPicture_boxMark glyph hlt X X' Y Y' ![2, 2, 1]
    obtain ⟨W, hW⟩ := exists_pictured_ballWithHoles hglyph (S (X.box Y) (X'.box Y')).2
      (S X X').2 (S Y Y').2 hF.toIsCollarFrame (o := Pi.single 0 1 + Pi.single 1 1) (o' := 0)
      (fun i => by fin_cases i <;> simp <;> norm_num) (fun i => by fin_cases i <;> norm_num)
      ⟨1, .inr (by simp)⟩
      (fun p hp _ => (boxMark_holePlace glyph X X' Y Y' hp).1)
      (fun p hp _ => (boxMark_holePlace glyph X X' Y Y' hp).2) hreg.isBent
      (isSemilinear_boxMark glyph X X' Y Y') fun p hp =>
        hasLocalModel_boxMark glyph hglyph X X' Y Y' hp
    exact ⟨W, isBallWithHoles_of_isPictured hF _ _ _ _ _ hreg.isTame hW⟩
  choose bxB hbx using @box_
  have crossing_ : ∀ {a b c : A.data.D3} {f f' : SurfaceWord A.data a b}
      {g g' : SurfaceWord A.data b c} (X : StepSequence G f f') (Y : StepSequence G g g'),
      ∃ W : DefectBordism (DefectObj.empty D)
          (S ((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y))
            ((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g'))))).1,
        W.IsBall (crossingMark glyph X Y) ![2, 2, 1] (S _ _).2 := by
    intro a b c f f' g g' X Y
    obtain ⟨F, δ, ν, hF⟩ := exists_isBallFrame_crossing hlt X Y
    have hreg := isRegularPicture_crossingMark glyph hlt X Y (boxWithHoles ![2, 2, 1] [])
    obtain ⟨W, hW⟩ := exists_pictured_ball hglyph (S _ _).2 hF.toIsCollarFrame hreg.isBent
      (isSemilinear_crossingMark glyph X Y)
      (fun p _ => hasLocalModel_crossingMark glyph hglyph X Y p) fun _ => 0
    exact ⟨W, isBall_of_isPictured hF _ hreg.isTame hW⟩
  choose crB hcr using @crossing_
  exact ⟨{ sphere := fun X X' => (S X X').1
           sphereChart := fun X X' => (S X X').2
           idBall := idB, idBall_isBall := hid
           vcomp := vcB, vcomp_isBall := hvc
           hcomp := hcB, hcomp_isBall := hhc
           box := bxB, box_isBall := hbx
           crossing := crB, crossing_isBall := hcr }⟩

/-- Presentations of the diagrams with folds and of their duals exist. -/
theorem nonempty_dualPresentation (A : AdjacencyReading D) : Nonempty (DualPresentation A) := by
  have hglyph : (FoldedLabel.glyph (A := A)).IsLineOrFold := FoldedLabel.isLineOrFold_glyph
  have hlt : (FoldedLabel.glyph (A := A)).IsLineOrTurn := FoldedLabel.isLineOrTurn_glyph
  obtain ⟨P⟩ := nonempty_presentation hglyph
  have hone : boxWithHoles ![1, 1, 1] [] = {q : Fin 3 → ℝ | ∀ i, q i ∈ Icc (0 : ℝ) 1} := by
    ext q
    simp [boxWithHoles, Fin.forall_fin_succ]
  have ev_ : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
      ∃ W : DefectBordism (DefectObj.empty D)
          (P.sphere (X.comp (FoldedSequence.dagger X)) .nil),
        W.IsBall (evMark X) ![1, 1, 1]
          (P.sphereChart (X.comp (FoldedSequence.dagger X)) .nil) := by
    intro a b f g X
    obtain ⟨δ, hF⟩ := exists_isBallFrame_evBall X
    have hbent : IsBentPicture (evMark X) (boxWithHoles ![1, 1, 1] []) :=
      hone ▸ isBentPicture_evMark X
    obtain ⟨W, hW⟩ := exists_pictured_ball hglyph (P.sphereChart _ _) hF.toIsCollarFrame hbent
      (isSemilinear_evMark X) (fun p _ => hasLocalModel_evMark X p) fun _ => 0
    exact ⟨W, isBall_of_isPictured hF _ hbent.isTame hW⟩
  choose evB hev using @ev_
  have coev_ : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
      ∃ W : DefectBordism (DefectObj.empty D)
          (P.sphere .nil (StepSequence.comp (FoldedSequence.dagger X) X)),
        W.IsBall (coevMark X) ![1, 1, 1]
          (P.sphereChart .nil (StepSequence.comp (FoldedSequence.dagger X) X)) := by
    intro a b f g X
    obtain ⟨δ, hF⟩ := exists_isBallFrame_coevBall X
    have hbent : IsBentPicture (coevMark X) (boxWithHoles ![1, 1, 1] []) :=
      hone ▸ isBentPicture_coevMark X
    obtain ⟨W, hW⟩ := exists_pictured_ball hglyph (P.sphereChart _ _) hF.toIsCollarFrame hbent
      (isSemilinear_coevMark X) (fun p _ => hasLocalModel_coevMark X p) fun _ => 0
    exact ⟨W, isBall_of_isPictured hF _ hbent.isTame hW⟩
  choose coevB hcoev using @coev_
  have tri_ : ∀ {a b : A.data.D3} (f : SurfaceWord A.data a b),
      ∃ W : DefectBordism (DefectObj.empty D)
          (P.sphere (FoldedSequence.zorro f) (FoldedSequence.straight f)),
        W.IsStraighteningBall f
          (P.sphereChart (FoldedSequence.zorro f) (FoldedSequence.straight f)) := by
    intro a b f
    obtain ⟨F, δ, ν, hF, hfix⟩ := exists_isCollarFrame_straightening f
    have hreg := ((FoldedSequence.straight f).isRegularPicture FoldedLabel.glyph hlt).mono
      (S := boxWithHoles ![1, 1, 1] []) (subset_univ _)
    obtain ⟨W, hW⟩ := exists_pictured_ball hglyph (P.sphereChart _ _) hF hreg.isBent
      (isSemilinear_productMark _ _)
      (fun p _ => hasLocalModel_of_product hglyph (FoldedSequence.straight f)
        (R := Homeomorph.refl _)
        ⟨IsPiecewiseAffine.id, IsPiecewiseAffine.id, fun _ _ _ _ => Iff.rfl⟩
        (.of_forall fun _ => rfl))
      fun _ => 0
    exact ⟨W, isStraighteningBall_of_isPictured hF hfix _ hreg.isTame hW⟩
  choose triB htri using @tri_
  exact ⟨{ toPresentation := P
           evBall := evB, evBall_isBall := hev
           coevBall := coevB, coevBall_isBall := hcoev
           triangulatorBall := triB, triangulatorBall_isBall := htri }⟩

end DefectTQFT

end
