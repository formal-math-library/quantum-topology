/-
The operations of a theory on manifolds with smooth strata obey the laws of a Gray category.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Gray.Operations
import Canon.Lemmas.DefectTQFT.Gray.LimitOperations
import Canon.Lemmas.Supplements.DefectGray.LimitDuals

/-!
# The Gray category of a theory on manifolds with smooth strata

The 3-morphisms of a theory on decorated manifolds with smooth strata are those of its restriction
to complexes, and so are the operations.  So the Gray category that the restriction gives to a
presentation is the one of the theory.

## Main results

* `DefectTQFT.isLinearGrayCategory_smoothOperations`: the operations form a linear Gray category.
* `DefectTQFT.isLinearGrayCategoryWithDuals_smoothDualOperations`: with folds they form one with
  duals.
-/

noncomputable section

open CategoryTheory FurtherTheory.SphereValues Supplements.DefectGray

namespace DefectTQFT

universe v u

variable {D : DefectData.{u} 3} {F : (adjacencyLevel.{u} 3).Maps D.Label}
  (H : TriangulationsMatch D F) {k : Type v} [Field k] (Z : DecoratedClosed F ⥤ ModuleCat.{v} k)
  [Z.Braided]

section Lines

variable {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} (hglyph : glyph.IsLineOrFold)

section Sphere

variable (P : Presentation glyph) {a b c : A.data.D3} {f g p f' : SurfaceWord A.data a b}
  {q q' : SurfaceWord A.data b c}

/-- The 3-morphisms from `X` to `X'` are the vectors on the sphere of a presentation. -/
def smoothSphereEquiv (X X' : StepSequence G f g) : smoothThreeMorphisms glyph Z X X' ≃ₗ[k]
    (H.matching.functor ⋙ Z).obj (P.sphere X X') :=
  (smoothLimitEquiv H Z X X').trans (limitEquiv hglyph P (H.matching.functor ⋙ Z) X X')

/-- The identity of the presentation is that of the theory. -/
theorem smoothSphereEquiv_id₃ (X : StepSequence G f g) :
    smoothSphereEquiv H Z hglyph P X X ((smoothOperations H Z hglyph).id₃ X) =
      (P.cellOperations (H.matching.functor ⋙ Z)).id₃ X :=
  (congrArg (limitEquiv hglyph P _ X X) (smoothLimitEquiv_choose H Z
    (existsUnique_identity hglyph _ X))).trans (limitEquiv_id₃ hglyph P _ X)

/-- The vertical composite of the presentation is that of the theory. -/
theorem smoothSphereEquiv_comp₃ {X Y W : StepSequence G f g} (φ : smoothThreeMorphisms glyph Z X Y)
    (ψ : smoothThreeMorphisms glyph Z Y W) :
    smoothSphereEquiv H Z hglyph P X W ((smoothOperations H Z hglyph).comp₃ φ ψ) =
      (P.cellOperations (H.matching.functor ⋙ Z)).comp₃ (smoothSphereEquiv H Z hglyph P X Y φ)
        (smoothSphereEquiv H Z hglyph P Y W ψ) :=
  (congrArg (limitEquiv hglyph P _ X W) (smoothLimitEquiv_choose_apply H Z
    (existsUnique_vcomp hglyph _ X Y W) φ ψ)).trans (limitEquiv_comp₃ hglyph P _ _ _)

/-- The horizontal composite of the presentation is that of the theory. -/
theorem smoothSphereEquiv_hcomp₃ {X X' : StepSequence G f g} {Y Y' : StepSequence G g p}
    (φ : smoothThreeMorphisms glyph Z X X') (ψ : smoothThreeMorphisms glyph Z Y Y') :
    smoothSphereEquiv H Z hglyph P (X.comp Y) (X'.comp Y')
        ((smoothOperations H Z hglyph).hcomp₃ φ ψ) =
      (P.cellOperations (H.matching.functor ⋙ Z)).hcomp₃ (smoothSphereEquiv H Z hglyph P X X' φ)
        (smoothSphereEquiv H Z hglyph P Y Y' ψ) :=
  (congrArg (limitEquiv hglyph P _ _ _) (smoothLimitEquiv_choose_apply H Z
    (existsUnique_hcomp hglyph _ X X' Y Y') φ ψ)).trans (limitEquiv_hcomp₃ hglyph P _ _ _)

/-- The Gray product of the presentation is that of the theory. -/
theorem smoothSphereEquiv_box₃ {X X' : StepSequence G f f'} {Y Y' : StepSequence G q q'}
    (φ : smoothThreeMorphisms glyph Z X X') (ψ : smoothThreeMorphisms glyph Z Y Y') :
    smoothSphereEquiv H Z hglyph P (X.box Y) (X'.box Y')
        ((smoothOperations H Z hglyph).box₃ φ ψ) =
      (P.cellOperations (H.matching.functor ⋙ Z)).box₃ (smoothSphereEquiv H Z hglyph P X X' φ)
        (smoothSphereEquiv H Z hglyph P Y Y' ψ) :=
  (congrArg (limitEquiv hglyph P _ _ _) (smoothLimitEquiv_choose_apply H Z
    (existsUnique_box hglyph _ X X' Y Y') φ ψ)).trans (limitEquiv_box₃ hglyph P _ _ _)

/-- The tensorator of the presentation is that of the theory. -/
theorem smoothSphereEquiv_tensorator (X : StepSequence G f f') (Y : StepSequence G q q') :
    smoothSphereEquiv H Z hglyph P _ _ ((smoothOperations H Z hglyph).tensorator X Y) =
      (P.cellOperations (H.matching.functor ⋙ Z)).tensorator X Y :=
  (congrArg (limitEquiv hglyph P _ _ _) (smoothLimitEquiv_choose H Z
    (existsUnique_crossing hglyph _ X Y))).trans (limitEquiv_tensorator hglyph P _ X Y)

end Sphere

/-- The 3-morphisms of a theory are a copy of the lifted vectors that its restriction gives to the
spheres of a presentation. -/
def smoothCopy (P : Presentation glyph) : (P.cellOperations (k := ULift.{max 1 u} k)
    ((H.matching.functor ⋙ Z) ⋙ liftModules.{max 1 u} k)).Copy
      (ULift.ringEquiv.symm : k ≃+* ULift.{max 1 u} k).toRingHom where
  Hom₃ := (smoothOperations H Z hglyph).Hom₃
  addCommGroup := (smoothOperations H Z hglyph).addCommGroup
  module := (smoothOperations H Z hglyph).module
  id₃ := (smoothOperations H Z hglyph).id₃
  comp₃ := (smoothOperations H Z hglyph).comp₃
  hcomp₃ := (smoothOperations H Z hglyph).hcomp₃
  box₃ := (smoothOperations H Z hglyph).box₃
  tensorator := (smoothOperations H Z hglyph).tensorator
  equiv := (smoothSphereEquiv H Z hglyph P _ _).toAddEquiv.trans AddEquiv.ulift.symm
  map_smul c φ := congrArg ULift.up ((smoothSphereEquiv H Z hglyph P _ _).map_smul c φ)
  map_id₃ X := congrArg ULift.up (smoothSphereEquiv_id₃ H Z hglyph P X)
  map_comp₃ φ ψ := congrArg ULift.up (smoothSphereEquiv_comp₃ H Z hglyph P φ ψ)
  map_hcomp₃ φ ψ := congrArg ULift.up (smoothSphereEquiv_hcomp₃ H Z hglyph P φ ψ)
  map_box₃ φ ψ := congrArg ULift.up (smoothSphereEquiv_box₃ H Z hglyph P φ ψ)
  map_tensorator X Y := congrArg ULift.up (smoothSphereEquiv_tensorator H Z hglyph P X Y)

/-- A theory on decorated manifolds with smooth strata gives a linear Gray category. -/
theorem isLinearGrayCategory_smoothOperations :
    (smoothOperations H Z hglyph).IsLinearGrayCategory := by
  obtain ⟨P⟩ := nonempty_presentation hglyph
  exact (smoothCopy H Z hglyph P).isLinearGrayCategory
    (Presentation.isLinearGrayCategory_operations (P.isCoherent hglyph)
      (k := ULift.{max 1 u} k) ((H.matching.functor ⋙ Z) ⋙ liftModules.{max 1 u} k))

end Lines

section Duals

variable (P : DualPresentation D.reading) {a b : D.reading.data.D3}
  {f g : SurfaceWord D.reading.data a b}

/-- The evaluation of the presentation is that of the theory. -/
theorem smoothSphereEquiv_ev (X : FoldedSequence f g) :
    smoothSphereEquiv H Z FoldedLabel.isLineOrFold_glyph P.toPresentation _ _
      ((smoothDualOperations H Z).ev X) = (P.dualOperations (H.matching.functor ⋙ Z)).ev X :=
  (congrArg (limitEquiv _ _ _ _ _) (smoothLimitEquiv_choose H Z (existsUnique_ev _ X))).trans
    ((existsUnique_ev (H.matching.functor ⋙ Z) X).choose_spec.1
      (sphere P.toPresentation FoldedLabel.isLineOrFold_glyph _ _) _ (P.evBall_isBall X))

/-- The coevaluation of the presentation is that of the theory. -/
theorem smoothSphereEquiv_coev (X : FoldedSequence f g) :
    smoothSphereEquiv H Z FoldedLabel.isLineOrFold_glyph P.toPresentation _ _
      ((smoothDualOperations H Z).coev X) = (P.dualOperations (H.matching.functor ⋙ Z)).coev X :=
  (congrArg (limitEquiv _ _ _ _ _) (smoothLimitEquiv_choose H Z (existsUnique_coev _ X))).trans
    ((existsUnique_coev (H.matching.functor ⋙ Z) X).choose_spec.1
      (sphere P.toPresentation FoldedLabel.isLineOrFold_glyph _ _) _ (P.coevBall_isBall X))

/-- The triangulator of the presentation is that of the theory. -/
theorem smoothSphereEquiv_triangulator (f : SurfaceWord D.reading.data a b) :
    smoothSphereEquiv H Z FoldedLabel.isLineOrFold_glyph P.toPresentation _ _
      ((smoothDualOperations H Z).triangulator f) =
        (P.dualOperations (H.matching.functor ⋙ Z)).triangulator f :=
  (congrArg (limitEquiv _ _ _ _ _)
    (smoothLimitEquiv_choose H Z (existsUnique_triangulator _ f))).trans
      ((existsUnique_triangulator (H.matching.functor ⋙ Z) f).choose_spec.1
        (sphere P.toPresentation FoldedLabel.isLineOrFold_glyph _ _) _
          (P.triangulatorBall_isBall f))

end Duals

/-- A theory on decorated manifolds with smooth strata gives a linear Gray category with duals. -/
theorem isLinearGrayCategoryWithDuals_smoothDualOperations :
    (smoothDualOperations H Z).IsLinearGrayCategoryWithDuals := by
  obtain ⟨P⟩ := nonempty_dualPresentation D.reading
  exact (smoothCopy H Z FoldedLabel.isLineOrFold_glyph
    P.toPresentation).isLinearGrayCategoryWithDuals
    (O := P.dualOperations (k := ULift.{max 1 u} k)
      ((H.matching.functor ⋙ Z) ⋙ liftModules.{max 1 u} k))
    (fun X => congrArg ULift.up (smoothSphereEquiv_ev H Z P X))
    (fun X => congrArg ULift.up (smoothSphereEquiv_coev H Z P X))
    (fun f => congrArg ULift.up (smoothSphereEquiv_triangulator H Z P f))
    (P.isLinearGrayCategoryWithDuals_of
      (P.toPresentation.isCoherent FoldedLabel.isLineOrFold_glyph) (fun X Y => P.coevBall_comp X Y)
      (fun hB _ _ _ _ X Y => P.isTurnedShell_mate hB X Y)
      ((H.matching.functor ⋙ Z) ⋙ liftModules.{max 1 u} k))

end DefectTQFT

end
