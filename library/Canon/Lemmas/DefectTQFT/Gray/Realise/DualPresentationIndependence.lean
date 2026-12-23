/-
The balls of the duals in two presentations.
-/
import Canon.DefectTQFT.Gray.DualEvaluation
import Canon.Lemmas.DefectTQFT.Gray.Cells.Transfer
import Canon.Lemmas.DefectTQFT.Gray.Bend.CoevId
import Canon.Lemmas.DefectTQFT.Gray.Realise.IndependenceValues

/-!
# Independence of the presentation with duals

The transfers between the spheres of two presentations with duals carry the arches, the valleys
and the straightening balls of the one to those of the other, so a functor gives both the same
operations with duals up to linear isomorphisms of the spaces of 3-morphisms.

## Main results

* `DefectTQFT.DualPresentation.evBall_comp_transfer`, `coevBall_comp_transfer`,
  `triangulatorBall_comp_transfer`.
* `DefectTQFT.DualPresentation.exists_dualHom₃Equiv`.
-/

open Set CategoryTheory MonoidalCategory

noncomputable section

namespace DefectTQFT

universe v u

open TensorValue

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  {f g : SurfaceWord A.data a b}

/-- A transfer carries a ball to any ball with the same picture, when the picture does not see
the margins. -/
theorem IsSphereTransfer.toHom_comp_eq_of_isBall {X Y : FoldedSequence f g} {M N : DefectObj D}
    {V : DefectBordism (DefectObj.empty D) M} {W : DefectBordism (DefectObj.empty D) N}
    {ψ : M.complex.PictureIso cubeBoundary (sphereMark FoldedLabel.glyph X Y) fun q => [cubeOutward q]}
    {χ : N.complex.PictureIso cubeBoundary (sphereMark FoldedLabel.glyph X Y) fun q => [cubeOutward q]}
    {t : M ⟶ N}
    (ht : IsSphereTransfer (sphereMark FoldedLabel.glyph X Y) (fun x => (ψ.toHomeomorph x).1)
      (fun x => (χ.toHomeomorph x).1) t)
    {μ : (Fin 3 → ℝ) → Mark D.Label} (hV : V.IsBall μ ![1, 1, 1] ψ)
    (hW : W.IsBall μ ![1, 1, 1] χ) (hbent : IsBentPicture μ {q | ∀ i, q i ∈ Icc (0 : ℝ) 1})
    (hbd : EqOn μ (sphereMark FoldedLabel.glyph X Y) cubeBoundary) {η : ℝ} (h0 : 0 < η)
    (hη : η ≤ 1 / 4) (hμ : ∀ r, μ (fun i => marginClamp η (r i)) = μ r) :
    V.toHom ≫ t = W.toHom := by
  obtain ⟨F, hF, hFη⟩ := exists_marginFrame h0 hη
  have hf := ht.isFrameNormal
    (hV.isFrameNormal FoldedLabel.isLineOrTurn_glyph hbent hbd h0 hη hμ hF hFη fun _ => 0)
  have hg := hW.isFrameNormal FoldedLabel.isLineOrTurn_glyph hbent hbd h0 hη hμ hF hFη fun _ => 0
  refine IsFramedNormal.unique ⟨F, hf⟩ ⟨F, hg⟩ (fun r => ?_)
    (fun r hr => absurd (mem_univ r) hr) fun x => isEmpty_empty.elim x
  rw [← hμ, ← hμ r]
  refine congrArg μ (funext fun i => ?_)
  simp only [boxClamp, marginClamp, Pi.zero_apply, Pi.one_apply]
  grind

namespace DualPresentation

variable (P P' : DualPresentation A)

/-- Transfers carry the ball of an evaluation to that of the other presentation. -/
theorem evBall_comp_transfer (X : FoldedSequence f g)
    {t : P.sphere (X.comp (FoldedSequence.dagger X)) .nil ⟶
      P'.sphere (X.comp (FoldedSequence.dagger X)) .nil}
    (ht : P.toPresentation.IsTransfer P'.toPresentation _ _ t) :
    (P.evBall X).toHom ≫ t = (P'.evBall X).toHom := by
  obtain ⟨ξ, hξ, -, hX⟩ := X.exists_margin FoldedLabel.glyph
  exact IsSphereTransfer.toHom_comp_eq_of_isBall ht (P.evBall_isBall X) (P'.evBall_isBall X)
    (isBentPicture_evMark X) (eqOn_evMark X) (η := min (1 / 8) (ξ / 2))
    (lt_min (by norm_num) (half_pos hξ)) ((min_le_left _ _).trans (by norm_num))
    (evMark_marginClamp X (hX _ (by linarith [min_le_right (1 / 8 : ℝ) (ξ / 2)]))
      (le_min (by norm_num) (half_pos hξ).le) (min_le_left _ _))

/-- Transfers carry the ball of a coevaluation to that of the other presentation. -/
theorem coevBall_comp_transfer (X : FoldedSequence f g)
    {t : P.sphere .nil (StepSequence.comp (FoldedSequence.dagger X) X) ⟶
      P'.sphere .nil (StepSequence.comp (FoldedSequence.dagger X) X)}
    (ht : P.toPresentation.IsTransfer P'.toPresentation _ _ t) :
    (P.coevBall X).toHom ≫ t = (P'.coevBall X).toHom := by
  obtain ⟨ξ, hξ, -, hX⟩ := X.exists_margin FoldedLabel.glyph
  exact IsSphereTransfer.toHom_comp_eq_of_isBall ht (P.coevBall_isBall X) (P'.coevBall_isBall X)
    (isBentPicture_coevMark X) (eqOn_coevMark X) (η := min (1 / 8) (ξ / 2))
    (lt_min (by norm_num) (half_pos hξ)) ((min_le_left _ _).trans (by norm_num))
    (coevMark_marginClamp X (hX _ (by linarith [min_le_right (1 / 8 : ℝ) (ξ / 2)]))
      (le_min (by norm_num) (half_pos hξ).le) (min_le_left _ _))

/-- Transfers carry a triangulator to that of the other presentation: both are cells over parallel
surfaces with the same ends. -/
theorem triangulatorBall_comp_transfer (f : SurfaceWord A.data a b)
    {t : P.sphere (FoldedSequence.zorro f) (FoldedSequence.straight f) ⟶
      P'.sphere (FoldedSequence.zorro f) (FoldedSequence.straight f)}
    (ht : P.toPresentation.IsTransfer P'.toPresentation _ _ t) :
    (P.triangulatorBall f).toHom ≫ t = (P'.triangulatorBall f).toHom := by
  obtain ⟨θ, hθ, hθ', hd⟩ := exists_isDiagramMap_zorro_straight f
  have hZ := ((FoldedSequence.zorro f).isRegularPicture FoldedLabel.glyph
    FoldedLabel.isLineOrTurn_glyph).isTame
  obtain ⟨φ, φ', hs⟩ := (P.isProductCell_triangulatorBall f hθ hθ' hd).comp_transfer ht
  exact IsCell.eq_of_straight f hd hZ (isTame_productMark_straight f)
    (hs.isCell hZ (isTame_productMark_straight f)) (P'.isCell_triangulatorBall f hθ hθ' hd hZ)

/-- A monoidal functor gives two presentations with duals linearly isomorphic spaces of
3-morphisms with all their operations, evaluations, coevaluations and triangulators. -/
theorem exists_dualHom₃Equiv {k : Type v} [Field k] (Z : DefectObj D ⥤ ModuleCat.{v} k)
    [Z.Monoidal] :
    ∃ e : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X Y : FoldedSequence f g),
        Z.obj (P.sphere X Y) ≃ₗ[k] Z.obj (P'.sphere X Y),
      (∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
        e X X ((P.dualOperations Z).id₃ X) = (P'.dualOperations Z).id₃ X) ∧
      (∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X Y W : FoldedSequence f g)
        (φ : Z.obj (P.sphere X Y)) (ψ : Z.obj (P.sphere Y W)),
        e X W ((P.dualOperations Z).comp₃ φ ψ) =
          (P'.dualOperations Z).comp₃ (e X Y φ) (e Y W ψ)) ∧
      (∀ {a b : A.data.D3} {f g h : SurfaceWord A.data a b} (X X' : FoldedSequence f g)
        (Y Y' : FoldedSequence g h) (φ : Z.obj (P.sphere X X')) (ψ : Z.obj (P.sphere Y Y')),
        e (X.comp Y) (X'.comp Y') ((P.dualOperations Z).hcomp₃ φ ψ) =
          (P'.dualOperations Z).hcomp₃ (e X X' φ) (e Y Y' ψ)) ∧
      (∀ {a b c : A.data.D3} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
        (X X' : FoldedSequence f f') (Y Y' : FoldedSequence g g')
        (φ : Z.obj (P.sphere X X')) (ψ : Z.obj (P.sphere Y Y')),
        e (X.box Y) (X'.box Y') ((P.dualOperations Z).box₃ φ ψ) =
          (P'.dualOperations Z).box₃ (e X X' φ) (e Y Y' ψ)) ∧
      (∀ {a b c : A.data.D3} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
        (X : FoldedSequence f f') (Y : FoldedSequence g g'),
        e _ _ ((P.dualOperations Z).tensorator X Y) = (P'.dualOperations Z).tensorator X Y) ∧
      (∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
        e _ _ ((P.dualOperations Z).ev X) = (P'.dualOperations Z).ev X ∧
          e _ _ ((P.dualOperations Z).coev X) = (P'.dualOperations Z).coev X) ∧
      ∀ {a b : A.data.D3} (f : SurfaceWord A.data a b),
        e _ _ ((P.dualOperations Z).triangulator f) = (P'.dualOperations Z).triangulator f := by
  have hlt : (FoldedLabel.glyph (A := A)).IsLineOrTurn := FoldedLabel.isLineOrTurn_glyph
  obtain ⟨e, he⟩ := P.toPresentation.exists_transferIso P'.toPresentation
    FoldedLabel.isLineOrFold_glyph
  refine ⟨fun X Y => (Z.mapIso (e X Y)).toLinearEquiv,
    fun X => (vec_comp Z _ _).symm.trans
      (congrArg (vec Z) (P.toPresentation.idBall_comp_transfer _ hlt X (he X X))),
    fun X Y W φ ψ => map_bilin_eq Z
      (P.toPresentation.vcomp_comp_transfer _ hlt X Y W (he ..) (he ..) (he ..)) φ ψ,
    fun X X' Y Y' φ ψ => map_bilin_eq Z
      (P.toPresentation.hcomp_comp_transfer _ hlt X X' Y Y' (he ..) (he ..) (he ..)) φ ψ,
    fun X X' Y Y' φ ψ => map_bilin_eq Z
      (P.toPresentation.box_comp_transfer _ hlt X X' Y Y' (he ..) (he ..) (he ..)) φ ψ,
    fun X Y => (vec_comp Z _ _).symm.trans
      (congrArg (vec Z) (P.toPresentation.crossing_comp_transfer _ hlt X Y (he ..))),
    fun X => ⟨(vec_comp Z _ _).symm.trans
        (congrArg (vec Z) (P.evBall_comp_transfer P' X (he ..))),
      (vec_comp Z _ _).symm.trans
        (congrArg (vec Z) (P.coevBall_comp_transfer P' X (he ..)))⟩,
    fun f => (vec_comp Z _ _).symm.trans
      (congrArg (vec Z) (P.triangulatorBall_comp_transfer P' f (he ..)))⟩

end DualPresentation

end DefectTQFT

end
