import Canon.HigherFusion.Ribbon.Category
import Canon.HigherFusion.Ribbon.Proofs.IntervalTransport
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Moves of the coordinates as framed pictures

A move of the coordinates that pulls one family of intervals back to another is a tube between
their cells.  Its derivative is diagonal and positive, and the powers `1 - t` of the derivative
frame it for the rotation `1`.  These powers are multiplicative, so mutually inverse moves give
inverse framed pictures: cells over one simplex with the same numbers of intervals are isomorphic.

## Main definitions

* `HigherFusion.intervalsCell`: the cell of separated families of intervals.
* `HigherFusion.boxMovePicture`: the framed picture of a move.

## Main results

* `HigherFusion.exists_framedIso_intervalsCell`
-/

open scoped ContDiff Matrix

open CategoryTheory HigherBord TangleGeneral.Generation

noncomputable section

namespace HigherFusion

variable {l : ℕ} {k : Fin 3 → ℕ} {I I' : ∀ i, IntSimplex (k i) l}
  (hI : ∀ i, IsSeparatedFamily (I i)) (hI' : ∀ i, IsSeparatedFamily (I' i))
  (φ : BoxMove 3 l) (h : φ.intervals I' = I)

/-- The cell of separated families of intervals. -/
abbrev intervalsCell (I : ∀ i, IntSimplex (k i) l) (hI : ∀ i, IsSeparatedFamily (I i)) : Cell :=
  ⟨l, k, ⟨I, fun i j j' h s => hI i j j' h s⟩⟩

/-- A point moved along a move of the coordinates. -/
def movedSpacePoint (x : SpacePoint l) : SpacePoint l :=
  (fun i => φ.toFun i x.2 (x.1 i), x.2)

/-- Moving is continuous. -/
theorem continuous_movedSpacePoint : Continuous (movedSpacePoint φ) :=
  (continuous_pi fun i => (φ.continuous_toFun i).comp
    (continuous_snd.prodMk ((continuous_apply i).comp continuous_fst))).prodMk continuous_snd

include h in
/-- Moving carries the first boxes to the second. -/
theorem movedSpacePoint_mem_box (x : SpacePoint l) :
    x ∈ boxFamily I ↔ movedSpacePoint φ x ∈ boxFamily I' := by
  subst h
  exact φ.mem_boxFamily_intervals I' (((Fin.elim0 : Fin 0 → ℝ), x.1, x.2))

include h in
/-- Moving carries the first intervals to the second. -/
theorem movedSpacePoint_inSlab (i : Fin 3) (x : SpacePoint l) :
    (intervalsCell I hI).InSlab i x ↔ (intervalsCell I' hI').InSlab i (movedSpacePoint φ x) := by
  subst h
  refine exists_congr fun j => and_congr ?_ ?_
  · change φ.inv i x.2 ((I' i).a j x.2) ≤ x.1 i ↔ (I' i).a j x.2 ≤ φ.toFun i x.2 (x.1 i)
    rw [← not_lt, φ.lt_inv_iff, not_lt]
  · change x.1 i ≤ φ.inv i x.2 ((I' i).b j x.2) ↔ φ.toFun i x.2 (x.1 i) ≤ (I' i).b j x.2
    rw [← not_lt, φ.inv_lt_iff, not_lt]

include h in
/-- Moving carries the first strand region to the second. -/
theorem movedSpacePoint_mem (x : SpacePoint l) :
    x ∈ (intervalsCell I hI).tubeSpace ↔ movedSpacePoint φ x ∈ (intervalsCell I' hI').tubeSpace :=
  and_congr (movedSpacePoint_mem_box φ h x) (and_congr
    (not_congr (movedSpacePoint_inSlab hI hI' φ h 0 x))
    (not_congr (movedSpacePoint_inSlab hI hI' φ h 1 x)))

/-- The map of the tube of a move. -/
def boxMoveMap : SpacePoint l → Fin 3 → ℝ :=
  (intervalsCell I hI).tubeSpace.indicator fun x => (movedSpacePoint φ x).1

/-- On the strand region the map of a move is the move. -/
theorem boxMoveMap_of_mem {x : SpacePoint l} (hx : x ∈ (intervalsCell I hI).tubeSpace) :
    boxMoveMap hI φ x = fun i => φ.toFun i x.2 (x.1 i) :=
  Set.indicator_of_mem (f := fun x => (movedSpacePoint φ x).1) hx

/-- The derivative of the map of a move is diagonal. -/
theorem spaceJacobian_boxMoveMap {x : SpacePoint l} (hx : x ∈ (intervalsCell I hI).tubeSpace) :
    spaceJacobian (boxMoveMap hI φ) x =
      Matrix.diagonal fun i => deriv (φ.toFun i x.2) (x.1 i) := by
  have he : (fun y => boxMoveMap hI φ (y, x.2)) =ᶠ[nhds x.1]
      fun y i => φ.toFun i x.2 (y i) :=
    Filter.eventually_of_mem
      (((intervalsCell I hI).isOpen_tubeSpace.preimage
        (continuous_id.prodMk continuous_const)).mem_nhds hx)
      fun y hy => boxMoveMap_of_mem hI φ (x := (y, x.2)) hy
  have hd : HasFDerivAt (fun y : Fin 3 → ℝ => fun i => φ.toFun i x.2 (y i))
      (ContinuousLinearMap.pi fun i =>
        deriv (φ.toFun i x.2) (x.1 i) • (ContinuousLinearMap.proj i)) x.1 :=
    hasFDerivAt_pi.2 fun i =>
      ((φ.hasDerivAt i x.2 (x.1 i)).comp_hasFDerivAt x.1
        (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) i x.1) :)
  rw [spaceJacobian, he.fderiv_eq, hd.fderiv]
  ext i j
  simp [LinearMap.toMatrix'_apply, Matrix.diagonal_apply, Pi.single_apply]

include h in
/-- The map of a move is a tube. -/
theorem isTubeMap_boxMoveMap :
    IsTubeMap (intervalsCell I hI) (intervalsCell I' hI') OrderHom.id (intervalsCell I hI).tubeSpace
      (boxMoveMap hI φ) := by
  have hm : ∀ x ∈ (intervalsCell I hI).tubeSpace,
      ((boxMoveMap hI φ x, ExtSimplex.map (OrderHom.id : Fin (l + 1) →o Fin (l + 1)) x.2) :
        SpacePoint l) = movedSpacePoint φ x :=
    fun x hx => Prod.ext (boxMoveMap_of_mem hI φ hx) (ExtSimplex.map_id x.2)
  have hpos : ∀ (x : SpacePoint l) i, deriv (φ.toFun i x.2) (x.1 i) ≠ 0 :=
    fun x i => (φ.deriv_pos i _ _).ne'
  refine ⟨(intervalsCell I hI).isOpen_tubeSpace, subset_rfl,
    fun x hx => Set.indicator_of_notMem hx _, fun x hx => ?_, ?_, fun x hx w => ?_,
    fun x hx => ?_, fun x hx hd => ?_, fun x hx hs => ?_, fun L hL hLc => ?_,
    fun L hL hLc W hW hWc => ?_⟩
  · exact (hm x hx).symm ▸ (movedSpacePoint_mem hI hI' φ h x).1 hx
  · choose G hG hGφ using φ.smooth
    refine (contDiff_pi.2 fun i => (hG i).comp
      (((contDiff_retractToSimplex l).comp contDiff_snd).prodMk
        ((contDiff_apply ℝ ℝ i).comp contDiff_fst))).contDiffOn.congr fun v hv => ?_
    refine (boxMoveMap_of_mem hI φ (x := spaceRetract v) hv).trans (funext fun i => ?_)
    exact (hGφ i (retractToSimplex v.2) (v.1 i)).symm
  · refine ⟨fun i => w i / deriv (φ.toFun i x.2) (x.1 i), ?_⟩
    rw [spaceJacobian_boxMoveMap hI φ hx]
    simp [Matrix.mulVec_diagonal, mul_div_cancel₀ _ (hpos x _)]
  · rw [spaceJacobian_boxMoveMap hI φ hx, Matrix.det_diagonal]
    exact Finset.prod_nonneg fun i _ => (φ.deriv_pos i _ _).le
  · rw [spaceJacobian_boxMoveMap hI φ hx, Matrix.det_diagonal] at hd
    exact absurd hd (Finset.prod_pos fun i _ => φ.deriv_pos i _ _).ne'
  · rw [spaceJacobian_boxMoveMap hI φ hx]
    refine ⟨(hm x hx).symm ▸ (movedSpacePoint_inSlab hI hI' φ h 2 x).1 hs,
      fun v hv => by simp [Matrix.mulVec_diagonal, hv], fun w =>
        ⟨![w 0 / deriv (φ.toFun 0 x.2) (x.1 0), w 1 / deriv (φ.toFun 1 x.2) (x.1 1), 0],
          rfl, ?_, ?_⟩⟩ <;>
      simp [Matrix.mulVec_diagonal, mul_div_cancel₀ _ (hpos x _)]
  · refine ⟨movedSpacePoint φ '' L, ?_, hLc.image (continuous_movedSpacePoint φ),
      fun x hx hxL => (hm x hx).symm ▸ ⟨x, hxL, rfl⟩⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (movedSpacePoint_mem_box φ h x).1 (hL hx)
  · convert hLc.inter_right (hWc.isClosed.preimage (continuous_movedSpacePoint φ)) using 1
    ext x
    constructor
    · rintro ⟨hx, hxL, hxW⟩
      rw [hm x hx] at hxW
      exact ⟨hxL, hxW⟩
    · rintro ⟨hxL, hxW⟩
      have hx := (movedSpacePoint_mem hI hI' φ h x).2 (hW hxW)
      exact ⟨hx, hxL, (hm x hx).symm ▸ hxW⟩

/-- The frames of a move: the powers of its derivative. -/
def boxMoveFrame : SpacePoint l → unitInterval → Matrix (Fin 3) (Fin 3) ℝ :=
  (intervalsCell I hI).tubeSpace.indicator fun x t =>
    Matrix.diagonal fun i => deriv (φ.toFun i x.2) (x.1 i) ^ (1 - (t : ℝ))

/-- On the strand region the frames of a move are diagonal. -/
theorem boxMoveFrame_of_mem {x : SpacePoint l} (hx : x ∈ (intervalsCell I hI).tubeSpace)
    (t : unitInterval) : boxMoveFrame hI φ x t =
      Matrix.diagonal fun i => deriv (φ.toFun i x.2) (x.1 i) ^ (1 - (t : ℝ)) :=
  congrFun (Set.indicator_of_mem (f := fun (x : SpacePoint l) (t : unitInterval) =>
    Matrix.diagonal fun i => deriv (φ.toFun i x.2) (x.1 i) ^ (1 - (t : ℝ))) hx) t

/-- The framed picture of a move of the coordinates. -/
def boxMovePicture : FramedPictureCell.mk (intervalsCell I hI) ⟶
    FramedPictureCell.mk (intervalsCell I' hI') :=
  ⟨⟨(⟨(OrderHom.id, _, _), isTubeMap_boxMoveMap hI hI' φ h⟩, 1, boxMoveFrame hI φ), by
    dsimp only [IsFraming]
    refine ⟨fun x hx t => congrFun (Set.indicator_of_notMem hx _) t, ?_, fun x hx => ?_,
      fun x hx t _ => ?_, fun x hx => ?_⟩
    · refine (Continuous.matrix_diagonal (continuous_pi fun i => ?_)).continuousOn.congr
        fun p hp => congrFun (Set.indicator_of_mem hp.1 _) p.2
      exact ((φ.continuous_deriv i).comp ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_apply i).comp (continuous_fst.comp continuous_fst)))).rpow
          (continuous_const.sub (continuous_subtype_val.comp continuous_snd))
            fun p => Or.inl (φ.deriv_pos i _ _).ne'
    · change boxMoveFrame hI φ x 0 = spaceJacobian (boxMoveMap hI φ) x
      rw [boxMoveFrame_of_mem hI φ hx, spaceJacobian_boxMoveMap hI φ hx]
      simp
    · change 0 < (boxMoveFrame hI φ x t).det
      rw [boxMoveFrame_of_mem hI φ hx, Matrix.det_diagonal]
      exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (φ.deriv_pos i _ _) _
    · change boxMoveFrame hI φ x 1 = 1
      rw [boxMoveFrame_of_mem hI φ hx]
      simp⟩, rfl⟩

variable (ψ : BoxMove 3 l) (h' : ψ.intervals I = I')

/-- A move followed by its inverse is the identity picture. -/
theorem boxMovePicture_comp (hψφ : ∀ i s t, ψ.toFun i s (φ.toFun i s t) = t) :
    boxMovePicture hI hI' φ h ≫ boxMovePicture hI' hI ψ h' = 𝟙 _ := by
  let f := (boxMovePicture hI hI' φ h).1
  let g := (boxMovePicture hI' hI ψ h').1
  have hto : ∀ x ∈ (intervalsCell I hI).tubeSpace, f.tube.toTarget x = movedSpacePoint φ x :=
    fun x hx => Prod.ext (boxMoveMap_of_mem hI φ hx) (ExtSimplex.map_id x.2)
  have hmem : ∀ x ∈ (intervalsCell I hI).tubeSpace,
      x ∈ TubeMap.compSet f.tube g.tube := fun x hx =>
    ⟨hx, show f.tube.toTarget x ∈ (intervalsCell I' hI').tubeSpace from
      (hto x hx).symm ▸ (movedSpacePoint_mem hI hI' φ h x).1 hx⟩
  have hU : TubeMap.compSet f.tube g.tube = (intervalsCell I hI).tubeSpace :=
    Set.Subset.antisymm (fun x hx => hx.1) hmem
  have hderiv : ∀ i s t, deriv (ψ.toFun i s) (φ.toFun i s t) * deriv (φ.toFun i s) t = 1 :=
    fun i s t => ((ψ.hasDerivAt i s _).comp t (φ.hasDerivAt i s t)).unique
      ((hasDerivAt_id t).congr_of_eventuallyEq (Filter.Eventually.of_forall (hψφ i s)))
  refine Subtype.ext (Picture.ext (TubeMap.ext rfl (hU.trans (TubeMap.id_U _).symm)
    (funext fun x => ?_)) (ContinuousMap.ext fun s => one_mul 1) (funext fun x =>
      funext fun t => ?_))
  · change TubeMap.compMap f.tube g.tube x = (TubeMap.id (intervalsCell I hI)).ψ x
    by_cases hx : x ∈ (intervalsCell I hI).tubeSpace
    · rw [TubeMap.compMap_of_mem _ _ (hmem x hx), TubeMap.id_ψ _ hx, hto x hx]
      refine (boxMoveMap_of_mem hI' ψ ((movedSpacePoint_mem hI hI' φ h x).1 hx)).trans ?_
      exact funext fun i => hψφ i x.2 (x.1 i)
    · exact (Set.indicator_of_notMem (fun hc => hx hc.1) _).trans
        ((TubeMap.id (intervalsCell I hI)).eq_zero x fun hc => hx ((TubeMap.id_U _).le hc)).symm
  · change Picture.compFrame f g x t = (intervalsCell I hI).tubeSpace.indicator
      (1 : SpacePoint l → unitInterval → Matrix (Fin 3) (Fin 3) ℝ) x t
    by_cases hx : x ∈ (intervalsCell I hI).tubeSpace
    · rw [Picture.compFrame_of_mem _ _ (hmem x hx), hto x hx, Set.indicator_of_mem hx]
      refine (congrArg₂ (· * ·)
        (boxMoveFrame_of_mem hI' ψ ((movedSpacePoint_mem hI hI' φ h x).1 hx) t)
        (boxMoveFrame_of_mem hI φ hx t)).trans ?_
      rw [Matrix.diagonal_mul_diagonal]
      refine (congrArg Matrix.diagonal (funext fun i => ?_)).trans Matrix.diagonal_one
      rw [← Real.mul_rpow (ψ.deriv_pos i _ _).le (φ.deriv_pos i _ _).le]
      exact (congrArg (· ^ _) (hderiv i x.2 (x.1 i))).trans (Real.one_rpow _)
    · rw [Set.indicator_of_notMem hx]
      exact congrFun (Set.indicator_of_notMem (fun hc => hx hc.1) _) t

/-- Transporting back and forth changes no coordinate. -/
theorem transportMove_transportMove {d : ℕ} {k : Fin d → ℕ} (I J : ∀ i, IntSimplex (k i) l)
    (hI : ∀ i, IsSeparatedFamily (I i)) (hJ : ∀ i, IsSeparatedFamily (J i)) (i : Fin d)
    (s : ExtSimplex l) (t : ℝ) :
    (transportMove J I hJ hI).toFun i s ((transportMove I J hI hJ).toFun i s t) = t := by
  refine ((stepMove I J hI hJ).strictMono i s).injective ?_
  exact ((stepMove I J hI hJ).toFun_inv i s _).trans ((stepMove J I hJ hI).toFun_inv i s _)

/-- **Cells over one simplex with the same numbers of intervals are isomorphic by framed
pictures** that keep the parameters. -/
theorem exists_framedIso_intervalsCell :
    ∃ u : FramedPictureCell.mk (intervalsCell I hI) ≅
        FramedPictureCell.mk (intervalsCell I' hI'),
      u.hom.1.tube.param = OrderHom.id :=
  ⟨⟨boxMovePicture hI hI' _ (intervals_transportMove I I' hI hI'),
    boxMovePicture hI' hI _ (intervals_transportMove I' I hI' hI),
    boxMovePicture_comp hI hI' _ _ _ _ (transportMove_transportMove I I' hI hI'),
    boxMovePicture_comp hI' hI _ _ _ _ (transportMove_transportMove I' I hI' hI)⟩, rfl⟩

end HigherFusion

end
