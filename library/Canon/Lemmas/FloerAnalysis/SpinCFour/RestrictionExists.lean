/-
A Spin^c structure restricts to every piece of the boundary.
-/
import Canon.Lemmas.EulerStructure.Correspondence.Outward
import Canon.Lemmas.FloerAnalysis.SpinCFour.RestrictionUnique
import Canon.Lemmas.Manifold.Orientation.Frame

/-!
# Restrictions exist

An outward field of a four-manifold is transverse to a piece of the boundary.  The side of the
piece on which it lies, for given orientations, is locally constant, so up to a locally constant
sign it is a field on the positive side, and it gives a positive normal of the complex tangencies
for every almost complex structure.

## Main results

* `FloerAnalysis.eventually_normalSide_pos`: the positive side is open.
* `FloerAnalysis.IsBoundaryPiece.exists_restrictsTo`: the restriction exists.
* `FloerAnalysis.IsBoundaryPiece.existsUnique_restrictsTo`: on a compact manifold there is exactly
  one.
-/

open scoped Manifold ContDiff Topology Bundle
open Module Set Filter

noncomputable section

namespace FloerAnalysis

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oX : Manifold.Orientation (𝓡∂ 4) X}
  {oY : Manifold.Orientation (𝓡 3) Y} {j : Y → X}

/-- A linear equivalence that carries an orientation to another keeps positive frames. -/
private theorem det_pos_iff_of_map_orientation {V W ι κ : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {b : Basis ι ℝ V} {b' : Basis ι ℝ W} {o : Orientation ℝ V κ}
    {o' : Orientation ℝ W κ} (hb : b.orientation = (Orientation.reindex ℝ V e).symm o)
    (hb' : b'.orientation = (Orientation.reindex ℝ W e).symm o') {A : V ≃ₗ[ℝ] W}
    (hA : Orientation.map κ A o = o') (u : ι → V) :
    0 < b'.det (fun i => A (u i)) ↔ 0 < b.det u := by
  rw [Equiv.eq_symm_apply, ← Basis.orientation_reindex] at hb hb'
  have h : b'.orientation = (b.map A).orientation := by
    apply (Orientation.reindex ℝ W e).injective
    rw [← Basis.orientation_reindex, ← Basis.orientation_reindex, hb', ← hA, ← hb,
      ← Basis.orientation_map]
    rfl
  have hpos : 0 < b'.det fun i => A (b i) := (b'.orientation_eq_iff_det_pos (b.map A)).1 h
  have hdet : b'.det (fun i => A (u i)) = b'.det (fun i => A (b i)) * b.det u :=
    congrArg (fun f : V [⋀^ι]→ₗ[ℝ] ℝ => f u)
      ((b'.det.compLinearMap A.toLinearMap).eq_smul_basis_det b)
  rw [hdet, mul_pos_iff_of_pos_left hpos]

/-- A field along a piece of the boundary that is on its positive side at a point is so near the
point. -/
theorem eventually_normalSide_pos (hj : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j)
    {N : ∀ y, TangentSpace (𝓡∂ 4) (j y)}
    (hN : Continuous fun y => (⟨j y, N y⟩ : TangentBundle (𝓡∂ 4) X)) {y₀ : Y}
    (h : 0 < normalSide oX oY j y₀ (N y₀)) : ∀ᶠ y in 𝓝 y₀, 0 < normalSide oX oY j y (N y) := by
  let c := fun y => (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.adjustToOrientation
    (orientationThree oY y)
  let B := fun x => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.adjustToOrientation
    (orientationFour oX x)
  let D : Y → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    fun y => (mfderiv (𝓡 3) (𝓡∂ 4) j y).toLinearMap
  let C : Y → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun y => tangentCoordChange (𝓡∂ 4) (j y) (j y₀) (j y)
  let V : Y → Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    fun y i => VectorFieldTrace.constField (𝓡 3) y₀ (c y₀ i) y
  have hread : ∀ {σ : ∀ y, TangentSpace (𝓡∂ 4) (j y)},
      ContinuousAt (fun y => (⟨j y, σ y⟩ : TangentBundle (𝓡∂ 4) X)) y₀ →
        ContinuousAt (fun y => C y (σ y)) y₀ := fun hσ =>
    ((FiberBundle.continuousAt_totalSpace _ _).1 hσ).2
  have hV : ∀ i, ContinuousAt (fun y => C y (D y (V y i))) y₀ := fun i =>
    hread ((hj.continuous_tangentMap (by simp)).continuousAt.comp
      ((VectorFieldTrace.contMDiffOn_constField (s := c y₀ i)).continuousOn.continuousAt
        ((isOpen_extChartAt_source y₀).mem_nhds (mem_extChartAt_source y₀))))
  let F : Y → Fin 4 → EuclideanSpace ℝ (Fin 4) :=
    fun y => ![C y (D y (V y 0)), C y (N y), C y (D y (V y 1)), C y (D y (V y 2))]
  have hF : ContinuousAt (fun y => (B (j y₀)).det (F y)) y₀ := by
    refine (Manifold.continuous_basis_det _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
    fin_cases i
    exacts [hV 0, hread hN.continuousAt, hV 1, hV 2]
  have hC₀ : ∀ w, C y₀ w = w := fun w => tangentCoordChange_self (mem_extChartAt_source _)
  have hV₀ : V y₀ = c y₀ := funext fun i => tangentCoordChange_self (mem_extChartAt_source _)
  have h₀ : 0 < (B (j y₀)).det (F y₀) := by
    simp only [F, hC₀]
    rw [NormalSide.det_frame (c := c y₀), hV₀, Basis.det_self, one_mul]
    exact h.trans_eq (congrArg _ (hC₀ (N y₀)).symm)
  filter_upwards [hF.eventually (lt_mem_nhds h₀), oY.locally_const y₀,
    hj.continuous.continuousAt.eventually (oX.locally_const (j y₀)),
    (isOpen_extChartAt_source (I := 𝓡 3) y₀).mem_nhds (mem_extChartAt_source y₀)]
    with y hy ⟨A, hA, hAo⟩ ⟨A', hA', hAo'⟩ hs
  have h1 : 0 < (B (j y)).det ![D y (V y 0), N y, D y (V y 1), D y (V y 2)] := by
    refine (det_pos_iff_of_map_orientation (b' := B (j y₀)) _
      (Basis.orientation_adjustToOrientation _ _) (Basis.orientation_adjustToOrientation _ _)
      hAo' _).1 (hy.trans_eq (congrArg (B (j y₀)).det (funext fun i => ?_)))
    fin_cases i
    exacts [(hA' _).symm, (hA' _).symm, (hA' _).symm, (hA' _).symm]
  have h2 : 0 < (c y).det (V y) :=
    (det_pos_iff_of_map_orientation (b' := c y₀) _
      (Basis.orientation_adjustToOrientation _ _) (Basis.orientation_adjustToOrientation _ _)
      hAo _).1 <| zero_lt_one.trans_eq <| (c y₀).det_self.symm.trans <|
        congrArg (c y₀).det <| funext fun i => ((hA _).trans <|
          (tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source y⟩, hs⟩).trans <|
            tangentCoordChange_self hs).symm
  exact pos_of_mul_pos_right (h1.trans_eq (NormalSide.det_frame (c := c y) (V y) (N y))) h2.le

/-- Along a piece of the boundary there is a continuous field on its positive side. -/
theorem exists_normalSide_pos [T2Space X] [SigmaCompactSpace X] (hj : IsBoundaryPiece j) :
    ∃ N : ∀ y, TangentSpace (𝓡∂ 4) (j y),
      Continuous (fun y => (⟨j y, N y⟩ : TangentBundle (𝓡∂ 4) X)) ∧
        ∀ y, 0 < normalSide oX oY j y (N y) := by
  obtain ⟨w, hw, hout⟩ := SmoothEulerStructure.exists_contMDiff_isOutward (𝓡∂ 4) X
  let f : Y → ℝ := fun y => normalSide oX oY j y (w (j y))
  have hne : ∀ y, f y ≠ 0 := fun y h0 =>
    ((Checks.EulerStructure.isOutward_iff (hj.2.2.2 y) _).1
      (hout _ (hj.2.2.2 y))).notMem_range_mfderiv (I := 𝓡 3) BoundarylessManifold.isInteriorPoint
        (hj.1.mdifferentiable (by simp) y) (NormalSide.mem_range_of_side_eq_zero (hj.2.2.1 y) h0)
  have hneg : ∀ y, normalSide oX oY j y (-w (j y)) = -f y := fun y => map_neg _ _
  have hc : Continuous fun y => (⟨j y, w (j y)⟩ : TangentBundle (𝓡∂ 4) X) :=
    hw.continuous.comp hj.1.continuous
  have hc' : Continuous fun y => (⟨j y, -w (j y)⟩ : TangentBundle (𝓡∂ 4) X) :=
    hw.neg_section.continuous.comp hj.1.continuous
  refine ⟨fun y => if 0 < f y then w (j y) else -w (j y),
    continuous_iff_continuousAt.2 fun y₀ => ?_, fun y => ?_⟩
  · rcases (hne y₀).lt_or_gt with h | h
    · refine hc'.continuousAt.congr ?_
      filter_upwards [eventually_normalSide_pos (oX := oX) (oY := oY) hj.1 hc'
        ((neg_pos.2 h).trans_eq (hneg y₀).symm)] with y hy
      rw [if_neg (neg_pos.1 (hy.trans_eq (hneg y))).not_gt]
    · refine hc.continuousAt.congr ?_
      filter_upwards [eventually_normalSide_pos (oX := oX) (oY := oY) hj.1 hc h] with y hy
      rw [if_pos hy]
  · dsimp only
    split_ifs with h
    · exact h
    · exact (neg_pos.2 ((hne y).lt_of_le (not_lt.1 h))).trans_eq (hneg y).symm

/-- **A `Spin^c` structure restricts to every piece of the boundary.** -/
theorem IsBoundaryPiece.exists_restrictsTo [T2Space X] [SigmaCompactSpace X]
    (hj : IsBoundaryPiece j) (s : SpinCStructure oX) : ∃ t, RestrictsTo oY j s t := by
  obtain ⟨S, rfl⟩ := Quot.exists_rep s
  obtain ⟨N, hN, hpos⟩ := exists_normalSide_pos (oX := oX) (oY := oY) hj
  exact ⟨_, hj, S, rfl, normalOf N S.J, isRelativeVectorField_normalOf hj hN hpos S,
    (isPositiveNormal_iff hj S).2 fun y =>
      normalSide_normalOf hj hpos (S.J_J (hj.notMem_punctures S y)), rfl⟩

/-- **On a compact manifold the restriction exists and is unique.** -/
theorem IsBoundaryPiece.existsUnique_restrictsTo [T2Space X] [CompactSpace X]
    (hj : IsBoundaryPiece j) (s : SpinCStructure oX) : ∃! t, RestrictsTo oY j s t :=
  existsUnique_of_exists_of_unique (hj.exists_restrictsTo s) fun _ _ =>
    RestrictsTo.eq_of_restrictsTo

end FloerAnalysis
