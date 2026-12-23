import Canon.AlgebraicTopology.TQFT.Defect.GrayCategory

noncomputable section

namespace GrayCategoryWideningWall

open Set Topology Manifold Filter
open scoped Manifold ContDiff

/-- The identity chart of an open model onto a stratification of the model space that agrees
with it (labels and orientations) on the model's region, at a point of that region. -/
theorem selfChart {L : ℕ → Type} {n : ℕ} (X : StratifiedModel L n)
    (s : OrientedStratification L (Fin n → ℝ) (Fin n → ℝ)) (hX : IsOpen X.carrier)
    (x : Fin n → ℝ) (hx : x ∈ X.carrier) (hlab : ∀ y ∈ X.carrier, s.label y = X.strat.label y)
    (hor : ∀ y ∈ X.carrier, s.orient y = X.strat.orient y) :
    s.IsStratumwiseModelledAt {X} 𝓘(ℝ, Fin n → ℝ) univ x := by
  refine ⟨X, rfl, id, mapsTo_univ _ _, injOn_id _, IsEmbedding.subtypeVal, ?_, fun y hy =>
    ⟨hlab y hy, id, EventuallyEq.rfl, contMDiffWithinAt_id, ?_, 1, one_pos, ?_⟩⟩
  · rw [image_id, nhdsWithin_univ]; exact hX.mem_nhds hx
  · rw [mfderivWithin_id (hX.uniqueMDiffWithinAt hy)]; exact fun a b h => by simpa using h
  · rw [mfderivWithin_id (hX.uniqueMDiffWithinAt hy)]; simp only [one_smul, id, hor y hy]
    exact (DFunLike.congr_fun ExteriorAlgebra.map_id _).symm

/-- The instance: on the wall of dimension `0` in `ℝ` (labels `a = 0`, `b = 1`, `c = 2` in `ℕ`),
`m₂` holds at the origin at `n = 0`: source `1` on `y₀ < 0`, target `2` on `y₀ > 0`.
Catalogue: qt-con-the-source-target-map-m2-on-2-strata. -/
theorem isSourceTarget_wall_zero :
    (StratifiedModel.wall (L := fun _ => ℕ) 0 0 1 2).strat.IsSourceTarget (n := 0)
      𝓘(ℝ, Fin 1 → ℝ) 0 (0 : ℕ) (1 : ℕ) (2 : ℕ) :=
  ⟨by simp [StratifiedModel.wall],
    selfChart _ _ isOpen_univ 0 trivial (fun _ _ => rfl) (fun _ _ => rfl)⟩

/-- The dropped assumption fails at that instance: at the origin of the wall of dimension `0`,
`byStrata` gives a stratum of dimension `0`, not `2`, containing the origin, and the ambient
space `Fin 1 → ℝ` has a dimension other than `3`.
Catalogue: qt-con-the-source-target-map-m2-on-2-strata. -/
theorem wall_zero_not_two_in_three :
    ((OrientedStratification.byStrata
        (StratifiedModel.wall (L := fun _ => ℕ) 0 0 1 2).strat).label 0).1 = 0 ∧
      (0 : Fin 1 → ℝ) ∈ (((OrientedStratification.byStrata
        (StratifiedModel.wall (L := fun _ => ℕ) 0 0 1 2).strat).label 0).2 : Set (Fin 1 → ℝ)) ∧
      ((OrientedStratification.byStrata
        (StratifiedModel.wall (L := fun _ => ℕ) 0 0 1 2).strat).label 0).1 ≠ 2 ∧
      Module.finrank ℝ (Fin 1 → ℝ) ≠ 3 := by
  have h0 : ((StratifiedModel.wall (L := fun _ => ℕ) 0 0 1 2).strat.label 0).1 = 0 := by
    simp [StratifiedModel.wall]
  refine ⟨h0, ?_, ?_, ?_⟩
  · show (0 : Fin 1 → ℝ) ∈ connectedComponentIn
      {y | ((StratifiedModel.wall (L := fun _ => ℕ) 0 0 1 2).strat.label y).1 =
        ((StratifiedModel.wall (L := fun _ => ℕ) 0 0 1 2).strat.label 0).1} 0
    exact mem_connectedComponentIn rfl
  · show ((StratifiedModel.wall (L := fun _ => ℕ) 0 0 1 2).strat.label 0).1 ≠ 2
    rw [h0]; decide
  · rw [Module.finrank_fin_fun]; decide

/-- An instance at the printed dimension: on the wall of dimension `2` in `ℝ³`, `m₂`
holds at the origin
at `n = 2`.
Catalogue: qt-con-the-source-target-map-m2-on-2-strata. -/
theorem isSourceTarget_wall_two :
    (StratifiedModel.wall (L := fun _ => ℕ) 2 0 1 2).strat.IsSourceTarget (n := 2)
      𝓘(ℝ, Fin 3 → ℝ) 0 (0 : ℕ) (1 : ℕ) (2 : ℕ) :=
  ⟨by simp [StratifiedModel.wall],
    selfChart _ _ isOpen_univ 0 trivial (fun _ _ => rfl) (fun _ _ => rfl)⟩

end GrayCategoryWideningWall
