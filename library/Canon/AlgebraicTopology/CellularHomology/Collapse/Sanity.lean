import Canon.AlgebraicTopology.CellularHomology.Collapse

open Set Metric unitInterval Topology

universe u

noncomputable section

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

namespace EuclideanSpace

/-- The north pole `(0, …, 0, 1)` of `Sⁿ`. -/
def collapseNorthPole (n : ℕ) : sphere (0 : 𝔼 (n + 1)) 1 :=
  ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (0 : 𝔼 n).ofLp 1), by
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp⟩

/-- May's compatibility `ιₙ ∘ νₙ = −ξₙ : Dⁿ/Sⁿ⁻¹ → ΣSⁿ⁻¹`, where `−1`
is the sign map `y ∧ t ↦ y ∧ (1 − t)` of the suspension.
Catalogue: ht-con-compatible-homeomorphisms-between-the-three-models-of-s. -/
theorem sphereHomeomorphSuspension_diskToSphere (n : ℕ)
    (q : PointedQuotient (closedBall (0 : 𝔼 n) 1) {y | ‖(y : 𝔼 n)‖ = 1}) :
    sphereHomeomorphSuspension n (diskToSphere n q) =
      UnreducedSuspension.flip _ (diskToSuspension n q) := by
  apply (sphereHomeomorphSuspension n).symm.injective
  rw [Homeomorph.symm_apply_apply]
  apply Subtype.ext
  induction q using Quot.ind with | mk a => ?_
  rcases a with y | _
  · show _ = ((sphereHomeomorphSuspension n).symm (UnreducedSuspension.flip _
        (dite ((y : 𝔼 n) = 0) _ _)) : 𝔼 (n + 1))
    by_cases hy : (y : 𝔼 n) = 0
    · rw [dif_pos hy]
      show WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
        (√(1 - (2 * ‖(y : 𝔼 n)‖ - 1) ^ 2) • ‖(y : 𝔼 n)‖⁻¹ •
          (y : 𝔼 n)).ofLp (2 * ‖(y : 𝔼 n)‖ - 1)) =
          WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (0 : 𝔼 n).ofLp
            (if (!true) = true then 1 else -1))
      rw [hy]; norm_num
    · rw [dif_neg hy]
      show WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
        (√(1 - (2 * ‖(y : 𝔼 n)‖ - 1) ^ 2) • ‖(y : 𝔼 n)‖⁻¹ •
          (y : 𝔼 n)).ofLp (2 * ‖(y : 𝔼 n)‖ - 1)) =
          WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
            (√(1 - (2 * (1 - (1 - ‖(y : 𝔼 n)‖)) - 1) ^ 2) • ‖(y : 𝔼 n)‖⁻¹ •
              (y : 𝔼 n)).ofLp (2 * (1 - (1 - ‖(y : 𝔼 n)‖)) - 1))
      rw [sub_sub_cancel]
  · rfl

/-- `νₙ` sends the centre of `Dⁿ` to the south pole `(0, …, 0, −1)` of `Sⁿ`.
Catalogue: ht-con-compatible-homeomorphisms-between-the-three-models-of-s. -/
theorem diskToSphere_centre (n : ℕ) :
    (diskToSphere n (PointedQuotient.mk _ ⟨0, by simp⟩) : 𝔼 (n + 1)) =
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (0 : 𝔼 n).ofLp (-1)) := by
  show WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (√(1 - (2 * ‖(0 : 𝔼 n)‖ - 1) ^ 2) •
    ‖(0 : 𝔼 n)‖⁻¹ • (0 : 𝔼 n)).ofLp (2 * ‖(0 : 𝔼 n)‖ - 1)) = _
  norm_num

/-- `ιₙ` sends the north pole of `Sⁿ` to the pole `1` (`true`) of `ΣSⁿ⁻¹`.
Catalogue: ht-con-compatible-homeomorphisms-between-the-three-models-of-s. -/
theorem sphereHomeomorphSuspension_northPole (n : ℕ) :
    sphereHomeomorphSuspension n (collapseNorthPole n) = UnreducedSuspension.pole true := by
  apply (sphereHomeomorphSuspension n).symm.injective
  rw [Homeomorph.symm_apply_apply]
  rfl

end EuclideanSpace

namespace Topology.UnreducedSuspension

/-- The sign map of `ΣSⁿ⁻¹` is not the identity: it moves the pole `1` to the pole `0`.
Catalogue: ht-con-compatible-homeomorphisms-between-the-three-models-of-s. -/
theorem flip_ne_id (n : ℕ) : flip (sphere (0 : 𝔼 n) 1) ≠ ContinuousMap.id _ := by
  intro h
  have := congrArg (fun f : C(UnreducedSuspension (sphere (0 : 𝔼 n) 1),
      UnreducedSuspension (sphere (0 : 𝔼 n) 1)) ↦
    ((EuclideanSpace.sphereHomeomorphSuspension n).symm (f (pole true)) :
      𝔼 (n + 1)).ofLp (Fin.last n)) h
  change Fin.snoc (α := fun _ ↦ ℝ) (0 : 𝔼 n).ofLp (if (!true) = true then (1 : ℝ) else -1)
      (Fin.last n) =
    Fin.snoc (α := fun _ ↦ ℝ) (0 : 𝔼 n).ofLp (if true = true then (1 : ℝ) else -1)
      (Fin.last n) at this
  norm_num at this

end Topology.UnreducedSuspension

namespace Topology.CWSpace

variable {X : Type u} [TopologicalSpace X] [CWSpace X]

/-- The laws of `CellCollapse` determine the map: two collapse maps of the same cell agree.
Catalogue: ht-con-collapse-map-j-x-x-s-of-an-n-cell. -/
theorem CellCollapse.toContinuousMap_eq {n : ℕ} {j : RelCWComplex.cell (univ : Set X) n}
    (c c' : CellCollapse X n j) : c.toContinuousMap = c'.toContinuousMap := by
  refine ContinuousMap.ext fun q ↦ ?_
  induction q using Quot.ind with | mk a => ?_
  rcases a with ⟨x, hxm⟩ | _
  · by_cases hx : x ∈ RelCWComplex.openCell n j
    · obtain ⟨y, hy, rfl⟩ := hx
      exact (c.map_cell y (ball_subset_closedBall hy)).trans
        (c'.map_cell y (ball_subset_closedBall hy)).symm
    · exact (c.map_of_notMem ⟨x, hxm⟩ hx).trans (c'.map_of_notMem ⟨x, hxm⟩ hx).symm
  · exact c.map_base.trans c'.map_base.symm

/-- For a vertex `j` (`n = 0`, `X⁰/X⁻¹ = X⁰₊`), `πⱼ` sends `j` to `−1 ∈ S⁰`, the
point other than the basepoint `1`.
Catalogue: ht-con-collapse-map-j-x-x-s-of-an-n-cell. -/
theorem CellCollapse.apply_vertex {j : RelCWComplex.cell (univ : Set X) 0}
    (c : CellCollapse X 0 j) :
    (c.toContinuousMap (PointedQuotient.mk _ ⟨RelCWComplex.map 0 j 0,
      RelCWComplex.closedCell_subset_skeletonLT 0 j
        (mem_image_of_mem (RelCWComplex.map 0 j) (mem_closedBall_self zero_le_one))⟩) :
          𝔼 1) 0 = -1 := by
  rw [c.map_cell 0 (mem_closedBall_self zero_le_one)]
  show 2 * ‖((EuclideanSpace.cubeToBall 0 0 : closedBall (0 : 𝔼 0) 1) : 𝔼 0)‖ - 1 = -1
  simp [EuclideanSpace.norm_eq]

/-- For vertices `j ≠ k`, `πⱼ` sends `k` to the basepoint `1 ∈ S⁰`.
Catalogue: ht-con-collapse-map-j-x-x-s-of-an-n-cell. -/
theorem CellCollapse.apply_other_vertex {j k : RelCWComplex.cell (univ : Set X) 0}
    (hjk : j ≠ k) (c : CellCollapse X 0 j) :
    (c.toContinuousMap (PointedQuotient.mk _ ⟨RelCWComplex.map 0 k 0,
      RelCWComplex.closedCell_subset_skeletonLT 0 k
        (mem_image_of_mem (RelCWComplex.map 0 k) (mem_closedBall_self zero_le_one))⟩) :
          𝔼 1) 0 = 1 := by
  rw [c.map_of_notMem _ fun h ↦ Set.disjoint_left.1
    (RelCWComplex.disjoint_openCell_of_ne (by simpa using hjk)) h
    (RelCWComplex.map_zero_mem_openCell 0 k)]
  rfl

/-- If `X` has a single `n`-cell `j`, then
`α : Dⁿ/Sⁿ⁻¹ ≅ Xⁿ/Xⁿ⁻¹` is the map induced by `j` and `πⱼ ∘ α` is `νₙ`
alone. Every point of `Xⁿ/Xⁿ⁻¹` is the basepoint or `[j(y)]` for a `y` in the cube, and there
`πⱼ[j(y)] = νₙ[r(y)]` (`r = cubeToBall`).
Catalogue: ht-con-collapse-map-j-x-x-s-of-an-n-cell. -/
theorem CellCollapse.eq_base_or_exists_of_unique_cell {n : ℕ}
    {j : RelCWComplex.cell (univ : Set X) n} (hj : ∀ k, k = j) (c : CellCollapse X n j)
    (q : PointedQuotient (RelCWComplex.skeletonLT (univ : Set X) (n + 1))
      {x | (x : X) ∈ RelCWComplex.skeletonLT (univ : Set X) n}) :
    q = PointedQuotient.base _ _ ∨
      ∃ y, ∃ hy : y ∈ closedBall (0 : Fin n → ℝ) 1,
        q = PointedQuotient.mk _ ⟨RelCWComplex.map n j y,
          RelCWComplex.closedCell_subset_skeletonLT n j (mem_image_of_mem _ hy)⟩ ∧
        c.toContinuousMap q =
          EuclideanSpace.diskToSphere n
            (PointedQuotient.mk _ (EuclideanSpace.cubeToBall n y)) := by
  induction q using Quot.ind with | mk a => ?_
  rcases a with ⟨x, hx⟩ | _
  · have hx' : x ∈ (RelCWComplex.skeletonLT (univ : Set X) n : Set X) ∪
        ⋃ k : RelCWComplex.cell (univ : Set X) n, RelCWComplex.closedCell n k := by
      rw [RelCWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ]
      exact_mod_cast hx
    rcases hx' with hxn | hxc
    · exact .inl (Quot.sound ⟨hxn, trivial⟩)
    · obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 hxc
      obtain rfl := hj k
      exact .inr ⟨y, hy, rfl, c.map_cell y hy⟩
  · exact .inl rfl

end Topology.CWSpace

