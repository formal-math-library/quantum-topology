/-
The plane without the points (k, 0): a surface with infinitely many ends.
-/
import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.FactorizationHomology.BandSheets
import Canon.Lemmas.FactorizationHomology.FiniteEnds
import Canon.Lemmas.FactorizationHomology.OrthantBoundary
import Canon.Lemmas.FactorizationHomology.SurfaceEmbedding
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# The plane without a row of points

The plane without the points `(k, 0)`, for `k = 1, 2, …`, is a connected oriented surface
without boundary, and it is not compact.  Removing the origin from it gives the plane without
the points `(k, 0)`, for `k = 0, 1, 2, …`, a surface with infinitely many ends: outside the
circles of radius `1/3` around `n + 1` of the removed points, no `n` preconnected subsets have
a union with compact complement.

## Main definitions

* `FactorizationHomology.Surface.rowPunctured`: the plane without the points `(k, 0)`,
  `k ≥ 1`.
* `FactorizationHomology.Surface.rowPuncturedCompl`: the surface `rowPunctured` without the
  origin.

## Main results

* `FactorizationHomology.Surface.not_finite_ends_rowPuncturedCompl`
-/

open Set Metric Topology

namespace FactorizationHomology

namespace Surface

universe u

variable {s : Bool}

/-- An open subset of a surface without boundary is a surface without boundary. -/
instance boundarylessManifold_restrict (N : Surface.{u} s) [BoundarylessManifold N.corners N]
    (U : TopologicalSpace.Opens N) :
    BoundarylessManifold (N.restrict U).corners (N.restrict U) := by
  refine ⟨fun x => ?_⟩
  by_contra hx
  have h1 : (N.restrict U).corners.IsBoundaryPoint x :=
    ((N.restrict U).corners.isInteriorPoint_or_isBoundaryPoint x).resolve_left hx
  have h2 := (Hom.isBoundaryPoint_iff (N.ofRestrict U) x).2 h1
  exact (N.corners.isInteriorPoint_iff_not_isBoundaryPoint _).1
    BoundarylessManifold.isInteriorPoint h2

/-- The plane has no boundary. -/
instance boundarylessManifold_plane :
    BoundarylessManifold (Surface.plane.{u} s).corners (Surface.plane.{u} s) := by
  refine ⟨fun x => ?_⟩
  by_contra hx
  exact ModelDisk.not_isBoundaryPoint_orthant_empty x
    (((Surface.plane.{u} s).corners.isInteriorPoint_or_isBoundaryPoint x).resolve_left hx)

/-- The coordinates of the points of the plane. -/
def planeCoords : Surface.plane.{0} false ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  (ModelDisk.homeomorph (H := Orthant ∅)).trans planeHomeomorph.symm

/-- The point `(k, 0)` of the plane. -/
noncomputable def rowPoint (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (k : ℝ)

/-- The distance between the points `(j, 0)` and `(k, 0)` of the plane is `|j - k|`. -/
theorem dist_rowPoint (j k : ℕ) : dist (rowPoint j) (rowPoint k) = |(j : ℝ) - k| := by
  unfold rowPoint
  rw [PiLp.dist_single_same, Real.dist_eq]

/-- Two different points of the row are at distance at least one. -/
theorem one_le_dist_rowPoint {j k : ℕ} (h : j ≠ k) : 1 ≤ dist (rowPoint j) (rowPoint k) := by
  rw [dist_rowPoint]
  have h1 : (1 : ℤ) ≤ |(j : ℤ) - k| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast h))
  exact_mod_cast h1

/-- The set of the points `(k, 0)`, `k ≥ 1`, is closed in the plane. -/
theorem isClosed_range_rowPoint_succ : IsClosed (range fun k : ℕ => rowPoint (k + 1)) :=
  isClosed_of_pairwise_le_dist one_pos (by
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hne
    exact one_le_dist_rowPoint fun h => hne (congrArg rowPoint h))

/-- The plane without the points `(k, 0)`, for `k = 1, 2, …`, as an oriented surface. -/
noncomputable def rowPunctured : Surface.{0} false :=
  (Surface.plane false).restrict ⟨planeCoords ⁻¹' (range fun k : ℕ => rowPoint (k + 1))ᶜ,
    isClosed_range_rowPoint_succ.isOpen_compl.preimage planeCoords.continuous⟩

/-- The plane without the points `(k, 0)`, `k ≥ 1`, is connected: these are countably many
points. -/
instance connectedSpace_rowPunctured : ConnectedSpace rowPunctured :=
  Subtype.connectedSpace (planeCoords.isConnected_preimage.2
    ((countable_range _).isConnected_compl_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num)))

/-- The plane without the points `(k, 0)`, `k ≥ 1`, has no boundary. -/
instance boundarylessManifold_rowPunctured :
    BoundarylessManifold rowPunctured.corners rowPunctured :=
  boundarylessManifold_restrict _ _

/-- The origin of the plane, a point of the plane without the points `(k, 0)`, `k ≥ 1`. -/
noncomputable def rowPunctured.origin : rowPunctured :=
  ⟨planeCoords.symm (rowPoint 0), by
    rintro ⟨k, hk⟩
    have h1 : rowPoint (k + 1) = rowPoint 0 := by
      simpa using hk
    have h2 := one_le_dist_rowPoint (Nat.succ_ne_zero k)
    rw [h1, dist_self] at h2
    exact absurd h2 (by norm_num)⟩

/-- The plane without the points `(k, 0)`, for `k = 0, 1, 2, …`, as an oriented surface: the
surface `rowPunctured` without the origin. -/
noncomputable def rowPuncturedCompl : Surface.{0} false :=
  rowPunctured.restrict ⟨(↑({rowPunctured.origin} : Finset rowPunctured) : Set rowPunctured)ᶜ,
    (Finset.finite_toSet _).isClosed.isOpen_compl⟩

/-- The coordinates of the points of the plane without the points `(k, 0)`. -/
noncomputable def rowPuncturedCompl.coords (x : rowPuncturedCompl) :
    EuclideanSpace ℝ (Fin 2) :=
  planeCoords x.1.1

/-- The coordinates induce the topology of the plane without the points `(k, 0)`, `k ≥ 0`. -/
theorem rowPuncturedCompl.isInducing_coords : IsInducing rowPuncturedCompl.coords :=
  planeCoords.isInducing.comp (IsInducing.subtypeVal.comp IsInducing.subtypeVal)

/-- The coordinates of the points of the plane without the points `(k, 0)`, `k ≥ 0`, are the points
of the plane other than these. -/
theorem rowPuncturedCompl.range_coords : range rowPuncturedCompl.coords = (range rowPoint)ᶜ := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩ ⟨k, hk⟩
    have hk' : rowPoint k = planeCoords x.1.1 := hk
    rcases Nat.eq_zero_or_eq_succ_pred k with h0 | h1
    · have h2 : x.1 = rowPunctured.origin :=
        Subtype.ext (planeCoords.injective (hk'.symm.trans
          ((congrArg rowPoint h0).trans (planeCoords.apply_symm_apply _).symm)))
      exact x.2 (Finset.mem_coe.2 (Finset.mem_singleton.2 h2))
    · exact x.1.2 ⟨k.pred, (congrArg rowPoint h1).symm.trans hk'⟩
  · intro hy
    have h1 : planeCoords.symm y ∈ planeCoords ⁻¹'
        (range fun k : ℕ => rowPoint (k + 1))ᶜ := by
      rintro ⟨k, hk⟩
      exact hy ⟨k + 1, by simpa using hk⟩
    have h2 : (⟨planeCoords.symm y, h1⟩ : rowPunctured) ∉
        (↑({rowPunctured.origin} : Finset rowPunctured) : Set rowPunctured) := by
      intro h
      have h3 : planeCoords.symm y = planeCoords.symm (rowPoint 0) :=
        congrArg Subtype.val (Finset.mem_singleton.1 (Finset.mem_coe.1 h))
      exact hy ⟨0, (planeCoords.symm.injective h3).symm⟩
    exact ⟨⟨⟨planeCoords.symm y, h1⟩, h2⟩, planeCoords.apply_symm_apply y⟩

/-- The set of the points `(k, 0)`, `k ≥ 0`, is closed in the plane. -/
theorem isClosed_range_rowPoint : IsClosed (range rowPoint) :=
  isClosed_of_pairwise_le_dist one_pos (by
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hne
    exact one_le_dist_rowPoint fun h => hne (congrArg rowPoint h))

/-- The coordinates are an open embedding of the plane without the points `(k, 0)` in the
plane. -/
theorem rowPuncturedCompl.isOpenEmbedding_coords : IsOpenEmbedding rowPuncturedCompl.coords :=
  ⟨⟨rowPuncturedCompl.isInducing_coords, planeCoords.injective.comp
    (Subtype.val_injective.comp Subtype.val_injective)⟩, by
    rw [rowPuncturedCompl.range_coords]
    exact isClosed_range_rowPoint.isOpen_compl⟩

/-- The plane without the points `(k, 0)`, `k = 0, 1, 2, …`, has infinitely many ends: for no
`n` are there, outside every compact subset, `n` preconnected subsets whose union has a compact
complement. -/
theorem not_finite_ends_rowPuncturedCompl (n : ℕ) :
    ¬ ∀ K : Set rowPuncturedCompl, IsCompact K → ∃ C : Fin n → Set rowPuncturedCompl,
      (∀ i, IsPreconnected (C i)) ∧ (∀ i, Disjoint (C i) K) ∧ IsCompact (⋃ i, C i)ᶜ := by
  have hne : ∀ {j k : ℕ} {y : EuclideanSpace ℝ (Fin 2)}, dist y (rowPoint k) < 1 →
      y = rowPoint j → j = k := by
    intro j k y hy hyj
    by_contra hjk
    rw [hyj] at hy
    exact absurd (one_le_dist_rowPoint hjk) (not_le.2 hy)
  refine Metric.not_forall_isCompact_exists_preconnected (c := rowPoint) (r := 1 / 3)
    rowPuncturedCompl.isInducing_coords.continuous (fun k => ?_) (fun k => ?_)
    (fun j k hjk => ?_) (fun k => ?_) n
  · rw [rowPuncturedCompl.range_coords]
    exact fun h => h ⟨k, rfl⟩
  · refine (rowPuncturedCompl.isInducing_coords.isCompact_preimage_iff ?_).2
      (isCompact_sphere _ _)
    rw [rowPuncturedCompl.range_coords]
    rintro y hy ⟨j, rfl⟩
    rw [mem_sphere] at hy
    have h1 : j = k := hne (by rw [hy]; norm_num) rfl
    rw [h1, dist_self] at hy
    norm_num at hy
  · rw [disjoint_left]
    intro y hyj hyk
    rw [mem_ball] at hyj hyk
    have h1 := one_le_dist_rowPoint hjk
    have h2 := dist_triangle_left (rowPoint j) (rowPoint k) y
    linarith
  · refine closure_mono ?_ ((dense_compl_singleton (rowPoint k)).open_subset_closure_inter
      isOpen_ball (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 3)))
    rintro y ⟨hy, hyk⟩
    refine ⟨hy, ?_⟩
    rw [rowPuncturedCompl.range_coords]
    rintro ⟨j, rfl⟩
    rw [mem_ball] at hy
    exact hyk (by rw [hne (lt_trans hy (by norm_num)) rfl]; exact mem_singleton _)

end Surface

end FactorizationHomology
