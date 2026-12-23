/-
The product of two finite CW complexes.
-/
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.MetricSpace.Isometry

/-!
# The product of two finite CW complexes

For two topological spaces `X` and `Y` with finite CW structures, in Mathlib's form
`Topology.CWComplex (Set.univ : Set X)`, the product `X × Y` carries the CW structure
`Topology.CWComplex.prod` whose cells are the products of a cell of `X` and a cell of `Y`.  The
cells of Mathlib's CW complexes are cubes, the unit balls of the maximum norm, so the product of
an `m`-cell and an `n`-cell is an `(m + n)`-cell on the nose: its characteristic map is the
product of the two characteristic maps, after splitting the `m + n` coordinates.

* `Topology.CWComplex.CellPair`: the cells of dimension `k` of the product.
* `Topology.CWComplex.prod`: the CW structure of `X × Y`; `Topology.CWComplex.finite_prod`: it
  is finite.
* `Topology.CWComplex.openCell_prod`, `Topology.CWComplex.closedCell_prod`: its cells are the
  products of the cells of `X` and of `Y`.
* `Topology.CWComplex.prodCellEquiv`: all its cells are the pairs of a cell of `X` and a cell of
  `Y`.
-/

open Metric Set

namespace Topology.CWComplex

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [cwX : CWComplex (Set.univ : Set X)] [cwY : CWComplex (Set.univ : Set Y)]

variable (X Y) in
/-- The cells of dimension `k` of the product `X × Y` of two CW complexes: the pairs of a cell
of `X` and a cell of `Y` whose dimensions add up to `k`. -/
abbrev CellPair (k : ℕ) : Type u :=
  {p : (Σ m, cell (Set.univ : Set X) m) × (Σ n, cell (Set.univ : Set Y) n) // p.1.1 + p.2.1 = k}

/-- The `k = m + n` coordinates of a product of an `m`-cell and an `n`-cell, split into the
first `m` and the last `n` of them; the splitting is an isometry for the maximum norms. -/
noncomputable def prodSplit {k : ℕ} (c : CellPair X Y k) :
    (Fin k → ℝ) ≃ᵢ (Fin c.1.1.1 → ℝ) × (Fin c.1.2.1 → ℝ) :=
  (Fin.appendIsometryOfEq c.2).symm

/-- The splitting of the coordinates sends the origin to the origin. -/
theorem prodSplit_zero {k : ℕ} (c : CellPair X Y k) : prodSplit c 0 = 0 := by
  simp only [prodSplit, Fin.appendIsometryOfEq_symm_apply]
  rfl

/-- The open unit cube of dimension `m + n` is the product of the open unit cubes of dimensions
`m` and `n`. -/
theorem prodSplit_preimage_ball {k : ℕ} (c : CellPair X Y k) :
    prodSplit c ⁻¹' (ball 0 1 ×ˢ ball 0 1) = ball 0 1 := by
  rw [ball_prod_same, Prod.mk_zero_zero, IsometryEquiv.preimage_ball,
    (prodSplit c).symm_apply_eq.2 (prodSplit_zero c).symm]

/-- The closed unit cube of dimension `m + n` is the product of the closed unit cubes of
dimensions `m` and `n`. -/
theorem prodSplit_preimage_closedBall {k : ℕ} (c : CellPair X Y k) :
    prodSplit c ⁻¹' (closedBall 0 1 ×ˢ closedBall 0 1) = closedBall 0 1 := by
  rw [closedBall_prod_same, Prod.mk_zero_zero, IsometryEquiv.preimage_closedBall,
    (prodSplit c).symm_apply_eq.2 (prodSplit_zero c).symm]

/-- The boundary of the unit cube of dimension `m + n`: one of the two factors lies on the
boundary of its cube. -/
theorem prodSplit_preimage_sphere {k : ℕ} (c : CellPair X Y k) :
    prodSplit c ⁻¹' (sphere 0 1 ×ˢ closedBall 0 1 ∪ closedBall 0 1 ×ˢ sphere 0 1) =
      sphere 0 1 := by
  have h := sphere_prod ((0 : Fin c.1.1.1 → ℝ), (0 : Fin c.1.2.1 → ℝ)) 1
  dsimp only at h
  rw [Prod.mk_zero_zero] at h
  rw [← h, IsometryEquiv.preimage_sphere, (prodSplit c).symm_apply_eq.2 (prodSplit_zero c).symm]

/-- The characteristic map of the product of a cell of `X` and a cell of `Y`: the product of
the two characteristic maps, after splitting the coordinates. -/
noncomputable def prodMap (k : ℕ) (c : CellPair X Y k) : PartialEquiv (Fin k → ℝ) (X × Y) :=
  (prodSplit c).toEquiv.toPartialEquiv.trans
    ((map (C := (Set.univ : Set X)) c.1.1.1 c.1.1.2).prod
      (map (C := (Set.univ : Set Y)) c.1.2.1 c.1.2.2))

/-- The characteristic map of a product cell, evaluated. -/
theorem prodMap_apply (k : ℕ) (c : CellPair X Y k) (v : Fin k → ℝ) :
    prodMap k c v = (map (C := (Set.univ : Set X)) c.1.1.1 c.1.1.2 (prodSplit c v).1,
      map (C := (Set.univ : Set Y)) c.1.2.1 c.1.2.2 (prodSplit c v).2) :=
  rfl

/-- The image under the characteristic map of a product cell of a product of two sets of
coordinates is the product of the images. -/
theorem prodMap_image (k : ℕ) (c : CellPair X Y k) (s : Set (Fin c.1.1.1 → ℝ))
    (t : Set (Fin c.1.2.1 → ℝ)) :
    prodMap k c '' (prodSplit c ⁻¹' (s ×ˢ t)) =
      (map (C := (Set.univ : Set X)) c.1.1.1 c.1.1.2 '' s) ×ˢ
        (map (C := (Set.univ : Set Y)) c.1.2.1 c.1.2.2 '' t) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨v, hv, h⟩
    rw [prodMap_apply, Prod.mk.injEq] at h
    exact ⟨⟨_, hv.1, h.1⟩, ⟨_, hv.2, h.2⟩⟩
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
    refine ⟨(prodSplit c).symm (a, b), ?_, ?_⟩
    · show prodSplit c ((prodSplit c).symm (a, b)) ∈ s ×ˢ t
      rw [(prodSplit c).apply_symm_apply]
      exact ⟨ha, hb⟩
    · rw [prodMap_apply, (prodSplit c).apply_symm_apply]

/-- The open cell of a product cell is the product of the two open cells. -/
theorem prodMap_image_ball (k : ℕ) (c : CellPair X Y k) :
    prodMap k c '' ball 0 1 =
      openCell (C := (Set.univ : Set X)) c.1.1.1 c.1.1.2 ×ˢ
        openCell (C := (Set.univ : Set Y)) c.1.2.1 c.1.2.2 := by
  rw [← prodSplit_preimage_ball c, prodMap_image]
  rfl

/-- The closed cell of a product cell is the product of the two closed cells. -/
theorem prodMap_image_closedBall (k : ℕ) (c : CellPair X Y k) :
    prodMap k c '' closedBall 0 1 =
      closedCell (C := (Set.univ : Set X)) c.1.1.1 c.1.1.2 ×ˢ
        closedCell (C := (Set.univ : Set Y)) c.1.2.1 c.1.2.2 := by
  rw [← prodSplit_preimage_closedBall c, prodMap_image]
  rfl

/-- The characteristic map of a product cell is defined on the open unit cube. -/
theorem prodMap_source (k : ℕ) (c : CellPair X Y k) : (prodMap k c).source = ball 0 1 := by
  rw [prodMap, PartialEquiv.trans_source, PartialEquiv.prod_source, source_eq, source_eq,
    Equiv.toPartialEquiv_source, univ_inter]
  exact prodSplit_preimage_ball c

/-- The characteristic map of a product cell is continuous on the closed unit cube. -/
theorem prodMap_continuousOn (k : ℕ) (c : CellPair X Y k) :
    ContinuousOn (prodMap k c) (closedBall 0 1) := by
  have h := (continuousOn (C := (Set.univ : Set X)) c.1.1.1 c.1.1.2).prodMap
    (continuousOn (C := (Set.univ : Set Y)) c.1.2.1 c.1.2.2)
  refine h.comp (prodSplit c).continuous.continuousOn fun v hv => ?_
  rw [← prodSplit_preimage_closedBall c] at hv
  exact hv

/-- The inverse of the characteristic map of a product cell is continuous on the open cell. -/
theorem prodMap_continuousOn_symm (k : ℕ) (c : CellPair X Y k) :
    ContinuousOn (prodMap k c).symm (prodMap k c).target := by
  have h := (continuousOn_symm (C := (Set.univ : Set X)) c.1.1.1 c.1.1.2).prodMap
    (continuousOn_symm (C := (Set.univ : Set Y)) c.1.2.1 c.1.2.2)
  refine ((prodSplit c).symm.continuous.comp_continuousOn h).mono fun p hp => ?_
  rw [prodMap, PartialEquiv.trans_target, PartialEquiv.prod_target] at hp
  exact hp.1

/-- The open cells of the product are pairwise disjoint. -/
theorem prodMap_pairwiseDisjoint :
    (univ : Set (Σ k, CellPair X Y k)).PairwiseDisjoint
      (fun c => prodMap c.1 c.2 '' ball 0 1) := by
  rintro ⟨k, ⟨⟨a, b⟩, hk⟩⟩ - ⟨k', ⟨⟨a', b'⟩, hk'⟩⟩ - hne
  subst hk hk'
  rw [Function.onFun, prodMap_image_ball, prodMap_image_ball, disjoint_prod]
  by_cases h1 : a = a'
  · right
    refine RelCWComplex.disjoint_openCell_of_ne fun h2 => hne ?_
    subst h1
    have h3 : b = b' := h2
    subst h3
    rfl
  · left
    exact RelCWComplex.disjoint_openCell_of_ne h1

/-- The boundary of a product cell lies in the closed product cells of lower dimension. -/
theorem prodMap_mapsTo (k : ℕ) (c : CellPair X Y k) :
    MapsTo (prodMap k c) (sphere 0 1)
      (⋃ (l < k) (d : CellPair X Y l), prodMap l d '' closedBall 0 1) := by
  obtain ⟨⟨⟨m, i⟩, ⟨n, j⟩⟩, hk⟩ := c
  subst hk
  intro v hv
  rw [← prodSplit_preimage_sphere (⟨(⟨m, i⟩, ⟨n, j⟩), rfl⟩ : CellPair X Y (m + n))] at hv
  simp only [mem_iUnion, exists_prop]
  rcases hv with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨I, hI⟩ := CWComplex.mapsTo (C := (Set.univ : Set X)) m i
    obtain ⟨m', hm', i', -, hmem⟩ := by simpa only [mem_iUnion, exists_prop] using hI ha
    refine ⟨m' + n, by omega, ⟨(⟨m', i'⟩, ⟨n, j⟩), rfl⟩, ?_⟩
    rw [prodMap_image_closedBall]
    exact ⟨hmem, mem_image_of_mem _ hb⟩
  · obtain ⟨I, hI⟩ := CWComplex.mapsTo (C := (Set.univ : Set Y)) n j
    obtain ⟨n', hn', j', -, hmem⟩ := by simpa only [mem_iUnion, exists_prop] using hI hb
    refine ⟨m + n', by omega, ⟨(⟨m, i⟩, ⟨n', j'⟩), rfl⟩, ?_⟩
    rw [prodMap_image_closedBall]
    exact ⟨mem_image_of_mem _ ha, hmem⟩

/-- The closed product cells cover the product. -/
theorem prodMap_union :
    ⋃ (k : ℕ) (c : CellPair X Y k), prodMap k c '' closedBall 0 1 = univ := by
  refine eq_univ_of_forall fun ⟨x, y⟩ => ?_
  have hx : x ∈ ⋃ (m : ℕ) (i : cell (Set.univ : Set X) m), closedCell m i := by
    rw [CWComplex.union]
    trivial
  have hy : y ∈ ⋃ (n : ℕ) (j : cell (Set.univ : Set Y) n), closedCell n j := by
    rw [CWComplex.union]
    trivial
  obtain ⟨m, i, hx⟩ := by simpa only [mem_iUnion] using hx
  obtain ⟨n, j, hy⟩ := by simpa only [mem_iUnion] using hy
  simp only [mem_iUnion]
  refine ⟨m + n, ⟨(⟨m, i⟩, ⟨n, j⟩), rfl⟩, ?_⟩
  rw [prodMap_image_closedBall]
  exact ⟨hx, hy⟩

variable [finX : Finite (Set.univ : Set X)] [finY : Finite (Set.univ : Set Y)]

/-- A product of two finite CW complexes has finitely many cells in every dimension. -/
theorem finite_prodCell (k : ℕ) : _root_.Finite (CellPair X Y k) := by
  have := RelCWComplex.finite_cells_of_finite (C := (Set.univ : Set X))
  have := RelCWComplex.finite_cells_of_finite (C := (Set.univ : Set Y))
  exact Subtype.finite

/-- A product of two finite CW complexes has no cells of large dimension. -/
theorem eventually_isEmpty_prodCell : ∀ᶠ k in Filter.atTop, IsEmpty (CellPair X Y k) := by
  have hX := RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X))
    (D := ∅)
  have hY := RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set Y))
    (D := ∅)
  rw [Filter.eventually_atTop] at hX hY ⊢
  obtain ⟨N, hN⟩ := hX
  obtain ⟨M, hM⟩ := hY
  refine ⟨N + M, fun k hk => ⟨fun ⟨⟨⟨m, i⟩, ⟨n, j⟩⟩, h⟩ => ?_⟩⟩
  by_cases hm : N ≤ m
  · exact (hN m hm).false i
  · exact (hM n (by simp only at h; omega)).false j

variable (X Y) in
/-- **The product of two finite CW complexes.** The cells of `X × Y` are the products of a cell
of `X` and a cell of `Y`, with the products of the characteristic maps. -/
@[reducible] noncomputable def prod : CWComplex (Set.univ : Set (X × Y)) :=
  CWComplex.mkFinite _ (CellPair X Y) prodMap eventually_isEmpty_prodCell finite_prodCell
    prodMap_source prodMap_continuousOn prodMap_continuousOn_symm prodMap_pairwiseDisjoint
    prodMap_mapsTo prodMap_union

attribute [local instance] prod

/-- The product of two finite CW complexes is a finite CW complex. -/
theorem finite_prod : Finite (Set.univ : Set (X × Y)) :=
  CWComplex.finite_mkFinite _ (CellPair X Y) prodMap eventually_isEmpty_prodCell finite_prodCell
    prodMap_source prodMap_continuousOn prodMap_continuousOn_symm prodMap_pairwiseDisjoint
    prodMap_mapsTo prodMap_union

/-- An open cell of the product is the product of an open cell of `X` and an open cell of
`Y`. -/
theorem openCell_prod (k : ℕ) (c : cell (Set.univ : Set (X × Y)) k) :
    openCell (C := (Set.univ : Set (X × Y))) k c =
      openCell (C := (Set.univ : Set X)) c.1.1.1 c.1.1.2 ×ˢ
        openCell (C := (Set.univ : Set Y)) c.1.2.1 c.1.2.2 :=
  prodMap_image_ball k c

/-- A closed cell of the product is the product of a closed cell of `X` and a closed cell of
`Y`. -/
theorem closedCell_prod (k : ℕ) (c : cell (Set.univ : Set (X × Y)) k) :
    closedCell (C := (Set.univ : Set (X × Y))) k c =
      closedCell (C := (Set.univ : Set X)) c.1.1.1 c.1.1.2 ×ˢ
        closedCell (C := (Set.univ : Set Y)) c.1.2.1 c.1.2.2 :=
  prodMap_image_closedBall k c

/-- The cells of the product are the pairs of a cell of `X` and a cell of `Y`; the dimension of
the pair is the sum of the two dimensions. -/
def prodCellEquiv :
    (Σ k, cell (Set.univ : Set (X × Y)) k) ≃
      (Σ m, cell (Set.univ : Set X) m) × (Σ n, cell (Set.univ : Set Y) n) :=
  Equiv.sigmaFiberEquiv fun p : (Σ m, cell (Set.univ : Set X) m) ×
    (Σ n, cell (Set.univ : Set Y) n) => p.1.1 + p.2.1

/-- The dimension of a cell of the product is the sum of the dimensions of its two factors. -/
theorem prodCellEquiv_dim (c : Σ k, cell (Set.univ : Set (X × Y)) k) :
    (prodCellEquiv c).1.1 + (prodCellEquiv c).2.1 = c.1 :=
  c.2.2

end Topology.CWComplex
