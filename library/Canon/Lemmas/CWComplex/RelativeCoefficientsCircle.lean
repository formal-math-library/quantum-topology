import Canon.Lemmas.CWComplex.CellularChain
import Canon.Lemmas.CWComplex.Circle
import Canon.Lemmas.CWComplex.RelativeCellular
import Canon.Lemmas.Topology.SimplexToClosedBall

/-!
# Relative cellular chains: terms, vanishing differentials, and the circle

Let `A` be a subcomplex of a CW complex `X`.  The module `C_n(X, A)` of relative cellular chains
is free on the `n`-cells of `X` outside `A`; it is zero when there is no such cell and isomorphic
to the ring of coefficients when there is exactly one.  A differential of `C_*(X, A)` vanishes
when the differential of `C_*(X)` between the same degrees does.

The circle `ℝ / ℤ` has the CW structure of one vertex and one edge
(`UnitAddCircle.cwComplex`).  Both ends of the edge are attached to the vertex, so the
differential `C_1 ⟶ C_0` of its cellular chain complex vanishes.  The relative cellular chain
complex of the circle modulo its vertex is the ring of coefficients in degree `1` and zero in the
other degrees; modulo the empty subcomplex it is the ring in degrees `0` and `1`, with zero
differential.

The subcomplexes are skeleta: `skeletonLT C 0` is empty, `skeletonLT univ 1` is the vertex of the
circle, and `skeletonLT C ⊤` is the whole complex.

## Main results

* `Topology.RelCWComplex.exists_bases_cellularChainComplexB_d_one`: in the cell bases, the
  differential `C_1(X) ⟶ C_0(X)` sends an edge to its end point minus its starting point.
* `Topology.CWComplex.Subcomplex.isZero_relativeCellularChainComplex_X`,
  `Topology.CWComplex.Subcomplex.nonempty_relativeCellularChainComplex_X_iso`: the cases of no
  cell and of one cell outside `A`.
* `Topology.CWComplex.Subcomplex.relativeCellularChainComplex_d_eq_zero`: vanishing of a
  differential of `C_*(X, A)`.
* `UnitAddCircle.cellularChainComplexB_d_one_zero`: the differential of the circle vanishes.
-/

open CategoryTheory Limits Set Metric Topology Topology.RelCWComplex

universe u v

namespace Topology.RelCWComplex

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X)
  {D : Set X} [RelCWComplex C D]

/-- **The cellular boundary of an edge.**  The modules of cellular `1`-chains and `0`-chains of
`cellularChainComplexB R id C` have bases indexed by the `1`-cells and the `0`-cells in which the
differential sends an edge to its end point minus its starting point: if the characteristic map
of the `1`-cell `e` sends the end points `1` and `-1` of the interval `[-1, 1]` to the `0`-cells
`v` and `w`, then `d e = v - w`. -/
theorem exists_bases_cellularChainComplexB_d_one :
    ∃ (b₁ : Module.Basis (cell C 1) R ((cellularChainComplexB R (id : X → X) C).X 1))
      (b₀ : Module.Basis (cell C 0) R ((cellularChainComplexB R (id : X → X) C).X 0)),
      ∀ (e : cell C 1) (v w : cell C 0),
        map 1 e (fun _ => 1) = map 0 v ![] → map 1 e (fun _ => -1) = map 0 w ![] →
          ((cellularChainComplexB R (id : X → X) C).d 1 0).hom (b₁ e) = b₀ v - b₀ w := by
  obtain ⟨b₁, h₁⟩ := exists_basis_cellularChainComplex_id R C 1
  obtain ⟨b₀, h₀⟩ := exists_basis_cellularChainComplex_id R C 0
  refine ⟨b₁, b₀, fun e v w hv hw => ?_⟩
  let χe : C(closedBall (0 : Fin 1 → ℝ) 1, X) :=
    ⟨fun x => map 1 e x, (continuousOn 1 e).domRestrict⟩
  have hpt : ∀ (c : cell C 0) (x : closedBall (0 : Fin 0 → ℝ) 1),
      map 0 c (x : Fin 0 → ℝ) = map 0 c ![] := fun c x =>
    congrArg (map 0 c) (Subsingleton.elim _ _)
  have e1 : b₁ e = cellClass R (id : X → X) C 1 χe := h₁ e χe fun x => rfl
  have ev : b₀ v = cellClass R (id : X → X) C 0 (ContinuousMap.const _ (map 0 v ![])) :=
    h₀ v _ fun x => (hpt v x).symm
  have ew : b₀ w = cellClass R (id : X → X) C 0 (ContinuousMap.const _ (map 0 w ![])) :=
    h₀ w _ fun x => (hpt w x).symm
  have hmem1 : ∀ x : closedBall (0 : Fin 1 → ℝ) 1, χe x ∈ liftedSkeletonLT (id : X → X) C 2 :=
    fun x => closedCell_subset_skeletonLT 1 e ⟨x, x.2, rfl⟩
  have hmem0 : ∀ c : cell C 0, map 0 c ![] ∈ liftedSkeletonLT (id : X → X) C 1 :=
    fun c => closedCell_subset_skeletonLT 0 c ⟨![], by simp, rfl⟩
  have hend1 : χe (stdSimplex.toClosedBall 1 (stdSimplex.vertex 1)) = map 0 v ![] := by
    show map 1 e (stdSimplex.toClosedBall 1 (stdSimplex.vertex 1) : Fin 1 → ℝ) = _
    rw [stdSimplex.coe_toClosedBall_one_vertex_one]
    exact hv
  have hend0 : χe (stdSimplex.toClosedBall 1 (stdSimplex.vertex 0)) = map 0 w ![] := by
    show map 1 e (stdSimplex.toClosedBall 1 (stdSimplex.vertex 0) : Fin 1 → ℝ) = _
    rw [stdSimplex.coe_toClosedBall_one_vertex_zero]
    exact hw
  have hd := cellularChainComplex_d_cellClass_one R (id : X → X) C χe hmem1
    (hend0 ▸ hmem0 w) (hend1 ▸ hmem0 v)
  rw [hend1, hend0, ← e1, ← ev, ← ew] at hd
  exact hd

end Topology.RelCWComplex

namespace Topology.CWComplex.Subcomplex

section Terms

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X}
  [CWComplex C] (A : Subcomplex C)

/-- If every `n`-cell of `X` is a cell of the subcomplex `A`, then `C_n(X, A)` is zero. -/
theorem isZero_relativeCellularChainComplex_X (n : ℕ) (h : ∀ i : cell C n, i ∈ A.I n) :
    IsZero ((relativeCellularChainComplex R A).X n) :=
  haveI := subsingleton_relativeCellularChainComplex_X R A h
  ModuleCat.isZero_of_subsingleton _

/-- A differential of the relative cellular chain complex `C_*(X, A)` vanishes when the
differential of `C_*(X)` between the same degrees does. -/
theorem relativeCellularChainComplex_d_eq_zero (n : ℕ)
    (h : (cellularChainComplexB R (id : X → X) C).d (n + 1) n = 0) :
    (relativeCellularChainComplex R A).d (n + 1) n = 0 := by
  refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_))
  refine (relativeCellularChainComplex_d_mk R A n x).trans ?_
  rw [h]
  exact Submodule.Quotient.mk_zero _

/-- The relative cellular chain complex of a CW complex modulo the whole complex is zero in
every degree. -/
theorem isZero_relativeCellularChainComplex_X_top (C : Set X) [CWComplex C] (n : ℕ) :
    IsZero ((relativeCellularChainComplex R (skeletonLT C ⊤)).X n) :=
  isZero_relativeCellularChainComplex_X R _ n fun i => by
    rw [RelCWComplex.skeletonLT_I]
    exact WithTop.coe_lt_top n

end Terms

section Unit

variable (R : Type u) [CommRing R] {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X}
  [CWComplex C] (A : Subcomplex C)

/-- If exactly one `n`-cell of `X` is not a cell of the subcomplex `A`, then `C_n(X, A)` is
isomorphic to the ring of coefficients. -/
theorem nonempty_relativeCellularChainComplex_X_iso (n : ℕ) (i₀ : cell C n)
    (h : ∀ i : cell C n, i ∉ A.I n ↔ i = i₀) :
    Nonempty ((relativeCellularChainComplex R A).X n ≅ ModuleCat.of R R) := by
  obtain ⟨b, -⟩ := exists_basis_relativeCellularChainComplex R A n
  have : Unique {i : cell C n // i ∉ A.I n} :=
    { default := ⟨i₀, (h i₀).2 rfl⟩
      uniq := fun i => Subtype.ext ((h i.1).1 i.2) }
  exact ⟨(b.repr ≪≫ₗ Finsupp.uniqueLinearEquiv R R default).toModuleIso⟩

end Unit

end Topology.CWComplex.Subcomplex

namespace UnitAddCircle

open Topology.CWComplex.Subcomplex

attribute [local instance] cwComplex

/-- The characteristic map of the edge sends the end point `1` of the interval to the vertex. -/
theorem map_edge_one :
    map (C := (univ : Set UnitAddCircle)) 1 edge (fun _ => 1) =
      map (C := (univ : Set UnitAddCircle)) 0 vertex ![] := by
  rw [map_edge, map_vertex]
  norm_num

/-- The characteristic map of the edge sends the end point `-1` of the interval to the
vertex. -/
theorem map_edge_neg_one :
    map (C := (univ : Set UnitAddCircle)) 1 edge (fun _ => -1) =
      map (C := (univ : Set UnitAddCircle)) 0 vertex ![] := by
  rw [map_edge, map_vertex]
  norm_num

section Terms

variable (R : Type v) [CommRing R]

/-- The differential `C_1 ⟶ C_0` of the cellular chain complex of the circle vanishes. -/
theorem cellularChainComplexB_d_one_zero :
    (cellularChainComplexB R (id : UnitAddCircle → UnitAddCircle) univ).d 1 0 = 0 := by
  obtain ⟨b₁, b₀, h⟩ := exists_bases_cellularChainComplexB_d_one R (univ : Set UnitAddCircle)
  refine ModuleCat.hom_ext (b₁.ext fun e => ?_)
  rw [h e vertex vertex map_edge_one map_edge_neg_one, sub_self]
  rfl

/-- The relative cellular chain complex of the circle modulo any subcomplex is zero in every
degree from `2` on. -/
theorem isZero_relativeCellularChainComplex_X_add_two
    (A : Subcomplex (univ : Set UnitAddCircle)) (n : ℕ) :
    IsZero ((relativeCellularChainComplex R A).X (n + 2)) :=
  isZero_relativeCellularChainComplex_X R A (n + 2) fun i =>
    ((isEmpty_cell_add_two n).false i).elim

/-- Every differential of the relative cellular chain complex of the circle modulo a subcomplex
is zero. -/
theorem relativeCellularChainComplex_d_eq_zero_circle
    (A : Subcomplex (univ : Set UnitAddCircle)) (i j : ℕ) :
    (relativeCellularChainComplex R A).d i j = 0 := by
  by_cases hij : j + 1 = i
  · subst hij
    rcases j with _ | j
    · exact relativeCellularChainComplex_d_eq_zero R A 0 (cellularChainComplexB_d_one_zero R)
    · exact (isZero_relativeCellularChainComplex_X_add_two R A j).eq_of_src _ _
  · exact (relativeCellularChainComplex R A).shape i j hij

/-- The relative cellular chain complex of the circle modulo its vertex is zero in every degree
other than `1`. -/
theorem isZero_relativeCellularChainComplex_X_vertex (n : ℕ) (hn : n ≠ 1) :
    IsZero ((relativeCellularChainComplex R (skeletonLT (univ : Set UnitAddCircle) 1)).X n) :=
  isZero_relativeCellularChainComplex_X R _ n fun i => by
    rcases n with _ | _ | n
    · rw [RelCWComplex.skeletonLT_I]
      change ((0 : ℕ) : ℕ∞) < 1
      norm_num
    · exact absurd rfl hn
    · exact ((isEmpty_cell_add_two n).false i).elim

end Terms

section Unit

variable (R : Type) [CommRing R]

/-- In degree `1` the relative cellular chain complex of the circle modulo its vertex is the ring
of coefficients. -/
theorem nonempty_relativeCellularChainComplex_X_vertex_iso :
    Nonempty ((relativeCellularChainComplex R (skeletonLT (univ : Set UnitAddCircle) 1)).X 1 ≅
      ModuleCat.of R R) :=
  nonempty_relativeCellularChainComplex_X_iso R _ 1 edge fun i => by
    rw [RelCWComplex.skeletonLT_I]
    refine ⟨fun _ => rfl, fun _ h => ?_⟩
    change ((1 : ℕ) : ℕ∞) < 1 at h
    norm_num at h

/-- In degrees `0` and `1` the relative cellular chain complex of the circle modulo the empty
subcomplex is the ring of coefficients. -/
theorem nonempty_relativeCellularChainComplex_X_empty_iso (n : ℕ) (hn : n < 2) :
    Nonempty ((relativeCellularChainComplex R (skeletonLT (univ : Set UnitAddCircle) 0)).X n ≅
      ModuleCat.of R R) := by
  have hI : ∀ (m : ℕ) (i : cell (univ : Set UnitAddCircle) m),
      i ∉ (skeletonLT (univ : Set UnitAddCircle) 0).I m := fun m i => by
    rw [RelCWComplex.skeletonLT_I]
    intro h
    change (m : ℕ∞) < 0 at h
    exact not_lt_zero h
  rcases n with _ | _ | n
  · exact nonempty_relativeCellularChainComplex_X_iso R _ 0 vertex fun i =>
      ⟨fun _ => rfl, fun _ => hI 0 i⟩
  · exact nonempty_relativeCellularChainComplex_X_iso R _ 1 edge fun i =>
      ⟨fun _ => rfl, fun _ => hI 1 i⟩
  · omega

end Unit

end UnitAddCircle
