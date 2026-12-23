/-
Euler chains and the connected components of a finite CW complex.
-/
import Canon.Lemmas.CWComplex.LocallyPathConnected
import Canon.Lemmas.EulerStructure.Quotient

/-!
# Euler chains and connected components

Let `X` be a finite CW complex (a Mathlib CW structure on `Set.univ`).  Turaev's criterion says
that `X` has an Euler structure exactly when the Euler characteristic of every connected
component of `X` vanishes.  The Euler characteristic of a component is the alternating number
of the cells of `X` that lie in it; a cell lies in the component of a point `x` when its centre
does, because the cells are connected.

## Main results

* `Topology.CWComplex.EulerChain.signedCellSum_ite_joined`: for an Euler chain, the alternating
  number of the cells whose point is joined to a given point vanishes.
* `Topology.CWComplex.nonempty_eulerChain_iff_forall_joined`: a finite CW complex carries an
  Euler chain exactly when, for every point `x`, the alternating number of the cells whose
  centre is joined to `x` by a path vanishes.
* `Topology.CWComplex.nonempty_eulerChain_iff_forall_connectedComponent`,
  `Topology.CWComplex.nonempty_eulerStructure_iff_forall_connectedComponent`: the same for the
  cells with centre in the connected component of `x`, in a Hausdorff space.
-/

universe u

open CategoryTheory AlgebraicTopology

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- Two points joined by a path are the vertices `0` and `1` of a singular 1-simplex. -/
theorem exists_simplex_of_joined {a b : X} (h : Joined a b) :
    ∃ γ : C(stdSimplex ℝ (Fin 2), X),
      γ (stdSimplex.vertex 0) = a ∧ γ (stdSimplex.vertex 1) = b := by
  obtain ⟨P⟩ := h
  refine ⟨⟨fun s => P (stdSimplexHomeomorphUnitInterval s), by fun_prop⟩, ?_, ?_⟩
  · show P (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0)) = a
    rw [show stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0) = 0 from rfl, P.source]
  · show P (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1)) = b
    rw [show stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1) = 1 from rfl, P.target]

/-- The two end points of a singular 1-simplex are joined by a path. -/
theorem joined_vertex_zero_vertex_one (σ : C(stdSimplex ℝ (Fin 2), X)) :
    Joined (σ (stdSimplex.vertex 0)) (σ (stdSimplex.vertex 1)) := by
  have : PathConnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_stdSimplex ℝ (Fin 2)).isPathConnected
      ⟨_, (stdSimplex.vertex 0 : stdSimplex ℝ (Fin 2)).2⟩)
  exact ⟨(PathConnectedSpace.somePath (stdSimplex.vertex 0 : stdSimplex ℝ (Fin 2))
    (stdSimplex.vertex 1)).map σ.continuous⟩

/-- **The augmentation of a path component.**  For a point `x` of a space there is a linear
functional on singular 0-chains which takes the value `1` on the points joined to `x` by a
path and `0` on the other points, and vanishes on boundaries. -/
theorem exists_augmentation_joined (x : X) :
    ∃ φ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X 0 →ₗ[ℤ] ℤ,
      (∀ (y : X) [Decidable (Joined x y)],
        φ (simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) y)) =
          if Joined x y then 1 else 0) ∧
      ∀ c, φ (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom c) = 0 := by
  classical
  obtain ⟨φ, hφ⟩ := exists_linearMap_simplexChain (X := X) (n := 0)
    (fun ρ => if Joined x (ρ (stdSimplex.vertex 0)) then 1 else 0)
  have hφc : ∀ (y : X) [Decidable (Joined x y)],
      φ (simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) y)) =
        if Joined x y then 1 else 0 := by
    intro y _
    rw [hφ]
    exact if_congr Iff.rfl rfl rfl
  refine ⟨φ, hφc, fun c => ?_⟩
  have h : φ.comp ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom = 0 := by
    refine singularChain_linearMap_ext (R := ℤ) (X := X) (n := 1) (M := ℤ) fun σ => ?_
    have h1 : singularSimplexChain ℤ σ = simplexChain
        (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op (SimplexCategory.mk 1)) σ) := by
      rw [simplexChain_eq_singularSimplexChain, Equiv.symm_apply_apply]
    have hj := joined_vertex_zero_vertex_one
      (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op (SimplexCategory.mk 1)) σ)
    rw [h1, LinearMap.comp_apply, d_simplexChain_one, map_sub, hφc, hφc,
      if_congr ⟨fun h => h.trans hj.symm, fun h => h.trans hj⟩ rfl rfl, sub_self]
    rfl
  exact LinearMap.congr_fun h c

end AlgebraicTopology

namespace Topology.CWComplex

variable {X : Type u} [TopologicalSpace X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)]

/-- For an Euler chain of a finite CW complex and a point `x`, the alternating number of the
cells whose point is joined to `x` by a path vanishes: the Euler characteristic of the path
component of `x` is zero. -/
theorem EulerChain.signedCellSum_ite_joined (ξ : EulerChain X) (x : X)
    [DecidablePred fun c : Σ n, cell (Set.univ : Set X) n => Joined x (ξ.point c)] :
    signedCellSum (fun c : Σ n, cell (Set.univ : Set X) n =>
      if Joined x (ξ.point c) then (1 : ℤ) else 0) = 0 := by
  obtain ⟨φ, h1, h2⟩ := exists_augmentation_joined x
  have h := h2 ξ.chain
  rw [ξ.d_chain, ← AddMonoidHom.coe_coe, map_signedCellSum] at h
  exact (congrArg signedCellSum (funext fun c => (h1 (ξ.point c)).symm)).trans h

omit fin in
/-- The point of an Euler chain in a cell is joined to the centre of the cell by a path. -/
theorem joined_map_zero_of_mem_openCell {c : Σ n, cell (Set.univ : Set X) n} {y : X}
    (hy : y ∈ openCell c.1 c.2) : Joined (map (C := (Set.univ : Set X)) c.1 c.2 0) y := by
  have := RelCWComplex.contractibleSpace_openCell (C := (Set.univ : Set X)) c.1 c.2
  obtain ⟨γ, -, h0, h1⟩ := exists_simplex_joining (openCell c.1 c.2)
    (⟨0, Metric.mem_ball_self one_pos, rfl⟩ :
      map (C := (Set.univ : Set X)) c.1 c.2 0 ∈ openCell c.1 c.2) hy
  exact h0 ▸ h1 ▸ joined_vertex_zero_vertex_one γ

/-- If the cells of a finite CW complex are distributed into classes, each of them with
alternating number of cells zero, then the alternating sum over the cells of a family which is
constant on every class vanishes. -/
theorem signedCellSum_comp_eq_zero {M κ : Type*} [AddCommGroup M] [DecidableEq κ]
    (r : (Σ n, cell (Set.univ : Set X) n) → κ) (g : κ → M)
    (h : ∀ c₀, signedCellSum (fun c : Σ n, cell (Set.univ : Set X) n =>
      if r c = r c₀ then (1 : ℤ) else 0) = 0) :
    signedCellSum (fun c => g (r c)) = 0 := by
  have hfin : _root_.Finite (Σ n, cell (Set.univ : Set X) n) :=
    RelCWComplex.finite_cells_of_finite
  have := Fintype.ofFinite (Σ n, cell (Set.univ : Set X) n)
  rw [signedCellSum_eq_finsum, finsum_eq_sum_of_fintype,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image r) (g := r)
      (fun c _ => Finset.mem_image_of_mem r (Finset.mem_univ c))]
  refine Finset.sum_eq_zero fun y hy => ?_
  obtain ⟨c₀, -, rfl⟩ := Finset.mem_image.1 hy
  have h1 : ∑ c ∈ Finset.univ.filter (fun c => r c = r c₀), (-1 : ℤ) ^ c.1 = 0 := by
    have h2 := h c₀
    rw [signedCellSum_eq_finsum, finsum_eq_sum_of_fintype] at h2
    rw [Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) h2
    split_ifs <;> simp
  refine Eq.trans (Finset.sum_congr rfl fun c hc => ?_)
    ((Finset.sum_smul (s := Finset.univ.filter fun c => r c = r c₀)
      (f := fun c : Σ n, cell (Set.univ : Set X) n => (-1 : ℤ) ^ c.1)
      (x := g (r c₀))).symm.trans
        ((congrArg (fun a : ℤ => a • g (r c₀)) h1).trans (zero_smul ℤ _)))
  rw [(Finset.mem_filter.1 hc).2]

/-- **Euler chains and path components.**  A finite CW complex carries an Euler chain exactly
when, for every point `x`, the alternating number of the cells whose centre is joined to `x`
by a path vanishes, that is when the Euler characteristic of every path component is zero.
The chain is a union of spiders, one in every path component, with arcs from one point of the
component to the centres of its cells. -/
theorem nonempty_eulerChain_iff_forall_joined
    [∀ x : X, DecidablePred fun c : Σ n, cell (Set.univ : Set X) n =>
      Joined x (map (C := (Set.univ : Set X)) c.1 c.2 0)] :
    Nonempty (EulerChain X) ↔ ∀ x : X,
      signedCellSum (fun c : Σ n, cell (Set.univ : Set X) n =>
        if Joined x (map (C := (Set.univ : Set X)) c.1 c.2 0) then (1 : ℤ) else 0) = 0 := by
  classical
  constructor
  · rintro ⟨ξ⟩ x
    refine Eq.trans (congrArg signedCellSum (funext fun c => ?_)) (ξ.signedCellSum_ite_joined x)
    have hj := joined_map_zero_of_mem_openCell (ξ.point_mem c)
    exact if_congr ⟨fun h => h.trans hj, fun h => h.trans hj.symm⟩ rfl rfl
  · intro hχ
    -- a point in the path component of every cell, the same for the cells of one component
    let r : (Σ n, cell (Set.univ : Set X) n) → X := fun c =>
      Quotient.out (Quotient.mk (pathSetoid X) (map (C := (Set.univ : Set X)) c.1 c.2 0))
    have hr : ∀ c, Joined (r c) (map (C := (Set.univ : Set X)) c.1 c.2 0) := fun c =>
      Quotient.mk_out (s := pathSetoid X) _
    have hr' : ∀ c c',
        Joined (r c) (map (C := (Set.univ : Set X)) c'.1 c'.2 0) ↔ r c' = r c := by
      intro c c'
      constructor
      · intro h
        exact congrArg Quotient.out
          (Quotient.sound (s := pathSetoid X) ((hr c).symm.trans h).symm)
      · intro h
        exact h ▸ hr c'
    choose σ hσ0 hσ1 using fun c => exists_simplex_of_joined (hr c)
    refine ⟨{ chain := signedCellSum fun c => simplexChain (σ c)
              point := fun c => map (C := (Set.univ : Set X)) c.1 c.2 0
              point_mem := fun c => ⟨0, Metric.mem_ball_self one_pos, rfl⟩
              d_chain := ?_ }⟩
    rw [d_signedCellSum_simplexChain]
    have h0 : signedCellSum (fun c : Σ n, cell (Set.univ : Set X) n => simplexChain
        (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (σ c (stdSimplex.vertex 0)))) = 0 := by
      refine Eq.trans (congrArg signedCellSum (funext fun c => ?_))
        (signedCellSum_comp_eq_zero r
          (fun y => simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) y)) fun c₀ => ?_)
      · rw [hσ0]
      · refine Eq.trans (congrArg signedCellSum (funext fun c => ?_)) (hχ (r c₀))
        exact if_congr (hr' c₀ c).symm rfl rfl
    rw [h0, sub_zero]
    congr 1
    funext c
    rw [hσ1]

/-- **Turaev's criterion for Euler chains.**  A finite CW complex in a Hausdorff space carries
an Euler chain exactly when, for every point `x`, the alternating number of the cells with
centre in the connected component of `x` vanishes: the Euler characteristic of every connected
component is zero. -/
theorem nonempty_eulerChain_iff_forall_connectedComponent [T2Space X]
    [∀ x : X, DecidablePred fun c : Σ n, cell (Set.univ : Set X) n =>
      map (C := (Set.univ : Set X)) c.1 c.2 0 ∈ connectedComponent x] :
    Nonempty (EulerChain X) ↔ ∀ x : X,
      signedCellSum (fun c : Σ n, cell (Set.univ : Set X) n =>
        if map (C := (Set.univ : Set X)) c.1 c.2 0 ∈ connectedComponent x then (1 : ℤ)
          else 0) = 0 := by
  classical
  have := locallyPathConnectedSpace X
  refine nonempty_eulerChain_iff_forall_joined.trans (forall_congr' fun x => ?_)
  have h : ∀ c : Σ n, cell (Set.univ : Set X) n,
      Joined x (map (C := (Set.univ : Set X)) c.1 c.2 0) ↔
        map (C := (Set.univ : Set X)) c.1 c.2 0 ∈ connectedComponent x := by
    intro c
    rw [← pathComponent_eq_connectedComponent x]
    exact Iff.rfl
  refine Eq.congr_left (congrArg signedCellSum (funext fun c => ?_))
  exact if_congr (h c) rfl rfl

/-- **Turaev's criterion for Euler structures.**  The set of Euler structures of a finite CW
complex in a Hausdorff space is non-void exactly when, for every point `x`, the alternating
number of the cells with centre in the connected component of `x` vanishes: the Euler
characteristic of every connected component is zero. -/
theorem nonempty_eulerStructure_iff_forall_connectedComponent [T2Space X]
    [∀ x : X, DecidablePred fun c : Σ n, cell (Set.univ : Set X) n =>
      map (C := (Set.univ : Set X)) c.1 c.2 0 ∈ connectedComponent x] :
    Nonempty (EulerStructure X) ↔ ∀ x : X,
      signedCellSum (fun c : Σ n, cell (Set.univ : Set X) n =>
        if map (C := (Set.univ : Set X)) c.1 c.2 0 ∈ connectedComponent x then (1 : ℤ)
          else 0) = 0 :=
  Iff.trans ⟨fun ⟨e⟩ => Quot.inductionOn e fun ξ => ⟨ξ⟩, fun ⟨ξ⟩ => ⟨EulerStructure.mk ξ⟩⟩
    nonempty_eulerChain_iff_forall_connectedComponent

end Topology.CWComplex
