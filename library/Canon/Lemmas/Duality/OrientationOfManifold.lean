/-
The orientation on chains of an oriented manifold without boundary.
-/
import Canon.Lemmas.Duality.Orientation
import Canon.Lemmas.Manifold.LocalCycleConstancy

/-!
# The orientation on chains of an oriented manifold

An oriented manifold of positive dimension all of whose points are interior is oriented on chains
(`AlgebraicTopology.IsOrientation`) by the chains which represent its orientation.

## Main results

* `Manifold.isOrientation_isLocalCycleAt`.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology Set
open scoped Manifold Topology

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The preferred chart at a point, restricted to the interior of its target. -/
def interiorExtChart (I : ModelWithCorners ℝ E H) (x : M) : OpenPartialHomeomorph M E where
  toFun := extChartAt I x
  invFun := (extChartAt I x).symm
  source := (extChartAt I x).source ∩ extChartAt I x ⁻¹' interior (extChartAt I x).target
  target := interior (extChartAt I x).target
  map_source' _ hy := hy.2
  map_target' q hq := ⟨(extChartAt I x).map_target (interior_subset hq), by
    rw [mem_preimage, (extChartAt I x).right_inv (interior_subset hq)]
    exact hq⟩
  left_inv' _ hy := (extChartAt I x).left_inv hy.1
  right_inv' _ hq := (extChartAt I x).right_inv (interior_subset hq)
  open_source := (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
    isOpen_interior
  open_target := isOpen_interior
  continuousOn_toFun := (continuousOn_extChartAt x).mono inter_subset_left
  continuousOn_invFun := (continuousOn_extChartAt_symm x).mono interior_subset

/-- **An oriented manifold without boundary is oriented on chains.** -/
theorem isOrientation_isLocalCycleAt (o : Orientation I M) {n : ℕ} (hn : finrank ℝ E = n)
    (h0 : n ≠ 0) (hi : ∀ x : M, I.IsInteriorPoint x) :
    IsOrientation fun (z : singularChain M n) x => IsLocalCycleAt o z x := by
  classical
  subst hn
  intro x
  have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, Nat.pos_of_ne_zero h0⟩⟩
  -- a frame with the orientation at `x`, as coordinates
  let v := (finBasis ℝ E).adjustToOrientation (o.toFun x)
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    (v.equiv (EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ).toBasis
      (Equiv.refl _)).toContinuousLinearEquiv
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (o.locally_const x)
  set e := ((interiorExtChart I x).restrOpen O hOo).transHomeomorph L.toHomeomorph
  refine ⟨e, ⟨⟨mem_extChartAt_source x, I.isInteriorPoint_iff.1 (hi x)⟩, hxO⟩, fun y hy z => ?_⟩
  -- one simplex represents both at `y`
  obtain ⟨a, b, N, ha, hb, hdet, -, hpN, hN, -⟩ :=
    exists_affine_simplex_mem_nhds (e.open_target.mem_nhds (e.map_source hy))
  obtain ⟨t₀, ht₀, h₀⟩ := hN _ hpN
  set σ := affineSimplexOn e.continuousOn_symm a ha
  have h1 : IsOrientationCycleAt (⇑e) (Finsupp.single σ 1) y :=
    ⟨e, a, ha, t₀, b, hy, fun _ _ => rfl, ht₀, h₀, hb, hdet, HomologousRel.refl _ _⟩
  let a' : Fin (finrank ℝ E + 1) → E := fun k => L.symm (a k)
  have haff : ∀ t, SingularSimplex.affine a' t = L.symm (SingularSimplex.affine a t) := fun t => by
    simp only [a', SingularSimplex.affine_apply, map_sum, map_smul]
  have ha' : ∀ t, SingularSimplex.affine a' t ∈ interior (extChartAt I x).target := fun t => by
    rw [haff]
    exact (ha t).1
  let w : Basis (Fin (finrank ℝ E)) ℝ E := b.map L.symm.toLinearEquiv
  have hw : w.orientation = o.toFun x := by
    have h : (EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ).toBasis.orientation = b.orientation :=
      (Basis.orientation_eq_iff_det_pos _ b).2 hdet
    rw [Basis.orientation_map, ← h, ← Basis.orientation_map]
    refine (congrArg Basis.orientation ?_).trans
      (Basis.orientation_adjustToOrientation (finBasis ℝ E) (o.toFun x))
    refine Basis.eq_of_apply_eq fun i => ?_
    rw [Basis.map_apply]
    show L.symm _ = v i
    rw [L.symm_apply_eq]
    exact (v.equiv_apply i _ (Equiv.refl _)).symm
  have hy' : (extChartAt I x).symm (L.symm (e y)) = y := e.left_inv hy
  have hloc : IsLocalCycleAt o (Finsupp.single σ 1) y := by
    have hσ : σ = affineSimplexOn ((continuousOn_extChartAt_symm x).mono interior_subset) a' ha' :=
      congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t =>
        (congrArg (extChartAt I x).symm (haff t)).symm)
    rw [hσ, ← hy']
    refine isLocalCycleAt_single_affineSimplexOn_extChartAt_symm o isOpen_interior subset_rfl _ w a'
      (fun i => ?_) ha' 1 (Or.inl ⟨hw, rfl⟩) t₀ ht₀ (by rw [haff, h₀]) ?_
    · rw [Basis.map_apply, hb, map_sub]
      rfl
    · rw [hy']
      exact hO y hy.2
  exact ⟨fun hz => h1.of_homologousRel (hloc.homologousRel rfl (hi y) hz),
    fun hz => hloc.of_homologousRel (h1.homologousRel hz)⟩

end Manifold
