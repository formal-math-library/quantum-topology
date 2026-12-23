/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.System
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.JoinOriented
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.Oriented
import Canon.Lemmas.TopManifold.CollarInterior

/-!
# Systems oriented by comparison at one point

The interior of a compact connected manifold with boundary is connected, so a system whose free
faces lie on the boundary is oriented as soon as its chain is a local cycle of the orientation at
one interior point.  At an inner point a tetrahedron may be shrunk about the point, and two
tetrahedra homotopic through maps whose boundaries avoid a point are homologous relative to its
complement, so the local cycle can be computed in any neighbourhood of the point.

## Main definitions

* `FieldTheoryResults.CutOrientation.shrink`: the standard simplex shrunk about a point.

## Main results

* `FieldTheoryResults.CutOrientation.isOriented_of_isLocalCycleAt`: orientation from one local cycle.
* `FieldTheoryResults.CutOrientation.homologousRel_shrink`: a tetrahedron shrunk about an inner point.
-/

open Set Function Filter AlgebraicTopology
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace FieldTheoryResults.CutOrientation

open DefectTQFT DefectTQFT.TetraSystem

/-- **The standard simplex shrunk about a point** by a factor between zero and one. -/
def shrink (y : stdSimplex ℝ (Fin 4)) (r : unitInterval) :
    C(stdSimplex ℝ (Fin 4), stdSimplex ℝ (Fin 4)) :=
  ⟨fun z => ⟨(1 - (r : ℝ)) • (y : Fin 4 → ℝ) + (r : ℝ) • (z : Fin 4 → ℝ),
      convex_stdSimplex ℝ (Fin 4) y.2 z.2 (sub_nonneg.2 r.2.2) r.2.1 (by ring)⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

/-- A coordinate of a point of the shrunk simplex. -/
theorem shrink_apply (y : stdSimplex ℝ (Fin 4)) (r : unitInterval) (z : stdSimplex ℝ (Fin 4))
    (i : Fin 4) : shrink y r z i = (1 - (r : ℝ)) * y i + (r : ℝ) * z i :=
  rfl

/-- The shrunk simplex moves continuously with the factor. -/
theorem continuous_shrink (y : stdSimplex ℝ (Fin 4)) :
    Continuous fun p : unitInterval × stdSimplex ℝ (Fin 4) => shrink y p.1 p.2 :=
  Continuous.subtype_mk (by fun_prop) _

/-- The simplex shrunk by one is the simplex. -/
theorem shrink_one (y : stdSimplex ℝ (Fin 4)) : shrink y 1 = ContinuousMap.id _ :=
  ContinuousMap.ext fun z => Subtype.ext (funext fun i => by
    show shrink y 1 z i = z i
    simp [shrink_apply])

/-- Only the point itself is shrunk onto the point, unless the factor is zero. -/
theorem eq_of_shrink_eq {y z : stdSimplex ℝ (Fin 4)} {r : unitInterval} (hr : 0 < (r : ℝ))
    (h : shrink y r z = y) : z = y :=
  Subtype.ext (funext fun i => by
    show z i = y i
    have e : shrink y r z i = y i := by rw [h]
    rw [shrink_apply] at e
    exact mul_left_cancel₀ hr.ne' (by linarith))

/-- A small shrunk simplex lies in a given neighbourhood of the point. -/
theorem exists_shrink_mem {y : stdSimplex ℝ (Fin 4)} {V : Set (stdSimplex ℝ (Fin 4))}
    (hV : V ∈ 𝓝 y) : ∃ r : unitInterval, 0 < (r : ℝ) ∧ ∀ z, shrink y r z ∈ V := by
  obtain ⟨O, hOV, hO, hyO⟩ := mem_nhds_iff.1 hV
  have h0 : ∀ z, shrink y 0 z = y := fun z => Subtype.ext (funext fun i => by
    show shrink y 0 z i = y i
    simp [shrink_apply])
  obtain ⟨u, v, hu, -, h0u, huv, hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : unitInterval))) (isCompact_univ (X := stdSimplex ℝ (Fin 4)))
    (hO.preimage (continuous_shrink y)) (by
      rintro ⟨r, z⟩ ⟨rfl, -⟩
      show shrink y 0 z ∈ O
      rw [h0]
      exact hyO)
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  have hm : 0 < min (e / 2) 1 := lt_min (half_pos he) one_pos
  refine ⟨⟨min (e / 2) 1, hm.le, min_le_right _ _⟩, hm,
    fun z => hOV (hsub (mk_mem_prod (hball ?_) (huv (mem_univ z))))⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  show |min (e / 2) 1 - 0| < e
  rw [sub_zero, abs_of_pos hm]
  linarith [min_le_left (e / 2) 1]

section System

variable {M : Type} [TopologicalSpace M] {A : Set M}

/-- An inner point of a tetrahedron in the coordinates of the model. -/
private theorem exists_model_point {T : TetraSystem M A} (t : Fin T.card)
    {y : stdSimplex ℝ (Fin 4)} (hy : ∀ i, 0 < y i) :
    ∃ p ∈ DualModel.openTetrahedron, DualModel.bary p = y ∧ T.chart t p = T.cell t y := by
  refine ⟨∑ i, y i • DualModel.vertex i, fun i => ?_,
    DualModel.bary_combination _ (stdSimplex.sum_eq_one y), ?_⟩
  · rw [DualModel.bary_combination _ (stdSimplex.sum_eq_one y)]
    exact hy i
  · rw [T.chart_of_mem ((DualModel.bary_combination _ (stdSimplex.sum_eq_one y)).symm ▸ y.2)]
    exact congrArg (T.cell t) (Subtype.ext
      (DualModel.bary_combination _ (stdSimplex.sum_eq_one y)))

/-- An inner point of a tetrahedron is the image of itself alone in that tetrahedron and of no
point of another one. -/
private theorem eq_of_cell_eq {T : TetraSystem M A} {t t' : Fin T.card}
    {y z : stdSimplex ℝ (Fin 4)} (hy : ∀ i, 0 < y i) (h : T.cell t' z = T.cell t y) :
    t' = t ∧ z = y := by
  obtain ⟨p, hp, hb, hc⟩ := exists_model_point (T := T) t hy
  obtain ⟨e, e'⟩ := T.eq_of_cell_eq_chart hp (h.trans hc.symm)
  exact ⟨e, Subtype.ext (e'.trans hb)⟩

/-- At an inner point the chain of a system is the tetrahedron there with its sign. -/
theorem homologousRel_chain_cell (T : TetraSystem M A) (t : Fin T.card)
    {y : stdSimplex ℝ (Fin 4)} (hy : ∀ i, 0 < y i) :
    HomologousRel {T.cell t y}ᶜ T.chain (Finsupp.single (SingularSimplex.ofMap (T.cell t))
      (if T.positive t then (-1 : ℤ) else 1)) := by
  obtain ⟨p, hp, -, hc⟩ := exists_model_point (T := T) t hy
  exact hc ▸ T.homologousRel_chain t hp

/-- Two tetrahedra homotopic through maps whose boundaries avoid a point are homologous relative
to the complement of the point. -/
theorem homologousRel_of_homotopy {x : M} (H : C(unitInterval × stdSimplex ℝ (Fin 4), M))
    (hx : ∀ s z, (∃ i, z i = 0) → H (s, z) ≠ x) (f g : C(stdSimplex ℝ (Fin 4), M))
    (hf : ∀ z, H (0, z) = f z) (hg : ∀ z, H (1, z) = g z) (c : ℤ) :
    HomologousRel {x}ᶜ (Finsupp.single (SingularSimplex.ofMap f) c)
      (Finsupp.single (SingularSimplex.ofMap g) c) := by
  let K : C(stdSimplex ℝ (Fin 4) × unitInterval, M) := ⟨fun q => H (q.2, q.1), by fun_prop⟩
  obtain ⟨w, u, hu, hw⟩ := exists_boundary_eq_sub_of_homotopy ({x}ᶜ : Set M) K
    fun z hz s => hx s z hz
  have e₀ : K.comp ⟨fun z => (z, 0), by fun_prop⟩ = f := ContinuousMap.ext hf
  have e₁ : K.comp ⟨fun z => (z, 1), by fun_prop⟩ = g := ContinuousMap.ext hg
  rw [e₀, e₁] at hw
  have h : HomologousRel {x}ᶜ (Finsupp.single (SingularSimplex.ofMap f) (1 : ℤ))
      (Finsupp.single (SingularSimplex.ofMap g) 1) := ⟨w, u, hu, hw⟩
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using h.zsmul c

/-- **At an inner point a tetrahedron may be shrunk** about the point. -/
theorem homologousRel_shrink (T : TetraSystem M A) (t : Fin T.card)
    {y : stdSimplex ℝ (Fin 4)} (hy : ∀ i, 0 < y i) {r : unitInterval} (hr : 0 < (r : ℝ))
    (c : ℤ) :
    HomologousRel {T.cell t y}ᶜ (Finsupp.single (SingularSimplex.ofMap (T.cell t)) c)
      (Finsupp.single (SingularSimplex.ofMap ((T.cell t).comp (shrink y r))) c) := by
  let τ : C(unitInterval, unitInterval) :=
    ⟨fun s => ⟨(1 - (s : ℝ)) + (s : ℝ) * r,
      by nlinarith [s.2.1, s.2.2, r.2.1], by nlinarith [s.2.1, s.2.2, r.2.2]⟩, by fun_prop⟩
  refine homologousRel_of_homotopy ⟨fun q => T.cell t (shrink y (τ q.1) q.2),
    (T.cell t).continuous.comp ((continuous_shrink y).comp
      ((τ.continuous.comp continuous_fst).prodMk continuous_snd))⟩ (fun s z hz he => ?_)
    _ _ (fun z => ?_) (fun z => ?_) c
  · have hτ : 0 < (τ s : ℝ) := by
      show 0 < (1 - (s : ℝ)) + (s : ℝ) * r
      nlinarith [s.2.1, s.2.2, r.2.2]
    obtain ⟨i, hi⟩ := hz
    change T.cell t (shrink y (τ s) z) = _ at he
    rw [eq_of_shrink_eq hτ (eq_of_cell_eq hy he).2] at hi
    exact (hy i).ne' hi
  · have e : τ 0 = 1 := Subtype.ext (by show (1 - (0 : ℝ)) + (0 : ℝ) * r = 1; ring)
    show T.cell t (shrink y (τ 0) z) = T.cell t z
    rw [e, shrink_one, ContinuousMap.id_apply]
  · have e : τ 1 = r := Subtype.ext (by show (1 - (1 : ℝ)) + (1 : ℝ) * r = r; ring)
    show T.cell t (shrink y (τ 1) z) = _
    rw [e]
    rfl

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {o : Manifold.Orientation (𝓡∂ 3) M}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The interior of a compact connected manifold with boundary is connected. -/
theorem isPreconnected_interior [T2Space M] [CompactSpace M] [ConnectedSpace M] :
    IsPreconnected ((𝓡∂ 3).interior M) := by
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.isTopologicalManifold_of_compactSpace fun x => ⟨chartAt _ x, mem_chart_source _ x⟩
  rw [← ModelWithCorners.compl_boundary, ← TopManifold.boundary_eq_modelBoundary]
  exact TopManifold.isPreconnected_compl_boundary hM

variable {U : TetraSystem M ((𝓡∂ 3).boundary M)}

/-- **A system is oriented by one local cycle** on a compact connected manifold. -/
theorem isOriented_of_isLocalCycleAt [T2Space M] [CompactSpace M] [ConnectedSpace M] {x : M}
    (hx : x ∈ (𝓡∂ 3).interior M) (h : Manifold.IsLocalCycleAt o U.chain x) :
    U.IsOriented o :=
  RimSystem.isOriented_of_isLocalCycleAt rfl isPreconnected_interior hx h

end System

end FieldTheoryResults.CutOrientation

end
