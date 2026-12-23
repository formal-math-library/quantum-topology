/-
A compact connected subset of a surface which is locally an arc is a smooth simple closed curve.
-/
import Canon.Lemmas.SurfaceDiagram.SmoothStrands
import Canon.Lemmas.Topology.LineOrCircle
import Canon.Surface.SmoothMulticurve

/-!
# Compact connected curves in a surface

A compact connected subset of a surface which near each of its points is, in smooth coordinates,
a line is a circle by the topological classification of curves.  Its continuous periodic
parametrisation is made smooth by a change of parameter
(`Skein.SurfaceDiagram.exists_smooth_periodic_parametrisation`).

## Main results

* `Export.exists_periodic_param_of_isArcAt`: the topological parametrisation.
* `Export.isSmoothSimpleClosedCurve_of_isArcAt`: the curve is a smooth simple closed curve.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Export

open Skein Skein.SurfaceDiagram

/-- The coordinate plane. -/
private abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

variable {F : Type*} [TopologicalSpace F]

/-- The point of the first axis with the given coordinate. -/
private def axisPoint (x : ℝ) : Plane := !₂[x, 0]

private theorem contDiff_axisPoint : ContDiff ℝ ∞ axisPoint := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  exacts [contDiff_id, contDiff_const]

private theorem axisPoint_apply_zero {y : Plane} (hy : y 1 = 0) : axisPoint (y 0) = y := by
  ext i
  fin_cases i
  exacts [rfl, hy.symm]

/-- A curve is near each of its points the range of an open embedding of the line. -/
private theorem exists_isOpenEmbedding_of_chart {C : Set F}
    (e : OpenPartialHomeomorph F Plane) (he : ∀ q ∈ e.source, (q ∈ C ↔ e q 1 = 0))
    (p : C) (hp : (p : F) ∈ e.source) : ∃ g : ℝ → C, Topology.IsOpenEmbedding g ∧ p ∈ range g := by
  classical
  have : Nonempty C := ⟨p⟩
  have hmem : ∀ x : ℝ, axisPoint x ∈ e.target → e.symm (axisPoint x) ∈ C := fun x hx => by
    rw [he _ (e.map_target hx), e.right_inv hx]
    rfl
  let d : OpenPartialHomeomorph C ℝ :=
    { toFun := fun q => e q 0
      invFun := fun x => if hx : axisPoint x ∈ e.target then ⟨e.symm (axisPoint x), hmem x hx⟩
        else p
      source := {q | (q : F) ∈ e.source}
      target := {x | axisPoint x ∈ e.target}
      map_source' := fun q hq => by
        show axisPoint (e q 0) ∈ e.target
        rw [axisPoint_apply_zero ((he _ hq).1 q.2)]
        exact e.map_source hq
      map_target' := fun x hx => by
        show (((if hx : axisPoint x ∈ e.target then ⟨e.symm (axisPoint x), hmem x hx⟩
          else p) : C) : F) ∈ e.source
        rw [dif_pos (show axisPoint x ∈ e.target from hx)]
        exact e.map_target hx
      left_inv' := fun q hq => by
        have h0 := axisPoint_apply_zero ((he _ hq).1 q.2)
        have h1 : axisPoint (e q 0) ∈ e.target := by rw [h0]; exact e.map_source hq
        simp only [dif_pos h1]
        apply Subtype.ext
        show e.symm (axisPoint (e q 0)) = q
        rw [h0, e.left_inv hq]
      right_inv' := fun x hx => by
        simp only [dif_pos (show axisPoint x ∈ e.target from hx)]
        rw [e.right_inv hx]
        rfl
      open_source := e.open_source.preimage continuous_subtype_val
      open_target := e.open_target.preimage contDiff_axisPoint.continuous
      continuousOn_toFun := by
        exact (EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn
          (e.continuousOn.comp continuous_subtype_val.continuousOn fun _ hq => hq)
      continuousOn_invFun := by
        rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
        refine (e.continuousOn_symm.comp contDiff_axisPoint.continuous.continuousOn
          fun _ hx => hx).congr fun x hx => ?_
        simp only [Function.comp_apply, dif_pos (show axisPoint x ∈ e.target from hx)] }
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 d.open_target (d p) (d.map_source hp)
  let ν : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.univBall (d p) r
  have hνs : ν.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hνt : ν.target = Metric.ball (d p) r := OpenPartialHomeomorph.univBall_target _ hr
  have hks : (ν.trans d.symm).source = univ := by
    refine eq_univ_of_forall fun t => ⟨?_, hrT ?_⟩
    · show t ∈ ν.source
      rw [hνs]; trivial
    · rw [← hνt]
      exact ν.map_source (by rw [hνs]; trivial)
  refine ⟨ν.trans d.symm, (ν.trans d.symm).isOpenEmbedding hks, 0, ?_⟩
  show d.symm (ν 0) = p
  rw [OpenPartialHomeomorph.univBall_apply_zero, d.left_inv hp]

/-- **A compact connected curve is a circle**: it has a continuous parametrisation of period `1`
which is injective modulo the period. -/
theorem exists_periodic_param_of_isArcAt [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
    {C : Set F} (hC : IsCompact C) (hconn : IsConnected C) (h : ∀ p ∈ C, IsArcAt C p) :
    ∃ g : ℝ → F, Continuous g ∧ (∀ u, g (u + 1) = g u) ∧
      (∀ u v, g u = g v → ∃ k : ℤ, v = u + k) ∧ range g = C := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have : ConnectedSpace C := Subtype.connectedSpace hconn
  have harc : ∀ p : C, ∃ g : ℝ → C, Topology.IsOpenEmbedding g ∧ p ∈ range g := fun p => by
    obtain ⟨e, -, hp, -, hK⟩ := h p p.2
    exact exists_isOpenEmbedding_of_chart e ((image_inter_source_eq_iff e _ _).1 hK) p hp
  choose g hg hgp using harc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p => range (g p))
    (fun p => (hg p).isOpen_range) fun p _ => mem_iUnion.2 ⟨p, hgp p⟩
  have : ∀ p : t, SecondCountableTopology (range (g p)) := fun p =>
    (hg p).isEmbedding.toHomeomorph.symm.isEmbedding.isInducing.secondCountableTopology
  have : SecondCountableTopology C :=
    TopologicalSpace.secondCountableTopology_of_countable_cover (fun p : t => (hg p).isOpen_range)
      (eq_univ_of_forall fun x => by
        obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
        exact mem_iUnion.2 ⟨⟨p, hp⟩, hx⟩)
  rcases OpenArc.nonempty_homeomorph_real_or_circle (fun p => ⟨g p, hg p, hgp p⟩) with hφ | hφ
  · obtain ⟨φ⟩ := hφ
    exact absurd φ.compactSpace (not_compactSpace_iff.2 inferInstance)
  obtain ⟨φ⟩ := hφ
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨fun u => (φ.symm (Circle.exp (2 * Real.pi * u)) : F),
    continuous_subtype_val.comp (φ.symm.continuous.comp (Circle.exp.continuous.comp (by fun_prop))),
    fun u => ?_, fun u v huv => ?_, ?_⟩
  · show ((φ.symm (Circle.exp (2 * Real.pi * (u + 1))) : C) : F) = _
    rw [mul_add, mul_one, Circle.periodic_exp]
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (φ.symm.injective (Subtype.ext huv))
    refine ⟨-m, ?_⟩
    push_cast
    nlinarith
  · ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact Subtype.coe_prop _
    · intro hx
      obtain ⟨a, ha⟩ := Circle.exp_surjective (φ ⟨x, hx⟩)
      refine ⟨a / (2 * Real.pi), ?_⟩
      show ((φ.symm (Circle.exp (2 * Real.pi * (a / (2 * Real.pi)))) : C) : F) = x
      rw [mul_div_cancel₀ _ hpi.ne', ha, φ.symm_apply_apply]

/-- **A compact connected curve in a surface is a smooth simple closed curve.**  If the compact
connected subset `C` is near each of its points a line in smooth coordinates, it is the image of
a periodic immersion of the line which is injective modulo the period. -/
theorem isSmoothSimpleClosedCurve_of_isArcAt [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {C : Set F} (hC : IsCompact C) (hconn : IsConnected C)
    (h : ∀ p ∈ C, IsArcAt C p) : Surface.IsSmoothSimpleClosedCurve C := by
  obtain ⟨g, hgc, hg1, hginj, hgr⟩ := exists_periodic_param_of_isArcAt hC hconn h
  have hgC : ∀ u, g u ∈ C := fun u => hgr ▸ mem_range_self u
  obtain ⟨τ, -, hτ, hsm, hne⟩ := exists_smooth_periodic_parametrisation hgc hg1 fun t =>
    ⟨C, h _ (hgC t), Ioo (t - 1 / 2) (t + 1 / 2), Ioo_mem_nhds (by linarith) (by linarith),
      fun u hu v hv huv => by
        obtain ⟨k, rfl⟩ := hginj u v huv
        have h1 : |(k : ℝ)| < 1 := by
          rw [abs_lt]
          constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
        have hk : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
        rw [hk, Int.cast_zero, add_zero],
      fun u _ => hgC u⟩
  refine ⟨fun t => g (τ t), hsm, fun t => ?_, fun t => ?_, fun t t' ht => ?_,
    fun t => isInteriorPoint_of_isArcAt (h _ (hgC _)), ?_⟩
  · simpa [hg1] using congrArg g (hτ t 1)
  · let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => g (τ t)) t
    have hL : L 1 ≠ 0 := fun h1 => hne t (ContinuousLinearMap.ext_ring h1)
    exact (injective_iff_map_eq_zero L).2 fun a ha => (smul_eq_zero.1
      (show a • L 1 = 0 by rw [← map_smul, smul_eq_mul, mul_one, ha])).resolve_right hL
  · obtain ⟨k, hk⟩ := hginj _ _ ht
    exact ⟨k, τ.injective (hk.trans (hτ t k).symm)⟩
  · rw [← hgr]
    exact τ.surjective.range_comp g

end Export
