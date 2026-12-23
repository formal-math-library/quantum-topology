/-
Orientation preserving homeomorphisms of oriented manifolds in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.LocalDegree
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Topology.LocalDegreeBall
import Canon.Manifold.OrientedHomeomorphic
import Canon.Other.Proofs.Manifold.OrientedHomeomorph

/-!
# Orientation preserving homeomorphisms in the two parts of the library

`Manifold.Orientation.HomeomorphPreserves` deforms the expression of a homeomorphism in charts
to an affine map; `Canon.IsTopologicallyOrientationPreserving` asks that the chart expression,
corrected by a linear isomorphism, have local degree one.  On manifolds modelled on Euclidean
space, with or without boundary or corners, they are the same condition.

## Main results

* `Manifold.Orientation.homeomorphPreserves_toOther_iff`: the equivalence.
-/

open Metric Filter Set Module
open scoped Manifold Topology

noncomputable section

namespace Bridge

variable {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {p : EuclideanSpace ℝ (Fin n)}

/-- A map of local degree one is deformed to the translation on a whole ball, the centre included,
through maps under which only the centre goes to the origin: the given deformation is rescaled to
the interpolated length. -/
theorem exists_ball_homotopy (hg : IsOrientationPreservingAt g p) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ K : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => K q.1 q.2)
        (Icc (0 : ℝ) 1 ×ˢ ball p ε) ∧
      (∀ v ∈ ball p ε, K 0 v = g v - g p) ∧ (∀ v ∈ ball p ε, K 1 v = v - p) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ ball p ε, K t v = 0 ↔ v = p := by
  obtain ⟨ε, hε, K, hK, hK01, hK0⟩ := hg.exists_ball_homotopy
  exact ⟨ε, hε, fun t v => K (t, v), hK, fun v hv => (hK01 v hv).1, fun v hv => (hK01 v hv).2, hK0⟩

end Bridge

namespace Manifold

variable {n : ℕ} {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- A homeomorphism preserves orientation through a deformation in charts exactly when its chart
expressions, corrected by linear isomorphisms of the tangent orientations, have local degree one
at the interior points. -/
theorem Orientation.homeomorphPreserves_toOther_iff (o : Orientation I M) (o' : Orientation I' M')
    (h : M ≃ₜ M') :
    Canon.IsTopologicallyOrientationPreserving o.toOther o'.toOther h ↔
      o.HomeomorphPreserves o' h := by
  have key : ∀ (x : M) (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)),
      I.IsInteriorPoint x →
      (∀ᶠ v in 𝓝 (extChartAt I x x), v ∈ (extChartAt I x).target ∧
        h ((extChartAt I x).symm v) ∈ (extChartAt I' (h x)).source) ∧
      ∀ᶠ v in 𝓝 (extChartAt I x x), ContinuousAt
        (fun v => L.symm (extChartAt I' (h x) (h ((extChartAt I x).symm v)))) v := by
    intro x L hx
    have hT : interior (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
      isOpen_interior.mem_nhds (ModelWithCorners.isInteriorPoint_iff.1 hx)
    have hcs : ∀ v ∈ interior (extChartAt I x).target,
        ContinuousAt (extChartAt I x).symm v := fun v hv =>
      (continuousOn_extChartAt_symm x).continuousAt (mem_interior_iff_mem_nhds.1 hv)
    have hS : ∀ᶠ v in 𝓝 (extChartAt I x x),
        h ((extChartAt I x).symm v) ∈ (extChartAt I' (h x)).source := by
      refine (h.continuous.continuousAt.comp (hcs _ (mem_of_mem_nhds hT))).preimage_mem_nhds
        ((isOpen_extChartAt_source _).mem_nhds ?_)
      simp
    refine ⟨Filter.Eventually.and (Filter.mem_of_superset hT interior_subset) hS, ?_⟩
    filter_upwards [hT, hS] with v hv hv'
    exact L.symm.continuous.continuousAt.comp
      ((continuousAt_extChartAt' (x := h x) (by simpa [extChartAt_source] using hv')).comp
        (h.continuous.continuousAt.comp (hcs v hv)))
  constructor
  · rintro ⟨-, hf⟩ x hx
    obtain ⟨L, hL, hdeg⟩ := hf x hx
    obtain ⟨hmem, hcont⟩ := key x L hx
    obtain ⟨ε₁, hε₁, K, hK, hK0, hK1, hKz⟩ :=
      Bridge.exists_ball_homotopy (Bridge.preservingAt_of_otherPreservingAt hcont hdeg)
    obtain ⟨e, he, heo⟩ := (Canon.preservesOrientation_iff_exists_linearEquiv _ _ _).1 hL
    set φ := extChartAt I x
    set ψ := extChartAt I' (h x)
    set U := φ.source ∩ φ ⁻¹' ball (φ x) ε₁ ∩ h ⁻¹' ψ.source
    refine ⟨e, U, fun q => ψ (h x) + L (K q.2 (φ q.1)), heo, ?_, fun y hy => hy.1.1,
      fun y hy => hy.2, ?_, fun y hy => ⟨?_, ?_, fun t ht => ?_⟩⟩
    · exact inter_mem (inter_mem (extChartAt_source_mem_nhds x)
        ((continuousAt_extChartAt x).preimage_mem_nhds (ball_mem_nhds _ hε₁)))
        (h.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (h x)))
    · refine continuousOn_const.add (L.continuous.comp_continuousOn ?_)
      exact hK.comp (f := fun q : M × ℝ => (q.2, φ q.1)) (continuousOn_snd.prodMk
        ((continuousOn_extChartAt x).comp continuousOn_fst fun q hq => hq.1.1.1))
        fun q hq => ⟨hq.2, hq.1.1.2⟩
    · change ψ (h x) + L (K 0 (φ y)) = ψ (h y)
      rw [hK0 _ hy.1.2, φ.left_inv hy.1.1, φ.left_inv (mem_extChartAt_source x), map_sub,
        L.apply_symm_apply, L.apply_symm_apply, add_sub_cancel]
    · change ψ (h x) + L (K 1 (φ y)) - ψ (h x) = e (φ y - φ x)
      rw [hK1 _ hy.1.2, add_sub_cancel_left]
      exact (he _).symm
    · change ψ (h x) + L (K t (φ y)) = ψ (h x) ↔ y = x
      rw [add_eq_left, L.map_eq_zero_iff, hKz t ht _ hy.1.2]
      exact ⟨fun e => φ.injOn hy.1.1 (mem_extChartAt_source x) e, fun e => e ▸ rfl⟩
  · intro hh
    refine ⟨h.continuous, fun x hx => ?_⟩
    obtain ⟨A, U, G, hA, hU, hUs, -, hG, hGy⟩ := hh x hx
    let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (show EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) from A).toContinuousLinearEquiv
    refine ⟨L, (Canon.preservesOrientation_iff_exists_linearEquiv _ _ _).2 ⟨A, fun v => rfl, hA⟩,
      Bridge.otherPreservingAt_of_preservingAt ?_⟩
    obtain ⟨hmem, hcont⟩ := key x L hx
    set φ := extChartAt I x
    set ψ := extChartAt I' (h x)
    have hcs : ContinuousAt φ.symm (φ x) := continuousAt_extChartAt_symm x
    have hx0 : φ.symm (φ x) = x := φ.left_inv (mem_extChartAt_source x)
    have hUp : ∀ᶠ v in 𝓝 (φ x), φ.symm v ∈ U := hcs.preimage_mem_nhds (hx0.symm ▸ hU)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hmem.and hUp)
    have hb : ∀ v ∈ ball (φ x) ε \ {φ x}, v ∈ φ.target ∧ φ.symm v ∈ U :=
      fun v hv => ⟨(hball (mem_ball.1 hv.1)).1.1, (hball (mem_ball.1 hv.1)).2⟩
    refine isOrientationPreservingAt_of_homotopy hcont.self_of_nhds hε
      (fun t v => L.symm (G (φ.symm v, t) - ψ (h x))) ?_ (fun v hv => ?_) (fun v hv => ?_)
      fun t ht v hv => ?_
    · refine L.symm.continuous.comp_continuousOn (ContinuousOn.sub ?_ continuousOn_const)
      exact hG.comp (f := fun q : ℝ × EuclideanSpace ℝ (Fin n) => (φ.symm q.2, q.1))
        (((continuousOn_extChartAt_symm x).comp continuousOn_snd
          fun q hq => (hb _ hq.2).1).prodMk continuousOn_fst)
        fun q hq => ⟨(hb _ hq.2).2, hq.1⟩
    · show L.symm (G (φ.symm v, 0) - ψ (h x)) = _
      rw [(hGy _ (hb v hv).2).1, map_sub, hx0]
    · show L.symm (G (φ.symm v, 1) - ψ (h x)) = _
      rw [(hGy _ (hb v hv).2).2.1, φ.right_inv (hb v hv).1]
      exact L.symm_apply_apply _
    · rw [Ne, L.symm.map_eq_zero_iff, sub_eq_zero, (hGy _ (hb v hv).2).2.2 t ht]
      intro e
      exact hv.2 (by rw [mem_singleton_iff, ← e, φ.right_inv (hb v hv).1])

end Manifold
