/-
An exterior adapted to the drawn all-A state surface.
-/
import Canon.Knot.StateSurface.Proofs.Model.Drawing
import Canon.Knot.StateSurface.Proofs.Model.Frame
import Canon.Knot.StateSurface.Proofs.Model.UnderPoints
import Canon.Knot.StateSurface.Proofs.Flat

/-!
# The adapted exterior of a drawn state surface

In the frame along the curves of a diagram the drawn all-`A` state surface has single points at
every parameter, so the sphere has an exterior of the link adapted to it.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.exists_isExteriorAdaptedTo`
* `SkeinStructure.StateSurface.exists_adapted_drawing`
-/

open Set Filter Topology Metric
open scoped Manifold

noncomputable section

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

variable {n : ℕ} {D : PlaneDiagram n}

namespace BoxSystem.StateDiscs

variable {X : BoxSystem D}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  (S : X.StateDiscs) {δ : ℝ}

/-- **The drawn surface has an adapted exterior.** -/
theorem exists_isExteriorAdaptedTo (hδ : X.IsLow δ) (hL : D.IsProjectionOf L)
    (hax : ∀ x : D.crossings, ∀ u : ℝ, |u| ≤ 2 →
      L (X.overComp x) (X.overParam x + X.unit * u) = lift (X.box x (u, 0)) (δ * profile u) ∧
      L (X.underComp x) (X.underParam x + X.sgn x * (X.unit * u)) =
        lift (X.box x (0, u)) (-(δ * profile u)))
    (hflat : ∀ i r, (∀ x : D.crossings, D i r ∉ X.box x '' square) → L i r = lift (D i r) 0)
    (hbox : ∀ x : D.crossings, IsCrossingBox L.carrier x (X.box x) (fun s => δ * profile s)
      (fun s => -(δ * profile s))) :
    ∃ E, L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.surface δ) E := by
  obtain ⟨A, B, hA, hB, hAper, hBper, hne, hout, hover, hunder⟩ := S.exists_frame hδ.1
  have hAB : ∀ i t, A i t ^ 2 + B i t ^ 2 ≠ 0 := fun i t h => by
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff] at h
    exact (hne i t).elim (fun h' => h' h.1) fun h' => h' h.2
  have he := X.unit_pos
  refine exists_isExteriorAdaptedTo_of_hasSinglePoints (X := X) hL hA hB hAper hBper hAB
    (isCompact_allAStateSurface (S.isAllAStateSurface hδ hL hflat hbox)).isClosed fun i t₀ => ?_
  by_cases h1 : ∃ x : D.crossings, i = X.underComp x ∧
      t₀ ∈ near (X.underParam x) (3 / 2 * X.unit)
  · -- an undercrossing arc
    obtain ⟨x, rfl, k, hk⟩ := h1
    obtain ⟨a, b, hab, hfr⟩ := hunder x
    have hsg := X.sgn_mul_sgn x
    refine S.hasSinglePoints_under hδ (fun x v hv => (hax x v hv).2) hA hB hAB x hab (k := k)
      (v₀ := X.sgn x * (t₀ - X.underParam x - k * (2 * Real.pi)) / X.unit) ?_ ?_ fun v hv => ?_
    · rw [abs_div, abs_mul, abs_of_pos he, div_lt_iff₀ he]
      rcases X.sgn_eq x with e | e <;> rw [e] <;> simpa using hk
    · field_simp
      linear_combination -(t₀ - X.underParam x - k * (2 * Real.pi)) * hsg
    · rw [(hAper (X.underComp x)).int_mul k (X.underParam x + X.sgn x * (X.unit * v)),
        (hBper (X.underComp x)).int_mul k (X.underParam x + X.sgn x * (X.unit * v))]
      exact hfr v (by linarith)
  push Not at h1
  by_cases h2 : D i t₀ ∈ ⋃ x, X.box x '' square
  · -- an overcrossing arc
    obtain ⟨x, u, hu, ⟨hi, k, hk⟩ | ⟨hi, k, hk⟩⟩ := exists_axis_of_mem_boxes h2
    · subst hi
      have hu1 : |u| ≤ 1 := abs_le.2 ⟨hu.1, hu.2⟩
      refine S.hasSinglePoints_over hδ.1 (fun x v hv => (hax x v hv).1) x (k := k) (u₀ := u)
        (by linarith) (by linarith) ?_
      filter_upwards [Metric.ball_mem_nhds t₀ he] with t ht
      rw [mem_ball, Real.dist_eq] at ht
      have hv : |u + (t - t₀) / X.unit| ≤ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_div, abs_of_pos he]
        linarith [(div_le_one he).2 ht.le]
      have e : X.overParam x + X.unit * (u + (t - t₀) / X.unit) + k * (2 * Real.pi) = t := by
        field_simp
        linear_combination -hk
      rw [← e, (hAper _).int_mul k (X.overParam x + X.unit * (u + (t - t₀) / X.unit)),
        (hBper _).int_mul k (X.overParam x + X.unit * (u + (t - t₀) / X.unit))]
      exact hover x _ hv
    · refine absurd ?_ (h1 x hi)
      refine ⟨k, ?_⟩
      rw [show t₀ - X.underParam x - k * (2 * Real.pi) = X.sgn x * (X.unit * u) by linarith,
        abs_mul, abs_mul, abs_of_pos he]
      rcases X.sgn_eq x with e | e <;> rw [e] <;>
        simp only [abs_neg, abs_one, one_mul] <;> nlinarith [abs_le.2 ⟨hu.1, hu.2⟩]
  · -- an edge
    refine S.hasSinglePoints_edge hflat h2 ?_
    filter_upwards [Metric.ball_mem_nhds t₀ (show 0 < X.unit / 4 by linarith)] with t ht
    rw [mem_ball, Real.dist_eq] at ht
    refine hout i t fun x hx ⟨k, hk⟩ => h1 x hx ⟨k, ?_⟩
    calc |t₀ - X.underParam x - k * (2 * Real.pi)|
        ≤ |t - X.underParam x - k * (2 * Real.pi)| + |t₀ - t| := by
          refine le_trans (le_of_eq ?_) (abs_add_le _ _)
          congr 1
          ring
      _ < 3 / 2 * X.unit := by rw [abs_sub_comm t₀ t]; linarith

end BoxSystem.StateDiscs

/-- A link of the sphere with a diagram is isotopic to one with an all-`A` state surface for it
and an exterior adapted to that surface. -/
theorem exists_adapted_drawing (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    {P : Diagram.PD} {o : P.Orientation} (hK : P.IsDiagramOfSphere o K) :
    ∃ (D : PlaneDiagram n)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (F : Set (EuclideanSpace ℝ (Fin 3)))
      (E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      K.IsotopicB L.toSphere ∧ P.Presents o D ∧ D.IsAllAStateSurface L F ∧
        L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E := by
  obtain ⟨D, X, S, δ, L, hKL, hP, hδ, hL, hax, hflat, hbox⟩ := exists_drawing K hK
  obtain ⟨E, hE⟩ := S.exists_isExteriorAdaptedTo hδ hL hax hflat hbox
  exact ⟨D, L, S.surface δ, E, hKL, hP, S.isAllAStateSurface hδ hL hflat hbox, hE⟩

end SkeinStructure.StateSurface
