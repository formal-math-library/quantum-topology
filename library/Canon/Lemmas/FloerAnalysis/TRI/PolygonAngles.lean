/-
Turns of the edges of a polygon and the boundary angles of the index of a disk.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PolygonIndex

/-!
# Turns and boundary angles

A turn of an edge is the increase of a boundary angle in the sense of the Maslov index of a disk,
and every boundary angle in the same trivialisation has this increase.

## Main results

* `FloerAnalysis.Polygon.HasEdgeTurn.exists_isBoundaryAngle`: a turn gives a boundary angle.
* `FloerAnalysis.Polygon.HasEdgeTurn.eq_of_isBoundaryAngle`: all boundary angles have that
  increase.
-/

noncomputable section

namespace FloerAnalysis.Polygon

open HeegaardFloer HeegaardFloer.ClassMaslov
open Complex Metric Set Filter
open HeegaardFloer.CurveFamily
open scoped Manifold Topology Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {q : (Fin d → S) → X}
  {c : Fin d → Circle → S} {u : C(closedBall (0 : ℂ) 1, X)}
  {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t₀ t₁ δ : ℝ}

/-- The tangent vectors of a curve of a family at a point are real multiples of one another. -/
theorem tangentLine_range (hc : IsCurveFamily c) (k : Fin d) (p : S) (τ τ' : ℂ)
    (h : IsTangentVector (range (c k)) p τ) (h' : IsTangentVector (range (c k)) p τ')
    (h0 : τ ≠ 0) : ∃ r : ℝ, τ' = r * τ := by
  have hp : p ∈ range (c k) := by
    obtain ⟨γ, e, hγ, -⟩ := h
    exact e ▸ hγ 0
  obtain ⟨s, rfl⟩ := hp
  obtain ⟨r, rfl⟩ := (isTangentVector_range_iff (hc.contMDiff k) (hc.injective k)
    (hc.velocity_ne_zero k)).1 h
  obtain ⟨r', rfl⟩ := (isTangentVector_range_iff (hc.contMDiff k) (hc.injective k)
    (hc.velocity_ne_zero k)).1 h'
  have hr : (r : ℂ) ≠ 0 := left_ne_zero_of_mul h0
  exact ⟨r' / r, by push_cast; field_simp⟩

/-- A turn of an edge is the increase of a boundary angle. -/
theorem HasEdgeTurn.exists_isBoundaryAngle (hc : IsCurveFamily c)
    (h : HasEdgeTurn q c (fun s => diskExtension u (Complex.exp (s * I)))
      (fun s => Ψ (Complex.exp (s * I))) t₀ t₁ δ) :
    ∃ ϑ, IsBoundaryAngle q (fun k => range (c k)) u Ψ t₀ t₁ ϑ ∧ ϑ t₁ - ϑ t₀ = δ := by
  obtain ⟨σ, ϑ, hϑc, hδ, hσ⟩ := h
  refine ⟨ϑ, ⟨hϑc, fun t j => c j (σ t j), fun t j => velocity (c j) (σ t j),
    fun t => frameDet q c (σ t) (Ψ (Complex.exp (t * I))), fun t ht => ?_⟩, hδ.symm⟩
  obtain ⟨e1, e2, e3⟩ := hσ t ht
  refine ⟨e1, fun k => ⟨mem_range_self _, ?_⟩, rfl, e2, ?_⟩
  · simpa using isTangentVector_range_real_mul (hc.contMDiff k) (σ t k) 1
  · rw [e3]
    exact sq_eq_norm_mul_turn e2

/-- Every boundary angle in the trivialisation of a turn has that increase. -/
theorem HasEdgeTurn.eq_of_isBoundaryAngle
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    (hc : IsCurveFamily c) (hΨ : IsTrivialization u Ψ) (h01 : t₀ ≤ t₁)
    (h : HasEdgeTurn q c (fun s => diskExtension u (Complex.exp (s * I)))
      (fun s => Ψ (Complex.exp (s * I))) t₀ t₁ δ)
    {ϑ : ℝ → ℝ} (hϑ : IsBoundaryAngle q (fun k => range (c k)) u Ψ t₀ t₁ ϑ) :
    ϑ t₁ - ϑ t₀ = δ := by
  obtain ⟨ϑ', hϑ', hδ⟩ := h.exists_isBoundaryAngle hc
  have key := eq_of_exp_eq_one (g := fun t => ϑ t - ϑ' t) h01 (hϑ.1.sub hϑ'.1) fun t ht => by
    have hmem : Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le
    rw [MaslovUnique.exp_sub_eq_of_isBoundaryAngle (fun p p' => (hfib p p').1) hc.disjoint
      (tangentLine_range hc) hϑ' hϑ ht, div_self (MaslovUnique.det_ne_zero hΨ hmem)]
    simp
  linarith [key]

end FloerAnalysis.Polygon
