/-
The clockwise order of rays at a boundary point of an oriented surface.
-/
import Canon.Lemmas.Manifold.ChartPath
import Canon.Lemmas.Skein.PositivePairDet
import Canon.Skein.MulticurveLinkRelations

/-!
# The clockwise order of rays

At a boundary point of an oriented surface the rays into the surface are ordered by their slopes:
one ray is clockwise from another when its slope is smaller, or for every such pair when it is
larger, according to the orientation.

## Main results

* `Export.exists_isClockwiseFrom_iff`: the clockwise order in terms of slopes.
-/

open Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Export

open Skein.MullerSkein.IsQuantumBracelet Skein.MulticurveLink

/-- The determinants of two positive pairs have one sign. -/
theorem mul_planeCross_pos {n : ℕ} {w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin n)}
    {a b a' b' : EuclideanSpace ℝ (Fin 2)} (h : IsPositivePair w a b)
    (h' : IsPositivePair w a' b') : 0 < planeCross a b * planeCross a' b' := by
  have hne := h.planeCross_ne_zero
  obtain ⟨e, β, rfl, rfl, rfl⟩ := h
  obtain ⟨e', β', hw, rfl, rfl⟩ := h'
  obtain rfl : n = 2 := by simpa using (Fintype.card_congr e.toEquiv).symm
  obtain rfl : e = OrderIso.refl (Fin 2) := Subsingleton.elim _ _
  obtain rfl : e' = OrderIso.refl (Fin 2) := Subsingleton.elim _ _
  set s := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hβ : ∀ γ : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      planeCross (γ 0) (γ 1) = s.det γ := fun γ => by
    rw [← det_basisFun_eq_planeCross]
    congr 1
    ext i : 1
    fin_cases i <;> rfl
  have h1 : s.det β' = s.det β * β.det β' := DFunLike.congr_fun (s.det.eq_smul_basis_det β) ⇑β'
  have h2 : 0 < β.det β' := (β.orientation_eq_iff_det_pos β').1 hw.symm
  show 0 < planeCross (β 0) (β 1) * planeCross (β' 0) (β' 1)
  have h3 : planeCross (β 0) (β 1) ≠ 0 := hne
  rw [hβ, hβ, h1, ← mul_assoc]
  rw [hβ] at h3
  exact mul_pos (mul_self_pos.2 h3) h2

/-- Whether a pair of vectors is positive is read off the sign of its determinant. -/
theorem exists_isPositivePair_iff
    (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ a b, IsPositivePair w a b ↔ 0 < s * planeCross a b := by
  obtain ⟨a, b, h⟩ : ∃ a b, IsPositivePair w a b := by
    have hc : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) =
        finrank ℝ (EuclideanSpace ℝ (Fin 2)) := Fintype.card_fin _
    have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
      ⟨Fin.cast finrank_euclideanSpace_fin.symm 0⟩
    exact ⟨_, _, Fin.castOrderIso finrank_euclideanSpace_fin.symm, w.someBasis hc,
      w.someBasis_orientation hc, rfl, rfl⟩
  exact ⟨planeCross a b, h.planeCross_ne_zero, fun a' b' => ⟨mul_planeCross_pos h, h.of_mul_pos⟩⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- At a boundary point the vectors that do not point below the boundary point inwards. -/
theorem isInward_iff {p : S} (hp : (𝓡∂ 2).IsBoundaryPoint p) {c : EuclideanSpace ℝ (Fin 2)} :
    IsInward (I := 𝓡∂ 2) p c ↔ 0 ≤ c 0 := by
  have key : ∀ ε : ℝ, extChartAt (𝓡∂ 2) p p + ε • c ∈ range (𝓡∂ 2) ↔ 0 ≤ ε * c 0 := fun ε => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ (extChartAt (𝓡∂ 2) p p + ε • c) 0 ↔ _
    rw [PiLp.add_apply, Manifold.extChartAt_apply_zero_of_isBoundaryPoint hp, zero_add,
      PiLp.smul_apply, smul_eq_mul]
  simp only [IsInward, key]
  refine ⟨fun h => ?_, fun h => eventually_mem_nhdsWithin.mono fun ε hε =>
    mul_nonneg (le_of_lt hε) h⟩
  obtain ⟨ε, hε, hε0⟩ := (h.and self_mem_nhdsWithin).exists
  exact nonneg_of_mul_nonneg_right hε hε0

/-- **The clockwise order in terms of slopes.**  Of two rays into the surface at a boundary point
the one clockwise from the other has the smaller slope, taken with a sign which depends on the
orientation. -/
theorem exists_isClockwiseFrom_iff (o : Manifold.Orientation (𝓡∂ 2) S) {p : S}
    (hp : (𝓡∂ 2).IsBoundaryPoint p) : ∃ s : ℝ, s ≠ 0 ∧ ∀ v w : EuclideanSpace ℝ (Fin 2),
      0 < v 0 → 0 < w 0 → (IsClockwiseFrom o p v w ↔ s * (v 1 / v 0) < s * (w 1 / w 0)) := by
  obtain ⟨s, hs, h⟩ := exists_isPositivePair_iff (o.toFun p)
  refine ⟨s, hs, fun v w hv hw => ?_⟩
  have e : s * planeCross v w = v 0 * w 0 * (s * (w 1 / w 0) - s * (v 1 / v 0)) := by
    rw [planeCross]
    field_simp
  have hlt : s * (v 1 / v 0) < s * (w 1 / w 0) ↔ 0 < s * planeCross v w := by
    rw [e, mul_pos_iff_of_pos_left (mul_pos hv hw), sub_pos]
  rw [hlt]
  constructor
  · rintro ⟨c, hc, h₁, h₂⟩
    have hc0 : 0 ≤ c 0 := (isInward_iff hp).1 hc
    have e₁ : 0 < s * planeCross v c := (h v c).1 h₁
    have e₂ : 0 < s * planeCross c w := (h c w).1 h₂
    refine pos_of_mul_pos_right (a := c 0) ?_ hc0
    have key : c 0 * (s * planeCross v w) =
        w 0 * (s * planeCross v c) + v 0 * (s * planeCross c w) := by
      simp only [planeCross]
      ring
    rw [key]
    exact add_pos (mul_pos hw e₁) (mul_pos hv e₂)
  · intro hvw
    have e₁ : planeCross v (v + w) = planeCross v w := by
      simp only [planeCross, PiLp.add_apply]
      ring
    have e₂ : planeCross (v + w) w = planeCross v w := by
      simp only [planeCross, PiLp.add_apply]
      ring
    exact ⟨v + w, (isInward_iff hp).2 (add_pos hv hw).le, (h _ _).2 (by rwa [e₁]),
      (h _ _).2 (by rwa [e₂])⟩

end Export

end
