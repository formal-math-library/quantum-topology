import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Words
import Canon.Lemmas.PlanarAlgebra.BoxTangleOperations

/-!
# The parts of tangles that arise from others

The operations on labelled tangles in the standard box put the parts of tangles together. Here are
the tools to compare the results with drawings.

## Main results

* `Checks.BoxTangle.exists_eqOn_standardBox`: homeomorphisms that fix the boundary of the standard
  box are changed outside the box.
* `Checks.BoxTangle.IsBoxOf.isImageBox_iff`: images of the boxes of a tangle.
* `Checks.BoxTangle.mem_cut_iff`: images of drawings from which boxes are cut out.
-/

open Set PlanarAlgebra LabelledBoxTangle FurtherNotions.PlanarIsotopy

noncomputable section

namespace Checks.BoxTangle

universe u

variable {L : ℕ → Type u} {j k : ℕ} {ι κ : Type} {m : ι → ℕ} {m' : κ → ℕ} {c : ι → ℂ ≃ₜ ℂ}
  {c' : κ → ℂ ≃ₜ ℂ} {S S' : Set ℂ} {p q a : ℂ ≃ₜ ℂ} {z : ℂ}

/-- One orientation-preserving diffeomorphism after the other. -/
theorem isOrientedDiffeo_trans (hp : IsOrientedDiffeo p) (hq : IsOrientedDiffeo q) :
    IsOrientedDiffeo (p.trans q) :=
  isOrientedDiffeo_iff.2 ((isOrientedDiffeo_iff.1 hp).trans (isOrientedDiffeo_iff.1 hq))

/-- A homeomorphism that fixes the boundary of the standard box may be changed outside the box so
that it moves no point there. -/
theorem exists_eqOn_standardBox {φ : ℂ ≃ₜ ℂ} (hφ : ∀ z ∈ frontier (standardBox k), φ z = z) :
    ∃ ψ : ℂ ≃ₜ ℂ, EqOn ψ φ (standardBox k) ∧ ∀ z ∉ interior (standardBox k), ψ z = z := by
  classical
  have hQ : IsClosed (standardBox k) := (isCompact_convex_standardBox k).1.isClosed
  have h1 : ∀ {φ : ℂ ≃ₜ ℂ}, (∀ z ∈ frontier (standardBox k), φ z = z) →
      Continuous ((standardBox k).piecewise φ id) := fun {φ} h =>
    continuous_piecewise h φ.continuous.continuousOn continuous_id.continuousOn
  have h2 : ∀ {φ : ℂ ≃ₜ ℂ}, (∀ z ∈ frontier (standardBox k), φ z = z) → ∀ z,
      (standardBox k).piecewise φ.symm id ((standardBox k).piecewise φ id z) = z := by
    intro φ h z
    by_cases hz : z ∈ standardBox k
    · have h3 : φ z ∈ standardBox k := (image_standardBox h).le ⟨z, hz, rfl⟩
      rw [piecewise_eq_of_mem _ _ _ hz, piecewise_eq_of_mem _ _ _ h3, φ.symm_apply_apply]
    · rw [piecewise_eq_of_notMem _ _ _ hz, id, piecewise_eq_of_notMem _ _ _ hz, id]
  have h3 : ∀ z ∈ frontier (standardBox k), φ.symm z = z := fun z hz =>
    φ.symm_apply_eq.2 (hφ z hz).symm
  let ψ : ℂ ≃ₜ ℂ := ⟨⟨_, _, h2 hφ, h2 h3⟩, h1 hφ, h1 h3⟩
  refine ⟨ψ, fun z hz => piecewise_eq_of_mem _ _ _ hz, fun z hz => ?_⟩
  by_cases h4 : z ∈ standardBox k
  · exact (piecewise_eq_of_mem _ _ _ h4).trans (hφ z (hQ.frontier_eq ▸ ⟨h4, hz⟩))
  · exact piecewise_eq_of_notMem _ _ _ h4

/-- Images of boxes, with their marked points and labels. -/
theorem IsBoxOf.isImageBox_iff {T : LabelledBoxTangle L j} {U : LabelledBoxTangle L k} {i : T.Boxes}
    {i' : U.Boxes} {x : Sigma L} {c : ℂ ≃ₜ ℂ} (h : IsBoxOf T i x c) :
    U.boxLabel i' = T.boxLabel i ∧ T.IsImageBox a i U i' ↔ IsBoxOf U i' x (c.trans a) := by
  obtain ⟨rfl, h2, h3⟩ := h
  refine and_congr_right fun h4 => and_congr ?_ ?_
  · rw [h2, image_image]
    rfl
  · refine forall₂_congr fun j j' => forall_congr' fun hj => ?_
    rw [h3 j j rfl]
    rfl

/-- The map `q` carries a part of what is left of one drawing onto a part of what is left of the
other one. -/
theorem mem_cut_iff (σ : ι → κ) (hz : z ∈ standardBox j) (hqz : q z ∈ standardBox k)
    (hS : q z ∈ S' ↔ z ∈ S) (hm : ∀ i, m' (σ i) = m i)
    (hc : ∀ i, ∀ w ∈ interior (standardBox (m i)), c' (σ i) w = q (c i w))
    (hκ : ∀ i ∉ range σ, q z ∉ c' i '' interior (standardBox (m' i))) :
    q z ∈ cut k m' c' S' ↔ z ∈ cut j m c S := by
  refine and_congr (and_congr hS (iff_of_true hqz hz)) ⟨fun h i hi => h (σ i) ?_, fun h i hi => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := hi
    exact ⟨w, by rwa [hm], hc i w hw⟩
  · by_cases hi' : i ∈ range σ
    · obtain ⟨i, rfl⟩ := hi'
      obtain ⟨w, hw, h1⟩ := hi
      rw [hm] at hw
      exact h i ⟨w, hw, q.injective ((hc i w hw).symm.trans h1)⟩
    · exact hκ i hi' hi

end Checks.BoxTangle

end
