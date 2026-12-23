/-
Common branches of the diagrams of two projected links.
-/
import Canon.Lemmas.Diagram.PlaneMovie
import Canon.Lemmas.Diagram.OfLink
import Canon.Diagram.Projection

/-!
# Common branches of the diagrams of two projected links

Two links in space which agree, with the same directions, over the complement of a set `U` of
the plane have vertical projections with the same branches and the same overcrossings off `U`.

## Main results

* `Diagram.PlaneDiagram.IsProjectionOf.sameBranch`: a common point of two links with positively
  proportional velocities projects to a common branch of the two projections.
* `Diagram.PlaneDiagram.IsProjectionOf.isOver_iff_of_eq`: a common point of the two links over
  the complement of `U` is an overcrossing of both projections or of none.
* `Diagram.PlaneDiagram.IsProjectionOf.exists_sameBranch`: the two projections have the same
  branches and the same overcrossings off `U`.
* `Diagram.PlaneDiagram.IsProjectionOf.sameParam_of_sameBranch`: the common branch through a
  point is unique.
-/

open scoped ContDiff Manifold

namespace Diagram

namespace PlaneDiagram

variable {n₁ n₂ : ℕ} {D₁ : PlaneDiagram n₁} {D₂ : PlaneDiagram n₂}
  {M₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {M₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}

/-- A point of a link which is a point of a second link with a positively proportional velocity
projects to a common branch of the two projections. -/
theorem IsProjectionOf.sameBranch (h₁ : D₁.IsProjectionOf M₁) (h₂ : D₂.IsProjectionOf M₂)
    {i : Fin n₁} {s : ℝ} {j : Fin n₂} {t : ℝ} (hM : M₂ j t = M₁ i s) {κ : ℝ} (hκ : 0 < κ)
    (hd : deriv (M₂ j) t = κ • deriv (M₁ i) s) : SameBranch D₁ D₂ i s j t := by
  refine ⟨by rw [h₂.1, h₁.1, hM], κ, hκ, ?_⟩
  have e₁ : D₁ i = fun s => vertProj (M₁ i s) := funext fun s => h₁.1 i s
  have e₂ : D₂ j = fun t => vertProj (M₂ j t) := funext fun t => h₂.1 j t
  rw [e₁, e₂, deriv_vertProj_comp ((M₁.contDiff i).differentiable (by simp) s),
    deriv_vertProj_comp ((M₂.contDiff j).differentiable (by simp) t), hd, ← vertProjL_apply,
    map_smul, vertProjL_apply]

/-- Two points of two links which coincide and lie over a point of the plane off `U` are
overcrossings of the two projections at the same time, if the two links have the same points
over the complement of `U`. -/
theorem IsProjectionOf.isOver_iff_of_eq (h₁ : D₁.IsProjectionOf M₁) (h₂ : D₂.IsProjectionOf M₂)
    {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hC₁ : ∀ i s, D₁ i s ∉ U → ∃ j t, M₂ j t = M₁ i s)
    (hC₂ : ∀ j t, D₂ j t ∉ U → ∃ i s, M₂ j t = M₁ i s)
    {i : Fin n₁} {s : ℝ} {j : Fin n₂} {t : ℝ} (hM : M₂ j t = M₁ i s) (hU : D₁ i s ∉ U) :
    D₂.IsOver j t ↔ D₁.IsOver i s := by
  have hD : D₂ j t = D₁ i s := by rw [h₂.1, h₁.1, hM]
  -- with partners of the two points which coincide, both sides compare the same heights
  have key : ∀ (i' : Fin n₁) (s' : ℝ) (j' : Fin n₂) (t' : ℝ), M₂ j' t' = M₁ i' s' →
      D₁ i s = D₁ i' s' → ¬ SameParam i i' s s' → ¬ SameParam j j' t t' →
      (D₂.IsOver j t ↔ D₁.IsOver i s) := by
    intro i' s' j' t' hM' hD₁ hne₁ hne₂
    have hD₂ : D₂ j t = D₂ j' t' := by rw [hD, hD₁, h₂.1 j' t', h₁.1 i' s', hM']
    rw [h₂.2 j j' t t' hD₂ hne₂, h₁.2 i i' s s' hD₁ hne₁, hM, hM']
  constructor
  · intro hover
    obtain ⟨j', t', hD₂, hne₂⟩ := D₂.isOver_crossing hover
    obtain ⟨i', s', hM'⟩ := hC₂ j' t' (by rw [← hD₂, hD]; exact hU)
    have hD₁ : D₁ i s = D₁ i' s' := by rw [← hD, hD₂, h₂.1 j' t', h₁.1 i' s', hM']
    have hne₁ : ¬ SameParam i i' s s' := fun hsame =>
      hne₂ (M₂.injective (by rw [hM, hM', link_apply_eq_of_sameParam M₁ hsame]))
    exact (key i' s' j' t' hM' hD₁ hne₁ hne₂).1 hover
  · intro hover
    obtain ⟨i', s', hD₁, hne₁⟩ := D₁.isOver_crossing hover
    obtain ⟨j', t', hM'⟩ := hC₁ i' s' (by rw [← hD₁]; exact hU)
    have hne₂ : ¬ SameParam j j' t t' := fun hsame =>
      hne₁ (M₁.injective (by rw [← hM, ← hM', link_apply_eq_of_sameParam M₂ hsame]))
    exact (key i' s' j' t' hM' hD₁ hne₁ hne₂).2 hover

/-- **Common branches of two projected links.**  Let `D₁`, `D₂` be the vertical projections of
the links `M₁`, `M₂`.  If every point of `M₁` whose projection is not in `U` is a point of `M₂`
with a positively proportional velocity, and conversely, then off `U` the two diagrams have the
same branches, with the same directions and the same overcrossings. -/
theorem IsProjectionOf.exists_sameBranch (h₁ : D₁.IsProjectionOf M₁) (h₂ : D₂.IsProjectionOf M₂)
    {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hC₁ : ∀ i s, D₁ i s ∉ U → ∃ j t, M₂ j t = M₁ i s ∧
      ∃ κ : ℝ, 0 < κ ∧ deriv (M₂ j) t = κ • deriv (M₁ i) s)
    (hC₂ : ∀ j t, D₂ j t ∉ U → ∃ i s, M₂ j t = M₁ i s ∧
      ∃ κ : ℝ, 0 < κ ∧ deriv (M₂ j) t = κ • deriv (M₁ i) s) :
    (∀ i s, D₁ i s ∉ U →
        ∃ j t, SameBranch D₁ D₂ i s j t ∧ (D₂.IsOver j t ↔ D₁.IsOver i s)) ∧
      ∀ j t, D₂ j t ∉ U →
        ∃ i s, SameBranch D₁ D₂ i s j t ∧ (D₂.IsOver j t ↔ D₁.IsOver i s) := by
  have hC₁' : ∀ i s, D₁ i s ∉ U → ∃ j t, M₂ j t = M₁ i s := fun i s hU => by
    obtain ⟨j, t, hM, -⟩ := hC₁ i s hU
    exact ⟨j, t, hM⟩
  have hC₂' : ∀ j t, D₂ j t ∉ U → ∃ i s, M₂ j t = M₁ i s := fun j t hU => by
    obtain ⟨i, s, hM, -⟩ := hC₂ j t hU
    exact ⟨i, s, hM⟩
  refine ⟨fun i s hU => ?_, fun j t hU => ?_⟩
  · obtain ⟨j, t, hM, κ, hκ, hd⟩ := hC₁ i s hU
    exact ⟨j, t, h₁.sameBranch h₂ hM hκ hd, h₁.isOver_iff_of_eq h₂ hC₁' hC₂' hM hU⟩
  · obtain ⟨i, s, hM, κ, hκ, hd⟩ := hC₂ j t hU
    have hU' : D₁ i s ∉ U := by
      rw [h₁.1, ← hM, ← h₂.1]
      exact hU
    exact ⟨i, s, h₁.sameBranch h₂ hM hκ hd, h₁.isOver_iff_of_eq h₂ hC₁' hC₂' hM hU'⟩

/-- A branch of `D₂` which is a common branch with the branch of `D₁` through the parameter
`(i, s)` is the branch through any point `(j', t')` of `M₂` which is the point `(i, s)` of `M₁`
with a positively proportional velocity: the two parameters are the same point of the
circles. -/
theorem IsProjectionOf.sameParam_of_sameBranch (h₁ : D₁.IsProjectionOf M₁)
    (h₂ : D₂.IsProjectionOf M₂) {i : Fin n₁} {s : ℝ} {j j' : Fin n₂} {t t' : ℝ}
    (hb : SameBranch D₁ D₂ i s j t) (hM : M₂ j' t' = M₁ i s) {κ : ℝ} (hκ : 0 < κ)
    (hd : deriv (M₂ j') t' = κ • deriv (M₁ i) s) : SameParam j j' t t' := by
  obtain ⟨hD, c, -, hdc⟩ := hb
  obtain ⟨hD', c', hc', hdc'⟩ := h₁.sameBranch h₂ hM hκ hd
  by_contra hne
  have hli := D₂.transversal (hD.trans hD'.symm) hne
  have h0 := (LinearIndependent.pair_iff.1 hli) c' (-c) (by
    rw [hdc, hdc', smul_smul, smul_smul, mul_comm c' c, neg_mul, neg_smul, add_neg_cancel])
  exact hc'.ne' h0.1

end PlaneDiagram

end Diagram
