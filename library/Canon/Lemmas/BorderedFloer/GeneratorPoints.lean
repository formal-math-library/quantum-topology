/-
The points of a generator of a bordered diagram.
-/
import Canon.BorderedFloer.AnalyticDiagram

/-!
# The points of a generator

A generator of a bordered diagram of genus `g` has `g` points.  Conversely `g` points, exactly one
of which lies on each of the `g` disjoint β-circles, all lie on these circles.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.isGenerator_iff`: generators are sets of `g` points.
-/

open Set

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- A set with one point on each β-circle has `g` points on all of them. -/
theorem encard_inter_betaSet {x : Set H.Surface}
    (hβ : ∀ j, ∃! a, a ∈ x ∧ a ∈ range (H.beta j)) : (x ∩ H.betaSet).encard = H.genus := by
  choose f hf hu using hβ
  have hx : x ∩ H.betaSet = range f := by
    refine subset_antisymm (fun a ha => ?_) ?_
    · obtain ⟨j, hj⟩ := mem_iUnion.1 ha.2
      exact ⟨j, (hu j a ⟨ha.1, hj⟩).symm⟩
    · rintro _ ⟨j, rfl⟩
      exact ⟨(hf j).1, mem_iUnion.2 ⟨j, (hf j).2⟩⟩
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact disjoint_left.1 (H.circle_spec.2.2.1 hne) (hf i).2 (hij ▸ (hf j).2)
  rw [hx, ← image_univ, hinj.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]

/-- **The generators of a bordered diagram** of genus `g` are the sets of `g` points on its α-curves
with exactly one on each β-circle, exactly one on each α-circle and at most one on each α-arc. -/
theorem isGenerator_iff {x : Set H.Surface} :
    H.IsGenerator x ↔ x.encard = H.genus ∧ x ⊆ H.alphaSet \ {H.puncture} ∧
      (∀ j, ∃! a, a ∈ x ∧ a ∈ range (H.beta j)) ∧
      (∀ i, ∃! a, a ∈ x ∧ a ∈ range (H.alpha i)) ∧ ∀ i, (x ∩ range (H.arc i)).Subsingleton := by
  constructor
  · rintro ⟨h, hβ, hα⟩
    exact ⟨inter_eq_left.2 (h.trans inter_subset_right) ▸ encard_inter_betaSet hβ,
      h.trans inter_subset_left, hβ, hα⟩
  · rintro ⟨h, hα, hβ, h'⟩
    have hx : x ∩ H.betaSet = x :=
      ((finite_of_encard_eq_coe h).inter_of_left _).eq_of_subset_of_encard_le inter_subset_left
        (h.trans (encard_inter_betaSet hβ).symm).le
    exact ⟨subset_inter hα (inter_eq_left.1 hx), hβ, h'⟩

end BorderedFloer.AnalyticBorderedDiagram
