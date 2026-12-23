/-
Angles of functions on unions, and the points of a diagram at its two spheres.
-/
import Canon.Lemmas.Lasagna.Twist.Proofs.Shells.Core

/-!
# Angles on unions

Disjoint closed sets that have angles relative to parts of a set have, together, angles relative to
this set.  The points of a diagram with one centred ball at the spheres are those of its links.

## Main results

* `Lasagna.HasAngles.union`: disjoint closed sets.
* `Lasagna.Diagram.smul_mem_carrier_iff`: the points of a diagram at its two spheres.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Lasagna

/-- **Angles on unions** of disjoint closed sets. -/
theorem HasAngles.union {X : Type*} [TopologicalSpace X] {C₁ C₂ B₁ B₂ B : Set X}
    (h₁ : HasAngles C₁ B₁) (h₂ : HasAngles C₂ B₂) (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂)
    (hd : Disjoint C₁ C₂) (hB₁ : B₁ ⊆ B) (hB₂ : B₂ ⊆ B) : HasAngles (C₁ ∪ C₂) B := by
  classical
  refine ⟨?_, fun f hf h0 h1 => ?_⟩
  · rintro x (hx | hx)
    · obtain ⟨P, hPC, hP, hxP, hPB⟩ := h₁.meets x hx
      exact ⟨P, hPC.trans subset_union_left, hP, hxP, hPB.mono (inter_subset_inter_right _ hB₁)⟩
    · obtain ⟨P, hPC, hP, hxP, hPB⟩ := h₂.meets x hx
      exact ⟨P, hPC.trans subset_union_right, hP, hxP, hPB.mono (inter_subset_inter_right _ hB₂)⟩
  · obtain ⟨θ₁, hθ₁, h₁'⟩ := h₁.exists_angle f (hf.mono subset_union_left)
      (fun x hx => h0 x (.inl hx)) fun x hx => h1 x (hB₁ hx)
    obtain ⟨θ₂, hθ₂, h₂'⟩ := h₂.exists_angle f (hf.mono subset_union_right)
      (fun x hx => h0 x (.inr hx)) fun x hx => h1 x (hB₂ hx)
    have e₁ : EqOn (C₁.piecewise θ₁ θ₂) θ₁ C₁ := fun x hx => piecewise_eq_of_mem _ _ _ hx
    have e₂ : EqOn (C₁.piecewise θ₁ θ₂) θ₂ C₂ := fun x hx =>
      piecewise_eq_of_notMem _ _ _ (hd.notMem_of_mem_right hx)
    refine ⟨C₁.piecewise θ₁ θ₂, (hθ₁.congr e₁).union_of_isClosed (hθ₂.congr e₂) hC₁ hC₂, ?_⟩
    rintro x (hx | hx)
    · rw [e₁ hx]
      exact h₁' x hx
    · rw [e₂ hx]
      exact h₂' x hx

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {K K' : SphereLink}

/-- **The points of a diagram at its two spheres** are those of its links. -/
theorem Diagram.smul_mem_carrier_iff (D : Diagram (fun _ : Unit => K) K') {r : ℝ} (hr : 0 < r)
    (hb : ∀ x ∈ closedBall (0 : E4) 1, (D.ball ()).toFun x = r • x) (p : sphere (0 : E4) 1) :
    (r • (p : E4) ∈ D.surface.carrier ↔ p ∈ K.carrier) ∧
      ((p : E4) ∈ D.surface.carrier ↔ p ∈ K'.carrier) := by
  have key : ∀ {B : Ball (Manifold.Orientation.euclidean 4)} {M : SphereLink} {s : ℝ},
      0 < s → D.surface.Crosses B M → (∀ q, B.sphereMap q = s • (q : E4)) →
      (s • (p : E4) ∈ D.surface.carrier ↔ p ∈ M.carrier) := by
    intro B M s hs h hB
    constructor
    · intro hp
      obtain ⟨q, hq, e⟩ := h.1.subset ⟨hp, p, hB p⟩
      exact Subtype.ext (smul_right_injective E4 hs.ne' ((hB q).symm.trans e)) ▸ hq
    · exact fun hp => hB p ▸ (h.1.superset (mem_image_of_mem _ hp)).1
  have h1 := key one_pos D.crosses_standard' fun q => (one_smul ℝ _).symm
  rw [one_smul] at h1
  exact ⟨key hr (D.crosses' ()) fun q => hb q (sphere_subset_closedBall q.2), h1⟩

end Lasagna

end
