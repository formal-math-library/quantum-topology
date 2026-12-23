/-
Smooth functions on a glued bordism.
-/
import Canon.Bordism.Gluing
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.LocalDiffeomorphCancel

/-!
# Smooth functions on a glued bordism

Functions on two bordisms that near their common end are one function of the points of that end
make together one smooth function on the glued bordism.

## Main results

* `BordismB.IsGluing.exists_function`: the function on the glued bordism.
* `BordismB.IsGluing.contMDiff_of_parts`: it is smooth.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BordismB.IsGluing

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  (h : IsGluing W₁ W₂ X j₁ j₂)
include h

/-- Functions on the two parts of a glued bordism that agree at the common end are one function. -/
theorem exists_function {E : Type*} {f₁ : W₁.carrier → E} {f₂ : W₂.carrier → E}
    (hf : ∀ y : N.carrier, f₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) =
      f₂ (W₂.inCollar (Manifold.halfLineMk 0, y))) :
    ∃ f : X.carrier → E, f ∘ j₁ = f₁ ∧ f ∘ j₂ = f₂ := by
  classical
  have hr : ∀ x, x ∈ range j₁ ∨ x ∈ range j₂ := fun x =>
    (mem_union _ _ _).1 (h.range_union.symm ▸ mem_univ x)
  refine ⟨fun x => if hx : x ∈ range j₁ then f₁ hx.choose else f₂ ((hr x).resolve_left hx).choose,
    funext fun w => ?_, funext fun w => ?_⟩
  · have hw : j₁ w ∈ range j₁ := ⟨w, rfl⟩
    simp only [comp_apply, dif_pos hw]
    exact congrArg f₁ (h.injective_left hw.choose_spec)
  · by_cases hw : j₂ w ∈ range j₁
    · simp only [comp_apply, dif_pos hw]
      obtain ⟨y, hy, hy'⟩ := (h.eq_iff _ _).1 hw.choose_spec
      rw [hy, hf y, ← hy']
    · simp only [comp_apply, dif_neg hw]
      exact congrArg f₂ (h.injective_right ((hr (j₂ w)).resolve_left hw).choose_spec)

/-- A function on a glued bordism is smooth when it is so on both parts and near the common end
depends on the point of that end alone. -/
theorem contMDiff_of_parts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X.carrier → E} {g : N.carrier → E} (h₁ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, E) ∞ (f ∘ j₁))
    (h₂ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, E) ∞ (f ∘ j₂)) (hg : ContMDiff (𝓡 m) 𝓘(ℝ, E) ∞ g)
    {ε : ℝ} (hε : 0 < ε)
    (hf₁ : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε → f (j₁ (W₁.outCollar p)) = g p.2)
    (hf₂ : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε → f (j₂ (W₂.inCollar p)) = g p.2) :
    ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, E) ∞ f := by
  have hseam (y : N.carrier) : ContMDiffAt (𝓡∂ (m + 1)) 𝓘(ℝ, E) ∞ f
      (bicollar W₁ W₂ j₁ j₂ (0, y)) := by
    refine (h.isLocalDiffeomorphAt_bicollar y).contMDiffAt_of_comp
      ((hg.contMDiffAt.comp (0, y) contMDiffAt_snd).congr_of_eventuallyEq ?_)
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (neg_lt_zero.2 hε) hε)] with q hq
    show f (bicollar W₁ W₂ j₁ j₂ q) = g q.2
    rw [bicollar]
    split_ifs with h0
    · exact hf₁ _ (by simpa [Manifold.halfLineMk] using ⟨by linarith [hq.1], hε⟩)
    · exact hf₂ _ (by simpa [Manifold.halfLineMk] using ⟨hq.2, hε⟩)
  have hleft (y : N.carrier) :
      bicollar W₁ W₂ j₁ j₂ (0, y) = j₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) := by
    simp [bicollar]
  have hzero (t : EuclideanHalfSpace 1) (ht : t.1 0 = 0) : t = Manifold.halfLineMk 0 :=
    (Manifold.halfLineMk_coord t).symm.trans (congrArg Manifold.halfLineMk ht)
  intro x
  rcases (mem_union _ _ _).1 (h.range_union.symm ▸ mem_univ x) with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨⟨t, y⟩, ht, rfl⟩ := hw
      rw [hzero t ht]
      exact hleft y ▸ hseam y
    · exact (h.isLocalDiffeomorphAt_left w hw).contMDiffAt_of_comp (h₁ w)
  · by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨⟨t, y⟩, ht, rfl⟩ := hw
      rw [hzero t ht, ← (h.eq_iff _ _).2 ⟨y, rfl, rfl⟩]
      exact hleft y ▸ hseam y
    · exact (h.isLocalDiffeomorphAt_right w hw).contMDiffAt_of_comp (h₂ w)

end BordismB.IsGluing

end
