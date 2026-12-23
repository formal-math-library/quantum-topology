import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Products of one-point compactifications

The product of the one-point compactifications of finitely many Hausdorff spaces maps continuously
to the one-point compactification of their product.

## Main definitions

* `ComplementaryLemmas.Wedge.smash`: this map.
-/

open OnePoint Topology

noncomputable section

namespace ComplementaryLemmas.Wedge

variable {ι : Type*} {B : ι → Type*}

open Classical in
/-- The map `∏ Bᵢ⁺ → (∏ Bᵢ)⁺`. -/
def smash (x : ∀ i, OnePoint (B i)) : OnePoint (∀ i, B i) :=
  if h : ∃ b : ∀ i, B i, x = fun i => OnePoint.some (b i) then OnePoint.some h.choose else ∞

theorem smash_coe (b : ∀ i, B i) : smash (fun i => OnePoint.some (b i)) = OnePoint.some b := by
  have h : ∃ b' : ∀ i, B i, (fun i => OnePoint.some (b i)) = fun i => OnePoint.some (b' i) :=
    ⟨b, rfl⟩
  rw [smash, dif_pos h]
  exact congrArg OnePoint.some (funext fun i => (OnePoint.coe_injective
    (congrFun h.choose_spec i)).symm)

theorem smash_infty {x : ∀ i, OnePoint (B i)} {i : ι} (h : x i = ∞) : smash x = ∞ :=
  dif_neg fun ⟨b, hb⟩ => OnePoint.coe_ne_infty (b i) ((congrFun hb i).symm.trans h)

theorem eq_coe_or_infty (x : ∀ i, OnePoint (B i)) :
    (∃ b : ∀ i, B i, x = fun i => OnePoint.some (b i)) ∨ ∃ i, x i = ∞ := by
  by_cases h : ∃ i, x i = ∞
  · exact .inr h
  · push Not at h
    choose b hb using fun i => OnePoint.ne_infty_iff_exists.1 (h i)
    exact .inl ⟨b, funext fun i => (hb i).symm⟩

theorem continuous_smash [Finite ι] [∀ i, TopologicalSpace (B i)] [∀ i, T2Space (B i)] :
    Continuous (smash (B := B)) := by
  refine continuous_def.2 fun O hO => isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨b, rfl⟩ | ⟨i, hi⟩ := eq_coe_or_infty x
  · rw [Set.mem_preimage, smash_coe] at hx
    refine Filter.mem_of_superset (((IsOpenEmbedding.piMap fun i => isOpenEmbedding_coe).isOpenMap _
      (hO.preimage continuous_coe)).mem_nhds ⟨b, hx, rfl⟩) ?_
    rintro _ ⟨b', hb', rfl⟩
    change smash (fun i => OnePoint.some (b' i)) ∈ O
    rwa [smash_coe]
  · rw [Set.mem_preimage, smash_infty hi] at hx
    have hC := (((isOpen_iff_of_mem hx).1 hO).2).image (continuous_apply i)
    refine Filter.mem_of_superset (((isOpen_compl_image_coe.2 ⟨hC.isClosed, hC⟩).preimage
      (continuous_apply i)).mem_nhds (by simp [hi])) fun x' hx' => ?_
    obtain ⟨b, rfl⟩ | ⟨j, hj⟩ := eq_coe_or_infty x'
    · rw [Set.mem_preimage, smash_coe]
      by_contra h
      exact hx' ⟨b i, ⟨b, h, rfl⟩, rfl⟩
    · rwa [Set.mem_preimage, smash_infty hj]

end ComplementaryLemmas.Wedge
