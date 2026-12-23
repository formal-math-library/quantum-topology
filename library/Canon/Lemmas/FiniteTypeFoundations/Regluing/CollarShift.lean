import Canon.Lemmas.FiniteTypeFoundations.Regluing.Basic
import Mathlib.Topology.UnitInterval

/-!
# Shifts of the levels of a bicollar

A continuous function of the level which fixes the levels outside a bounded interval
moves the points of the bicollar along their lines, and this motion is a homotopy of the identity.

## Main results

* `IsBicollar.exists_homotopy_level`: the homotopy.
-/

open Set Topology Function unitInterval

noncomputable section

namespace FiniteTypeFoundations.Regluing

variable {M : Type} [TopologicalSpace M] [T2Space M] {H₁ H₂ : Set M}
  [CompactSpace ↥(H₁ ∩ H₂)] {c : ↥(H₁ ∩ H₂) × ℝ → M}

/-- **Shifting the levels.** -/
theorem IsBicollar.exists_homotopy_level (hc : IsBicollar H₁ H₂ c) {φ : ℝ → ℝ} (hφ : Continuous φ)
    {a b : ℝ} (hout : ∀ t ∉ Ioo a b, φ t = t) :
    ∃ F : C(I × M, M), (∀ x, F (0, x) = x) ∧
      (∀ s z t, F (s, c (z, t)) = c (z, (1 - (s : ℝ)) * t + s * φ t)) ∧
      ∀ s x, x ∉ c '' (univ ×ˢ Ioo a b) → F (s, x) = x := by
  let G : I × M → M := fun q =>
    extend c (fun p => c (p.1, (1 - (q.1 : ℝ)) * p.2 + q.1 * φ p.2)) id q.2
  have hinj := hc.isOpenEmbedding.injective
  have hGc : ∀ s z t, G (s, c (z, t)) = c (z, (1 - (s : ℝ)) * t + s * φ t) := fun s z t =>
    hinj.extend_apply _ _ (z, t)
  have hG : ∀ s x, x ∉ c '' (univ ×ˢ Ioo a b) → G (s, x) = x := fun s x hx => by
    by_cases hxc : x ∈ range c
    · obtain ⟨⟨z, t⟩, rfl⟩ := hxc
      rw [hGc, hout t fun ht => hx ⟨(z, t), ⟨mem_univ _, ht⟩, rfl⟩]
      congr 2
      ring
    · exact extend_apply' _ _ _ hxc
  have hopen : IsOpen (c '' (univ ×ˢ Ioo a b)) :=
    hc.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have hclosed : IsClosed (c '' (univ ×ˢ Icc a b)) :=
    ((isCompact_univ.prod isCompact_Icc).image hc.isOpenEmbedding.continuous).isClosed
  have hcont : Continuous G := by
    rw [← continuousOn_univ, show (univ : Set (I × M)) = univ ×ˢ (c '' (univ ×ˢ Icc a b)) ∪
        univ ×ˢ (c '' (univ ×ˢ Ioo a b))ᶜ from
      (eq_univ_of_forall fun (q : I × M) => (em (q.2 ∈ c '' (univ ×ˢ Ioo a b))).imp
        (fun h => ⟨mem_univ _, image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) h⟩)
        fun h => ⟨mem_univ _, h⟩).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hclosed)
      (isClosed_univ.prod hopen.isClosed_compl)
    · let J : I × (↥(H₁ ∩ H₂) × ℝ) → I × M := Prod.map id c
      have hJ : IsEmbedding J := IsEmbedding.id.prodMap hc.isOpenEmbedding.isEmbedding
      rw [show (univ : Set I) ×ˢ (c '' (univ ×ˢ Icc a b)) =
          J '' (univ ×ˢ (univ ×ˢ Icc a b)) by
        rw [prodMap_image_prod, image_id], hJ.isInducing.continuousOn_image_iff]
      exact (hc.isOpenEmbedding.continuous.comp (f := fun q : I × (↥(H₁ ∩ H₂) × ℝ) =>
        (q.2.1, (1 - (q.1 : ℝ)) * q.2.2 + q.1 * φ q.2.2)) (by fun_prop)).continuousOn.congr
          fun q _ => hGc q.1 q.2.1 q.2.2
    · exact continuousOn_snd.congr fun q hq => hG q.1 q.2 hq.2
  refine ⟨⟨G, hcont⟩, fun x => ?_, hGc, hG⟩
  change G (0, x) = x
  by_cases hxc : x ∈ range c
  · obtain ⟨⟨z, t⟩, rfl⟩ := hxc
    simp [hGc]
  · exact extend_apply' _ _ _ hxc

end FiniteTypeFoundations.Regluing
