/-
Regluings by isotopic gluing maps.
-/
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Interior
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Surgery
import Canon.Lemmas.Manifold3.Heegaard

/-!
# Regluings by isotopic maps are homeomorphic

An isotopy of the gluing map, run through a collar of the surface in the second piece, carries
one regluing onto the other by a homeomorphism which respects the first pieces.

## Main results

* `IsRegluingData.exists_homeomorph_of_isotopy`: the homeomorphism;
* `IsRegluingData.compactSpace`, `IsRegluingData.connectedSpace`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Regluing

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {N' : Type} [TopologicalSpace N'] [T2Space N']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {oN' : Manifold.Orientation (𝓡 3) N'} {H₁ H₂ : Set M}
  {ψ ψ' : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)} {j₁ j₂ : M → N} {j₁' j₂' : M → N'}

omit [T2Space M] in
/-- A regluing of a compact manifold is compact. -/
theorem IsRegluingData.compactSpace [CompactSpace M] (hs : Manifold3.IsTwoSidedSplitting H₁ H₂)
    (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂) : CompactSpace N :=
  ⟨h.cover ▸ (hs.1.isCompact.image_of_continuousOn h.continuousOn_fst).union
    (hs.2.1.isCompact.image_of_continuousOn h.continuousOn_snd)⟩

/-- A regluing along a Heegaard splitting is connected. -/
theorem IsRegluingData.connectedSpace {g : ℕ} (hH : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂) : ConnectedSpace N := by
  obtain ⟨z, hz⟩ := hH.isConnected_inter.nonempty
  have h1 := hH.isConnected_fst.image j₁ h.continuousOn_fst
  have h2 := hH.isConnected_snd.image j₂ h.continuousOn_snd
  rw [connectedSpace_iff_univ, ← h.cover]
  exact h1.union ⟨j₁ z, ⟨z, hz.1, rfl⟩, ψ ⟨z, hz⟩, (ψ ⟨z, hz⟩).2.2, (h.glue ⟨z, hz⟩).symm⟩ h2

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The push of an isotopy through the collar in the second piece. -/
theorem exists_collarPush [CompactSpace ↥(H₁ ∩ H₂)]
    {c : ↥(H₁ ∩ H₂) × ℝ → M} (hc : IsBicollar H₁ H₂ c) (hs : Manifold3.IsTwoSidedSplitting H₁ H₂)
    (G : ℝ → (↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)))
    (hG : Continuous fun p : ℝ × ↥(H₁ ∩ H₂) => G p.1 p.2) (h0 : ∀ z, G 0 z = z) :
    ∃ Q : M → M, Bijective Q ∧ ContinuousOn Q H₂ ∧ (∀ x, Q x ∈ H₂ ↔ x ∈ H₂) ∧
      ∀ z : ↥(H₁ ∩ H₂), Q z = G 1 z := by
  let lev : ℝ → ℝ := fun t => 1 - (projIcc 0 1 zero_le_one t : ℝ)
  have hlev : Continuous lev := continuous_const.sub (continuous_subtype_val.comp continuous_projIcc)
  let Δ : ↥(H₁ ∩ H₂) × ℝ → ↥(H₁ ∩ H₂) × ℝ := fun p => (G (lev p.2) p.1, p.2)
  have hΔ : Bijective Δ := by
    refine bijective_iff_has_inverse.2 ⟨fun p => ((G (lev p.2)).symm p.1, p.2), fun p => ?_,
      fun p => ?_⟩ <;> simp [Δ]
  have hΔc : Continuous Δ := (hG.comp ((hlev.comp continuous_snd).prodMk continuous_fst)).prodMk
    continuous_snd
  have hinj := hc.isOpenEmbedding.injective
  let Q : M → M := extend c (c ∘ Δ) id
  have hQc : ∀ p, Q (c p) = c (Δ p) := fun p => hinj.extend_apply _ _ p
  have hQo : ∀ x ∉ range c, Q x = x := fun x hx => extend_apply' _ _ _ hx
  have hmem : ∀ x, Q x ∈ range c ↔ x ∈ range c := fun x => by
    by_cases hx : x ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      rw [hQc]
      simp
    · rw [hQo x hx]
  refine ⟨Q, ⟨fun x y hxy => ?_, fun y => ?_⟩, ?_, fun x => ?_, fun z => ?_⟩
  · have hiff : x ∈ range c ↔ y ∈ range c := by rw [← hmem x, ← hmem y, hxy]
    by_cases hx : x ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hiff.1 (mem_range_self p)
      rw [hQc, hQc] at hxy
      rw [hΔ.injective (hinj hxy)]
    · rwa [hQo x hx, hQo y (mt hiff.2 hx)] at hxy
  · by_cases hy : y ∈ range c
    · obtain ⟨q, rfl⟩ := hy
      obtain ⟨p, rfl⟩ := hΔ.surjective q
      exact ⟨c p, hQc p⟩
    · exact ⟨y, hQo y hy⟩
  · let A := c '' (univ ×ˢ Icc (0 : ℝ) 1)
    let B := H₂ \ c '' (univ ×ˢ Iio (1 : ℝ))
    have hA : IsClosed A :=
      ((isCompact_univ.prod isCompact_Icc).image hc.isOpenEmbedding.continuous).isClosed
    have hB : IsClosed B :=
      hs.2.1.sdiff (hc.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Iio))
    refine (ContinuousOn.union_of_isClosed ?_ ?_ hA hB).mono fun x hx => ?_
    · refine hc.isOpenEmbedding.isInducing.continuousOn_image_iff.2 ?_
      exact ((hc.isOpenEmbedding.continuous.comp hΔc).continuousOn).congr fun p _ => hQc p
    · refine continuousOn_id.congr fun x hx => ?_
      by_cases hxr : x ∈ range c
      · obtain ⟨⟨z, t⟩, rfl⟩ := hxr
        have ht : 1 ≤ t := not_lt.1 fun ht => hx.2 ⟨(z, t), ⟨mem_univ _, ht⟩, rfl⟩
        rw [hQc]
        simp [Δ, lev, projIcc_of_right_le _ ht, h0]
      · exact hQo x hxr
    · by_cases hxc : x ∈ c '' (univ ×ˢ Iio (1 : ℝ))
      · obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hxc
        exact Or.inl ⟨(z, t), ⟨mem_univ _, (hc.mem_snd_iff z t).1 hx, le_of_lt ht⟩, rfl⟩
      · exact Or.inr ⟨hx, hxc⟩
  · by_cases hx : x ∈ range c
    · obtain ⟨⟨z, t⟩, rfl⟩ := hx
      rw [hQc]
      simp [Δ, hc.mem_snd_iff]
    · rw [hQo x hx]
  · rw [← hc.apply_zero z, hQc, ← hc.apply_zero (G 1 z)]
    simp [Δ, lev, projIcc_left]

/-- Regluings by isotopic gluing maps are homeomorphic, respecting the first pieces. -/
theorem IsRegluingData.exists_homeomorph_of_isotopy [CompactSpace M]
    (hs : Manifold3.IsTwoSidedSplitting H₁ H₂) (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂)
    (h' : IsRegluingData oM H₁ H₂ ψ' oN' j₁' j₂')
    (Γ : ℝ → (↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)))
    (hΓ : Continuous fun p : ℝ × ↥(H₁ ∩ H₂) => Γ p.1 p.2) (h0 : Γ 0 = ψ) (h1 : Γ 1 = ψ') :
    ∃ Φ : N ≃ₜ N', ∀ x ∈ H₁, Φ (j₁ x) = j₁' x := by
  have : CompactSpace ↥(H₁ ∩ H₂) := isCompact_iff_compactSpace.1 hs.2.2.2.1
  have := h.compactSpace hs
  obtain ⟨c, hc⟩ := exists_isBicollar hs
  obtain ⟨Q, hQ, hQc, hQ2, hQz⟩ := exists_collarPush hc hs (fun t => ψ.symm.trans (Γ t))
    (hΓ.comp (continuous_fst.prodMk (ψ.symm.continuous.comp continuous_snd)))
    (fun z => by simp [h0])
  have hQψ : ∀ z : ↥(H₁ ∩ H₂), Q (ψ z) = ψ' z := fun z => by simp [hQz, h1]
  classical
  let f : N → N' := fun y =>
    if hy : y ∈ j₁ '' H₁ then j₁' hy.choose
    else j₂' (Q ((h.cover.symm.subset (mem_univ y)).resolve_left hy).choose)
  have hf₁ : ∀ x ∈ H₁, f (j₁ x) = j₁' x := fun x hx => by
    have hy : j₁ x ∈ j₁ '' H₁ := mem_image_of_mem _ hx
    simp only [f, dif_pos hy]
    rw [h.injOn_fst hy.choose_spec.1 hx hy.choose_spec.2]
  have hf₂ : ∀ x ∈ H₂, f (j₂ x) = j₂' (Q x) := fun x hx => by
    by_cases hy : j₂ x ∈ j₁ '' H₁
    · obtain ⟨z, hz, hzx⟩ := h.inter_eq.subset ⟨hy, mem_image_of_mem _ hx⟩
      rw [← hzx, hf₁ z hz.1]
      have hxz : x = ψ ⟨z, hz⟩ :=
        h.injOn_snd hx (ψ ⟨z, hz⟩).2.2 (hzx.symm.trans (h.glue ⟨z, hz⟩))
      rw [hxz, hQψ]
      exact h'.glue ⟨z, hz⟩
    · have hy' := (h.cover.symm.subset (mem_univ (j₂ x))).resolve_left hy
      simp only [f, dif_neg hy]
      rw [h.injOn_snd hy'.choose_spec.1 hx hy'.choose_spec.2]
  have hfc : Continuous f := by
    rw [← continuousOn_univ, ← h.cover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ ?_ ?_
    · have e : j₁ '' H₁ = H₁.domRestrict j₁ '' univ := by rw [image_univ, range_domRestrict]
      rw [e, h.isClosedEmbedding_fst.isEmbedding.isInducing.continuousOn_image_iff]
      exact (h'.isClosedEmbedding_fst.continuous.continuousOn).congr fun x _ => hf₁ x x.2
    · have e : j₂ '' H₂ = H₂.domRestrict j₂ '' univ := by rw [image_univ, range_domRestrict]
      rw [e, h.isClosedEmbedding_snd.isEmbedding.isInducing.continuousOn_image_iff]
      refine ContinuousOn.congr (f := fun x : H₂ => j₂' (Q x)) ?_ fun x _ => hf₂ x x.2
      exact (h'.continuousOn_snd.comp_continuous
        (continuousOn_iff_continuous_domRestrict.1 hQc) fun x => (hQ2 _).2 x.2).continuousOn
    · rw [← range_domRestrict]
      exact h.isClosedEmbedding_fst.isClosed_range
    · rw [← range_domRestrict]
      exact h.isClosedEmbedding_snd.isClosed_range
  have hsurj : Surjective f := fun y => by
    rcases h'.cover.symm.subset (mem_univ y) with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨j₁ x, hf₁ x hx⟩
    · obtain ⟨x', rfl⟩ := hQ.surjective x
      exact ⟨j₂ x', hf₂ x' ((hQ2 x').1 hx)⟩
  have hinj : Injective f := by
    have mixed : ∀ x ∈ H₁, ∀ y ∈ H₂, f (j₁ x) = f (j₂ y) → j₁ x = j₂ y := by
      intro x hx y hy he
      rw [hf₁ x hx, hf₂ y hy] at he
      obtain ⟨z, hz, hzx⟩ := h'.inter_eq.subset
        ⟨mem_image_of_mem _ hx, ⟨Q y, (hQ2 y).2 hy, he.symm⟩⟩
      obtain rfl : z = x := h'.injOn_fst hz.1 hx hzx
      have hQy : Q y = Q (ψ ⟨z, hz⟩) := by
        rw [hQψ]
        exact h'.injOn_snd ((hQ2 y).2 hy) (ψ' ⟨z, hz⟩).2.2 (he.symm.trans (h'.glue ⟨z, hz⟩))
      rw [hQ.injective hQy]
      exact h.glue ⟨z, hz⟩
    intro y₁ y₂ he
    rcases h.cover.symm.subset (mem_univ y₁) with ⟨x₁, hx₁, rfl⟩ | ⟨x₁, hx₁, rfl⟩ <;>
      rcases h.cover.symm.subset (mem_univ y₂) with ⟨x₂, hx₂, rfl⟩ | ⟨x₂, hx₂, rfl⟩
    · rw [hf₁ x₁ hx₁, hf₁ x₂ hx₂] at he
      rw [h'.injOn_fst hx₁ hx₂ he]
    · exact mixed x₁ hx₁ x₂ hx₂ he
    · exact (mixed x₂ hx₂ x₁ hx₁ he.symm).symm
    · rw [hf₂ x₁ hx₁, hf₂ x₂ hx₂] at he
      rw [hQ.injective (h'.injOn_snd ((hQ2 _).2 hx₁) ((hQ2 _).2 hx₂) he)]
  exact ⟨hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩), hf₁⟩

end FiniteTypeFoundations.Regluing
