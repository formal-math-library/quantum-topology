/-
In the double of a handlebody, part of the collar of one copy is shifted into the other copy.
-/
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.DoubleCopies
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Links3.Topology.ExtendHomeomorph

/-!
# Shifts along the collar of a double

In the double of a handlebody the collars of the Heegaard surface in the two copies form a bicollar.
A homeomorphism of the double moves points along it, from the first copy into the second one.

## Main results

* `ComparisonTheorems.SkeinHermitianForm.IsHandlebodyDouble.exists_bicollar`: the bicollar.
* `ComparisonTheorems.SkeinHermitianForm.IsHandlebodyDouble.exists_collarShift`: the homeomorphism.
-/

open Set Metric Function Topology WRT
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

/-- A homeomorphism of the line that moves the interval `[a, b]` up by one, and nothing outside an
interval that ends at `1`. -/
theorem exists_homeomorph_shift {a' a b : ℝ} (ha : a' < a) (hb : b < 0) :
    ∃ ξ : ℝ ≃ₜ ℝ, (∀ k ∈ Icc a b, ξ k = k + 1) ∧ ∀ k ∉ Ioo a' 1, ξ k = k := by
  have h1 : 0 < a - a' := sub_pos.2 ha
  have h2 : 1 < 1 - b := by linarith
  let f : ℝ → ℝ := fun k =>
    max k (min (k + 1) (min (k + (k - a') / (a - a')) (k + (1 - k) / (1 - b))))
  have hf : StrictMono f := fun k l hkl => by
    have h3 : (l - k) / (1 - b) < l - k := div_lt_self (sub_pos.2 hkl) h2
    have h4 : (l - k) / (1 - b) = (1 - k) / (1 - b) - (1 - l) / (1 - b) := by
      rw [← sub_div]
      ring
    refine max_lt_max hkl (min_lt_min (by linarith) (min_lt_min ?_ (by linarith)))
    gcongr
  have hid : ∀ k ∉ Ioo a' 1, f k = k := fun k hk => by
    refine max_eq_left ((min_le_right _ _).trans ?_)
    rcases le_or_gt k a' with h | h
    · refine (min_le_left _ _).trans ?_
      linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) h1.le]
    · have h3 : 1 ≤ k := not_lt.1 fun h' => hk ⟨h, h'⟩
      refine (min_le_right _ _).trans ?_
      linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h3) (zero_lt_one.trans h2).le]
  have hc : Continuous f := by fun_prop
  have hs : Surjective f := hc.surjective
    (Filter.tendsto_atTop_mono (fun k => le_max_left _ _) Filter.tendsto_id)
    (Filter.tendsto_id.congr' (by
      filter_upwards [Filter.eventually_le_atBot a'] with k hk
      exact (hid k fun h => h.1.not_ge hk).symm))
  refine ⟨(hf.orderIsoOfSurjective f hs).toHomeomorph, fun k hk => ?_, hid⟩
  have h3 : 1 ≤ (k - a') / (a - a') := (one_le_div h1).2 (by linarith [hk.1])
  have h4 : 1 ≤ (1 - k) / (1 - b) := (one_le_div (by linarith)).2 (by linarith [hk.2])
  show f k = k + 1
  rw [show f k = max k (min (k + 1) (min (k + (k - a') / (a - a')) (k + (1 - k) / (1 - b)))) from
    rfl, min_eq_left (le_min (by linarith) (by linarith)), max_eq_right (by linarith)]

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} {s : HeegaardSplitting oF g}
  {N : BordismB.ClosedOrientedManifold 3}
  {i₁ i₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier}

/-- The collars of the Heegaard surface in the two copies of the closed handlebody are the two
halves of a bicollar. -/
theorem IsHandlebodyDouble.exists_bicollar (h : IsHandlebodyDouble s N i₁ i₂) :
    ∃ β : F × ℝ → N.carrier, IsOpenEmbedding β ∧
      (∀ x, ∀ k ≤ 0, β (x, k) = i₁ (s.bicollar (x, k))) ∧
      ∀ x, ∀ k, 0 ≤ k → β (x, k) = i₂ (s.bicollar (x, -k)) := by
  obtain ⟨⟨hc₁, hi₁⟩, hc₂, hi₂⟩ := h.continuousOn_and_injOn
  have hc : Continuous s.bicollar := s.isLocalDiffeomorph.contMDiff.continuous
  have hup : ∀ x, ∀ k ≤ (0 : ℝ), s.bicollar (x, k) ∉ s.upper := fun x k hk hu =>
    ((s.isSplittingCollar.mem_right_iff x k).1 hu).not_ge hk
  have h0 : ∀ x, i₁ (s.bicollar (x, 0)) = i₂ (s.bicollar (x, 0)) := fun x =>
    (h.eq_iff (hup x 0 le_rfl) (hup x 0 le_rfl)).2 ⟨rfl, fun hl =>
      ((s.isSplittingCollar.mem_left_iff x 0).1 hl).false⟩
  let β : F × ℝ → N.carrier := fun p =>
    if p.2 ≤ 0 then i₁ (s.bicollar p) else i₂ (s.bicollar (p.1, -p.2))
  have h1 : ∀ x, ∀ k ≤ 0, β (x, k) = i₁ (s.bicollar (x, k)) := fun x k hk => if_pos hk
  have h2 : ∀ x, ∀ k, 0 ≤ k → β (x, k) = i₂ (s.bicollar (x, -k)) := fun x k hk => by
    rcases hk.eq_or_lt with rfl | hk
    · rw [h1 x 0 le_rfl, h0, neg_zero]
    · exact if_neg hk.not_ge
  have hβ : Continuous β := by
    refine continuous_if_le continuous_snd continuous_const
      (hc₁.comp hc.continuousOn fun p hp => hup p.1 p.2 hp)
      (hc₂.comp (by fun_prop) fun p hp => hup p.1 (-p.2) (neg_nonpos.2 hp)) ?_
    rintro ⟨x, k⟩ rfl
    rw [h0, neg_zero]
  have hβi : Injective β := by
    have key : ∀ x k y l, k ≤ 0 → 0 ≤ l → β (x, k) = β (y, l) → (x, k) = (y, l) := by
      intro x k y l hk hl he
      rw [h1 x k hk, h2 y l hl, h.eq_iff (hup x k hk) (hup y _ (neg_nonpos.2 hl))] at he
      obtain ⟨rfl, h3⟩ := Prod.ext_iff.1 (s.injective he.1)
      have h4 : ¬ k < 0 := fun h' => he.2 ((s.isSplittingCollar.mem_left_iff x k).2 h')
      exact Prod.ext rfl (by linarith [show k = -l from h3])
    rintro ⟨x, k⟩ ⟨y, l⟩ he
    rcases le_total k 0 with hk | hk <;> rcases le_total l 0 with hl | hl
    · rw [h1 x k hk, h1 y l hl] at he
      exact s.injective (hi₁ (hup x k hk) (hup y l hl) he)
    · exact key x k y l hk hl he
    · exact (key y l x k hl hk he.symm).symm
    · rw [h2 x k hk, h2 y l hl] at he
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1
        (s.injective (hi₂ (hup x _ (neg_nonpos.2 hk)) (hup y _ (neg_nonpos.2 hl)) he))
      exact Prod.ext h3 (neg_injective h4)
  refine ⟨β, .of_continuous_injective_isOpenMap hβ hβi ?_, h1, h2⟩
  refine Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 3)) rfl
    continuous_id injective_id (fun p => ?_)
    (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) q, mem_chart_source _ q⟩) hβ hβi
  obtain ⟨Φ, hp, -⟩ := s.isLocalDiffeomorph p
  exact ⟨Φ.toOpenPartialHomeomorph.trans (chartAt (EuclideanSpace ℝ (Fin 3)) (Φ p)),
    hp, mem_chart_source (EuclideanSpace ℝ (Fin 3)) (Φ p)⟩

/-- **Shift along the collar.**  A homeomorphism of the double takes part of the collar of the first
copy to its mirror image in the collar of the second one, and moves nothing further inside. -/
theorem IsHandlebodyDouble.exists_collarShift (h : IsHandlebodyDouble s N i₁ i₂) {a' a b : ℝ}
    (ha : a' < a) (hb : b < 0) :
    ∃ Ξ : N.carrier ≃ₜ N.carrier,
      (∀ x, ∀ k ∈ Icc a b, -1 ≤ k → Ξ (i₁ (s.bicollar (x, k))) = i₂ (s.bicollar (x, -1 - k))) ∧
      ∀ p ∉ s.upper, p ∉ s.bicollar '' (univ ×ˢ Ioc a' 0) → Ξ (i₁ p) = i₁ p := by
  obtain ⟨⟨-, hi₁⟩, -⟩ := h.continuousOn_and_injOn
  obtain ⟨β, hβ, h1, h2⟩ := h.exists_bicollar
  obtain ⟨ξ, hξ, hξ'⟩ := exists_homeomorph_shift ha hb
  have : CompactSpace F := (compactSpace_of_bicollar s.isHeegaardSplitting s.isLocalDiffeomorph
    s.injective s.image_zero).1
  obtain ⟨Ξ, hΞ, hΞ'⟩ := Published3.Links.exists_homeomorph_extend hβ
    ((Homeomorph.refl F).prodCongr ξ) (isCompact_univ.prod (isCompact_Icc (a := a') (b := 1)))
    fun x hx => Prod.ext rfl (hξ' _ fun hx' => hx ⟨mem_univ _, Ioo_subset_Icc_self hx'⟩)
  refine ⟨Ξ, fun x k hk hk1 => ?_, fun p hp hpc => ?_⟩
  · rw [← h1 x k (hk.2.trans hb.le), hΞ]
    show β (x, ξ k) = _
    rw [hξ k hk, h2 x _ (by linarith), neg_add']
    congr 3
    ring
  · by_cases hpβ : i₁ p ∈ β '' (univ ×ˢ Icc a' 1)
    · obtain ⟨⟨x, k⟩, ⟨-, hk⟩, he⟩ := hpβ
      rw [← he, hΞ]
      refine congrArg β (Prod.ext rfl (hξ' k fun hk' => ?_))
      rcases le_total k 0 with h0 | h0
      · rw [h1 x k h0] at he
        have hu : s.bicollar (x, k) ∉ s.upper := fun hu =>
          ((s.isSplittingCollar.mem_right_iff x k).1 hu).not_ge h0
        exact hpc ⟨(x, k), ⟨mem_univ _, hk'.1, h0⟩, hi₁ hu hp he⟩
      · rw [h2 x k h0] at he
        have hu : s.bicollar (x, -k) ∉ s.upper := fun hu =>
          ((s.isSplittingCollar.mem_right_iff x (-k)).1 hu).not_ge (neg_nonpos.2 h0)
        obtain ⟨rfl, h3⟩ := (h.eq_iff hp hu).1 he.symm
        have h4 : k = 0 := le_antisymm (not_lt.1 fun h' => h3
          ((s.isSplittingCollar.mem_left_iff x (-k)).2 (neg_lt_zero.2 h'))) h0
        subst h4
        exact hpc ⟨(x, -0), ⟨mem_univ _, by rw [neg_zero]; exact hk'.1, neg_zero.le⟩, rfl⟩
    · exact hΞ' _ hpβ

end ComparisonTheorems.SkeinHermitianForm
