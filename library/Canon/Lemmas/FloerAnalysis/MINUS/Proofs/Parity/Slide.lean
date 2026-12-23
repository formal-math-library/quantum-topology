/-
Sliding the common point of two systems along an arc which they share.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Moves
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Push

/-!
# Slides along shared arcs

When the `i`-th circles of two systems share an arc, a push along it carries either end to the
other and each system to itself.  So the value does not depend on which end is the `i`-th entry.

## Main results

* `FloerAnalysis.MinusParity.ParityLaws.value_slide`
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold ContDiff

namespace FloerAnalysis.MinusParity

/-- A bijection keeping a set and fixing the points in one of it and another, not both, keeps the
other. -/
theorem image_eq_self_of_fixed {X : Type*} {P : X → X} {C g : Set X} (hP : Bijective P)
    (hC : P '' C = C) (hg : ∀ x ∈ g, x ∉ C → P x = x) (hgC : ∀ x ∈ C, x ∉ g → P x = x) :
    P '' g = g := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro - ⟨x, hx, rfl⟩
    by_cases hxC : x ∈ C
    · by_contra hn
      exact hn (by rw [hP.1 (hgC (P x) (hC ▸ mem_image_of_mem P hxC) hn)]; exact hx)
    · rwa [hg x hx hxC]
  · by_cases hxC : x ∈ C
    · obtain ⟨y, hy, rfl⟩ : x ∈ P '' C := hC.symm ▸ hxC
      refine ⟨y, ?_, rfl⟩
      by_contra hn
      exact hn (by rw [hgC y hy hn] at hx; exact hx)
    · exact ⟨x, hx, hg x hx hxC⟩

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {n : ℕ} {μ ν : Fin n → SimpleClosedCurve (𝓡 2) F} {Z : Fin n → F}
  {o : ManifoldOrientation (𝓡 2) F}
  {c : (Fin n → SimpleClosedCurve (𝓡 2) F) → (Fin n → SimpleClosedCurve (𝓡 2) F) →
    (Fin n → F) → ZMod 2}

/-- The value does not depend on which end of a shared arc is the entry of the tuple. -/
theorem ParityLaws.value_slide (hc : ParityLaws o c) (hμ : IsCutSystem μ) (hν : IsCutSystem ν)
    (hZ : IsCommonTuple μ ν Z) (i : Fin n) {L : SimpleClosedCurve (𝓡 2) F}
    (hL : L.range = (ν i).range) {u₀ u₁ η : ℝ} (hlt : u₀ ≤ u₁) (hη : 0 < η)
    (hwide : u₁ - u₀ + 2 * η < 1)
    (hseg : ∀ u ∈ Icc (u₀ - η) (u₁ + η), L u ∈ (μ i).range) {K : Set F} (hK : IsClosed K)
    (hμK : (μ i).range ⊆ L.range ∪ K) (hKseg : ∀ u ∈ Icc (u₀ - η) (u₁ + η), L u ∉ K)
    (hend : Z i = L u₁) :
    value c μ ν Z = value c μ ν (update Z i (L u₀)) := by
  obtain ⟨e₀, he₀, hcore, -⟩ := exists_annularBand_subset o isOpen_univ (subset_univ L.range)
  set a := u₀ - η with ha
  set e := shearBand e₀ (fun _ => 0) a
  have he : IsAnnularBand (𝓡 2) e :=
    isAnnularBand_shearBand he₀ contDiff_const (fun _ => rfl) a
  have hcore' : ∀ t, e (t, 0) = L (t + a) := fun t => by
    rw [← hcore]
    simp [e, shearBand, IsAnnularBand.parallel]
  set t₁ := u₁ - u₀ + η with ht₁
  -- a window about the arc off the rest
  set W : Set F := (K ∪ ⋃ j ∈ {j | j ≠ i}, (μ j).range ∪ (ν j).range)ᶜ
  have hW : IsOpen W := (hK.union ((toFinite _).isClosed_biUnion fun j _ =>
    (μ j).isCompact_range.isClosed.union (ν j).isCompact_range.isClosed)).isOpen_compl
  have harc : ∀ t ∈ Icc 0 (t₁ + η), e (t, 0) ∈ W := fun t ht => by
    have hu : t + a ∈ Icc (u₀ - η) (u₁ + η) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hcore']
    simp only [W, mem_compl_iff, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists]
    exact ⟨hKseg _ hu, fun j hj => ⟨fun h => disjoint_left.1 (hμ.1 hj) h (hseg _ hu),
      fun h => disjoint_left.1 (hν.1 hj) h (hL ▸ mem_range_self (t + a))⟩⟩
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) (t₁ + η), e (t, s) ∈ W := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    exact (he.contMDiff.continuous.comp
      (continuous_snd.prodMk continuous_fst)).continuousAt.eventually
      (hW.mem_nhds (harc t ht))
  obtain ⟨r, hr, hrW⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨P, f, hP, -, hPe, hf, -, hout, hkeep⟩ :=
    he.exists_push (ρ := η) (t₁ := t₁) hη le_rfl (by linarith) (by linarith) (by linarith)
      (half_pos hr)
  have hT : IsTwistGenerated (𝓡 2) P := .of_isotopy hP.isCompactlyIsotopicToId
  have hfix : ∀ x ∉ W, P x = x := fun x hx => hout x fun ⟨q, hq, hqe⟩ => hx <| hqe ▸
    hrW (by rw [Real.dist_eq, sub_zero]; exact (abs_le.2 hq.2).trans_lt (half_lt_self hr)) _ hq.1
  have hj : ∀ j, j ≠ i → ∀ x, x ∈ (μ j).range ∪ (ν j).range → P x = x := fun j hj x hx =>
    hfix x fun h => h (.inr (mem_biUnion (x := j) hj hx))
  have hLP : P '' L.range = L.range := by
    refine Subset.antisymm ?_ ?_
    · rintro - ⟨-, ⟨u, rfl⟩, rfl⟩
      have h := hPe (u - a, 0)
      rw [hcore', sub_add_cancel] at h
      exact ⟨_, ((h.trans (hcore' _))).symm⟩
    · rintro - ⟨u, rfl⟩
      obtain ⟨y, hy⟩ := hT.bijective.2 (L u)
      have hu : L u = e (u - a, 0) := by rw [hcore', sub_add_cancel]
      obtain ⟨hiff, hh⟩ := hkeep y
      have hye : y ∈ range e := hiff.1 (hy.trans hu ▸ mem_range_self _)
      obtain ⟨⟨t, s⟩, rfl⟩ := hye
      rw [hy, hu] at hh
      have hh' := hh (mem_range_self _)
      rw [show extend e Prod.snd 0 (e (u - a, 0)) = (0 : ℝ) from he.bandHeight_apply (u - a, 0),
        show extend e Prod.snd 0 (e (t, s)) = s from he.bandHeight_apply (t, s)] at hh'
      exact ⟨e (t, s), by rw [← hh', hcore']; exact mem_range_self _, hy⟩
  have hgP : P '' (μ i).range = (μ i).range := by
    refine image_eq_self_of_fixed hT.bijective hLP (fun x hx hxL => ?_) fun x hx hxg => ?_
    · exact hfix x fun h => h (.inl ((hμK hx).resolve_left hxL))
    · refine hout x ?_
      rintro ⟨⟨t, s⟩, hq, hqe⟩
      obtain ⟨u, rfl⟩ := hx
      have hu : L u = e (u - a, 0) := by rw [hcore', sub_add_cancel]
      obtain ⟨hs, -⟩ := he.injective_mod _ _ (hqe.trans hu)
      simp only at hs
      refine hxg ?_
      rw [← hqe, hs, hcore']
      exact hseg _ ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  have hμP : ∀ j, (μ j).range = P '' (μ j).range := fun j => by
    rcases eq_or_ne j i with rfl | hne
    · exact hgP.symm
    · exact ((image_congr fun x hx => hj j hne x (.inl hx)).trans (image_id _)).symm
  have hνP : ∀ j, (ν j).range = P '' (ν j).range := fun j => by
    rcases eq_or_ne j i with rfl | hne
    · rw [← hL, hLP]
    · exact ((image_congr fun x hx => hj j hne x (.inr hx)).trans (image_id _)).symm
  have hPZ : P ∘ Z = update Z i (L u₀) := funext fun j => by
    rcases eq_or_ne j i with rfl | hne
    · rw [update_self, comp_apply, hend, show L u₁ = e (t₁, 0) by
        rw [hcore', ht₁, ha]; congr 1; ring, hPe, hf, hcore', ha]
      congr 1
      ring
    · rw [update_of_ne hne, comp_apply, hj j hne _ (.inl (hZ j).1)]
  rw [← hPZ]
  exact (hc.value_map hT hμ hν hZ hμP hνP).symm

end FloerAnalysis.MinusParity
