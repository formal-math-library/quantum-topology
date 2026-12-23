/-
Surgery rel boundary where the regluing of a piece is replaced by another one.
-/
import Canon.FiniteTypeFoundations.FiniteType.Surgery
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Puncture

/-!
# Replacing the regluing of a piece

Surgery along solid tori in an open piece of a space contains the surgery of the piece as an open
part, whose complement is the image of the complement of the piece.  So another regluing of the
piece with the same result, and the same map outside a compact set, gives a surgery of the space
with the same result rel boundary.

## Main results

* `FiniteTypeFoundations.IsTopologicalRegluing.exists_push`: the open part.
* `FiniteTypeFoundations.IsSurgeryRelBoundary.of_eventuallyEq`: the replacement.
-/

open Set Metric Topology Filter Clasper

noncomputable section

namespace FiniteTypeFoundations

variable {ι ι' X M N W W' : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace W]
  [TopologicalSpace W'] {κ : ι → ℝ × ℂ → W} {κ' : ι' → ℝ × ℂ → W} {ψ ψ' : W → W'}
  {σ : ι → ℝ × ℂ → W'} {σ' : ι' → ℝ × ℂ → W'}

/-- A point of the reglued space is the image of a point off the cores or on a new core. -/
theorem IsTopologicalRegluing.exists_eq (hκ : IsOpenSolidTori κ)
    (h : IsTopologicalRegluing κ ψ σ) (y : W') :
    (∃ p ∈ (GraphClasper.tubeCores κ)ᶜ, ψ p = y) ∨ ∃ x s, σ x (s, 0) = y := by
  by_cases hy : y ∈ GraphClasper.tubeCores σ
  · exact .inr (by simpa [GraphClasper.tubeCores] using hy)
  · exact .inl ((h.image_compl_tubeCores hκ).ge hy)

/-- Regluing in a piece is an open part of regluing in the space, whose complement is the image
of the complement of the piece. -/
theorem IsTopologicalRegluing.exists_push {j : W → M} (hj : IsOpenEmbedding j)
    (hκ : IsOpenSolidTori κ) (h : IsTopologicalRegluing κ ψ σ) {φ : M → N}
    {ν : ι → ℝ × ℂ → N} (hN : IsTopologicalRegluing (fun x => j ∘ κ x) φ ν) :
    ∃ f : W' → N, IsOpenEmbedding f ∧
      (∀ p ∈ (GraphClasper.tubeCores κ)ᶜ, f (ψ p) = φ (j p)) ∧
      range f = (φ '' (range j)ᶜ)ᶜ := by
  have hcases := h.exists_eq hκ
  obtain ⟨hψ, ⟨hσ, hσinj⟩, hσc, hcov, hglue⟩ := h
  obtain ⟨hφ, ⟨hν, hνinj⟩, hνc, hNcov, hNglue⟩ := hN
  set C := GraphClasper.tubeCores κ
  have hcores : GraphClasper.tubeCores (fun x => j ∘ κ x) = j '' C :=
    GraphClasper.tubeCores_comp κ j
  rw [hcores] at hφ hνc hNcov
  have hjC : ∀ {p}, p ∈ Cᶜ → j p ∈ (j '' C)ᶜ := fun hp hm => hp (hj.injective.mem_set_image.1 hm)
  have hψi : InjOn ψ Cᶜ := injOn_iff_injective.2 hψ.injective
  have hφi : InjOn φ (j '' C)ᶜ := injOn_iff_injective.2 hφ.injective
  -- off the cores the solid tori are images
  have hoff : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, q.2 ≠ 0 →
      ∃ p ∈ Cᶜ, ψ p = σ x q ∧ φ (j p) = ν x q := fun x ⟨s, w⟩ hq hw => by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hq.2
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hn : ‖(‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)‖ = ‖w‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
    refine ⟨κ x (w.arg, (‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)),
      hκ.notMem_tubeCores x (norm_pos_iff.1 (hn.symm ▸ hw0)) (hn.trans_lt hw1), ?_, ?_⟩
    · have e := hglue x w.arg (-s) ‖w‖ ⟨hw0, hw1⟩
      rwa [neg_neg, Complex.norm_mul_exp_arg_mul_I] at e
    · have e := hNglue x w.arg (-s) ‖w‖ ⟨hw0, hw1⟩
      rwa [neg_neg, Complex.norm_mul_exp_arg_mul_I] at e
  have key : ∀ y, ∃ z, (∀ p ∈ Cᶜ, ψ p = y → z = φ (j p)) ∧
      ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, σ x q = y → z = ν x q := by
    intro y
    rcases hcases y with ⟨p, hp, rfl⟩ | ⟨x, s, rfl⟩
    · refine ⟨φ (j p), fun p' hp' e => by rw [hψi hp' hp e], fun x q hq e => ?_⟩
      rcases eq_or_ne q.2 0 with h0 | h0
      · refine absurd ⟨p, hp, e.symm.trans ?_⟩ (hσc x q.1)
        rw [show q = (q.1, 0) from Prod.ext rfl h0]
      · obtain ⟨p', hp', e1, e2⟩ := hoff x q hq h0
        rw [← e2, hψi hp' hp (e1.trans e)]
    · refine ⟨ν x (s, 0), fun p hp e => absurd ⟨p, hp, e⟩ (hσc x s), fun x' q hq e => ?_⟩
      exact ((hνinj x' x q hq _ ⟨trivial, mem_ball_self one_pos⟩).2
        ((hσinj x' x q hq _ ⟨trivial, mem_ball_self one_pos⟩).1 e)).symm
  choose f hf hfν using key
  have hf' : ∀ p ∈ Cᶜ, f (ψ p) = φ (j p) := fun p hp => hf _ p hp rfl
  have hfν' : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, f (σ x q) = ν x q :=
    fun x q hq => hfν _ x q hq rfl
  have hcore : ∀ x (s : ℝ), f (σ x (s, 0)) = ν x (s, 0) :=
    fun x s => hfν' x _ ⟨trivial, mem_ball_self one_pos⟩
  have hinj : Function.Injective f := by
    intro y y' e
    rcases hcases y with ⟨p, hp, rfl⟩ | ⟨x, s, rfl⟩ <;>
      rcases hcases y' with ⟨p', hp', rfl⟩ | ⟨x', s', rfl⟩
    · rw [hf' p hp, hf' p' hp'] at e
      rw [hj.injective (hφi (hjC hp) (hjC hp') e)]
    · rw [hf' p hp, hcore] at e
      exact absurd ⟨_, hjC hp, e⟩ (hνc x' s')
    · rw [hf' p' hp', hcore] at e
      exact absurd ⟨_, hjC hp', e.symm⟩ (hνc x s)
    · rw [hcore, hcore] at e
      exact (hσinj x x' _ ⟨trivial, mem_ball_self one_pos⟩ _ ⟨trivial, mem_ball_self one_pos⟩).2
        ((hνinj x x' _ ⟨trivial, mem_ball_self one_pos⟩ _ ⟨trivial, mem_ball_self one_pos⟩).1 e)
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    rcases hcov.ge (mem_univ y) with ⟨p, hp, rfl⟩ | hy
    · rw [ContinuousAt, ← show Filter.map (Cᶜ.domRestrict ψ) (𝓝 ⟨p, hp⟩) = 𝓝 (ψ p) from
        hψ.map_nhds_eq ⟨p, hp⟩, tendsto_map'_iff, hf' p hp]
      have hr : Continuous fun a : ↥Cᶜ => (⟨j a, hjC a.2⟩ : ↥(j '' C)ᶜ) :=
        (hj.continuous.comp continuous_subtype_val).subtype_mk _
      exact ((hφ.continuous.comp hr).tendsto ⟨p, hp⟩).congr' (.of_forall fun a => (hf' a a.2).symm)
    · obtain ⟨x, q, hq, rfl⟩ := mem_iUnion.1 hy
      refine le_trans (Filter.map_mono ((hσ x).2.nhds_le (⟨q, hq⟩ :
        ↥((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1)))) ?_
      rw [Filter.map_map, hfν' x q hq]
      exact (((hν x).1.domRestrict).tendsto (⟨q, hq⟩ :
        ↥((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1))).congr' (.of_forall fun a => (hfν' x a a.2).symm)
  have hopen : IsOpenMap f := by
    refine IsOpenMap.of_nhds_le fun y => ?_
    rcases hcov.ge (mem_univ y) with ⟨p, hp, rfl⟩ | hy
    · have hC : IsOpenEmbedding (fun a : ↥Cᶜ => (⟨j a, hjC a.2⟩ : ↥(j '' C)ᶜ)) := by
        refine ⟨(hj.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ _, ?_⟩
        have e : range (fun a : ↥Cᶜ => (⟨j a, hjC a.2⟩ : ↥(j '' C)ᶜ)) =
            Subtype.val ⁻¹' range j := by
          ext ⟨m, hm⟩
          constructor
          · rintro ⟨a, ha⟩
            exact ⟨a, congrArg Subtype.val ha⟩
          · rintro ⟨a, rfl⟩
            exact ⟨⟨a, fun hc => hm ⟨a, hc, rfl⟩⟩, rfl⟩
        rw [e]
        exact hj.isOpen_range.preimage continuous_subtype_val
      rw [← show Filter.map (Cᶜ.domRestrict ψ) (𝓝 ⟨p, hp⟩) = 𝓝 (ψ p) from
        hψ.map_nhds_eq ⟨p, hp⟩, Filter.map_map, hf' p hp,
        show f ∘ Cᶜ.domRestrict ψ = (j '' C)ᶜ.domRestrict φ ∘ fun a : ↥Cᶜ => ⟨j a, hjC a.2⟩ from
          funext fun a => hf' a a.2]
      exact ((hφ.comp hC).map_nhds_eq ⟨p, hp⟩).ge
    · obtain ⟨x, q, hq, rfl⟩ := mem_iUnion.1 hy
      have hm : Filter.map (((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1).domRestrict (σ x)) (𝓝 ⟨q, hq⟩) ≤
          𝓝 (σ x q) := ((hσ x).1.domRestrict).tendsto ⟨q, hq⟩
      refine le_trans ?_ (Filter.map_mono hm)
      rw [Filter.map_map, hfν' x q hq,
        show f ∘ ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1).domRestrict (σ x) =
          ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1).domRestrict (ν x) from
          funext fun a => hfν' x a a.2]
      exact (hν x).2.nhds_le ⟨q, hq⟩
  refine ⟨f, .of_continuous_injective_isOpenMap hcont hinj hopen, hf', subset_antisymm ?_ ?_⟩
  · rintro _ ⟨y, rfl⟩ ⟨m, hm, e⟩
    have hmC : m ∈ (j '' C)ᶜ := fun hc => hm (image_subset_range _ _ hc)
    rcases hcases y with ⟨p, hp, rfl⟩ | ⟨x, s, rfl⟩
    · rw [hf' p hp] at e
      exact hm ⟨p, (hφi hmC (hjC hp) e).symm⟩
    · rw [hcore] at e
      exact hνc x s ⟨m, hmC, e⟩
  · intro z hz
    rcases hNcov.ge (mem_univ z) with ⟨m, hm, rfl⟩ | hz'
    · by_cases hr : m ∈ range j
      · obtain ⟨p, rfl⟩ := hr
        exact ⟨ψ p, hf' p fun hc => hm ⟨p, hc, rfl⟩⟩
      · exact absurd ⟨m, hr, rfl⟩ hz
    · obtain ⟨x, q, hq, rfl⟩ := mem_iUnion.1 hz'
      exact ⟨_, hfν' x q hq⟩

/-- **A surgery in a piece may be replaced by a surgery with the same result and the same map
outside a compact part of the piece.** -/
theorem IsSurgeryRelBoundary.of_eventuallyEq [T2Space M] {j : W → M} (hj : IsOpenEmbedding j)
    (hκ : IsOpenSolidTori κ) (h : IsTopologicalRegluing κ ψ σ) (hκ' : IsOpenSolidTori κ')
    (h' : IsTopologicalRegluing κ' ψ' σ') (hψ : ψ' =ᶠ[cocompact W] ψ)
    (hC : IsCompact (GraphClasper.tubeCores κ)) (hC' : IsCompact (GraphClasper.tubeCores κ'))
    {m : X → M} {m' : X → N} (hm : ∀ u, m u ∉ range j)
    (hN : IsSurgeryRelBoundary (fun x => j ∘ κ x) m m') :
    IsSurgeryRelBoundary (fun x => j ∘ κ' x) m m' := by
  classical
  obtain ⟨-, -, φ, ν, hreg, hφm⟩ := hN
  obtain ⟨f, hf, hfψ, hrange⟩ := h.exists_push hj hκ hreg
  obtain ⟨hφ, -, -, -, -⟩ := hreg
  rw [GraphClasper.tubeCores_comp κ j] at hφ
  obtain ⟨K₀, hK₀, hK₀ψ⟩ := mem_cocompact.1 hψ
  set C := GraphClasper.tubeCores κ
  set C' := GraphClasper.tubeCores κ'
  have hφi : InjOn φ (j '' C)ᶜ := injOn_iff_injective.2 hφ.injective
  let K := K₀ ∪ (C ∪ C')
  have hK : IsClosed (j '' K) := ((hK₀.union (hC.union hC')).image hj.continuous).isClosed
  obtain ⟨hψ', ⟨hσ, hσinj⟩, hσc, hcov, hglue⟩ := h'
  let F : M → N := fun z => if hz : z ∈ range j then f (ψ' hz.choose) else φ z
  have hFj : ∀ p, F (j p) = f (ψ' p) := fun p => by
    show dite _ _ _ = _
    rw [dif_pos ⟨p, rfl⟩, hj.injective (Exists.choose_spec (⟨p, rfl⟩ : j p ∈ range j))]
  have hFout : ∀ z, z ∉ j '' K → F z = φ z := fun z hz => by
    by_cases hr : z ∈ range j
    · obtain ⟨p, rfl⟩ := hr
      have hp : p ∉ K := fun hp => hz ⟨p, hp, rfl⟩
      rw [hFj, show ψ' p = ψ p from hK₀ψ fun hc => hp (.inl hc),
        hfψ p fun hc => hp (.inr (.inl hc))]
    · exact dif_neg hr
  have hout : ∀ z, z ∉ range j → F z = φ z := fun z hz => dif_neg hz
  refine ⟨⟨fun x => ⟨hj.continuous.comp_continuousOn (hκ'.1 x).1,
      hj.isOpenMap.comp (hκ'.1 x).2⟩, fun x x' q hq q' hq' =>
      hj.injective.eq_iff.trans (hκ'.2 x x' q hq q' hq')⟩,
    fun u h => hm u (image_subset_range _ _ (GraphClasper.tubeCores_comp κ' j ▸ h)),
    F, fun x => f ∘ σ' x,
    ⟨?_, ⟨fun x => ⟨hf.continuous.comp_continuousOn (hσ x).1, hf.isOpenMap.comp (hσ x).2⟩,
      fun x x' q hq q' hq' => hf.injective.eq_iff.trans (hσinj x x' q hq q' hq')⟩, ?_, ?_, ?_⟩,
    fun u => (hout _ (hm u)).trans (hφm u)⟩
  · rw [GraphClasper.tubeCores_comp κ' j]
    have hjC : ∀ {p}, j p ∈ (j '' C')ᶜ → p ∈ C'ᶜ := fun hp hc => hp ⟨_, hc, rfl⟩
    have hloc : ∀ z : ↥(j '' C')ᶜ, Filter.map ((j '' C')ᶜ.domRestrict F) (𝓝 z) = 𝓝 (F z) := by
      rintro ⟨z, hz⟩
      by_cases hr : z ∈ range j
      · obtain ⟨p, rfl⟩ := hr
        let ι₀ : ↥C'ᶜ → ↥(j '' C')ᶜ := fun a =>
          ⟨j a, fun hc => a.2 (hj.injective.mem_set_image.1 hc)⟩
        have hι : IsOpenEmbedding ι₀ := by
          refine ⟨(hj.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict (j '' C')ᶜ
            fun a : ↥C'ᶜ => fun hc => a.2 (hj.injective.mem_set_image.1 hc), ?_⟩
          convert hj.isOpen_range.preimage (continuous_subtype_val (p := (· ∈ (j '' C')ᶜ))) using 1
          ext ⟨w, hw⟩
          exact ⟨fun ⟨a, ha⟩ => ⟨a, congrArg Subtype.val ha⟩,
            fun ⟨a, ha⟩ => ⟨⟨a, hjC (ha ▸ hw)⟩, Subtype.ext ha⟩⟩
        rw [show 𝓝 (⟨j p, hz⟩ : ↥(j '' C')ᶜ) = _ from (hι.map_nhds_eq ⟨p, hjC hz⟩).symm,
          Filter.map_map, hFj,
          show (j '' C')ᶜ.domRestrict F ∘ ι₀ = f ∘ C'ᶜ.domRestrict ψ' from funext fun a => hFj a]
        exact (hf.comp hψ').map_nhds_eq ⟨p, hjC hz⟩
      · have hzK : z ∉ j '' K := fun hc => hr (image_subset_range _ _ hc)
        have hzC : z ∈ (j '' C)ᶜ := fun hc => hr (image_subset_range _ _ hc)
        have hopen' : IsOpen (j '' C)ᶜ := (hC.image hj.continuous).isClosed.isOpen_compl
        rw [show (j '' C')ᶜ.domRestrict F = F ∘ Subtype.val from rfl, ← Filter.map_map,
          ((hC'.image hj.continuous).isClosed.isOpen_compl).isOpenEmbedding_subtypeVal.map_nhds_eq,
          Filter.map_congr (eventuallyEq_of_mem (hK.isOpen_compl.mem_nhds hzK)
            fun w hw => hFout w hw), hFout z hzK,
          ← hopen'.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨z, hzC⟩, Filter.map_map]
        exact hφ.map_nhds_eq ⟨z, hzC⟩
    refine .of_continuous_injective_isOpenMap
      (continuous_iff_continuousAt.2 fun z => (hloc z).le) ?_
      (IsOpenMap.of_nhds_le fun z => (hloc z).ge)
    rintro ⟨z, hz⟩ ⟨z', hz'⟩ e
    change F z = F z' at e
    refine Subtype.ext (show z = z' from ?_)
    by_cases hr : z ∈ range j <;> by_cases hr' : z' ∈ range j
    · obtain ⟨p, rfl⟩ := hr
      obtain ⟨p', rfl⟩ := hr'
      rw [hFj, hFj] at e
      have := hψ'.injective (a₁ := ⟨p, hjC hz⟩) (a₂ := ⟨p', hjC hz'⟩) (hf.injective e)
      rw [show p = p' from congrArg Subtype.val this]
    · obtain ⟨p, rfl⟩ := hr
      rw [hFj, hout z' hr'] at e
      exact absurd ⟨z', hr', e.symm⟩ (hrange.le ⟨ψ' p, rfl⟩)
    · obtain ⟨p, rfl⟩ := hr'
      rw [hFj, hout z hr] at e
      exact absurd ⟨z, hr, e⟩ (hrange.le ⟨ψ' p, rfl⟩)
    · rw [hout z hr, hout z' hr'] at e
      exact hφi (fun hc => hr (image_subset_range _ _ hc))
        (fun hc => hr' (image_subset_range _ _ hc)) e
  · rintro x s ⟨z, hz, e⟩
    rw [GraphClasper.tubeCores_comp κ' j] at hz
    by_cases hr : z ∈ range j
    · obtain ⟨p, rfl⟩ := hr
      rw [hFj] at e
      exact hσc x s ⟨p, fun hc => hz ⟨p, hc, rfl⟩, hf.injective e⟩
    · rw [hout z hr] at e
      exact (hrange.le ⟨σ' x (s, 0), rfl⟩ :) ⟨z, hr, e⟩
  · refine eq_univ_of_forall fun y => ?_
    rw [GraphClasper.tubeCores_comp κ' j]
    by_cases hy : y ∈ range f
    · obtain ⟨y, rfl⟩ := hy
      rcases hcov.ge (mem_univ y) with ⟨p, hp, rfl⟩ | hy'
      · exact .inl ⟨j p, fun hc => hp (hj.injective.mem_set_image.1 hc), hFj p⟩
      · obtain ⟨x, q, hq, rfl⟩ := mem_iUnion.1 hy'
        exact .inr (mem_iUnion.2 ⟨x, q, hq, rfl⟩)
    · rw [hrange, notMem_compl_iff] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact .inl ⟨z, fun hc => hz (image_subset_range _ _ hc), hout z hz⟩
  · intro x t θ r hr
    exact (hFj _).trans (congrArg f (hglue x t θ r hr))

end FiniteTypeFoundations

end
