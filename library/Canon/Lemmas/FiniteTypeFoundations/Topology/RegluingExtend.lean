/-
A regluing of space supported in a compact set, carried by an embedding of space.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Puncture
import Canon.Lemmas.FiniteTypeFoundations.Topology.OpenSolidTori

/-!
# Regluings of space inside embedded space

A regluing of space which is the identity off a compact set gives one of space inside an embedded
copy, the identity off it.

## Main results

* `FiniteTypeFoundations.IsTopologicalRegluing.extend`
-/

open Set Metric Topology Filter Clasper

noncomputable section

namespace FiniteTypeFoundations

/-- The solid tori carried by an open embedding. -/
theorem IsOpenSolidTori.comp {ι M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    {κ : ι → ℝ × ℂ → M} (h : IsOpenSolidTori κ) {e : M → M'} (he : IsOpenEmbedding e) :
    IsOpenSolidTori fun x => e ∘ κ x :=
  ⟨fun x => ⟨he.continuous.comp_continuousOn (h.1 x).1, he.isOpenMap.comp (h.1 x).2⟩,
    fun x x' q hq q' hq' => he.injective.eq_iff.trans (h.2 x x' q hq q' hq')⟩

/-- **A regluing of space supported in a compact set** is one of space inside an embedded copy,
the identity outside. -/
theorem IsTopologicalRegluing.extend {ι : Type} [Finite ι]
    {κ ν : ι → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hκ : IsOpenSolidTori κ)
    (h : IsTopologicalRegluing κ F ν) {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hFK : ∀ p ∉ K, F p = p) {e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (he : IsOpenEmbedding e) :
    IsTopologicalRegluing (fun x => e ∘ κ x) (Function.extend e (e ∘ F) id)
      fun x => e ∘ ν x := by
  set F' := Function.extend e (e ∘ F) id
  have hFe : ∀ p, F' (e p) = e (F p) := fun p => he.injective.extend_apply _ _ p
  have hout : ∀ y ∉ range e, F' y = y := fun y hy => Function.extend_apply' _ _ _ hy
  obtain ⟨hF, hν, hc, hcov, hglue⟩ := h
  set C := GraphClasper.tubeCores κ
  have hcores : GraphClasper.tubeCores (fun x => e ∘ κ x) = e '' C :=
    GraphClasper.tubeCores_comp κ e
  have hCc : IsClosed (e '' C) := (hκ.isCompact_tubeCores.image he.continuous).isClosed
  have hFi : InjOn F Cᶜ := injOn_iff_injective.2 hF.injective
  have hC : ∀ {p}, e p ∈ (e '' C)ᶜ → p ∈ Cᶜ := fun hp hm => hp ⟨_, hm, rfl⟩
  have hnear : ∀ y ∉ range e, F' =ᶠ[𝓝 y] id := fun y hy => by
    filter_upwards [(hK.image he.continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨p, _, hp⟩ => hy ⟨p, hp⟩] with z hz
    by_cases hzr : z ∈ range e
    · obtain ⟨p, rfl⟩ := hzr
      rw [hFe, hFK p fun hp => hz ⟨p, hp, rfl⟩]
      rfl
    · exact hout z hzr
  have hcont : ContinuousOn F' (e '' C)ᶜ := fun y hy => by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hr : y ∈ range e
    · obtain ⟨p, rfl⟩ := hr
      have hFp : ContinuousAt F p := (continuousOn_iff_continuous_domRestrict.2
        hF.continuous).continuousAt
          (hκ.isCompact_tubeCores.isClosed.isOpen_compl.mem_nhds (hC hy))
      rw [← he.continuousAt_iff, show F' ∘ e = e ∘ F from funext hFe]
      exact he.continuous.continuousAt.comp hFp
    · exact continuousAt_id.congr (hnear y hr).symm
  have hinj : InjOn F' (e '' C)ᶜ := by
    intro y hy y' hy' hyy
    by_cases hr : y ∈ range e <;> by_cases hr' : y' ∈ range e
    · obtain ⟨p, rfl⟩ := hr
      obtain ⟨p', rfl⟩ := hr'
      rw [hFe, hFe] at hyy
      rw [hFi (hC hy) (hC hy') (he.injective hyy)]
    · obtain ⟨p, rfl⟩ := hr
      rw [hFe, hout y' hr'] at hyy
      exact absurd ⟨_, hyy⟩ hr'
    · obtain ⟨p, rfl⟩ := hr'
      rw [hFe, hout y hr] at hyy
      exact absurd ⟨_, hyy.symm⟩ hr
    · rwa [hout y hr, hout y' hr'] at hyy
  refine ⟨?_, IsOpenSolidTori.comp hν he, ?_, ?_, fun x t θ r hr => ?_⟩
  · rw [hcores]
    refine .of_continuous_injective_isOpenMap hcont.domRestrict hinj.injective fun V hV => ?_
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hV
    rw [image_domRestrict]
    exact Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hO.inter hCc.isOpen_compl)
      (hcont.mono inter_subset_right) (hinj.mono inter_subset_right)
  · rw [hcores]
    rintro x s ⟨y, hy, hyy⟩
    by_cases hr : y ∈ range e
    · obtain ⟨p, rfl⟩ := hr
      rw [hFe] at hyy
      exact hc x s ⟨p, hC hy, he.injective hyy⟩
    · rw [hout y hr] at hyy
      exact hr ⟨_, hyy.symm⟩
  · rw [hcores]
    refine eq_univ_of_forall fun y => ?_
    by_cases hr : y ∈ range e
    · obtain ⟨p, rfl⟩ := hr
      rcases hcov.ge (mem_univ p) with ⟨q, hq, rfl⟩ | hp
      · exact .inl ⟨e q, fun hm => hq (he.injective.mem_set_image.1 hm), hFe q⟩
      · obtain ⟨x, q, hq, rfl⟩ := mem_iUnion.1 hp
        exact .inr (mem_iUnion.2 ⟨x, q, hq, rfl⟩)
    · exact .inl ⟨y, fun hm => hr (image_subset_range _ _ hm), hout y hr⟩
  · exact (hFe _).trans (congrArg e (hglue x t θ r hr))

end FiniteTypeFoundations

end
