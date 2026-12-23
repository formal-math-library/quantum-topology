/-
Two fillings by one germ are the same cobordism.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.FillingFactor
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# Uniqueness of fillings

A filling is determined by the cobordism, the embedding of space off the lines and the germ: the
maps which present two of them fit together to an orientation preserving homeomorphism which
keeps the parametrisations.

## Main results

* `FiniteTypeFoundations.Slots.IsFilling.mk_eq`.
-/

open Set Topology TopManifold FiniteTypeFoundations.LocalDegree
open Canon (SlabTangle)

noncomputable section

namespace FiniteTypeFoundations.Slots

variable {g f m : ℕ}

/-- The complement of the image of the lines is not empty. -/
theorem IsLineGerm.exists_notMem_image {γ : SlabTangle m 0} {h : Space → Space} {U : Set Space}
    (hh : IsLineGerm γ h U) : ∃ y, y ∉ h '' lineTubes m 0 := by
  obtain ⟨C, hC, hCU, hid⟩ := hh.eventually_id
  obtain ⟨r, hr⟩ := hC.isBounded.subset_ball 0
  set p : Space := !₂[0, |r| + 1, 0]
  have hp : p ∉ C := fun hm => by
    have h1 : ‖p‖ < r := mem_ball_zero_iff.1 (hr hm)
    have h2 : ‖p 1‖ ≤ ‖p‖ := PiLp.norm_apply_le _ 1
    simp [p, abs_of_nonneg (by positivity : 0 ≤ |r| + 1)] at h2
    linarith [le_abs_self r]
  have hpl : p ∉ lineTubes m 0 := fun ⟨l, hl⟩ => by
    have := congrArg Complex.im (norm_le_zero_iff.1 hl)
    simp [lineCoord, p] at this
    linarith [abs_nonneg r]
  exact ⟨h p, hh.apply_notMem ⟨hCU hp, hpl⟩⟩

/-- **Fillings are unique.**  Two fillings by the same germ have the same class. -/
theorem IsFilling.mk_eq {M N N₂ : Cobordism g f} {E : Space → M.carrier} {γ : SlabTangle m 0}
    {h : Space → Space} {U : Set Space} (hE : IsLineEmbedding M E m) (hh : IsLineGerm γ h U)
    (hN : IsFilling M E m h U N) (hN₂ : IsFilling M E m h U N₂) :
    (Quot.mk _ N : CobordismClass g f) = Quot.mk _ N₂ := by
  classical
  obtain ⟨i, E', hN⟩ := hN
  obtain ⟨i₂, E₂, hN₂⟩ := hN₂
  have := M.compactSpace
  have := M.isTopologicalManifold.t2Space
  have := N.compactSpace
  have := N.connectedSpace
  have := N.isTopologicalManifold.t2Space
  have := N₂.isTopologicalManifold.t2Space
  have : Nonempty M.carrier := M.connectedSpace.toNonempty
  set A := (E '' Uᶜ)ᶜ
  set L := h '' lineTubes m 0
  -- the map
  let F : N.carrier → N₂.carrier := fun z =>
    if z ∈ i '' A then i₂ (Function.invFunOn i A z) else E₂ (Function.invFunOn E' Lᶜ z)
  have hFi : ∀ x ∈ A, F (i x) = i₂ x := fun x hx => by
    simp only [F, if_pos (mem_image_of_mem i hx)]
    rw [hN.injOn_outside.leftInvOn_invFunOn hx]
  have hFE : ∀ y ∉ L, F (E' y) = E₂ y := fun y hy => by
    by_cases hm : E' y ∈ i '' A
    · obtain ⟨x, hx, e⟩ := hm
      rw [← e, hFi x hx]
      exact (hN₂.glue x hx y hy).2 ((hN.glue x hx y hy).1 e)
    · simp only [F, if_neg hm]
      rw [hN.injOn_inside.leftInvOn_invFunOn hy]
  have hmem : ∀ z, (∃ x ∈ A, i x = z) ∨ ∃ y ∉ L, E' y = z :=
    fun z => hN.cover.ge (mem_univ z)
  have hinj : Function.Injective F := by
    intro a b e
    rcases hmem a with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      rcases hmem b with ⟨x', hx', rfl⟩ | ⟨y', hy', rfl⟩
    · rw [hFi x hx, hFi x' hx'] at e
      rw [hN₂.injOn_outside hx hx' e]
    · rw [hFi x hx, hFE y' hy'] at e
      exact (hN.glue x hx y' hy').2 ((hN₂.glue x hx y' hy').1 e)
    · rw [hFE y hy, hFi x' hx'] at e
      exact ((hN.glue x' hx' y hy).2 ((hN₂.glue x' hx' y hy).1 e.symm)).symm
    · rw [hFE y hy, hFE y' hy'] at e
      rw [hN₂.injOn_inside hy hy' e]
  have hsurj : Function.Surjective F := fun z => by
    rcases hN₂.cover.ge (mem_univ z) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    exacts [⟨i x, hFi x hx⟩, ⟨E' y, hFE y hy⟩]
  -- the two closed parts
  have hL : IsOpen (lineTubes m 0)ᶜ := (isClosed_lineTubes 0).isOpen_compl
  obtain ⟨K, hK, hUK, hKl⟩ :=
    exists_compact_between hh.isCompact_compl hL (compl_subset_compl.2 hh.lines_subset)
  have hKi : interior K ⊆ (lineTubes m 0)ᶜ := interior_subset.trans hKl
  have hEK : IsOpen (E '' interior K) := by
    rw [← range_domRestrict]
    exact (isOpenEmbedding_domRestrict M isOpen_interior (hE.continuousOn.mono hKi)
      (hE.injOn.mono hKi)).1.isOpen_range
  have hPA : (E '' interior K)ᶜ ⊆ A := compl_subset_compl.2 (image_mono hUK)
  have hP : IsCompact (E '' interior K)ᶜ := hEK.isClosed_compl.isCompact
  set Q := (h '' (U \ K))ᶜ
  have hQo : IsOpen (h '' (U \ K)) :=
    hh.isOpen_image (hh.isOpen.sdiff hK.isClosed) sdiff_subset
  have hQc : IsCompact Q := by
    obtain ⟨C, hC, hCU, hid⟩ := hh.eventually_id
    refine (hC.union hK).of_isClosed_subset hQo.isClosed_compl (compl_subset_comm.1 fun y hy => ?_)
    exact ⟨y, ⟨hCU fun hm => hy (.inl hm), fun hm => hy (.inr hm)⟩,
      hid y fun hm => hy (.inl hm)⟩
  have hQL : Q ⊆ Lᶜ := compl_subset_compl.2
    (image_mono fun x hx => ⟨hh.lines_subset hx, fun hm => hKl hm hx⟩)
  have hcov : i '' (E '' interior K)ᶜ ∪ E' '' Q = univ := by
    refine eq_univ_of_forall fun z => ?_
    rcases hmem z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · by_cases hxK : x ∈ E '' interior K
      · obtain ⟨v, hv, rfl⟩ := hxK
        have hvU : v ∈ U \ lineTubes m 0 := ⟨not_not.1 fun hn => hx ⟨v, hn, rfl⟩, hKi hv⟩
        refine .inr ⟨h v, fun ⟨v', hv', e⟩ => hv'.2 ?_,
          ((hN.glue _ hx _ (hh.apply_notMem hvU)).2 ⟨v, hvU, rfl, rfl⟩).symm⟩
        exact (hh.injOn hv'.1 hvU.1 e).symm ▸ interior_subset hv
      · exact .inl ⟨x, hxK, rfl⟩
    · by_cases hyQ : y ∈ Q
      · exact .inr ⟨y, hyQ, rfl⟩
      · obtain ⟨v, ⟨hvU, hvK⟩, rfl⟩ := not_not.1 hyQ
        have hvl : v ∉ lineTubes m 0 := fun hm => hy (mem_image_of_mem h hm)
        have hx : E v ∉ E '' interior K := fun ⟨v', hv', e⟩ =>
          hvK (hE.injOn (hKi hv') hvl e ▸ interior_subset hv')
        exact .inl ⟨E v, hx, (hN.glue _ (hPA hx) _ hy).2 ⟨v, ⟨hvU, hvl⟩, rfl, rfl⟩⟩
  have hc₁ := hN.continuousOn_outside.mono hPA
  have hc₂ := hN.continuousOn_inside.mono hQL
  have hFi' : EqOn (F ∘ i) i₂ (E '' interior K)ᶜ := fun x hx => hFi x (hPA hx)
  have hFE' : EqOn (F ∘ E') E₂ Q := fun y hy => hFE y (hQL hy)
  have hcont : Continuous F := by
    rw [← continuousOn_univ, ← hcov]
    exact (continuousOn_image_of_isCompact hP hc₁
      ((hN₂.continuousOn_outside.mono hPA).congr hFi')).union_of_isClosed
      (continuousOn_image_of_isCompact hQc hc₂
        ((hN₂.continuousOn_inside.mono hQL).congr hFE'))
      (hP.image_of_continuousOn hc₁).isClosed (hQc.image_of_continuousOn hc₂).isClosed
  let Φ : N.carrier ≃ₜ N₂.carrier :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩) hcont
  refine Quot.sound ⟨Φ, fun w => ?_, ?_⟩
  · show F (N.param w) = _
    have hw : M.param w ∈ A := fun ⟨v, hv, e⟩ => by
      have hb : M.param w ∈ manifoldBoundary 3 M.carrier := M.range_param ▸ mem_range_self w
      exact hE.mem_interior v (fun hm => hv (hh.lines_subset hm)) (e ▸ hb)
    rw [← hN.param w, hFi _ hw, hN₂.param w]
  · -- one point decides
    have hΦ : IsOpenEmbedding ((univ : Set N.carrier).domRestrict Φ) :=
      Φ.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
    refine (preservesOn_iff N.isTopologicalManifold N₂.isTopologicalManifold isOpen_univ hΦ).2
      fun z _ hz => ?_
    have := regularSpace_of_manifold N₂.isTopologicalManifold
    obtain ⟨y₀, hy₀⟩ := hh.exists_notMem_image
    have hLo : IsOpen Lᶜ := hh.isClosed_image.isOpen_compl
    have hI := LocalDegree.isOpen_manifoldInterior N.isTopologicalManifold
    refine carries_of_carries (isFamilyOn_localClass _ N.isTopologicalManifold)
      (isFamilyOn_localClass _ N₂.isTopologicalManifold)
      (isPreconnected_iff_preconnectedSpace.2
        N.isTopologicalManifold.pathConnectedSpace_manifoldInterior.connectedSpace.1)
      (Φ.isOpenEmbedding.comp hI.isOpenEmbedding_subtypeVal)
      (fun x hx => (mem_manifoldInterior_iff_of_embedding isOpen_univ hΦ trivial).2 hx)
      (hN.mem_interior y₀ hy₀) ?_ hz
    refine Carries.of_comp hLo hy₀
      (isOpenEmbedding_domRestrict N hLo hN.continuousOn_inside hN.injOn_inside).1
      (hN.carries y₀ hy₀) ?_
    exact (hN₂.carries y₀ hy₀).congr
      (Filter.eventuallyEq_of_mem (hLo.mem_nhds hy₀) fun y hy => (hFE y hy).symm)

end FiniteTypeFoundations.Slots

end
