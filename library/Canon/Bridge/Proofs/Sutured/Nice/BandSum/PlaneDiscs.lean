import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Port.Topology.Plane.RiemannMap
import Canon.Lemmas.Port.Topology.Plane.SimplyConnected

/-!
# Two criteria for open discs

Cutting an open disc along a relatively closed set whose pieces all run out of the disc leaves
discs.  The union of two open discs meeting in a connected set is a disc, once it is placed in the
plane as a bounded set.

## Main results

* `Sutured.Nice.nonempty_homeomorph_ball_of_cut`;
* `Sutured.Nice.nonempty_homeomorph_ball_of_union`.
-/

noncomputable section

open Set Filter Function Metric Bornology Port
open scoped Topology

namespace Sutured.Nice

/-- A bounded domain of the plane with logarithms is a disc. -/
theorem nonempty_homeomorph_ball_of_hasLogOn {Ω : Set ℂ} (ho : IsOpen Ω) (hc : IsConnected Ω)
    (hb : IsBounded Ω)
    (hlog : ∀ F : ℂ → ℂ, ContinuousOn F Ω → (∀ z ∈ Ω, F z ≠ 0) → HasLogOn F Ω) :
    Nonempty (Ω ≃ₜ ball (0 : ℂ) 1) := by
  obtain ⟨f, g, hf, hfm, hg, hgm, hinv⟩ := exists_invOn_ball_of_hasLogOn ho hc hb
    fun F hF h0 => hlog F hF.continuousOn h0
  exact ⟨{ toFun := fun y => ⟨g y, hgm y.2⟩
           invFun := fun y => ⟨f y, hfm y.2⟩
           left_inv := fun y => Subtype.ext (hinv.2 y.2)
           right_inv := fun y => Subtype.ext (hinv.1 y.2)
           continuous_toFun := (hg.continuousOn.domRestrict).subtype_mk _
           continuous_invFun := (hf.continuousOn.domRestrict).subtype_mk _ }⟩

/-- The outside of the open unit disc is preconnected. -/
theorem isPreconnected_compl_unitBall : IsPreconnected (ball (0 : ℂ) 1)ᶜ :=
  (isPreconnected_compl_closedBall 0 1).subset_closure
    (compl_subset_compl.2 ball_subset_closedBall)
    (by rw [closure_compl, interior_closedBall _ one_ne_zero])

/-- A component of an open part of the unit disc is a disc, if every removed point lies in a
preconnected removed set reaching the circle. -/
theorem nonempty_homeomorph_connectedComponentIn_of_reaches {U : Set ℂ} (hU : IsOpen U)
    (hUb : U ⊆ ball 0 1)
    (hG : ∀ g ∈ ball (0 : ℂ) 1 \ U, ∃ Q : Set ℂ,
      IsPreconnected Q ∧ g ∈ Q ∧ Q ⊆ Uᶜ ∧ ¬ closure Q ⊆ ball 0 1)
    {z : ℂ} (hz : z ∈ U) :
    Nonempty (connectedComponentIn U z ≃ₜ ball (0 : ℂ) 1) := by
  set C := connectedComponentIn U z
  have hCU : C ⊆ U := connectedComponentIn_subset _ _
  have hCb : IsBounded C := isBounded_ball.subset (hCU.trans hUb)
  have hout : ∀ g ∈ Uᶜ, ∃ A ⊆ Cᶜ, IsPreconnected A ∧ g ∈ A ∧ (ball (0 : ℂ) 1)ᶜ ⊆ A := by
    intro g hg
    by_cases hgb : g ∈ ball (0 : ℂ) 1
    · obtain ⟨Q, hQ, hgQ, hQU, hQb⟩ := hG g ⟨hgb, hg⟩
      obtain ⟨x, hxQ, hxb⟩ := not_subset.1 hQb
      refine ⟨insert x Q ∪ (ball (0 : ℂ) 1)ᶜ, ?_, ?_, Or.inl (Or.inr hgQ), subset_union_right⟩
      · exact union_subset (insert_subset (fun h => hxb (hUb (hCU h)))
          fun y hy h => hQU hy (hCU h)) (compl_subset_compl.2 (hCU.trans hUb))
      · exact (hQ.subset_closure (subset_insert x Q) (insert_subset hxQ subset_closure)).union x
          (mem_insert x Q) hxb isPreconnected_compl_unitBall
    · exact ⟨_, compl_subset_compl.2 (hCU.trans hUb), isPreconnected_compl_unitBall, hgb,
        Subset.rfl⟩
  obtain ⟨x₀, hx₀⟩ : ((ball (0 : ℂ) 1)ᶜ).Nonempty := ⟨2, by simp⟩
  have hCc : IsPreconnected Cᶜ := by
    refine isPreconnected_of_forall x₀ fun w hw => ?_
    by_cases hwU : w ∈ U
    · set D := connectedComponentIn U w
      have hwD : w ∈ D := mem_connectedComponentIn hwU
      have hDb : IsBounded D := isBounded_ball.subset ((connectedComponentIn_subset _ _).trans hUb)
      obtain ⟨y, hy⟩ : (frontier D).Nonempty := nonempty_frontier_iff.2 ⟨⟨w, hwD⟩, fun h =>
        NormedSpace.unbounded_univ ℝ ℂ (h ▸ hDb)⟩
      obtain ⟨A, hAC, hA, hyA, hA'⟩ := hout y (frontier_connectedComponentIn_subset_compl hU w hy)
      have hDC : D ⊆ Cᶜ := fun v hv hvC => hw (by
        show w ∈ connectedComponentIn U z
        rw [connectedComponentIn_eq hvC, ← connectedComponentIn_eq hv]
        exact hwD)
      exact ⟨A ∪ insert y D, union_subset hAC (insert_subset (hAC hyA) hDC), Or.inl (hA' hx₀),
        Or.inr (Or.inr hwD), hA.union y hyA (mem_insert y D)
          (isPreconnected_connectedComponentIn.subset_closure (subset_insert y D)
            (insert_subset (frontier_subset_closure hy) subset_closure))⟩
    · obtain ⟨A, hAC, hA, hwA, hA'⟩ := hout w hwU
      exact ⟨A, hAC, hA' hx₀, hwA, hA⟩
  exact nonempty_homeomorph_ball_of_hasLogOn hU.connectedComponentIn
    (isConnected_connectedComponentIn_iff.2 hz) hCb fun F hF h0 =>
      hasLogOn_of_isPreconnected_compl hU.connectedComponentIn hCb hCc hF h0

/-- Logarithms pass to the image under an injective map of a plane domain. -/
theorem hasLogOn_image {k F : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hk : ContinuousOn k D)
    (hki : InjOn k D)
    (hlog : ∀ G : ℂ → ℂ, ContinuousOn G D → (∀ z ∈ D, G z ≠ 0) → HasLogOn G D)
    (hF : ContinuousOn F (k '' D)) (h0 : ∀ z ∈ k '' D, F z ≠ 0) : HasLogOn F (k '' D) := by
  have hinv : ContinuousOn (invFunOn k D) (k '' D) := by
    intro w ⟨x, hx, hxw⟩
    subst hxw
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, hki.leftInvOn_invFunOn hx, _root_.tendsto_nhds]
    intro O hO hxO
    refine mem_of_superset ((Brouwer.isOpen_image_of_injOn (hD.inter hO)
      (hk.mono inter_subset_left) (hki.mono inter_subset_left)).mem_nhds ⟨x, ⟨hx, hxO⟩, rfl⟩) ?_
    rintro _ ⟨y, ⟨hy, hyO⟩, rfl⟩
    exact mem_preimage.2 ((hki.leftInvOn_invFunOn hy).symm ▸ hyO)
  refine ((hlog (F ∘ k) (hF.comp hk (mapsTo_image k D)) fun x hx => h0 _ ⟨x, hx, rfl⟩).comp hinv
    (surjOn_image k D).mapsTo_invFunOn).congr fun w hw => ?_
  exact congrArg F ((surjOn_image k D).rightInvOn_invFunOn hw)

variable {S : Type*} [TopologicalSpace S]

/-- An open disc cut along a relatively closed set, each point of which lies in a preconnected
part running out of the disc, consists of discs. -/
theorem nonempty_homeomorph_ball_of_cut [T2Space S] {R G : Set S}
    (hR : Nonempty (R ≃ₜ ball (0 : ℂ) 1)) (ho : IsOpen (R \ G))
    (hG : ∀ g ∈ R ∩ G, ∃ Q : Set S, IsPreconnected Q ∧ g ∈ Q ∧ Q ⊆ R ∩ G ∧ ¬ closure Q ⊆ R)
    {z : S} (hz : z ∈ R \ G) :
    Nonempty (connectedComponentIn (R \ G) z ≃ₜ ball (0 : ℂ) 1) := by
  obtain ⟨e⟩ := hR
  let g : R → ℂ := fun y => (e y : ℂ)
  have hg : Topology.IsEmbedding g := Topology.IsEmbedding.subtypeVal.comp e.isEmbedding
  have hgo : Topology.IsOpenEmbedding g :=
    isOpen_ball.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have hgr : range g = ball (0 : ℂ) 1 := by
    show range (Subtype.val ∘ e) = _
    rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]
  set U : Set ℂ := g '' (Subtype.val ⁻¹' (R \ G))
  have hU : IsOpen U := hgo.isOpenMap _ (ho.preimage continuous_subtype_val)
  have hUb : U ⊆ ball 0 1 := hgr ▸ image_subset_range _ _
  have hreach : ∀ w ∈ ball (0 : ℂ) 1 \ U, ∃ Q : Set ℂ,
      IsPreconnected Q ∧ w ∈ Q ∧ Q ⊆ Uᶜ ∧ ¬ closure Q ⊆ ball 0 1 := by
    rintro w ⟨hwb, hwU⟩
    obtain ⟨y, rfl⟩ := hgr.ge hwb
    have hyG : (y : S) ∈ G := by_contra fun h => hwU ⟨y, ⟨y.2, h⟩, rfl⟩
    obtain ⟨Q, hQ, hyQ, hQs, hQc⟩ := hG y ⟨y.2, hyG⟩
    have hQR : Q ⊆ R := fun x hx => (hQs hx).1
    set Q' : Set R := Subtype.val ⁻¹' Q
    have hval : Subtype.val '' Q' = Q := by
      rw [Subtype.image_preimage_coe, inter_eq_self_of_subset_right hQR]
    refine ⟨g '' Q', ?_, mem_image_of_mem g hyQ, ?_, fun hcl => hQc ?_⟩
    · exact (Topology.IsInducing.subtypeVal.isPreconnected_image.1 (hval.symm ▸ hQ)).image _
        hg.continuous.continuousOn
    · rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
      exact hx'.2 ((hg.injective he).symm ▸ (hQs hx).2)
    · have hK : IsCompact (closure (g '' Q')) :=
        (isBounded_ball.subset (hgr ▸ image_subset_range g Q')).isCompact_closure
      have h2 : IsCompact (g ⁻¹' closure (g '' Q')) :=
        hg.isInducing.isCompact_preimage' hK (hgr.symm ▸ hcl)
      have hsub : Q ⊆ Subtype.val '' (g ⁻¹' closure (g '' Q')) :=
        hval.ge.trans (image_mono fun x hx => subset_closure (mem_image_of_mem g hx))
      exact (closure_minimal hsub (h2.image continuous_subtype_val).isClosed).trans
        (Subtype.coe_image_subset R _)
  have hzU : g ⟨z, hz.1⟩ ∈ U := mem_image_of_mem g (show (⟨z, hz.1⟩ : R).1 ∈ R \ G from hz)
  obtain ⟨h⟩ := nonempty_homeomorph_connectedComponentIn_of_reaches hU hUb hreach hzU
  have hcc : g '' (Subtype.val ⁻¹' connectedComponentIn (R \ G) z) =
      connectedComponentIn U (g ⟨z, hz.1⟩) := by
    have hCR : connectedComponentIn (R \ G) z ⊆ R := fun x hx =>
      (connectedComponentIn_subset _ _ hx).1
    refine Subset.antisymm (IsPreconnected.subset_connectedComponentIn ?_ ?_ ?_) ?_
    · refine (Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_).image _
        hg.continuous.continuousOn
      rw [Subtype.image_preimage_coe, inter_eq_self_of_subset_right hCR]
      exact isPreconnected_connectedComponentIn
    · exact mem_image_of_mem g (show (⟨z, hz.1⟩ : R).1 ∈ connectedComponentIn (R \ G) z from
        mem_connectedComponentIn hz)
    · exact image_mono fun x hx => connectedComponentIn_subset (R \ G) z hx
    · set K : Set R := g ⁻¹' connectedComponentIn U (g ⟨z, hz.1⟩)
      have hK : g '' K = connectedComponentIn U (g ⟨z, hz.1⟩) := image_preimage_eq_of_subset
        ((connectedComponentIn_subset _ _).trans (image_subset_range _ _))
      have hKp : IsPreconnected (Subtype.val '' K) :=
        (hg.isInducing.isPreconnected_image.1 (hK.symm ▸ isPreconnected_connectedComponentIn)).image
          _ continuous_subtype_val.continuousOn
      have hKsub : Subtype.val '' K ⊆ connectedComponentIn (R \ G) z := by
        refine hKp.subset_connectedComponentIn
          ⟨⟨z, hz.1⟩, mem_connectedComponentIn hzU, rfl⟩ ?_
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hyx⟩ := connectedComponentIn_subset _ _ hx
        exact hg.injective hyx ▸ hy
      exact hK.ge.trans (image_mono (image_subset_iff.1 hKsub))
  refine ⟨Homeomorph.trans ?_ h⟩
  refine Homeomorph.trans ?_ (Homeomorph.setCongr hcc)
  refine Homeomorph.trans ?_ (hg.homeomorphImage (Subtype.val ⁻¹' connectedComponentIn (R \ G) z))
  exact
    { toFun := fun y => ⟨⟨y, (connectedComponentIn_subset _ _ y.2).1⟩, y.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun y => rfl
      right_inv := fun y => rfl }

/-- The union of a disc and a simply connected chart domain meeting it in a connected set is a
disc, if it is mapped injectively onto a bounded subset of the plane. -/
theorem nonempty_homeomorph_ball_of_union {N U₁ U₂ : Set S} {T : Set ℂ}
    (h₁ : Nonempty (U₁ ≃ₜ ball (0 : ℂ) 1))
    (e : OpenPartialHomeomorph ℂ S) (hT : IsOpen T) (hTb : IsBounded T)
    (hTc : IsPreconnected T) (hTs : T ⊆ e.source) (hTh : IsPreconnected Tᶜ) (hU₂ : U₂ = e '' T)
    (hN : N = U₁ ∪ U₂) (hcap : IsConnected (U₁ ∩ U₂))
    (f : S → ℂ) (hf : ContinuousOn f N) (hfi : InjOn f N) (hfb : IsBounded (f '' N)) :
    Nonempty (N ≃ₜ ball (0 : ℂ) 1) := by
  subst hN
  obtain ⟨h⟩ := h₁
  set h' : ℂ → S := Function.extend Subtype.val (fun x : ball (0 : ℂ) 1 => (h.symm x : S))
    fun _ => h.symm ⟨0, mem_ball_self one_pos⟩ with hh'
  have hh'x : ∀ x : ball (0 : ℂ) 1, h' x = h.symm x := fun x =>
    Subtype.val_injective.extend_apply _ _ x
  have hh'c : ContinuousOn h' (ball 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp h.symm.continuous).congr fun x => (hh'x x).symm
  have hh'i : InjOn h' (ball 0 1) := fun x hx y hy hxy => by
    rw [hh'x ⟨x, hx⟩, hh'x ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val (h.symm.injective (Subtype.ext hxy))
  have hh'r : h' '' ball 0 1 = U₁ := by
    ext y
    refine ⟨?_, fun hy => ⟨h ⟨y, hy⟩, (h ⟨y, hy⟩).2, by simp [hh'x]⟩⟩
    rintro ⟨x, hx, rfl⟩
    rw [hh'x ⟨x, hx⟩]
    exact (h.symm ⟨x, hx⟩).2
  have heT : ContinuousOn e T := e.continuousOn.mono hTs
  have hei : InjOn e T := e.injOn.mono hTs
  set k₁ : ℂ → ℂ := f ∘ h'
  set k₂ : ℂ → ℂ := f ∘ e
  have hm₁ : MapsTo h' (ball 0 1) (U₁ ∪ U₂) := fun x hx => Or.inl (hh'r ▸ mem_image_of_mem h' hx)
  have hm₂ : MapsTo e T (U₁ ∪ U₂) := fun x hx => Or.inr (hU₂ ▸ mem_image_of_mem e hx)
  have hk₁ : ContinuousOn k₁ (ball 0 1) := hf.comp hh'c hm₁
  have hk₂ : ContinuousOn k₂ T := hf.comp heT hm₂
  have hk₁i : InjOn k₁ (ball 0 1) := hfi.comp hh'i hm₁
  have hk₂i : InjOn k₂ T := hfi.comp hei hm₂
  have hopen : ∀ O : Set S, IsOpen O → IsOpen (f '' ((U₁ ∪ U₂) ∩ O)) := by
    intro O hO
    have h₁' : f '' (U₁ ∩ O) = k₁ '' (ball 0 1 ∩ h' ⁻¹' O) := by
      rw [image_comp, image_inter_preimage, hh'r]
    have h₂' : f '' (U₂ ∩ O) = k₂ '' (T ∩ e ⁻¹' O) := by
      rw [image_comp, image_inter_preimage, hU₂]
    rw [union_inter_distrib_right, image_union, h₁', h₂']
    exact (Brouwer.isOpen_image_of_injOn (hh'c.isOpen_inter_preimage isOpen_ball hO)
      (hk₁.mono inter_subset_left) (hk₁i.mono inter_subset_left)).union
      (Brouwer.isOpen_image_of_injOn (heT.isOpen_inter_preimage hT hO)
        (hk₂.mono inter_subset_left) (hk₂i.mono inter_subset_left))
  set Ω := f '' (U₁ ∪ U₂)
  have hΩ₁ : f '' U₁ = k₁ '' ball 0 1 := by rw [image_comp, hh'r]
  have hΩ₂ : f '' U₂ = k₂ '' T := by rw [image_comp, hU₂]
  have hΩ₁o : IsOpen (f '' U₁) :=
    hΩ₁ ▸ Brouwer.isOpen_image_of_injOn isOpen_ball hk₁ hk₁i
  have hΩ₂o : IsOpen (f '' U₂) := hΩ₂ ▸ Brouwer.isOpen_image_of_injOn hT hk₂ hk₂i
  have hΩi : f '' U₁ ∩ f '' U₂ = f '' (U₁ ∩ U₂) :=
    (hfi.image_inter subset_union_left subset_union_right).symm
  have hI : IsPreconnected (f '' U₁ ∩ f '' U₂) := hΩi ▸ hcap.isPreconnected.image f
    (hf.mono (inter_subset_left.trans subset_union_left))
  have hΩc : IsConnected Ω := by
    refine ⟨(hcap.nonempty.mono (inter_subset_left.trans subset_union_left)).image f, ?_⟩
    have hp₁ : IsPreconnected (f '' U₁) :=
      hΩ₁ ▸ isPreconnected_ball.image k₁ hk₁
    have hp₂ : IsPreconnected (f '' U₂) := hΩ₂ ▸ hTc.image k₂ hk₂
    obtain ⟨x, hx⟩ := hcap.nonempty
    show IsPreconnected (f '' (U₁ ∪ U₂))
    rw [image_union]
    exact hp₁.union (f x) ⟨x, hx.1, rfl⟩ ⟨x, hx.2, rfl⟩ hp₂
  obtain ⟨E⟩ := nonempty_homeomorph_ball_of_hasLogOn
    (by simpa [Ω] using hopen univ isOpen_univ) hΩc hfb fun F hF h0 => by
      show HasLogOn F (f '' (U₁ ∪ U₂))
      rw [image_union]
      refine HasLogOn.union_of_isOpen ?_ ?_ hΩ₁o hΩ₂o hI
      · rw [hΩ₁]
        refine hasLogOn_image isOpen_ball hk₁ hk₁i (fun G hG => hasLogOn_of_convex
          (convex_ball 0 1) hG) (hF.mono ?_) fun z hz => h0 z ?_
        · exact hΩ₁ ▸ image_mono subset_union_left
        · exact image_mono subset_union_left (hΩ₁ ▸ hz)
      · rw [hΩ₂]
        refine hasLogOn_image hT hk₂ hk₂i (fun G hG =>
          hasLogOn_of_isPreconnected_compl hT hTb hTh hG) (hF.mono ?_) fun z hz => h0 z ?_
        · exact hΩ₂ ▸ image_mono subset_union_right
        · exact image_mono subset_union_right (hΩ₂ ▸ hz)
  let φ : (U₁ ∪ U₂ : Set S) → Ω := fun x => ⟨f x, mem_image_of_mem f x.2⟩
  have hφ : Bijective φ :=
    ⟨fun x y hxy => Subtype.ext (hfi x.2 y.2 (congrArg Subtype.val hxy)), fun y => by
      obtain ⟨x, hx, hxy⟩ := y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  have hφc : Continuous φ := hf.domRestrict.subtype_mk _
  have hφo : IsOpenMap φ := by
    intro V hV
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hV
    have : φ '' (Subtype.val ⁻¹' O) = Subtype.val ⁻¹' (f '' ((U₁ ∪ U₂) ∩ O)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, ⟨x.2, hx⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxO⟩, hxy⟩
        exact ⟨⟨x, hx⟩, hxO, Subtype.ext hxy⟩
    rw [this]
    exact (hopen O hO).preimage continuous_subtype_val
  exact ⟨((Equiv.ofBijective φ hφ).toHomeomorphOfContinuousOpen hφc hφo).trans E⟩

end Sutured.Nice

end
