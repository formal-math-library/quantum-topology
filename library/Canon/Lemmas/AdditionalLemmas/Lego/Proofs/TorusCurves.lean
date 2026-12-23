/-
Essential curves of a torus with two punctures.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.TorusCurve
import Canon.Lemmas.FurtherNotions.CutComplex.TorusNeighbourhood
import Canon.Lemmas.Surface.ComplFinset

/-!
# Essential curves of a torus with two punctures

A curve of a punctured surface is essential when no side of it is a disc or an annulus.  So on a
torus with two punctures the curves which do not separate are essential, and so is the edge of a
disc which contains both punctures.

## Main results

* `AdditionalLemmas.Lego.isEssentialCurve_of_sides`
* `AdditionalLemmas.Lego.isEssentialCurve_of_isConnected_compl`
* `AdditionalLemmas.Lego.isEssentialCurve_edge`
-/

noncomputable section

open Metric Set Surface Topology
open BordismPresentation.Markings (eq_of_isOfType isOfType_unitDisc isOfType_puncturedDisc)
open FurtherTheorems.MaximalMarkings (exists_side isOfType_compl_disc)

namespace AdditionalLemmas.Lego

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] {D d : Set S}

/-- **The sides of an essential curve.**  A curve off a set `D` is essential in the complement of
`D` if no side of it there is a disc or an annulus. -/
theorem isEssentialCurve_of_sides (hp : ∀ x : S, IsPlanarAt x) (hd : IsSimpleClosedCurve d)
    (hDd : Disjoint D d) (h : ∀ V : Set S, IsOpen V → IsConnected V → Disjoint V D → V ⊆ dᶜ →
      (∀ x ∈ closure V, x ∉ D → x ∉ d → x ∈ V) → ∀ b, IsOfType ↥V 0 0 b → 3 ≤ b) :
    IsEssentialCurve (Subtype.val ⁻¹' d : Set ↥Dᶜ) := by
  obtain ⟨γ, hγ, hγd⟩ := id hd
  have hγU : ∀ z, γ z ∈ Dᶜ := fun z h => disjoint_left.1 hDd h (hγd ▸ mem_range_self z)
  have key : ∀ {K O : Set ℂ} {b : ℕ}, IsOpen O → O ⊆ K → IsOfType ↥O 0 0 b → ∀ f : ↥K → ↥Dᶜ,
      IsClosedEmbedding f → f '' {z | (z : ℂ) ∉ O} = Subtype.val ⁻¹' d → 3 ≤ b := by
    intro K O b hO hOK hOb f hf hfd
    have := hOb.connectedSpace
    obtain ⟨V, hVo, hVc, hVD, hVd, hcl, ⟨e⟩, -⟩ := exists_side hp hO hOK
      (isConnected_iff_connectedSpace.2 this) hf hfd hDd
    exact h V hVo hVc hVD hVd hcl b (hOb.of_homeomorph e)
  refine ⟨⟨_, hγ.codRestrict _ hγU, ?_⟩, ?_, ?_⟩
  · ext x
    simp only [mem_range, mem_preimage, ← hγd]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
  · rintro ⟨f, hf, hfc⟩
    have : CompactSpace ↥(closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    have hset : {z : ↥(closedBall (0 : ℂ) 1) | (z : ℂ) ∉ ball (0 : ℂ) 1} =
        {z : ↥(closedBall (0 : ℂ) 1) | ‖(z : ℂ)‖ = 1} := by
      ext ⟨z, hz⟩
      rw [mem_closedBall_zero_iff] at hz
      simp only [mem_ofPred_eq, mem_ball_zero_iff, not_lt]
      exact ⟨fun h => le_antisymm hz h, fun h => h.ge⟩
    have := key isOpen_ball ball_subset_closedBall isOfType_unitDisc f
      (hf.continuous.isClosedEmbedding hf.injective) (by rw [hset, hfc])
    omega
  · rintro ⟨f, hf, hfc⟩
    have hset : {z : ↥(closedBall (0 : ℂ) 1 \ {0}) | (z : ℂ) ∉ ball (0 : ℂ) 1 \ {0}} =
        {z : ↥(closedBall (0 : ℂ) 1 \ {0}) | ‖(z : ℂ)‖ = 1} := by
      ext ⟨z, hz, hz0⟩
      rw [mem_closedBall_zero_iff] at hz
      simp only [mem_ofPred_eq, Set.mem_sdiff, mem_ball_zero_iff, hz0, not_false_iff, and_true,
          not_lt]
      exact ⟨fun h => le_antisymm hz h, fun h => h.ge⟩
    have := key (isOpen_ball.sdiff isClosed_singleton)
      (sdiff_subset_sdiff_left ball_subset_closedBall)
      isOfType_puncturedDisc f hf (by rw [hset, hfc])
    omega

omit [T2Space S] [CompactSpace S] in
/-- A connected open part of a connected set which is closed in it is all of it. -/
theorem eq_of_isClosed_in {V W : Set S} (hV : IsOpen V) (hVc : V.Nonempty) (hVW : V ⊆ W)
    (hW : IsPreconnected W) (hcl : ∀ x ∈ closure V, x ∈ W → x ∈ V) : V = W := by
  obtain ⟨x, hx⟩ := hVc
  exact hVW.antisymm
    (hW.subset_of_closure_inter_subset hV ⟨x, hVW hx, hx⟩ fun y hy => hcl y hy.1 hy.2)

omit [T2Space S] [CompactSpace S] in
/-- Removing finitely many points of a part of a surface makes as many punctures. -/
theorem isOfType_sdiff {U : Set S} {g p : ℕ} (hU : IsOfType ↥U g 0 p) {P : Finset S} (hP : ↑P ⊆ U) :
    IsOfType ↥(U \ ↑P) g 0 (p + P.card) := by
  classical
  have h := hU.compl_finset (P.subtype (· ∈ U))
  rw [Finset.card_subtype, Finset.filter_true_of_mem hP] at h
  have hr : range (fun x : {x : ↥U // x ∉ P.subtype (· ∈ U)} => ((x : ↥U) : S)) = U \ ↑P := by
    ext x
    simp [and_comm]
  exact h.of_homeomorph ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr hr))

/-- **A curve which does not separate** a torus with two punctures is essential. -/
theorem isEssentialCurve_of_isConnected_compl (hS : IsOfType S 1 0 0) {P : Finset S}
    (hP : P.card = 2) {e : Set ↥(↑P : Set S)ᶜ} (he : IsSimpleClosedCurve e) (hc : IsConnected eᶜ) :
    IsEssentialCurve e := by
  have hv : IsEmbedding (Subtype.val : ↥(↑P : Set S)ᶜ → S) := IsEmbedding.subtypeVal
  obtain ⟨h, -, hT⟩ := FurtherNotions.CutComplex.exists_isOfType_compl_curve
    (hS.compl_finset_opens P) he hc
  have hT' := hT.of_homeomorph (hv.homeomorphImage eᶜ)
  have := hT'.connectedSpace
  have hPe : Disjoint (↑P) (Subtype.val '' e) := disjoint_left.2 (by
    rintro _ hy ⟨y, -, rfl⟩
    exact y.2 hy)
  rw [← preimage_image_eq e Subtype.val_injective]
  refine isEssentialCurve_of_sides hS.isPlanarAt_of_closed (he.image hv) hPe
    fun V hV hVc hVP hVd hcl b hb => ?_
  have hVW := eq_of_isClosed_in hV hVc.nonempty (W := Subtype.val '' eᶜ)
    (fun x hx => ⟨⟨x, disjoint_left.1 hVP hx⟩, fun h => hVd hx ⟨_, h, rfl⟩, rfl⟩)
    (isConnected_iff_connectedSpace.2 this).isPreconnected (by
      rintro _ hx ⟨x, hxe, rfl⟩
      exact hcl _ hx x.2 fun h => hxe (Subtype.val_injective.mem_set_image.1 h))
  have := (eq_of_isOfType (hVW ▸ hb) hT').2
  omega

/-- **The edge of a disc round both punctures** of a torus is essential. -/
theorem isEssentialCurve_edge (hS : IsOfType S 1 0 0) {P : Finset S} (hP : P.card = 2) {ψ : ℂ → S}
    (hψ : IsOpenEmbedding ψ) (hPψ : ↑P ⊆ ψ '' ball 0 1) :
    IsEssentialCurve (Subtype.val ⁻¹' (ψ '' sphere 0 1) : Set ↥(↑P : Set S)ᶜ) := by
  have hd : IsSimpleClosedCurve (ψ '' sphere 0 1) :=
    isSimpleClosedCurve_unit_circle.image hψ.isEmbedding
  have hB : IsOfType ↥(ψ '' ball 0 1) 0 0 1 :=
    isOfType_unitDisc.of_homeomorph (hψ.isEmbedding.homeomorphImage _)
  have hB' := isOfType_sdiff hB hPψ
  have hC := isOfType_compl_disc hS hψ
  have h1 := hB'.connectedSpace
  have h2 := hC.connectedSpace
  have hBd : Disjoint (ψ '' ball 0 1) (ψ '' sphere 0 1) :=
    (disjoint_image_iff hψ.injective).2 sphere_disjoint_ball.symm
  have hCd : (ψ '' closedBall 0 1)ᶜ ⊆ (ψ '' sphere 0 1)ᶜ :=
    compl_subset_compl.2 (image_mono sphere_subset_closedBall)
  refine isEssentialCurve_of_sides hS.isPlanarAt_of_closed hd (hBd.mono_left hPψ)
    fun V hV hVc hVP hVd hcl b hb => ?_
  have hcov : V ⊆ ψ '' ball 0 1 ∪ (ψ '' closedBall 0 1)ᶜ := fun x hx => by
    by_contra h
    rw [mem_union, not_or, notMem_compl_iff] at h
    obtain ⟨z, hz, rfl⟩ := h.2
    exact hVd hx ⟨z, (mem_closedBall.1 hz).antisymm (not_lt.1 fun h' => h.1 ⟨z, h', rfl⟩), rfl⟩
  have hdis : Disjoint (ψ '' ball 0 1) (ψ '' closedBall 0 1)ᶜ :=
    disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)
  rcases hVc.isPreconnected.subset_or_subset (hψ.isOpenMap _ isOpen_ball)
    ((isCompact_closedBall 0 1).image hψ.continuous).isClosed.isOpen_compl hdis hcov with h | h
  · have hVW := eq_of_isClosed_in hV hVc.nonempty (subset_sdiff.2 ⟨h, hVP⟩)
      (isConnected_iff_connectedSpace.2 h1).isPreconnected fun x hx hxW =>
        hcl x hx hxW.2 (disjoint_left.1 hBd hxW.1)
    have := (eq_of_isOfType (hVW ▸ hb) hB').2
    omega
  · have hVW := eq_of_isClosed_in hV hVc.nonempty h
      (isConnected_iff_connectedSpace.2 h2).isPreconnected fun x hx hxW =>
        hcl x hx (fun hxP => hxW (image_mono ball_subset_closedBall (hPψ hxP))) (hCd hxW)
    have := (eq_of_isOfType (hVW ▸ hb) hC).1
    omega

end AdditionalLemmas.Lego
