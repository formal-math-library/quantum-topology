/-
A filling factors through the cap of a chart in space off the lines.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.FillingSurgery
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineFactor

/-!
# Factoring a filling

A cap placed in space off the lines, over everything that a germ changes, becomes a cap placed
in a cobordism by a line embedding.  The cobordism is then a composite over this cap, and a
filling by the germ is the composite over the cap that the germ makes of it, with the same upper
factor.

## Main results

* `FiniteTypeFoundations.Slots.exists_factor_filling`.
-/

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations.LocalDegree
open Canon (SlabTangle)

noncomputable section

namespace FiniteTypeFoundations.Slots

variable {g f m : ℕ}

/-- The complement of the image of a compact part of an open piece stays preconnected when the
piece without it is. -/
theorem isPreconnected_diff_image {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {S : Set X} (hS : IsPreconnected S) {E : Y → X} {O K : Set Y}
    (hE : ContinuousOn E O) (hi : InjOn E O) (hK : IsCompact K) (hKO : K ⊆ O) (hOS : E '' O ⊆ S)
    (ho : IsOpen (E '' O)) (hSo : IsOpen S) (hc : IsPreconnected (O \ K)) :
    IsPreconnected (S \ E '' K) := by
  have hEK : IsCompact (E '' K) := hK.image_of_continuousOn (hE.mono hKO)
  have hc' : IsPreconnected (E '' O \ E '' K) := by
    rw [← hi.image_sdiff_subset hKO]
    exact hc.image _ (hE.mono sdiff_subset)
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv huv hd
  wlog hN : E '' O \ E '' K ⊆ u generalizing u v
  · have h' := isPreconnected_iff_subset_of_disjoint.1 hc' u v hu hv
      ((sdiff_subset_sdiff_left hOS).trans huv) (subset_eq_empty
        (inter_subset_inter_left _ (sdiff_subset_sdiff_left hOS)) hd)
    exact (this v u hv hu (union_comm u v ▸ huv) (inter_comm u v ▸ hd)
      (h'.resolve_left hN)).symm
  have hd' : ∀ x ∈ S \ E '' K, x ∈ v → x ∉ E '' O := fun x hx hxv hxO =>
    (eq_empty_iff_forall_notMem.1 hd x) ⟨hx, hN ⟨hxO, hx.2⟩, hxv⟩
  have hcov : S ⊆ (u \ E '' K ∪ E '' O) ∪ (v ∩ S) \ E '' K := fun x hx => by
    by_cases hxK : x ∈ E '' K
    · exact Or.inl (Or.inr (image_mono hKO hxK))
    · exact (huv ⟨hx, hxK⟩).elim (fun h => Or.inl (Or.inl ⟨h, hxK⟩))
        fun h => Or.inr ⟨⟨h, hx⟩, hxK⟩
  have hdis : S ∩ ((u \ E '' K ∪ E '' O) ∩ ((v ∩ S) \ E '' K)) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨hxS, h | h, ⟨⟨hxv, -⟩, hxK⟩⟩
    · exact eq_empty_iff_forall_notMem.1 hd x ⟨⟨hxS, hxK⟩, h.1, hxv⟩
    · exact hd' x ⟨hxS, hxK⟩ hxv h
  rcases isPreconnected_iff_subset_of_disjoint.1 hS _ _ ((hu.sdiff hEK.isClosed).union ho)
    ((hv.inter hSo).sdiff hEK.isClosed) hcov hdis with h | h
  · exact Or.inl fun x hx => (h hx.1).elim (fun h => h.1) fun h => hN ⟨h, hx.2⟩
  · exact Or.inr fun x hx => (h hx.1).1.1

/-- The germ maps open parts of its domain to open sets. -/
theorem IsLineGerm.isOpen_image {γ : SlabTangle m 0} {h : Space → Space} {U W : Set Space}
    (hh : IsLineGerm γ h U) (hW : IsOpen W) (hWU : W ⊆ U) : IsOpen (h '' W) := by
  rw [← range_domRestrict]
  exact (Brouwer.isOpenMap_of_continuous_of_injective (E := Space) (F := Space) rfl
    continuous_id Function.injective_id
    (fun u : W => by
      have : Nonempty W := ⟨u⟩
      exact ⟨(hW.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph Subtype.val, by simp⟩)
    (fun y : Space => ⟨OpenPartialHomeomorph.refl _, mem_univ y⟩)
    (hh.contDiffOn.continuousOn.mono hWU).domRestrict
    (hh.injOn.mono hWU).injective).isOpen_range

/-- **Factoring a filling.**  Let a cap be placed by `G` in space off the lines, with connected
complement there, and let the germ make another cap of it, everything outside being in its
domain.  A cobordism with a line embedding is a composite over the cap, and its fillings by the
germ are composites of the same upper factor over the other cap. -/
theorem exists_factor_filling {M : Cobordism g f} {E : Space → M.carrier}
    (hE : IsLineEmbedding M E m) {P : Cobordism m 0} {V : Set Space} (hV : IsBoxBody V)
    (φ : P.carrier ≃ₜ V) (hside : ∀ q, (φ (P.side q) : Space) = q - vertical)
    (hbot : ∀ x, (φ (P.bottom x) : Space) = x - vertical - vertical)
    {G : Space → Space} {O : Set Space} (hO : IsOpen O) (hpO : (!₂[0, 0, -2] : Space) ∈ O)
    (hGc : ContinuousOn G (V ∪ O)) (hGi : InjOn G (V ∪ O))
    (hGl : MapsTo G (V ∪ O) (lineTubes m 0)ᶜ) (hGp : Carries spaceClass spaceClass G !₂[0, 0, -2])
    (hconn : IsPreconnected ((lineTubes m 0)ᶜ \ G '' V))
    {γ : SlabTangle m 0} {h : Space → Space} {U : Set Space} (hh : IsLineGerm γ h U)
    (hU : closure (G '' V)ᶜ ⊆ U) {P' : Cobordism m 0} {ψ' : P'.carrier → Space}
    (hψ' : IsEmbedding ψ') (hr : range ψ' = (h '' (G '' V)ᶜ)ᶜ)
    (hw : ∀ w, ψ' (P'.param w) = h (G (φ (P.param w)))) :
    ∃ R : CobordismClass g (f + m),
      CobordismClass.comp R
        (CobordismClass.tensor (Quot.mk _ (Cobordism.identity f)) (Quot.mk _ P)) = Quot.mk _ M ∧
      ∀ N : Cobordism g f, IsFilling M E m h U N →
        CobordismClass.comp R
          (CobordismClass.tensor (Quot.mk _ (Cobordism.identity f)) (Quot.mk _ P')) =
            Quot.mk _ N := by
  classical
  have := M.compactSpace
  have := M.connectedSpace
  have := M.isTopologicalManifold.t2Space
  have := P.compactSpace
  have := P.isTopologicalManifold.t2Space
  have := P'.connectedSpace
  have hL : IsOpen (lineTubes m 0)ᶜ := (isClosed_lineTubes 0).isOpen_compl
  obtain ⟨hEo, -⟩ := isOpenEmbedding_domRestrict M hL hE.continuousOn hE.injOn
  have hcV : IsCompact (G '' V) :=
    hV.isCompact.image_of_continuousOn (hGc.mono subset_union_left)
  have hVl : G '' V ⊆ (lineTubes m 0)ᶜ := (hGl.mono_left subset_union_left).image_subset
  have hI : IsPreconnected (manifoldInterior 3 M.carrier) :=
    isPreconnected_iff_preconnectedSpace.2
      M.isTopologicalManifold.pathConnectedSpace_manifoldInterior.connectedSpace.toPreconnectedSpace
  -- the placed cap
  let ψ : P.carrier → Space := fun a => G (φ a)
  have hψc : Continuous ψ := (hGc.mono subset_union_left).comp_continuous
    (continuous_subtype_val.comp φ.continuous) fun a => (φ a).2
  have hψi : Function.Injective ψ := fun a b e =>
    φ.injective (Subtype.ext (hGi (Or.inl (φ a).2) (Or.inl (φ b).2) e))
  have hψr : range ψ = G '' V := by
    ext y
    exact ⟨fun ⟨a, e⟩ => ⟨φ a, (φ a).2, e⟩,
      fun ⟨v, hv, e⟩ => ⟨φ.symm ⟨v, hv⟩, by simp [ψ, e]⟩⟩
  have hUo : Uᶜ ⊆ interior (G '' V) := by
    rw [interior_eq_compl_closure_compl]
    exact compl_subset_compl.2 hU
  -- what the germ changes is inside the cap
  have hin : ψ ⁻¹' interior (G '' V) ⊆ manifoldInterior 3 P.carrier := fun a ha => by
    have : Nonempty P.carrier := ⟨a⟩
    have hs : ∀ v ∈ interior (G '' V), ψ (Function.invFun ψ v) = v := fun v hv =>
      Function.invFun_eq (hψr.ge (interior_subset hv))
    have hc : ContinuousOn (Function.invFun ψ) (interior (G '' V)) :=
      (hψc.isClosedEmbedding hψi).isInducing.continuousOn_iff.2
        (continuousOn_id.congr hs)
    have := (isOpenEmbedding_domRestrict P isOpen_interior hc fun v hv w hw e => by
      rw [← hs v hv, e, hs w hw]).2 (ψ a) ha
    rw [Function.leftInverse_invFun hψi a] at this
    intro _
    exact this
  obtain ⟨W, hWo, hKW, hWc⟩ := (hh.isOpen.isClosed_compl.preimage hψc).isCompact
    |>.exists_isOpen_closure_subset ((LocalDegree.isOpen_manifoldInterior
      P.isTopologicalManifold).mem_nhdsSet.2 ((preimage_mono hUo).trans hin))
  have hψU : ∀ a ∉ W, ψ a ∈ U := fun a ha => not_not.1 fun hn => ha (hKW hn)
  obtain ⟨R, hR, hR'⟩ := exists_upperFactor (e := fun v => E (G v)) hV φ hside hbot hO hpO
    (hE.continuousOn.comp hGc hGl) (hE.injOn.comp hGi hGl)
    (fun v hv => hE.mem_interior _ (hGl hv)) (hGp.comp (hE.carries _ (hGl (Or.inr hpO)))) (by
      rw [← image_image E G]
      exact isPreconnected_diff_image hI hE.continuousOn hE.injOn hcV hVl
        (image_subset_iff.2 hE.mem_interior)
        (by rw [← range_domRestrict]; exact hEo.isOpen_range)
        (LocalDegree.isOpen_manifoldInterior M.isTopologicalManifold) hconn) hWo hWc
  refine ⟨R, hR, fun N ⟨i, E', hN⟩ => ?_⟩
  -- the new cap
  let u : P.carrier → P'.carrier := fun a => Function.invFun ψ' (h (ψ a))
  have hmem : ∀ v ∈ U, (h v ∈ range ψ' ↔ v ∈ G '' V) := fun v hv => by
    rw [hr, mem_compl_iff]
    refine ⟨fun hn => not_not.1 fun h' => hn ⟨v, h', rfl⟩, fun h' ⟨v', hv', e⟩ => ?_⟩
    exact hv' (hh.injOn (hU (subset_closure hv')) hv e ▸ h')
  have hus : ∀ a, ψ a ∈ U → ψ' (u a) = h (ψ a) := fun a ha =>
    Function.invFun_eq ((hmem _ ha).2 (hψr ▸ ⟨a, rfl⟩))
  have huc : ContinuousOn u Wᶜ := hψ'.isInducing.continuousOn_iff.2
    ((hh.contDiffOn.continuousOn.comp hψc.continuousOn hψU).congr fun a ha => hus a (hψU a ha))
  have hui : InjOn u Wᶜ := fun a ha b hb e => hψi (hh.injOn (hψU a ha) (hψU b hb)
    (by rw [← hus a (hψU a ha), e, hus b (hψU b hb)]))
  have hparam : ∀ w, u (P.param w) = P'.param w := fun w => by
    simp only [u, ψ, ← hw w]
    exact Function.leftInverse_invFun hψ'.injective _
  have hopen : IsOpen (u '' (closure W)ᶜ) := by
    have e : u '' (closure W)ᶜ = ψ' ⁻¹' (h '' (U \ ψ '' closure W)) := by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        have hu' := hψU a fun h' => ha (subset_closure h')
        exact ⟨ψ a, ⟨hu', fun ⟨b, hb, e⟩ => ha (hψi e ▸ hb)⟩, (hus a hu').symm⟩
      · rintro ⟨v, ⟨hv, hn⟩, e⟩
        obtain ⟨a, rfl⟩ : v ∈ range ψ := hψr ▸ (hmem v hv).1 ⟨y, e.symm⟩
        exact ⟨a, fun h' => hn ⟨a, h', rfl⟩, hψ'.injective ((hus a hv).trans e)⟩
    rw [e]
    exact (hh.isOpen_image (hh.isOpen.sdiff
      ((isClosed_closure.isCompact.image hψc).isClosed)) sdiff_subset).preimage hψ'.continuous
  -- the new cap in the filling
  have hoff : ∀ y, ψ' y ∉ h '' lineTubes m 0 := by
    rintro y ⟨v, hv, e⟩
    exact hVl ((hmem v (hh.lines_subset hv)).1 ⟨y, e.symm⟩) hv
  have hsub : ((fun a => E (G (φ a))) '' W)ᶜ ⊆ (E '' Uᶜ)ᶜ := by
    refine compl_subset_compl.2 ?_
    rintro x ⟨v, hv, rfl⟩
    obtain ⟨a, rfl⟩ : v ∈ range ψ := hψr ▸ interior_subset (hUo hv)
    exact ⟨a, hKW hv, rfl⟩
  refine hR' N P' u huc hui hparam hopen i (fun y => E' (ψ' y))
    (hN.continuousOn_outside.mono hsub) (hN.injOn_outside.mono hsub) hN.param
    (hN.continuousOn_inside.comp_continuous hψ'.continuous hoff)
    (fun y z e => hψ'.injective (hN.injOn_inside (hoff y) (hoff z) e))
    (eq_univ_of_forall fun z => ?_) fun x hx y => ?_
  · have key : ∀ q ∉ h '' lineTubes m 0, E' q ∈ i '' ((fun a => E (G (φ a))) '' W)ᶜ ∪
        range fun y => E' (ψ' y) := fun q hq => by
      by_cases hqr : q ∈ range ψ'
      · exact Or.inr (hqr.imp fun y e => congrArg E' e)
      obtain ⟨v, hv, rfl⟩ := not_not.1 (fun h' => hqr (hr ▸ h'))
      have hvU : v ∈ U := hU (subset_closure hv)
      have hvl : v ∉ lineTubes m 0 := fun h' => hq ⟨v, h', rfl⟩
      have hx : E v ∉ (fun a => E (G (φ a))) '' W := fun ⟨a, _, e⟩ =>
        hv (hE.injOn (hVl ⟨φ a, (φ a).2, rfl⟩) hvl e ▸ ⟨φ a, (φ a).2, rfl⟩)
      exact Or.inl ⟨E v, hx, (hN.glue _ (hsub hx) _ hq).2 ⟨v, ⟨hvU, hvl⟩, rfl, rfl⟩⟩
    rcases hN.cover.ge (mem_univ z) with ⟨x, hx, rfl⟩ | ⟨q, hq, rfl⟩
    · by_cases hxW : x ∈ (fun a => E (G (φ a))) '' W
      · obtain ⟨a, ha, rfl⟩ := hxW
        have hal : ψ a ∉ lineTubes m 0 := hVl (hψr ▸ ⟨a, rfl⟩)
        have haU : ψ a ∈ U := not_not.1 fun hn => hx ⟨ψ a, hn, rfl⟩
        rw [(hN.glue _ hx _ (hh.apply_notMem ⟨haU, hal⟩)).2 ⟨ψ a, ⟨haU, hal⟩, rfl, rfl⟩]
        exact key _ (hh.apply_notMem ⟨haU, hal⟩)
      · exact Or.inl ⟨x, hxW, rfl⟩
    · exact key q hq
  · rw [hN.glue x (hsub hx) _ (hoff y)]
    constructor
    · rintro ⟨v, hv, rfl, e⟩
      obtain ⟨a, rfl⟩ : v ∈ range ψ := hψr ▸ (hmem v hv.1).1 ⟨y, e⟩
      exact ⟨a, fun ha => hx ⟨a, ha, rfl⟩, rfl,
        hψ'.injective (e.trans (hus a hv.1).symm)⟩
    · rintro ⟨a, ha, rfl, rfl⟩
      exact ⟨ψ a, ⟨hψU a ha, hVl (hψr ▸ ⟨a, rfl⟩)⟩, rfl, hus a (hψU a ha)⟩

end FiniteTypeFoundations.Slots

end
