/-
Translations of a piece of index one are determined on the incoming surface by the outgoing one.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Kernel
import Canon.Lemmas.BordismPresentation.Presentation.Rules.Translate

/-!
# The incoming map of a translation

When diffeomorphisms `f` and `g` of the ends commute with an ascending bordism, for example a
handle of index one, and `g` is homotopic to the identity, a map of the bordism fixes the outgoing
end and is `f` on the incoming one.  So `f` acts on loops only through tracks, and two
translations of a piece of index one with homotopic outgoing maps have homotopic incoming maps.

## Main results

* `BordismPresentation.actsThroughTracks_of_comm`: `f` acts through tracks.
* `BordismPresentation.Surgery.Piece.IsTranslate.homotopic_of_homotopic`: two translations.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Topology Filter CategoryTheory BordismB
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace BordismPresentation

variable {L M : ClosedOrientedManifold 2}

/-- A homotopy on the outgoing end is absorbed in the collar: a map of a bordism whose restriction
to the outgoing end is homotopic to the identity can be changed to fix that end, keeping its
values on the incoming end. -/
theorem exists_fixing_of_homotopic {W : BordismB L M} (ψ : C(W.carrier, W.carrier))
    (g : C(M.carrier, M.carrier)) (hg : g.Homotopic (ContinuousMap.id M.carrier))
    (hψ : ∀ y, ψ (W.outEnd y) = W.outEnd (g y)) :
    ∃ ψ' : C(W.carrier, W.carrier),
      (∀ y, ψ' (W.outEnd y) = W.outEnd y) ∧ ∀ x, ψ' (W.inEnd x) = ψ (W.inEnd x) := by
  obtain ⟨K⟩ := hg.symm
  have hO : IsOpenEmbedding W.outCollar := IsOpenEmbedding.of_continuous_injective_isOpenMap
    W.isLocalDiffeomorph_outCollar.contMDiff.continuous W.injective_outCollar
    W.isLocalDiffeomorph_outCollar.isOpenMap
  have h0 : halfLineCoord (halfLineMk 0) = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  let s : EuclideanHalfSpace 1 × M.carrier → ℝ := fun p => halfLineCoord p.1
  have hs : Continuous s := Manifold.continuous_halfLineCoord.comp continuous_fst
  let A : EuclideanHalfSpace 1 × M.carrier → W.carrier := fun p =>
    if s p ≤ 1 / 2 then W.outEnd (K (projIcc 0 1 zero_le_one (2 * s p), p.2))
    else ψ (W.outCollar (halfLineMk (min (2 * s p - 1) (s p)), p.2))
  have hA : Continuous A := by
    refine Continuous.if_le (W.outEnd.continuous.comp (K.continuous.comp
        ((continuous_projIcc.comp (continuous_const.mul hs)).prodMk continuous_snd)))
      (ψ.continuous.comp (hO.continuous.comp ((Manifold.continuous_halfLineMk.comp
        (((continuous_const.mul hs).sub continuous_const).min hs)).prodMk continuous_snd)))
      hs continuous_const fun p e => ?_
    show W.outEnd (K (projIcc 0 1 zero_le_one (2 * s p), p.2)) =
      ψ (W.outCollar (halfLineMk (min (2 * s p - 1) (s p)), p.2))
    rw [show min (2 * s p - 1) (s p) = 0 by rw [e]; norm_num,
      show (2 : ℝ) * s p = 1 by rw [e]; norm_num, projIcc_right]
    exact (congrArg W.outEnd (K.apply_one p.2)).trans (hψ p.2).symm
  let P : W.carrier → W.carrier := extend W.outCollar A ψ
  have hP : ∀ p, P (W.outCollar p) = A p := fun p => hO.injective.extend_apply _ _ p
  have hP' : ∀ w ∉ range W.outCollar, P w = ψ w := fun w hw => extend_apply' _ _ _ hw
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun w => by
    by_cases hw : w ∈ range W.outCollar
    · obtain ⟨p, rfl⟩ := hw
      exact hO.continuousAt_iff.1 ((hA.congr fun q => (hP q).symm).continuousAt)
    · refine (ψ.continuous.continuousAt (x := w)).congr ?_
      filter_upwards
        [(Manifold.isClosed_image_halfLineCoord_le hO.continuous 1).isOpen_compl.mem_nhds
        fun h => hw (image_subset_range _ _ h)] with v hv
      by_cases hv' : v ∈ range W.outCollar
      · obtain ⟨p, rfl⟩ := hv'
        have hp : 1 < s p := not_le.1 fun h => hv ⟨p, h, rfl⟩
        rw [hP]
        show ψ _ = if s p ≤ 1 / 2 then _ else ψ (W.outCollar (halfLineMk _, p.2))
        rw [if_neg (by linarith), min_eq_right (by linarith),
          show halfLineMk (s p) = p.1 from Manifold.halfLineMk_coord p.1]
      · exact (hP' v hv').symm
  refine ⟨⟨P, hPc⟩, fun y => ?_, fun x => hP' _
    (disjoint_left.1 W.disjoint_range (mem_range_self (halfLineMk 0, x)))⟩
  have hs0 : s (halfLineMk 0, y) = 0 := h0
  refine (hP (halfLineMk 0, y)).trans ?_
  show (if s (halfLineMk 0, y) ≤ 1 / 2 then _ else _) = W.outEnd y
  rw [if_pos (by rw [hs0]; norm_num)]
  refine congrArg W.outEnd (Eq.trans ?_ (K.apply_zero y))
  rw [hs0, mul_zero, projIcc_left]
  rfl

/-- Diffeomorphisms of the ends which commute with the class of a bordism come from a map of it. -/
theorem exists_map_of_comm {W : BordismB L M}
    {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier} {hf : L.orientation.Preserves L.orientation f}
    {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier} {hg : M.orientation.Preserves M.orientation g}
    (h : CategoryStruct.comp (X := L) (Y := M) (Z := M) (Hom.mk W) (Hom.ofDiffeo g hg) =
      CategoryStruct.comp (X := L) (Y := L) (Z := M) (Hom.ofDiffeo f hf) (Hom.mk W)) :
    ∃ ψ : C(W.carrier, W.carrier), (∀ x, ψ (W.inEnd x) = W.inEnd (f x)) ∧
      ∀ y, ψ (W.outEnd y) = W.outEnd (g y) := by
  have h' : Hom.mk (W.relabelOut g hg) = Hom.mk (W.relabelIn f hf) :=
    (Hom.mk_comp_ofDiffeo W g hg).symm.trans (h.trans (Hom.ofDiffeo_comp_mk W f hf))
  obtain ⟨ψ, hin, hout⟩ := (Hom.mk_eq_mk_iff.1 h').exists_homeomorph
  refine ⟨⟨ψ, ψ.continuous⟩, hin, fun y => ?_⟩
  have e : ψ (W.outEnd (g.symm (g y))) = W.outEnd (g y) := hout (g y)
  rwa [g.symm_apply_apply] at e

/-- **The incoming map acts through tracks**, when the outgoing one is homotopic to the identity
and the bordism ascends. -/
theorem actsThroughTracks_of_comm {W : BordismB L M} (hW : Handle.IsAscending W)
    {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier} {hf : L.orientation.Preserves L.orientation f}
    {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier} {hg : M.orientation.Preserves M.orientation g}
    (h : CategoryStruct.comp (X := L) (Y := M) (Z := M) (Hom.mk W) (Hom.ofDiffeo g hg) =
      CategoryStruct.comp (X := L) (Y := L) (Z := M) (Hom.ofDiffeo f hf) (Hom.mk W))
    (hgi : (g.toHomeomorph : C(M.carrier, M.carrier)).Homotopic (ContinuousMap.id M.carrier)) :
    ActsThroughTracks (f.toHomeomorph : C(L.carrier, L.carrier)) := by
  obtain ⟨ψ, hin, hout⟩ := exists_map_of_comm h
  obtain ⟨ψ', h₁, h₂⟩ := exists_fixing_of_homotopic ψ _ hgi hout
  exact hW.actsThroughTracks ψ' _ h₁ fun x => (h₂ x).trans (hin x)

namespace Surgery.Piece.IsTranslate

variable {L' M' : ClosedOrientedManifold 2} {x : L ⟶ M} {x' : L' ⟶ M'} {p : Piece x}
  {q : Piece x'} {f f' : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier}
  {hf : L.orientation.Preserves L'.orientation f}
  {hf' : L.orientation.Preserves L'.orientation f'}
  {g g' : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier}
  {hg : M.orientation.Preserves M'.orientation g}
  {hg' : M.orientation.Preserves M'.orientation g'}

/-- **Uniqueness of translations of index one.**  Two translations between pieces of index one
with homotopic outgoing maps and incoming maps which send each component to the same component
have homotopic incoming maps. -/
theorem homotopic_of_homotopic (hp : p.index = 1) (h : p.IsTranslate f hf g hg q)
    (h' : p.IsTranslate f' hf' g' hg' q)
    (hgg : (g.toHomeomorph : C(M.carrier, M'.carrier)).Homotopic g'.toHomeomorph)
    (hcomp : ∀ z, f' z ∈ connectedComponent (f z)) :
    (f.toHomeomorph : C(L.carrier, L'.carrier)).Homotopic f'.toHomeomorph := by
  obtain ⟨γ, hγ⟩ : ∃ γ, Surgery.IsBelt x γ := by
    cases p <;> simp [Piece.index] at hp
    exact ⟨_, ‹_›⟩
  obtain ⟨W, hx⟩ := Hom.exists_rep x
  obtain rfl := hx
  have hc' := (h.trans h'.symm).comm
  have hgi : ((g.trans g'.symm).toHomeomorph : C(M.carrier, M.carrier)).Homotopic
      (ContinuousMap.id M.carrier) := by
    have := (ContinuousMap.Homotopic.refl (g'.symm.toHomeomorph : C(M'.carrier, M.carrier))).comp
      hgg
    convert this using 1 <;> ext z <;> simp
  have key := (actsThroughTracks_of_comm (hγ.isAscending rfl) hc' hgi).homotopic_id
    (preserves_trans hf (preserves_symm f' hf')) fun z => by
    have hz := hcomp z
    have e := f'.symm.toHomeomorph.continuous.image_connectedComponent_subset (f z)
      (mem_image_of_mem _ hz)
    simp at e
    rw [← connectedComponent_eq_iff_mem] at e ⊢
    exact e.symm
  have key' := (ContinuousMap.Homotopic.refl (f'.toHomeomorph : C(L.carrier, L'.carrier))).comp key
  convert key' using 1 <;> ext z <;> simp

end Surgery.Piece.IsTranslate

end BordismPresentation
