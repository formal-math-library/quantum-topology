/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.CGP.State.Value.ExistsModel
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Present.ClosedBraid
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Degree
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Labels
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Pointed
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Bordism

/-!
# Labels for a map on a closed manifold

The presentation of a closed connected cobordism with a constant map has an open book.  Another
map, moved to the base point at one point of the first page, has degrees along the paths of this
page, and these are labels of the closed braid.

## Main results

* `ShortProofs.SurgeryHQFT.exists_isXBraidSurgery`: every closed connected cobordism with a map is
  presented by surgery on a labelled closed braid.
-/

open Set DefectTQFT HQFT Braid Braid.ClosedBraid
open DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open scoped Manifold ContDiff

universe w' v'

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G) (W : XCobordism.{0} X x 2)

/-- **A closed connected cobordism with a constant map** is presented by surgery on a closed braid
with trivial labels. -/
theorem exists_isXBraidSurgery_cobordism (h₀ : IsEmpty W.xBase₀.M) (h₁ : IsEmpty W.xBase₁.M)
    (hW : ConnectedSpace W.W) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)), IsXBraidSurgery φ w (fun _ => 1) (fun _ => 1)
      W.orientation.toOrientation (ContinuousMap.const W.W x) := by
  let V := cobordismBordism W
  have : IsEmpty (toClosedSurface W.xBase₀).carrier := h₀
  have : IsEmpty (toClosedSurface W.xBase₁).carrier := h₁
  have : ConnectedSpace V.carrier := hW
  obtain ⟨N, _, f, hf⟩ := V.exists_partModel ⊤ (by simp) (by simpa using isConnected_univ)
  obtain ⟨n, w, h, m, b, L, T, σ, hL, hlk, hσ, -⟩ := exists_isXBraidSurgery_const φ N.orientation
  let ι : (⊤ : TopologicalSpace.Opens V.carrier) ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V.carrier :=
    { toFun := Subtype.val
      invFun := fun y => ⟨y, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := contMDiff_subtype_val
      contMDiff_invFun := Manifold.contMDiff_opens_iff.2 contMDiff_id }
  exact ⟨n, w, h, m, b, L, T, fun y => ι (f.symm (σ y)), hL, hlk,
    (hσ.comp_diffeomorph f.symm hf.diffeomorph_symm).comp_diffeomorph ι
      (V.orientation.restrictOpens_preserves ⊤), _, ContinuousMap.Homotopic.refl _,
    fun a => ⟨Path.refl _, fun _ => rfl, by simp [strandDegree]⟩⟩

/-- **A closed connected cobordism with a map** to a path-connected space is presented by surgery
on a labelled closed braid: the labels are the degrees of the map along the first page of an open
book of the manifold. -/
theorem exists_isXBraidSurgery [PathConnectedSpace X] (h₀ : IsEmpty W.xBase₀.M)
    (h₁ : IsEmpty W.xBase₁.M) (hW : ConnectedSpace W.W) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (t : Fin n → G)
      (d : ReshetikhinTuraev.Component w → G),
      IsXBraidSurgery φ w t d W.orientation.toOrientation W.charMap := by
  classical
  obtain ⟨n, w, hw⟩ := exists_isXBraidSurgery_cobordism φ W h₀ h₁ hW
  obtain ⟨P⟩ := nonempty_presentation _ w _ _ _ _ hw
  have hI : ∀ k : Fin n, 1 / 10 ≤ ‖-Complex.I - (k.val : ℂ)‖ := fun k =>
    le_trans (by simp; norm_num) (Complex.abs_im_le_norm _)
  -- a homotopic map with the base point on the viewer's side of the page
  obtain ⟨g, hg, hx⟩ : ∃ g : C(W.W, X), W.charMap.Homotopic g ∧
      ∀ _ : Fin n, g (P.pageStart (basePt n)) = x := by
    rcases isEmpty_or_nonempty (Fin n) with h | ⟨⟨a⟩⟩
    · exact ⟨_, ContinuousMap.Homotopic.refl _, isEmptyElim⟩
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast Fin.pos a
    have hbook : book w (-Complex.I, 0) = Knot.stereoInv (cyl (pagePos n (-Complex.I)) 0) :=
      book_zero_of_safe w (by simp; linarith) (by simp) (by simp) hI
    have hfar : ∀ k : Fin n, 1 / 20 < ‖-Complex.I - (k.val : ℂ)‖ := fun k => by linarith [hI k]
    obtain ⟨hT2, -, -, -, -, hemb, -⟩ := P.isSurgeryMap
    obtain ⟨g, hg, hx⟩ := exists_homotopic_apply_eq
      (P.link.toSphere.complement.isOpen.preimage Knot.isOpenEmbedding_stereoInv.continuous)
      (hemb.comp (Knot.isOpenEmbedding_stereoInv.restrictPreimage
        (P.link.toSphere.complement : Set _)))
      ⟨cyl (pagePos n (-Complex.I)) 0, show Knot.stereoInv _ ∈ P.link.toSphere.complement from
        hbook ▸ book_mem_complement P.isClosedBraidFrom (neg_I_mem_page a) hfar
          ⟨le_rfl, zero_le_one⟩⟩
      W.charMap (PathConnectedSpace.somePath _ x)
    refine ⟨g, hg, fun _ => ?_⟩
    rw [P.pageStart_of_mem (p := basePt n) (neg_I_mem_page a), P.quot_eq_book _ hfar]
    exact (congrArg (fun y => g (P.surgery y)) hbook).trans hx
  -- the degrees along the paths of the first page
  let γ : ∀ z, Path x z := fun z =>
    if h : z = x then (Path.refl x).cast rfl h else PathConnectedSpace.somePath x z
  set ρ := mapDegree φ γ g
  refine ⟨n, w, P.legLabel ρ, P.holeLabel ρ, P.wordRow_labels ρ, P.m, P.base, P.link,
    P.tube.toSphere, P.surgery, P.isClosedBraidFrom, P.framing, P.isSurgeryMap, g, hg, fun a => ?_⟩
  have hb : (g.comp P.pageStart) (basePt n) = x := hx a
  refine ⟨((slotPath a (1 / 4) (by norm_num) le_rfl).map (g.comp P.pageStart).continuous).cast
    hb.symm hb.symm, fun s => ?_, ?_⟩
  · obtain ⟨⟨h₁, h₂, h₃⟩, hd⟩ := slotLoopAt_facts a (ρ := 1 / 4) (by norm_num) le_rfl s.2
    refine congrArg g ((P.pageStart_of_mem (p := slotPath a (1 / 4) (by norm_num) le_rfl s)
      (slotLoopAt_mem_page a (by norm_num) le_rfl s.2)).trans
      ((P.quot_eq_book _ fun k => lt_of_lt_of_le (by norm_num) (hd k)).trans
        (congrArg P.surgery ?_)))
    exact (book_zero_of_safe w h₁ h₂ h₃ fun k => le_trans (by norm_num) (hd k)).trans
      (by rw [slotLoopAt_quarter])
  · rw [mapDegree_of_loop φ γ (dif_pos rfl) (g.comp P.pageStart) hb, ← P.deg_slotPath_eq ρ a]
    rfl

end ShortProofs.SurgeryHQFT

end
