/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Book
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Degree
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Labels
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Pointed
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Bordism

/-!
# Presentations of closed cobordisms with a map

A closed connected manifold with a map to a path-connected pointed space is presented by surgery on
a labelled closed braid: after a homotopy the map sends the base point to the base point, and its
degrees on the first page of an open book are the labels.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.exists_isXBraidSurgery`: labels for an open book.
* `DefectTQFT.SurgeryHQFT.exists_isXBraidSurgery`: the presentation of a closed cobordism.
-/

open scoped Manifold ContDiff
open Complex (I)
open Set

universe w' w'' v' v''

noncomputable section

namespace DefectTQFT.SurgeryHQFT

namespace OpenBook.Presentation

open Braid Braid.ClosedBraid

variable {n : ℕ} {Y : Type v''} [TopologicalSpace Y] {y : Y} {G₀ : Type w''} [Group G₀]
  {ψ : FundamentalGroup.Concat Y y ≃* G₀} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t₀ : Fin n → G₀} {d₀ : ReshetikhinTuraev.Component w → G₀}
  {o : Manifold.Orientation J M} {g₀ : C(M, Y)} (P : Presentation ψ w t₀ d₀ o g₀)

include P in
/-- **Labels for a map on an open book**: a map to a path-connected pointed space gets labels on
the closed braid of an open book. -/
theorem exists_isXBraidSurgery {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X}
    {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G) (g : C(M, X)) :
    ∃ (t : Fin n → G) (d : ReshetikhinTuraev.Component w → G),
      IsXBraidSurgery φ w t d o g := by
  classical
  obtain ⟨g', hg', hbase⟩ : ∃ g' : C(M, X), g.Homotopic g' ∧
      ∀ _ : Fin n, g' (P.pageStart (basePt n)) = x := by
    rcases isEmpty_or_nonempty (Fin n) with h | ⟨⟨a⟩⟩
    · exact ⟨g, ContinuousMap.Homotopic.refl g, fun a => h.elim a⟩
    have hmem := neg_I_mem_page a
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast Fin.pos a
    have hbk : book w (-I, 0) = Knot.stereoInv (cyl (pagePos n (-I)) 0) :=
      book_zero_of_safe w (by simp; linarith) (by simp) (by simp) fun k =>
        le_trans (by simp; norm_num) (Complex.abs_im_le_norm _)
    have hfar : ∀ k : Fin n, 1 / 20 < ‖-I - (k.val : ℂ)‖ := fun k =>
      lt_of_lt_of_le (by simp; norm_num) (Complex.abs_im_le_norm _)
    have hc : cyl (pagePos n (-I)) 0 ∈ Knot.stereoInv ⁻¹' (P.link.toSphere.complement : Set _) := by
      show Knot.stereoInv _ ∈ P.link.toSphere.complement
      rw [← hbk]
      exact book_mem_complement P.isClosedBraidFrom hmem hfar ⟨le_rfl, zero_le_one⟩
    obtain ⟨hT2, -, -, -, -, hemb, -⟩ := P.isSurgeryMap
    have hφ := hemb.comp
      (Knot.isOpenEmbedding_stereoInv.restrictPreimage (P.link.toSphere.complement : Set _))
    obtain ⟨g', hg', hx⟩ := exists_homotopic_apply_eq
      (P.link.toSphere.complement.isOpen.preimage Knot.isOpenEmbedding_stereoInv.continuous) hφ
      ⟨_, hc⟩ g (PathConnectedSpace.somePath _ x)
    refine ⟨g', hg', fun _ => ?_⟩
    rw [P.pageStart_of_mem (p := basePt n) hmem, P.quot_eq_book _ hfar]
    show g' (P.surgery (book w (-I, 0))) = x
    rw [hbk]
    exact hx
  let γ : ∀ z, Path x z := fun z =>
    if h : z = x then (Path.refl x).cast rfl h else PathConnectedSpace.somePath x z
  have hγ : γ x = Path.refl x := dif_pos rfl
  set ρ := mapDegree φ γ g' with hρ
  refine ⟨P.legLabel ρ, P.holeLabel ρ, P.wordRow_labels ρ, P.m, P.base, P.link, P.tube.toSphere,
    P.surgery, P.isClosedBraidFrom, P.framing, P.isSurgeryMap, g', hg', fun a => ?_⟩
  have hx : (g'.comp P.pageStart) (basePt n) = x := hbase a
  refine ⟨((slotPath a (1 / 4) (by norm_num) le_rfl).map (g'.comp P.pageStart).continuous).cast
    hx.symm hx.symm, fun s => ?_, ?_⟩
  · obtain ⟨⟨h₁, h₂, h₃⟩, hd⟩ := slotLoopAt_facts a (ρ := 1 / 4) (by norm_num) le_rfl s.2
    show g' (P.pageStart (slotPath a (1 / 4) _ _ s)) = _
    rw [P.pageStart_of_mem (p := slotPath a (1 / 4) _ _ s)
        (slotLoopAt_mem_page a (by norm_num) le_rfl s.2),
      P.quot_eq_book _ fun k => lt_of_lt_of_le (by norm_num) (hd k)]
    show g' (P.surgery (book w (slotLoopAt (1 / 4) a s, 0))) = _
    rw [book_zero_of_safe w h₁ h₂ h₃ fun k => le_trans (by norm_num) (hd k), slotLoopAt_quarter]
  · rw [mapDegree_of_loop φ γ hγ (g'.comp P.pageStart) hx, ← P.deg_slotPath_eq ρ a]
    rfl

end OpenBook.Presentation

/-- **Every closed connected cobordism with a map has a presentation.** -/
theorem exists_isXBraidSurgery {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X}
    {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)
    (W : HQFT.XCobordism.{0} X x 2) (h₀ : IsEmpty W.xBase₀.M) (h₁ : IsEmpty W.xBase₁.M)
    (hW : ConnectedSpace W.W) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (t : Fin n → G)
      (d : ReshetikhinTuraev.Component w → G),
      IsXBraidSurgery φ w t d W.orientation.toOrientation W.charMap := by
  let V := cobordismBordism W
  have : IsEmpty (toClosedSurface W.xBase₀).carrier := h₀
  have : IsEmpty (toClosedSurface W.xBase₁).carrier := h₁
  have : ConnectedSpace V.carrier := hW
  obtain ⟨n, w, ⟨P⟩⟩ := exists_openBook V
  obtain ⟨t, d, h⟩ := P.exists_isXBraidSurgery φ W.charMap
  exact ⟨n, w, t, d, h⟩

end DefectTQFT.SurgeryHQFT

end
