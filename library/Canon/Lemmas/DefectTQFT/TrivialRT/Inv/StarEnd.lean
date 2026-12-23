/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarSurface

/-!
# The contraction at a cut edge of a surface at an end

The edge lies in one triangle; its element stands on one of the halves.

## Main results

* `DefectTQFT.GraphChoices.IsStarred.local_end`: an edge of a surface at an end.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

variable {k : Type u} [Field k] {A : StratifiedComplex (trivialRTLabel k) 0} {p q w : ℕ}
  {E E' : NetEnds k} (hpq : p ≠ q) (hw : w ∉ A.vertices) (he : {p, q} ∈ A.faces)
  {σ : SurfaceLabel k} (hσ : A.label {p, q} = some ⟨2, σ⟩)
  (hE : NetEnds.IsStarred A p q w E E') {c : GraphChoices A}
  {c' : GraphChoices (A.starEdge p q w)} (hc' : c'.IsFitting E') (h : c.IsStarred c')
  (hA : A.HasFacets ↑E.faces)

include hpq hw he hσ hE hc' h hA

/-- **An edge of a surface at an end**: one triangle and one element on each half. -/
theorem GraphChoices.IsStarred.local_end (hend : {p, q} ∈ E.faces) (α : Slot → ℕ) :
    indexSum (cutFlags A p q) (netRank A)
        (fun γ => c.cutFactor p q E (γ ∘ starSlot p q w)) α =
      indexSum (starredSlots A p q w E') (netRank (A.starEdge p q w)) (c'.starredFactor E') α := by
  classical
  have hpw := ne_new_left hw he
  have hqw := ne_new_right hw he
  obtain ⟨a, hco⟩ := hA.exists_one _ hend _ hσ (card_pair hpq)
  have hca := (hco a).2 rfl
  obtain ⟨x, y, hT, hxy⟩ : ∃ x y, CutTriangle A p q (insert a {p, q}) σ x y a ∧
      ((x = p ∧ y = q) ∨ (x = q ∧ y = p)) := by
    obtain hs | hs := Int.units_eq_one_or (natSign A.orient [p, q, a])
    · refine ⟨q, p, cutTriangle_of_coface hσ (pair_comm q p) hca ?_, .inr ⟨rfl, rfl⟩⟩
      rw [natSign_swap_fst A.orient hpq (fun hh => hca.1 (by simp [← hh]))
        (fun hh => hca.1 (by simp [← hh])), hs]
    · exact ⟨p, q, cutTriangle_of_coface hσ rfl hca hs, .inl ⟨rfl, rfl⟩⟩
  set T : Finset ℕ := insert a {p, q} with hTd
  have hTri : edgeTriangles A {p, q} = {T} := by
    ext U
    rw [mem_edgeTriangles_of_surface hpq hσ hA, mem_singleton]
    exact ⟨fun ⟨r, hr, hU⟩ => by rw [hU, (hco r).1 hr], fun hU => ⟨a, hca, hU⟩⟩
  have hxp : x = p ∨ x = q := hxy.imp (·.1) (·.1)
  have hyp : y = p ∨ y = q := (hxy.imp (·.2) (·.2)).symm
  obtain ⟨hxw, hyw, haw⟩ := hT.ne_new hpq hw
  have hne := hT.ne hpq
  obtain ⟨l1, l2, -⟩ := hT.label_pieces hpq hw
  have hline : ∀ x, A.label {p, q} ≠ some ⟨1, x⟩ := fun x => hσ ▸ surface_ne_line
  set n := c.netExponent E T
  set N := c'.netExponent E' {x, w, a} + c'.netExponent E' {w, y, a} - 2
  set M := σ.vec (α (.inl ({x, w, a}, {a, x}))) * σ.vec (α (.inl ({w, y, a}, {y, a})))
  set L := E.letter σ {p, q}
  have hold : indexSum (cutFlags A p q) (netRank A)
      (fun γ => c.cutFactor p q E (γ ∘ starSlot p q w)) α =
        σ.frobenius.counit (eulerPow σ n * M * (eulerPow σ (-1) * L) * 1) := by
    rw [show cutFlags A p q = {.inl (T, {p, q})} by simp [cutFlags, hTri], indexSum_singleton,
      show netRank A (.inl (T, {p, q})) = σ.rank by
        simp only [netRank, slotRank, Sum.elim_inl, hT.label_eq]; rfl]
    simp only [cutFactor, hTri, prod_singleton,
      (finprod_cut_eq_one (w := w) hpq hline _ (fun _ => 1)).1,
      hT.triangleAt_eq hpq hw, edgeAt_end E _ (card_pair hpq) hσ hend hTri,
      Function.comp_apply, starSlot_inl,
      show ∀ s, flagMove p q w {p, q} s = s by simp [flagMove, card_pair hpq]]
    have hno : ∀ (u f : Finset ℕ), a ∈ f → ((u, f) : Finset ℕ × Finset ℕ) ≠ (T, {p, q}) :=
      fun u f h₁ hh => hca.1 ((show f = {p, q} from congrArg Prod.snd hh) ▸ h₁)
    simp only [Function.update_apply, Sum.inl.injEq, hno _ _ (mem_insert_self a {x}),
      hno _ _ (show a ∈ ({y, a} : Finset ℕ) by simp), if_true, if_false, _root_.mul_one]
    refine Eq.trans (sum_congr rfl fun i _ => ?_)
      ((σ.sum_coord_counit _ (eulerPow σ n * M) 1).trans (by rw [_root_.mul_one]))
    simp only [_root_.mul_one, M, L]
    ring
  have hET : ∀ (u v : ℕ), ({u, v} : Finset ℕ) = {p, q} → u ≠ v →
      edgeTriangles (A.starEdge p q w) {u, w} = {insert w (T.erase v)} := by
    intro u v huv hne'
    have hu : u = p ∨ u = q := by simpa using (huv ▸ mem_insert_self u {v} :)
    ext s
    rw [mem_edgeTriangles_new hw hpq (show w ∈ ({u, w} : Finset ℕ) by simp), hTri, mem_singleton]
    have hv : v = p ∨ v = q := by simpa using (huv ▸ mem_insert_of_mem (mem_singleton_self v) :)
    constructor
    · rintro ⟨T', hT', hsub, hs⟩
      rw [mem_singleton.1 hT'] at hs
      have hus := hsub (mem_insert_self u {w})
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl hne'
      · exact hs.resolve_right fun hh => by simp [hh, hpw] at hus
      · exact hs.resolve_left fun hh => by simp [hh, hqw] at hus
      · exact absurd rfl hne'
    · rintro rfl
      refine ⟨T, mem_singleton_self T, ?_, ?_⟩
      · rcases hu with rfl | rfl <;> simp [insert_subset_iff, T, hne']
      · rcases hv with rfl | rfl
        exacts [.inr rfl, .inl rfl]
  have hxy' : ({x, y} : Finset ℕ) = {p, q} := hT.pair_eq
  have hhalf : halfFlags A p q w = {.inl ({x, w, a}, {x, w}), .inl ({w, y, a}, {y, w})} := by
    rw [← hT.erase_right hpq, ← hT.erase_left hpq]
    simp only [halfFlags, hTri, singleton_biUnion]
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact pair_comm _ _
  have hfe : ({x, w} : Finset ℕ) ≠ {y, w} := fun hh => by
    simpa [hne, hxw] using (hh.le (mem_insert_self x {w}) :)
  have hends : ∀ u, u = p ∨ u = q → ({u, w} : Finset ℕ) ∈ E'.faces := fun u hu => by
    obtain ⟨hl, hpar, -⟩ := label_half (A := A) hpq hu hpw hqw
    exact (hE.mem_faces _).2 ⟨by rw [mem_faces, hl, hσ]; rfl, hpar.symm ▸ hend⟩
  have hnew : indexSum (starredSlots A p q w E') (netRank (A.starEdge p q w))
      (c'.starredFactor E') α = σ.frobenius.counit (eulerPow σ N * M *
        (eulerPow σ (-1) * E'.letter σ {y, w}) * (eulerPow σ (-1) * E'.letter σ {x, w})) := by
    rw [starredSlots_eq hpq hw he hline, indexSum_union ?_,
      indexSum_congr (F' := fun γ => (∏ T ∈ edgeTriangles A {p, q}, c'.piecesAt p q w E' γ T) *
        edgeAt (A.starEdge p q w) E' γ {p, w} * edgeAt (A.starEdge p q w) E' γ {q, w} *
        ∏ᶠ e : LineCell (A.starEdge p q w), if w ∈ e.cell then c'.lineAt E' γ e else 1)
        fun γ _ _ => indexSum_spokeFlags hpq hw he hE hA γ]
    swap
    · simp only [hhalf, spokeFlags, hTri, singleton_biUnion, disjoint_left, mem_insert,
        mem_singleton]
      have hs : ∀ u : ℕ, u = p ∨ u = q → u ≠ w → ({u, w} : Finset ℕ) ≠ insert w (T \ {p, q}) :=
        fun u hu huw hh => by
          rcases mem_insert.1 (hh.le (mem_insert_self u {w})) with h' | h'
          exacts [huw h', (mem_sdiff.1 h').2 (by simpa using hu)]
      rintro i (rfl | rfl) hiT <;> simp [hs x hxp hxw, hs y hyp hyw] at hiT
    rw [hhalf, indexSum_insert (by simp [hfe]),
      show netRank (A.starEdge p q w) (.inl ({x, w, a}, {x, w})) = σ.rank by
        simp only [netRank, slotRank, Sum.elim_inl, l1]; rfl]
    have hedge : ∀ γ : Slot → ℕ, edgeAt (A.starEdge p q w) E' γ {p, w} *
        edgeAt (A.starEdge p q w) E' γ {q, w} =
          edgeAt (A.starEdge p q w) E' γ {x, w} * edgeAt (A.starEdge p q w) E' γ {y, w} :=
      fun γ => by
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
        exact mul_comm _ _
    simp only [mul_assoc _ (edgeAt (A.starEdge p q w) E' _ {p, w}), hedge, indexSum_singleton,
      show netRank (A.starEdge p q w) (.inl ({w, y, a}, {y, w})) = σ.rank by
        simp only [netRank, slotRank, Sum.elim_inl, l2]; rfl,
      hTri, prod_singleton, piecesAt, hT.indexSum_spoke hpq hw he hE hA,
      (finprod_cut_eq_one hpq hline (fun _ => 1) _).2,
      edgeAt_end E' _ (card_pair hxw) ((label_half (A := A) hpq hxp hpw hqw).1.trans hσ)
        (hends x hxp) ((hET x y hxy' hne).trans (by rw [hT.erase_right hpq])),
      edgeAt_end E' _ (card_pair hyw) ((label_half (A := A) hpq hyp hpw hqw).1.trans hσ)
        (hends y hyp) ((hET y x ((pair_comm y x).trans hxy') hne.symm).trans
          (by rw [hT.erase_left hpq]))]
    have ha : a ∉ ({x, w} : Finset ℕ) ∧ a ∉ ({y, w} : Finset ℕ) := by
      have := hca.1
      rw [← hxy'] at this
      simp only [mem_insert, mem_singleton, not_or] at this ⊢
      exact ⟨⟨this.1, haw⟩, this.2, haw⟩
    have hno : ∀ (u f g T' : Finset ℕ), a ∈ f → a ∉ g →
        ((u, f) : Finset ℕ × Finset ℕ) ≠ (T', g) :=
      fun u f g T' h₁ h₂ hh => h₂ ((show f = g from congrArg Prod.snd hh) ▸ h₁)
    simp only [Function.update_apply, Sum.inl.injEq,
      hno _ _ _ _ (mem_insert_self a {x}) ha.1, hno _ _ _ _ (mem_insert_self a {x}) ha.2,
      hno _ _ _ _ (show a ∈ ({y, a} : Finset ℕ) by simp) ha.1,
      hno _ _ _ _ (show a ∈ ({y, a} : Finset ℕ) by simp) ha.2,
      Prod.mk.injEq, hfe, hfe.symm, and_false, if_true, if_false, _root_.mul_one]
    refine Eq.trans (sum_congr rfl fun i _ => ?_)
      ((σ.sum_coord_counit (eulerPow σ (-1) * E'.letter σ {x, w})
        (eulerPow σ N * M * (eulerPow σ (-1) * E'.letter σ {y, w})) 1).trans
          (by rw [_root_.mul_one]))
    rw [_root_.mul_one, ← σ.sum_coord_counit (eulerPow σ (-1) * E'.letter σ {y, w})
      (eulerPow σ N * M) (σ.vec i), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [M, N, mul_assoc]
    ring
  rw [hold, hnew]
  obtain ⟨T₀, hT₀, hexp⟩ := h.netExponent_pieces_of_surface hpq hw he hσ hE hc'
  have hN : N = n + 1 := by
    have e₁ : N = _ := hexp hT
    rw [e₁, if_pos (by rw [hTri, mem_singleton] at hT₀; exact hT₀.symm),
      show E.weight {p, q} = 1 from if_pos hend]
  have hLyx : E'.letter σ {y, w} * E'.letter σ {x, w} = L := by
    obtain ⟨ha, hb⟩ | ⟨ha, hb⟩ := hE.letter_halves hend σ <;>
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, ha, hb] <;> simp [L]
  have hmove : ∀ (z : σ.carrier) (m : ℤ) (b : σ.carrier),
      z * (eulerPow σ m * b) = eulerPow σ m * (z * b) := fun z m b => by
    rw [← mul_assoc, ← SameStrata.eulerPow_comm σ m z, mul_assoc]
  have hadd : ∀ (m₁ m₂ : ℤ) (b : σ.carrier),
      eulerPow σ m₁ * (eulerPow σ m₂ * b) = eulerPow σ (m₁ + m₂) * b := fun m₁ m₂ b => by
    rw [eulerPow_add, mul_assoc]
  simp only [_root_.mul_one, mul_assoc, hmove M, hmove (E'.letter σ {y, w}), hadd, ← hLyx]
  congr 3
  linarith

end DefectTQFT
