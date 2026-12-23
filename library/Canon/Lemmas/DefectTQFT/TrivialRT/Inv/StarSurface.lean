/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarContract

/-!
# The contraction at a cut edge of a region or of a surface

An edge of a surface off the ends lies in two triangles, which give it opposite directions.  The
new vertex gives its weight to the exponent of one of the pieces.

## Main results

* `DefectTQFT.GraphChoices.local_region`: an edge in a region;
* `DefectTQFT.GraphChoices.IsStarred.local_interior`: an edge inside a surface.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

variable {k : Type u} [Field k] {A : StratifiedComplex (trivialRTLabel k) 0} {p q w : ℕ}
  {E E' : NetEnds k}

/-- The sign of a listing of a triangle that starts with an edge. -/
theorem natSign_pair_cons {a : ℕ} (σ : Finset ℕ → ℤˣ) (hpq : p ≠ q) :
    natSign σ [p, q, a] =
      (-1) ^ inversions [p, q] * natSign σ (({p, q} : Finset ℕ).sort (· ≤ ·) ++ [a]) := by
  have h := natSign_append σ (w₁ := [p, q]) (w₂ := [a]) (by simp [hpq]) (by simp)
  rw [show inversions [a] = 0 by simp [inversions], pow_zero, _root_.mul_one] at h
  simpa using h

/-- A simplex of a surface is not one of a line. -/
theorem surface_ne_line {σ : SurfaceLabel k} {x : LineMultimodule k} :
    (some ⟨2, σ⟩ : Option (Σ i, trivialRTLabel k i)) ≠ some ⟨1, x⟩ := fun h => by
  have h' := congrArg (fun z : Σ i, trivialRTLabel k i => (z.1 : ℕ)) (Option.some.inj h)
  simp at h'

variable (hpq : p ≠ q) (hw : w ∉ A.vertices) (he : {p, q} ∈ A.faces)
include hpq hw he

omit hw he in
/-- The label of a half of the cut edge, and of the new vertex. -/
theorem label_half {a : ℕ} (ha : a = p ∨ a = q) (hpw : p ≠ w) (hqw : q ≠ w) :
    (A.starEdge p q w).label {a, w} = A.label {p, q} ∧
      starParent p q w {a, w} = {p, q} ∧ (A.starEdge p q w).label {w} = A.label {p, q} := by
  have hns : ¬ ({p, q} : Finset ℕ) ⊆ {a, w} := by
    rcases ha with rfl | rfl <;> simp [insert_subset_iff, hpq, hpq.symm, hpw, hqw]
  have hpar : starParent p q w {a, w} = {p, q} := by
    rw [starParent, if_pos (by simp)]
    ext x
    simp only [mem_union, mem_erase, mem_insert, mem_singleton]
    grind
  refine ⟨by rw [label_starEdge_eq hns, hpar], hpar, ?_⟩
  rw [label_starEdge_eq (not_pair_subset_singleton hpq w), starParent,
    if_pos (mem_singleton_self w)]
  simp

omit hw he in
/-- Off lines no edge of a line is cut or has the new vertex. -/
theorem finprod_cut_eq_one (hline : ∀ x, A.label {p, q} ≠ some ⟨1, x⟩) (f : LineCell A → k)
    (g : LineCell (A.starEdge p q w) → k) :
    (∏ᶠ e, if e.cell = {p, q} then f e else 1) = 1 ∧
      (∏ᶠ e, if w ∈ e.cell then g e else 1) = 1 :=
  ⟨finprod_eq_one_of_forall_eq_one fun e =>
      if_neg fun hh => hline e.label (by rw [← hh, e.label_eq]),
    finprod_eq_one_of_forall_eq_one fun e =>
      if_neg fun hh => hline e.label (lineCell_new hpq e hh).2⟩

/-- At an edge of a region nothing is left to contract. -/
theorem GraphChoices.local_region {c : GraphChoices A} {c' : GraphChoices (A.starEdge p q w)}
    (hne : ∀ σ, A.label {p, q} ≠ some ⟨2, σ⟩) (hline : ∀ x, A.label {p, q} ≠ some ⟨1, x⟩)
    (htri : edgeTriangles A {p, q} = ∅) (α : Slot → ℕ) :
    indexSum (cutFlags A p q) (netRank A)
        (fun γ => c.cutFactor p q E (γ ∘ starSlot p q w)) α =
      indexSum (starredSlots A p q w E') (netRank (A.starEdge p q w)) (c'.starredFactor E') α := by
  have hpw := ne_new_left hw he
  have hqw := ne_new_right hw he
  have h1 : cutFlags A p q = ∅ := by simp [cutFlags, htri]
  have h2 : starredSlots A p q w E' = ∅ := by
    rw [starredSlots_eq hpq hw he hline]
    simp [halfFlags, spokeFlags, htri]
  rw [h1, h2, indexSum_empty, indexSum_empty]
  simp only [cutFactor, starredFactor, htri, prod_empty]
  have e0 : edgeAt A E (α ∘ starSlot p q w) {p, q} = 1 := by
    rw [edgeAt, if_pos (card_pair hpq), surfaceAt_of_ne hne]
  have e1 : ∀ a, a = p ∨ a = q → edgeAt (A.starEdge p q w) E' α {a, w} = 1 := fun a ha => by
    obtain ⟨hl, -, -⟩ := label_half (A := A) hpq ha hpw hqw
    rw [edgeAt, if_pos (card_pair (by rcases ha with rfl | rfl <;> assumption)),
      surfaceAt_of_ne fun σ => by rw [hl]; exact hne σ]
  rw [e0, e1 p (.inl rfl), e1 q (.inr rfl),
    (finprod_cut_eq_one (w := w) hpq hline _ (fun _ => 1)).1,
    (finprod_cut_eq_one hpq hline (fun _ => 1) _).2]
  simp

variable {σ : SurfaceLabel k} (hσ : A.label {p, q} = some ⟨2, σ⟩)
include hσ

omit hw he in
/-- The triangles at an edge of a surface are those of its cofaces. -/
theorem mem_edgeTriangles_of_surface (hA : A.HasFacets ↑E.faces) {T : Finset ℕ} :
    T ∈ edgeTriangles A {p, q} ↔ ∃ r, A.IsCoface {p, q} r ∧ T = insert r {p, q} := by
  rw [mem_edgeTriangles]
  constructor
  · rintro ⟨hsub, hc, τ, hτ⟩
    obtain ⟨r, hr⟩ := card_eq_one.1 (show (T \ {p, q}).card = 1 by
      rw [card_sdiff_of_subset hsub, card_pair hpq, hc])
    have hT : T = insert r {p, q} := by
      rw [← sdiff_union_of_subset hsub, hr, ← insert_eq]
    have hsame := (hA.frontier hτ hsub hσ).resolve_right (by simp)
    exact ⟨r, ⟨(mem_sdiff.1 (hr ▸ mem_singleton_self r :)).2, by rw [← hT, hτ, hσ, hsame]⟩, hT⟩
  · rintro ⟨r, ⟨hr, hl⟩, rfl⟩
    exact ⟨subset_insert _ _, by rw [card_insert_of_notMem hr, card_pair hpq],
      σ, hl.trans hσ⟩

omit hpq hw he in
/-- A listing that starts with the edge is one of a cut triangle, if it is negative. -/
theorem cutTriangle_of_coface {x y r : ℕ} (hxy : ({x, y} : Finset ℕ) = {p, q})
    (hr : A.IsCoface {p, q} r) (hneg : natSign A.orient [x, y, r] = -1) :
    CutTriangle A p q (insert r {p, q}) σ x y r where
  label_eq := hr.2.trans hσ
  eq := by
    rw [← hxy]
    ext
    simp
    tauto
  pair_eq := hxy
  left := fun h => hr.1 (hxy ▸ h ▸ mem_insert_self x _)
  right := fun h => hr.1 (hxy ▸ h ▸ mem_insert_of_mem (mem_singleton_self y))
  negative := hneg

variable (hE : NetEnds.IsStarred A p q w E E') {c : GraphChoices A}
  {c' : GraphChoices (A.starEdge p q w)} (hc' : c'.IsFitting E') (h : c.IsStarred c')
include hE hc' h

omit hσ hc' h in
/-- The weight of the new vertex is that of the cut edge. -/
theorem weight_new : E'.weight {w} = E.weight {p, q} := by
  obtain ⟨-, -, hl⟩ := label_half (A := A) hpq (.inl rfl : p = p ∨ p = q) (ne_new_left hw he)
    (ne_new_right hw he)
  rw [hE.weight_eq (by rw [mem_faces, hl]; exact he), starParent, if_pos (mem_singleton_self w)]
  simp

open Classical in
/-- The exponents of the pieces, with the vertex at the midpoint in one of them. -/
theorem GraphChoices.IsStarred.netExponent_pieces_of_surface :
    ∃ T₀ ∈ edgeTriangles A {p, q}, ∀ {T : Finset ℕ} {τ : SurfaceLabel k} {x y r : ℕ},
      CutTriangle A p q T τ x y r →
        c'.netExponent E' {x, w, r} + c'.netExponent E' {w, y, r} - 2 =
          c.netExponent E T + if T = T₀ then E.weight {p, q} else 0 := by
  obtain ⟨-, -, hl⟩ := label_half (A := A) hpq (.inl rfl : p = p ∨ p = q) (ne_new_left hw he)
    (ne_new_right hw he)
  let z₀ : SurfaceVertex (A.starEdge p q w) := ⟨(w, σ), hl.trans hσ⟩
  obtain ⟨hm, -⟩ := hc'.anchor_mem z₀
  obtain ⟨T₀, hT₀, -, hcell⟩ := (mem_edgeTriangles_new (p := p) (q := q) hw hpq
    (f := {w}) (mem_singleton_self w)).1 (mem_edgeTriangles.2
      ⟨singleton_subset_iff.2 hm, (c'.anchor z₀).card_eq, _, (c'.anchor z₀).label_eq⟩)
  refine ⟨T₀, hT₀, fun {T τ x y r} hT => ?_⟩
  rw [h.netExponent_pieces hpq hw hE hT]
  congr 1
  rw [finsum_eq_single _ z₀ fun z hz => if_neg fun hzw => hz ?_]
  · rw [weight_new hpq hw he hE]
    refine if_congr ⟨fun ⟨_, hmem⟩ => ?_, fun hTT => ?_⟩ rfl rfl
    · simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with e | e <;> rcases hcell with e' | e' <;> rw [e'] at e <;>
        exact eq_of_piece_eq hw (hT.mem hpq) hT₀ (by simp) (by simp) e.symm
    · subst hTT
      exact ⟨rfl, by simpa using hcell⟩
  · obtain ⟨⟨v, τ'⟩, hv⟩ := z
    obtain rfl : v = w := hzw.1
    cases hv.symm.trans z₀.2
    rfl

variable (hA : A.HasFacets ↑E.faces)
include hA

/-- **An edge inside a surface**: two triangles and two edges between their pieces. -/
theorem GraphChoices.IsStarred.local_interior (hend : {p, q} ∉ E.faces) (α : Slot → ℕ) :
    indexSum (cutFlags A p q) (netRank A)
        (fun γ => c.cutFactor p q E (γ ∘ starSlot p q w)) α =
      indexSum (starredSlots A p q w E') (netRank (A.starEdge p q w)) (c'.starredFactor E') α := by
  classical
  have hpw := ne_new_left hw he
  have hqw := ne_new_right hw he
  obtain ⟨a₀, b₀, hab₀, hco, hsign⟩ := hA.exists_two _ hend _ hσ (card_pair hpq)
  have hneg : natSign A.orient [p, q, b₀] = -natSign A.orient [p, q, a₀] := by
    rw [natSign_pair_cons _ hpq, natSign_pair_cons _ hpq,
      show natSign A.orient (({p, q} : Finset ℕ).sort (· ≤ ·) ++ [b₀]) =
        -natSign A.orient (({p, q} : Finset ℕ).sort (· ≤ ·) ++ [a₀]) from hsign, mul_neg]
  obtain ⟨a, b, hab, hco', hT₁, hT₂⟩ : ∃ a b, a ≠ b ∧ (∀ d, A.IsCoface {p, q} d ↔ d = a ∨ d = b) ∧
      CutTriangle A p q (insert a {p, q}) σ p q a ∧
      CutTriangle A p q (insert b {p, q}) σ q p b := by
    have key : ∀ a b, (∀ d, A.IsCoface {p, q} d ↔ d = a ∨ d = b) →
        natSign A.orient [p, q, a] = -1 → natSign A.orient [p, q, b] = 1 →
          CutTriangle A p q (insert a {p, q}) σ p q a ∧
            CutTriangle A p q (insert b {p, q}) σ q p b := fun a b hab h₁ h₂ => by
      have hb := (hab b).2 (.inr rfl)
      refine ⟨cutTriangle_of_coface hσ rfl ((hab a).2 (.inl rfl)) h₁,
        cutTriangle_of_coface hσ (pair_comm q p) hb ?_⟩
      rw [natSign_swap_fst A.orient hpq (fun hh => hb.1 (by simp [← hh]))
        (fun hh => hb.1 (by simp [← hh])), h₂]
    obtain hs | hs := Int.units_eq_one_or (natSign A.orient [p, q, a₀])
    · exact ⟨b₀, a₀, hab₀.symm, fun d => (hco d).trans or_comm,
        key b₀ a₀ (fun d => (hco d).trans or_comm) (by rw [hneg, hs]) hs⟩
    · exact ⟨a₀, b₀, hab₀, hco, key a₀ b₀ hco hs (by rw [hneg, hs, neg_neg])⟩
  set T₁ : Finset ℕ := insert a {p, q} with hT₁d
  set T₂ : Finset ℕ := insert b {p, q} with hT₂d
  have hne12 : T₁ ≠ T₂ := fun hh => by
    have : a ∈ T₂ := hh ▸ mem_insert_self a _
    rcases mem_insert.1 this with h' | h'
    · exact hab h'
    · exact ((hco' a).2 (.inl rfl)).1 h'
  have hTri : edgeTriangles A {p, q} = {T₁, T₂} := by
    ext T
    rw [mem_edgeTriangles_of_surface hpq hσ hA, mem_insert, mem_singleton]
    exact ⟨fun ⟨r, hr, hT⟩ => ((hco' r).1 hr).imp (fun (hh : r = a) => by rw [hT, hh])
        fun (hh : r = b) => by rw [hT, hh],
      fun hh => hh.elim (fun hT => ⟨a, (hco' a).2 (.inl rfl), hT⟩)
        fun hT => ⟨b, (hco' b).2 (.inr rfl), hT⟩⟩
  -- the complex
  have hcutF : cutFlags A p q = {.inl (T₁, {p, q}), .inl (T₂, {p, q})} := by
    simp [cutFlags, hTri]
  have hline : ∀ x, A.label {p, q} ≠ some ⟨1, x⟩ := fun x => hσ ▸ surface_ne_line
  set n₁ := c.netExponent E T₁
  set n₂ := c.netExponent E T₂
  set M₁ := σ.vec (α (.inl ({p, w, a}, {a, p}))) * σ.vec (α (.inl ({w, q, a}, {q, a})))
  set M₂ := σ.vec (α (.inl ({q, w, b}, {b, q}))) * σ.vec (α (.inl ({w, p, b}, {p, b})))
  have hold : indexSum (cutFlags A p q) (netRank A)
      (fun γ => c.cutFactor p q E (γ ∘ starSlot p q w)) α =
        σ.frobenius.counit (eulerPow σ n₂ * M₂ * eulerPow σ (-2) * (1 * (eulerPow σ n₁ * M₁)) *
          1) := by
    have hr : ∀ {T : Finset ℕ}, A.label T = some ⟨2, σ⟩ →
        netRank A (.inl (T, {p, q})) = σ.rank := fun {T} hl => by
      simp only [netRank, slotRank, Sum.elim_inl, hl]
      rfl
    rw [hcutF, indexSum_insert (by simp [hne12]), hr hT₁.label_eq]
    simp only [indexSum_singleton, hr hT₂.label_eq, cutFactor, hTri, prod_pair hne12,
      (finprod_cut_eq_one (w := w) hpq hline _ (fun _ => 1)).1,
      edgeAt_pair E _ (card_pair hpq) hσ hend hTri hne12, hT₁.triangleAt_eq hpq hw,
      hT₂.triangleAt_eq hpq hw, Function.comp_apply, starSlot_inl,
      show ∀ s, flagMove p q w {p, q} s = s by simp [flagMove, card_pair hpq]]
    have hno : ∀ (u : Finset ℕ) {f : Finset ℕ} {T : Finset ℕ} (a' : ℕ), a' ∈ f →
        a' ∉ ({p, q} : Finset ℕ) → ((u, f) : Finset ℕ × Finset ℕ) ≠ (T, {p, q}) :=
      fun u f T a' h₁ h₂ hh => by
        obtain rfl : f = {p, q} := congrArg Prod.snd hh
        exact h₂ h₁
    simp only [Function.update_apply, Sum.inl.injEq,
      hno _ a (mem_insert_self a {p}) ((hco' a).2 (.inl rfl)).1,
      hno _ a (show a ∈ ({q, a} : Finset ℕ) by simp) ((hco' a).2 (.inl rfl)).1,
      hno _ b (mem_insert_self b {q}) ((hco' b).2 (.inr rfl)).1,
      hno _ b (show b ∈ ({p, b} : Finset ℕ) by simp) ((hco' b).2 (.inr rfl)).1,
      Prod.mk.injEq, hne12, hne12.symm, and_true, if_true, if_false, _root_.mul_one]
    refine Eq.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
      ((σ.sum_coord_counit_edge _ (eulerPow σ n₁ * M₁) 1 (eulerPow σ n₂ * M₂) 1).trans
        (by rw [_root_.mul_one]))
    simp only [_root_.mul_one, M₁, M₂]
    ring
  -- the starred complex
  set N₁ := c'.netExponent E' {p, w, a} + c'.netExponent E' {w, q, a} - 2
  set N₂ := c'.netExponent E' {q, w, b} + c'.netExponent E' {w, p, b} - 2
  have hpieces : insert w (T₁.erase q) = {p, w, a} ∧ insert w (T₁.erase p) = {w, q, a} ∧
      insert w (T₂.erase p) = {q, w, b} ∧ insert w (T₂.erase q) = {w, p, b} :=
    ⟨hT₁.erase_right hpq, hT₁.erase_left hpq, hT₂.erase_right hpq, hT₂.erase_left hpq⟩
  obtain ⟨p1, p2, p3, p4⟩ := hpieces
  have hc1 : ({p, w, a} : Finset ℕ) ≠ {w, p, b} := fun hh => hne12 (eq_of_piece_eq hw
    (hT₁.mem hpq) (hT₂.mem hpq) (.inr rfl) (.inr rfl) (p1.trans (hh.trans p4.symm)))
  have hc2 : ({w, q, a} : Finset ℕ) ≠ {q, w, b} := fun hh => hne12 (eq_of_piece_eq hw
    (hT₁.mem hpq) (hT₂.mem hpq) (.inl rfl) (.inl rfl) (p2.trans (hh.trans p3.symm)))
  have hfe : ({p, w} : Finset ℕ) ≠ {q, w} := fun hh => by
    simpa [hpq, hpw] using (hh.le (mem_insert_self p {w}) :)
  have hhalf : halfFlags A p q w = {.inl ({p, w, a}, {p, w}), .inl ({w, p, b}, {p, w}),
      .inl ({w, q, a}, {q, w}), .inl ({q, w, b}, {q, w})} := by
    simp only [halfFlags, hTri, biUnion_insert, singleton_biUnion, p1, p2, p3, p4]
    ext
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  have hedges : ∀ (x : ℕ) (s t : Finset ℕ), x = p ∨ x = q →
      ({insert w (T₁.erase (if x = p then q else p)),
        insert w (T₂.erase (if x = p then q else p))} : Finset (Finset ℕ)) = {s, t} →
      edgeTriangles (A.starEdge p q w) {x, w} = {s, t} := by
    intro x s t hx hst
    rw [← hst]
    ext u
    rw [mem_edgeTriangles_new hw hpq (show w ∈ ({x, w} : Finset ℕ) by simp), hTri]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨T, hT, hsub, hu⟩
      have hxu := hsub (mem_insert_self x {w})
      rcases hx with rfl | rfl
      · rcases hu with rfl | rfl
        · rcases hT with rfl | rfl <;> simp
        · simp [hpw] at hxu
      · rcases hu with rfl | rfl
        · simp [hqw] at hxu
        · rcases hT with rfl | rfl <;> simp [hpq.symm]
    · rintro (rfl | rfl) <;> rcases hx with rfl | rfl
      · exact ⟨T₁, .inl rfl, by simp [insert_subset_iff, T₁, hpq], .inl (by simp)⟩
      · exact ⟨T₁, .inl rfl, by simp [insert_subset_iff, T₁, hpq.symm], .inr (by simp [hpq.symm])⟩
      · exact ⟨T₂, .inr rfl, by simp [insert_subset_iff, T₂, hpq], .inl (by simp)⟩
      · exact ⟨T₂, .inr rfl, by simp [insert_subset_iff, T₂, hpq.symm], .inr (by simp [hpq.symm])⟩
  have hET₁ := hedges p {p, w, a} {w, p, b} (.inl rfl) (by simp [p1, p4])
  have hET₂ := hedges q {w, q, a} {q, w, b} (.inr rfl) (by simp [hpq.symm, p2, p3])
  have hEnds : ∀ x, x = p ∨ x = q → ({x, w} : Finset ℕ) ∉ E'.faces := fun x hx hh => hend (by
    simpa [(label_half (A := A) hpq hx hpw hqw).2.1] using ((hE.mem_faces _).1 hh).2)
  have hnew : indexSum (starredSlots A p q w E') (netRank (A.starEdge p q w))
      (c'.starredFactor E') α = σ.frobenius.counit (eulerPow σ N₂ * M₂ *
        (eulerPow σ (-2) * eulerPow σ (-2) * (eulerPow σ N₁ * M₁))) := by
    rw [starredSlots_eq hpq hw he hline, indexSum_union ?_,
      indexSum_congr (F' := fun γ => (∏ T ∈ edgeTriangles A {p, q}, c'.piecesAt p q w E' γ T) *
        edgeAt (A.starEdge p q w) E' γ {p, w} * edgeAt (A.starEdge p q w) E' γ {q, w} *
        ∏ᶠ e : LineCell (A.starEdge p q w), if w ∈ e.cell then c'.lineAt E' γ e else 1)
        fun γ _ _ => indexSum_spokeFlags hpq hw he hE hA γ]
    swap
    · simp only [hhalf, spokeFlags, disjoint_left, mem_biUnion, mem_insert, mem_singleton]
      rintro i hi ⟨T, hT, hiT⟩
      have : ∀ x : ℕ, x = p ∨ x = q →
          ({x, w} : Finset ℕ) ≠ insert w (T \ {p, q}) := fun x hx hh => by
        have hxm := hh.le (mem_insert_self x {w})
        rcases mem_insert.1 hxm with hxw | hxT
        · rcases hx with rfl | rfl <;> contradiction
        · exact (mem_sdiff.1 hxT).2 (by simpa using hx)
      rcases hi with rfl | rfl | rfl | rfl <;>
        simp [Sum.inl.injEq, this p (.inl rfl), this q (.inr rfl)] at hiT
    have hr : ∀ {s f : Finset ℕ}, (A.starEdge p q w).label s = some ⟨2, σ⟩ →
        netRank (A.starEdge p q w) (.inl (s, f)) = σ.rank := fun {s f} hl => by
      simp only [netRank, slotRank, Sum.elim_inl, hl]
      rfl
    obtain ⟨l1, l2, -⟩ := hT₁.label_pieces hpq hw
    obtain ⟨l3, l4, -⟩ := hT₂.label_pieces hpq hw
    rw [hhalf, indexSum_insert (by simp [hc1, hfe]), hr l1]
    simp only [indexSum_insert (show (.inl ({w, p, b}, {p, w}) : Slot) ∉
        ({.inl ({w, q, a}, {q, w}), .inl ({q, w, b}, {q, w})} : Finset Slot) by simp [hfe]),
      indexSum_insert (show (.inl ({w, q, a}, {q, w}) : Slot) ∉
        ({.inl ({q, w, b}, {q, w})} : Finset Slot) by simp [hc2]),
      indexSum_singleton, hr l2, hr l3, hr l4, hTri, prod_pair hne12,
      (finprod_cut_eq_one hpq hline (fun _ => 1) _).2,
      piecesAt, hT₁.indexSum_spoke hpq hw he hE hA, hT₂.indexSum_spoke hpq hw he hE hA,
      edgeAt_pair E' _ (card_pair hpw) ((label_half (A := A) hpq (.inl rfl) hpw hqw).1.trans hσ)
        (hEnds p (.inl rfl)) hET₁ hc1,
      edgeAt_pair E' _ (card_pair hqw) ((label_half (A := A) hpq (.inr rfl) hpw hqw).1.trans hσ)
        (hEnds q (.inr rfl)) hET₂ hc2]
    have hno : ∀ (u : Finset ℕ) {f g T : Finset ℕ} (a' : ℕ), a' ∈ f → a' ∉ g →
        ((u, f) : Finset ℕ × Finset ℕ) ≠ (T, g) := fun u f g T a' h₁ h₂ hh =>
      h₂ ((show f = g from congrArg Prod.snd hh) ▸ h₁)
    have ha : a ∉ ({p, w} : Finset ℕ) ∧ a ∉ ({q, w} : Finset ℕ) := by
      have := ((hco' a).2 (.inl rfl)).1
      have haw : a ≠ w := (hT₁.ne_new hpq hw).2.2
      simp only [mem_insert, mem_singleton, not_or] at this ⊢
      exact ⟨⟨this.1, haw⟩, this.2, haw⟩
    have hb : b ∉ ({p, w} : Finset ℕ) ∧ b ∉ ({q, w} : Finset ℕ) := by
      have := ((hco' b).2 (.inr rfl)).1
      have hbw : b ≠ w := (hT₂.ne_new hpq hw).2.2
      simp only [mem_insert, mem_singleton, not_or] at this ⊢
      exact ⟨⟨this.1, hbw⟩, this.2, hbw⟩
    simp only [Function.update_apply, Sum.inl.injEq,
      hno _ a (mem_insert_self a {p}) ha.1, hno _ a (mem_insert_self a {p}) ha.2,
      hno _ a (show a ∈ ({q, a} : Finset ℕ) by simp) ha.1,
      hno _ a (show a ∈ ({q, a} : Finset ℕ) by simp) ha.2,
      hno _ b (mem_insert_self b {q}) hb.1, hno _ b (mem_insert_self b {q}) hb.2,
      hno _ b (show b ∈ ({p, b} : Finset ℕ) by simp) hb.1,
      hno _ b (show b ∈ ({p, b} : Finset ℕ) by simp) hb.2,
      Prod.mk.injEq, hfe, hfe.symm, hc1, hc1.symm, hc2, hc2.symm,
      and_true, and_false, if_true, if_false, _root_.mul_one]
    refine Eq.trans (sum_congr rfl fun i _ => sum_congr rfl fun i' _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun j' _ => ?_) (σ.sum_cut_interior_edge
        (z := eulerPow σ (-2)) (SameStrata.eulerPow_comm σ (-2))
        (eulerPow σ N₁ * M₁) (eulerPow σ N₂ * M₂))
    simp only [M₁, M₂, N₁, N₂]
    ring
  rw [hold, hnew]
  -- the exponents
  obtain ⟨T₀, hT₀, hexp⟩ := h.netExponent_pieces_of_surface hpq hw he hσ hE hc'
  have hN : N₁ + N₂ = n₁ + n₂ + 2 := by
    have e₁ : N₁ = _ := hexp hT₁
    have e₂ : N₂ = _ := hexp hT₂
    rw [e₁, e₂, show E.weight {p, q} = 2 from if_neg hend]
    rw [hTri, mem_insert, mem_singleton] at hT₀
    rcases hT₀ with rfl | rfl
    · rw [if_pos rfl, if_neg hne12.symm]; ring
    · rw [if_neg hne12, if_pos rfl]; ring
  have hmove : ∀ (n : ℤ) (x : σ.carrier), M₂ * (eulerPow σ n * x) = eulerPow σ n * (M₂ * x) :=
    fun n x => by rw [← mul_assoc, ← SameStrata.eulerPow_comm σ n M₂, mul_assoc]
  have hadd : ∀ (m n : ℤ) (x : σ.carrier),
      eulerPow σ m * (eulerPow σ n * x) = eulerPow σ (m + n) * x := fun m n x => by
    rw [eulerPow_add, mul_assoc]
  simp only [_root_.one_mul, _root_.mul_one, mul_assoc, hmove, hadd]
  congr 3
  linarith

end DefectTQFT
