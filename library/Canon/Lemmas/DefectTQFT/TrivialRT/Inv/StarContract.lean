/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarTriangle

/-!
# All cut triangles contracted along the edges into them

## Main definitions

* `DefectTQFT.GraphChoices.piecesAt`: the two pieces of a cut triangle, contracted.

## Main results

* `DefectTQFT.GraphChoices.IsStarred.netExponent_pieces`: their exponents;
* `DefectTQFT.CutTriangle.exists_or`: every cut triangle has a negative listing;
* `DefectTQFT.GraphChoices.indexSum_spokeFlags`: the factors at the new vertex, contracted.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

variable {k : Type u} [Field k] {A : StratifiedComplex (trivialRTLabel k) 0} {p q w : ℕ}
  {E E' : NetEnds k}

namespace GraphChoices

variable (E' p q w) in
/-- The two pieces of a cut triangle and the edge between them, contracted along that edge. -/
def piecesAt (c' : GraphChoices (A.starEdge p q w)) (α : Slot → ℕ) (T : Finset ℕ) : k :=
  indexSum {.inl (insert w (T.erase q), insert w (T \ {p, q})),
      .inl (insert w (T.erase p), insert w (T \ {p, q}))} (netRank (A.starEdge p q w))
    (fun γ => c'.triangleAt E' γ (insert w (T.erase q)) *
      c'.triangleAt E' γ (insert w (T.erase p)) *
      edgeAt (A.starEdge p q w) E' γ (insert w (T \ {p, q}))) α

end GraphChoices

/-- Listings of a triangle that differ by an exchange of the first two have opposite signs. -/
theorem natSign_swap_fst {x y r : ℕ} (σ : Finset ℕ → ℤˣ) (hxy : x ≠ y) (hxr : x ≠ r)
    (hyr : y ≠ r) : natSign σ [y, x, r] = -natSign σ [x, y, r] := by
  have h := natSign_map_swap σ (l := [x, y, r]) (by simp [hxy, hxr, hyr]) (a := x) (b := y)
    (by simp) (by simp) hxy
  simpa [Equiv.swap_apply_of_ne_of_ne hxr.symm hyr.symm] using h

variable (hpq : p ≠ q)
include hpq

/-- A cut triangle has a negative listing, starting at either end of the edge. -/
theorem CutTriangle.exists_or {T : Finset ℕ} (hT : T ∈ edgeTriangles A {p, q}) :
    ∃ σ r, CutTriangle A p q T σ p q r ∨ CutTriangle A p q T σ q p r := by
  obtain ⟨hsub, hc, σ, hσ⟩ := mem_edgeTriangles.1 hT
  obtain ⟨r, hr⟩ := card_eq_one.1 (show (T \ {p, q}).card = 1 by
    rw [card_sdiff_of_subset hsub, card_pair hpq, hc])
  have hrT : r ∈ T \ {p, q} := hr ▸ mem_singleton_self r
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hrT
  have hpr : p ≠ r := fun h => hrT.2.1 h.symm
  have hqr : q ≠ r := fun h => hrT.2.2 h.symm
  have heq : T = {p, q, r} := by
    rw [← sdiff_union_of_subset hsub, hr]
    ext
    simp
    tauto
  refine ⟨σ, r, ?_⟩
  obtain h | h := Int.units_eq_one_or (natSign A.orient [p, q, r])
  · refine .inr ⟨hσ, ?_, pair_comm q p, hqr, hpr, ?_⟩
    · rw [heq]
      ext
      simp
      tauto
    · rw [natSign_swap_fst A.orient hpq hpr hqr, h]
  · exact .inl ⟨hσ, heq, rfl, hpr, hqr, h⟩

variable (hw : w ∉ A.vertices)
include hw

/-- The simplices with as many vertices cut from a triangle are its two pieces. -/
theorem starParent_eq_iff_piece {T : Finset ℕ} (hT : T ∈ edgeTriangles A {p, q})
    (t : SurfaceCell (A.starEdge p q w)) :
    starParent p q w t.cell = T ↔
      t.cell ∈ ({insert w (T.erase q), insert w (T.erase p)} : Finset (Finset ℕ)) := by
  have hwT := notMem_of_mem_edgeTriangles hw hT
  obtain ⟨hsub, hc, -⟩ := mem_edgeTriangles.1 hT
  simp only [mem_insert, mem_singleton]
  constructor
  · intro h
    have hns : ¬ {p, q} ⊆ t.cell :=
      (mem_faces_starEdge.1 (mem_faces.2 (by rw [t.label_eq]; rfl))).1
    have hwt : w ∈ t.cell := by
      by_contra hwt
      exact hns (by rwa [← starParent_of_notMem (p := p) (q := q) hwt, h])
    refine (eq_of_starParent_eq hwt hns hwT h).resolve_left fun ht => ?_
    have h3 : t.cell.card = 3 := t.card_eq
    rw [ht, card_insert_of_notMem fun h => hwT (mem_sdiff.1 h).1, card_sdiff_of_subset hsub,
      card_pair hpq, hc] at h3
    omega
  · rintro (h | h) <;> rw [h]
    exacts [starParent_insert_erase rfl hwT hsub,
      starParent_insert_erase (pair_comm q p) hwT hsub]

variable (he : {p, q} ∈ A.faces) (hE : NetEnds.IsStarred A p q w E E')
  {c : GraphChoices A} {c' : GraphChoices (A.starEdge p q w)} (h : c.IsStarred c')

omit hpq hw

include hpq hw hE h

open Classical in
/-- **The exponents of the two pieces**: that of the triangle, and the new vertex. -/
theorem GraphChoices.IsStarred.netExponent_pieces {T : Finset ℕ} {σ : SurfaceLabel k}
    {x y r : ℕ} (hT : CutTriangle A p q T σ x y r) :
    c'.netExponent E' {x, w, r} + c'.netExponent E' {w, y, r} - 2 = c.netExponent E T +
      ∑ᶠ z : SurfaceVertex (A.starEdge p q w), if z.1.1 = w ∧ (c'.anchor z).cell ∈
        ({insert w (T.erase q), insert w (T.erase p)} : Finset (Finset ℕ))
        then E'.weight {w} else 0 := by
  have hxy : (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
    have hx : x ∈ ({p, q} : Finset ℕ) := hT.pair_eq ▸ by simp
    have hy : y ∈ ({p, q} : Finset ℕ) := hT.pair_eq ▸ by simp
    have := hT.ne hpq
    simp only [mem_insert, mem_singleton] at hx hy
    grind
  have hne : insert w (T.erase q) ≠ insert w (T.erase p) := fun hh => by
    obtain ⟨hsub, -⟩ := mem_edgeTriangles.1 (hT.mem hpq)
    have hp : p ∈ insert w (T.erase q) := mem_insert_of_mem (mem_erase.2 ⟨hpq, hsub (by simp)⟩)
    rw [hh] at hp
    simp only [mem_insert, mem_erase, ne_eq, not_true_eq_false, false_and, or_false] at hp
    exact notMem_of_mem_edgeTriangles hw (hT.mem hpq) (hp ▸ hsub (mem_insert_self p _))
  have key := h.sum_netExponent hpq hw hE
    ({insert w (T.erase q), insert w (T.erase p)} : Finset (Finset ℕ)) T
    (starParent_eq_iff_piece hpq hw (hT.mem hpq))
  rw [sum_pair hne] at key
  rw [← hT.erase_right hpq, ← hT.erase_left hpq]
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> linarith

include he

omit h

/-- The contracted pieces see the halves of the cut edge and the other edges only. -/
theorem piecesAt_congr (hA : A.HasFacets ↑E.faces) {T : Finset ℕ}
    (hT : T ∈ edgeTriangles A {p, q}) {α α' : Slot → ℕ}
    (hα : ∀ s f : Finset ℕ, (s = insert w (T.erase q) ∨ s = insert w (T.erase p)) →
      (∀ T' ∈ edgeTriangles A {p, q}, f ≠ insert w (T' \ {p, q})) →
      α (.inl (s, f)) = α' (.inl (s, f))) :
    c'.piecesAt p q w E' α T = c'.piecesAt p q w E' α' T := by
  obtain ⟨σ, r, hr⟩ := CutTriangle.exists_or hpq hT
  obtain ⟨x, y, hT'⟩ : ∃ x y, CutTriangle A p q T σ x y r :=
    hr.elim (fun h => ⟨_, _, h⟩) fun h => ⟨_, _, h⟩
  obtain ⟨hxw, hyw, hrw⟩ := hT'.ne_new hpq hw
  have hnot : ∀ a b : ℕ, (a = x ∨ a = y) → ∀ T' ∈ edgeTriangles A {p, q},
      ({a, b} : Finset ℕ) ≠ insert w (T' \ {p, q}) := fun a b ha T'' _ hh => by
    have := hh.le (mem_insert_self a {b})
    have hap : a ∈ ({p, q} : Finset ℕ) := hT'.pair_eq ▸ by
      rcases ha with rfl | rfl <;> simp
    rcases mem_insert.1 this with rfl | h'
    · rcases ha with rfl | rfl
      exacts [hxw rfl, hyw rfl]
    · exact (mem_sdiff.1 h').2 hap
  have hside : ∀ z, z = x ∨ z = y → z = p ∨ z = q := fun z hz => by
    have hm : z ∈ ({x, y} : Finset ℕ) := by simpa using hz
    simpa [hT'.pair_eq] using hm
  have hsx : ({x, w, r} : Finset ℕ) = insert w (T.erase q) ∨
      ({x, w, r} : Finset ℕ) = insert w (T.erase p) := by
    rw [← hT'.erase_right hpq]
    exact (hside y (.inr rfl)).symm.imp (by rintro rfl; rfl) (by rintro rfl; rfl)
  have hsy : ({w, y, r} : Finset ℕ) = insert w (T.erase q) ∨
      ({w, y, r} : Finset ℕ) = insert w (T.erase p) := by
    rw [← hT'.erase_left hpq]
    exact (hside x (.inl rfl)).symm.imp (by rintro rfl; rfl) (by rintro rfl; rfl)
  simp only [piecesAt]
  rw [hT'.indexSum_spoke hpq hw he hE hA, hT'.indexSum_spoke hpq hw he hE hA, pair_comm r x,
    hα _ _ hsx (hnot x r (.inl rfl)), hα _ _ hsy (hnot y r (.inr rfl)),
    hα _ _ hsy (hnot y w (.inr rfl)), hα _ _ hsx (hnot x w (.inl rfl))]

omit hE

omit hw he in
/-- An edge of a line with the new vertex is a half of the cut edge, which lies in that line. -/
theorem lineCell_new (e : LineCell (A.starEdge p q w)) (hwe : w ∈ e.cell) :
    (e.cell = {p, w} ∨ e.cell = {q, w}) ∧ A.label {p, q} = some ⟨1, e.label⟩ := by
  have hl := e.label_eq
  have hns : ¬ {p, q} ⊆ e.cell :=
    (mem_faces_starEdge.1 (mem_faces.2 (by rw [hl]; rfl))).1
  rw [label_starEdge_eq hns] at hl
  have hle := A.card_le hl
  obtain ⟨a, ha⟩ := card_eq_one.1 (show (e.cell.erase w).card = 1 by
    rw [card_erase_of_mem hwe, show e.cell.card = 2 from e.card_eq])
  have hea : e.cell = {a, w} := by rw [← insert_erase hwe, ha, pair_comm]
  have hpar : starParent p q w e.cell = insert a {p, q} := by
    rw [starParent, if_pos hwe, ha, ← insert_eq]
  rw [hpar] at hle hl
  have hap : a = p ∨ a = q := by
    by_contra hne
    rw [not_or] at hne
    simp [card_insert_of_notMem, hne.1, hne.2, hpq] at hle
  rcases hap with rfl | rfl
  · exact ⟨.inl hea, by simpa using hl⟩
  · exact ⟨.inr hea, by simpa using hl⟩

include hE

/-- **The factors at the new vertex after contracting the edges into the triangles.** -/
theorem GraphChoices.indexSum_spokeFlags (hA : A.HasFacets ↑E.faces) (α : Slot → ℕ) :
    indexSum (spokeFlags A p q w) (netRank (A.starEdge p q w)) (c'.starredFactor E') α =
      (∏ T ∈ edgeTriangles A {p, q}, c'.piecesAt p q w E' α T) *
        edgeAt (A.starEdge p q w) E' α {p, w} * edgeAt (A.starEdge p q w) E' α {q, w} *
          ∏ᶠ e : LineCell (A.starEdge p q w), if w ∈ e.cell then c'.lineAt E' α e else 1 := by
  classical
  have hspoke : ∀ T ∈ edgeTriangles A {p, q}, ∀ a : ℕ, a = p ∨ a = q →
      insert w (T \ {p, q}) ≠ ({a, w} : Finset ℕ) := fun T _ a ha hh => by
    have h1 := hh.ge (mem_insert_self a {w})
    rcases mem_insert.1 h1 with rfl | h'
    · exact hw (mem_vertices_of_mem he (by simpa using ha))
    · exact (mem_sdiff.1 h').2 (by simpa using ha)
  let R : (Slot → ℕ) → k := fun γ =>
    edgeAt (A.starEdge p q w) E' γ {p, w} * edgeAt (A.starEdge p q w) E' γ {q, w} *
      ∏ᶠ e : LineCell (A.starEdge p q w), if w ∈ e.cell then c'.lineAt E' γ e else 1
  have hF : ∀ γ, c'.starredFactor E' γ = R γ *
      ∏ T ∈ edgeTriangles A {p, q}, c'.triangleAt E' γ (insert w (T.erase q)) *
        c'.triangleAt E' γ (insert w (T.erase p)) *
        edgeAt (A.starEdge p q w) E' γ (insert w (T \ {p, q})) := fun γ => by
    simp only [starredFactor, R]
    ring
  rw [indexSum_congr (F' := fun γ => R γ * ∏ T ∈ edgeTriangles A {p, q},
      c'.triangleAt E' γ (insert w (T.erase q)) * c'.triangleAt E' γ (insert w (T.erase p)) *
        edgeAt (A.starEdge p q w) E' γ (insert w (T \ {p, q}))) fun γ _ _ => hF γ,
    indexSum_mul fun γ hγ => ?_]
  swap
  · have hev : ∀ (a : ℕ), a = p ∨ a = q → ∀ s, γ (.inl (s, {a, w})) = α (.inl (s, {a, w})) :=
      fun a ha s => hγ _ fun hmem => by
        obtain ⟨T, hT, hm⟩ := mem_biUnion.1 hmem
        simp only [mem_insert, mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at hm
        exact hspoke T hT a ha (hm.elim (·.2) (·.2)).symm
    have hinr : ∀ i, γ (.inr i) = α (.inr i) := fun i => hγ _ (by simp [spokeFlags])
    simp only [R]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) (finprod_congr fun e => ?_)
    · simp only [edgeAt, hev p (.inl rfl)]
    · simp only [edgeAt, hev q (.inr rfl)]
    · split_ifs with hwe
      · have hsite : ∀ v, c'.siteIndexAt E' γ e v = c'.siteIndexAt E' α e v := fun v => by
          simp only [siteIndexAt, hinr]
        have hs : ∀ s, γ (.inl (s, e.cell)) = α (.inl (s, e.cell)) := fun s => by
          rcases (lineCell_new hpq e hwe).1 with h | h <;> rw [h]
          exacts [hev p (.inl rfl) s, hev q (.inr rfl) s]
        simp only [lineAt, hsite, edgeMap, hs]
      · rfl
  simp only [R]
  rw [spokeFlags, indexSum_biUnion_prod _ _ (fun T hT T' hT' hne =>
    disjoint_spokes hw hT hT' hne _ _ _ _) _ (fun T => c'.piecesAt p q w E' α T) ?_ ?_]
  · ring
  · intro T hT γ γ' hγ
    have key : ∀ s f : Finset ℕ, (s = insert w (T.erase q) ∨ s = insert w (T.erase p)) →
        γ (.inl (s, f)) = γ' (.inl (s, f)) := fun s f hs => hγ _ fun T' hT' hne hmem => by
      simp only [mem_insert, mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at hmem
      rcases hmem with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases hs with rfl | rfl <;>
        exact hne (eq_of_piece_eq hw hT' hT (by simp) (by simp) h1.symm)
    have hadj : ∀ s ∈ edgeTriangles (A.starEdge p q w) (insert w (T \ {p, q})),
        s = insert w (T.erase q) ∨ s = insert w (T.erase p) := by
      intro s hs
      obtain ⟨T', hT', hsub, hs'⟩ := (mem_edgeTriangles_new hw hpq (mem_insert_self w _)).1 hs
      obtain ⟨hsubT, hcT, -⟩ := mem_edgeTriangles.1 hT
      obtain ⟨hsubT', hcT', -⟩ := mem_edgeTriangles.1 hT'
      have hTT : T = T' := by
        refine eq_of_subset_of_card_le ?_ (by omega)
        rw [← sdiff_union_of_subset hsubT]
        refine union_subset (fun a ha => ?_) hsubT'
        have ha' := hsub (mem_insert_of_mem ha)
        have haw : a ≠ w := fun h =>
          notMem_of_mem_edgeTriangles hw hT (h ▸ (mem_sdiff.1 ha).1)
        rcases hs' with rfl | rfl <;>
          exact (mem_erase.1 ((mem_insert.1 ha').resolve_left haw)).2
      rwa [← hTT] at hs'
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
    · simp only [triangleAt, key _ _ (.inl rfl)]
    · simp only [triangleAt, key _ _ (.inr rfl)]
    · unfold edgeAt
      split_ifs with hc hends
      · refine congrArg (surfaceAt (A.starEdge p q w) _) (funext fun σ => congrArg₂ (· * ·)
          (prod_congr rfl fun x hx => ?_) (prod_congr rfl fun x hx => ?_))
        · obtain ⟨h1, h2⟩ := mem_product.1 (mem_filter.1 hx).1
          rw [key _ _ (hadj _ h1), key _ _ (hadj _ h2)]
        · rw [key _ _ (hadj _ hx)]
      · refine congrArg (surfaceAt (A.starEdge p q w) _) (funext fun σ => congrArg (· * 1)
          (prod_congr rfl fun x hx => ?_))
        obtain ⟨h1, h2⟩ := mem_product.1 (mem_filter.1 hx).1
        rw [key _ _ (hadj _ h1), key _ _ (hadj _ h2)]
      · rfl
  · intro T hT β hβ
    refine piecesAt_congr hpq hw he hE hA hT fun s f _ hf => hβ _ fun T' hT' hmem => ?_
    simp only [mem_insert, mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at hmem
    exact hf T' hT' (hmem.elim (·.2) (·.2))

end DefectTQFT
