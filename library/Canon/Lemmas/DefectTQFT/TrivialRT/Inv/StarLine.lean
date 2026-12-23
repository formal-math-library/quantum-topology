/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarHalves
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarSheetSums
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarSurface

/-!
# The contraction at a cut edge of a line

On the complex and on the starred one the local factors contract to the rotations at the ends of
the edge around the action of one element on each sheet, that of its triangle.

## Main definitions

* `DefectTQFT.GraphChoices.sheetTriangle`: the triangle of a sheet at the cut edge;
* `DefectTQFT.GraphChoices.endsFunctional`: the entry of a map between the rotated ends.

## Main results

* `DefectTQFT.GraphChoices.IsStarred.local_line`: an edge of a line.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

variable {k : Type u} [Field k] {A : StratifiedComplex (trivialRTLabel k) 0} {p q w : ℕ}
  {x : LineMultimodule k} (hx : A.label {p, q} = some ⟨1, x⟩)
  (hc2 : ({p, q} : Finset ℕ).card + 0 = 2)

namespace GraphChoices

variable (c : GraphChoices A) (E : NetEnds k)

/-- The triangle of a sheet at the cut edge. -/
def sheetTriangle (i : Fin x.size) : Finset ℕ :=
  ((c.marking (LineCell.mk {p, q} x hx hc2)).number.symm i).1.cell

theorem sheetTriangle_injective : Function.Injective (c.sheetTriangle hx hc2) := fun _ _ hij =>
  (c.marking (LineCell.mk {p, q} x hx hc2)).number.symm.injective
    (Subtype.ext (SurfaceCell.ext_cell hij))

theorem edgeTriangles_eq_image :
    edgeTriangles A {p, q} = univ.image (c.sheetTriangle hx hc2) := by
  ext U
  rw [mem_edgeTriangles, mem_image]
  constructor
  · rintro ⟨hsub, hcard, σ, hσ⟩
    refine ⟨(c.marking (LineCell.mk {p, q} x hx hc2)).number ⟨SurfaceCell.mk U σ hσ hcard, hsub⟩,
      mem_univ _, ?_⟩
    show ((c.marking (LineCell.mk {p, q} x hx hc2)).number.symm _).1.cell = U
    rw [Equiv.symm_apply_apply]
    rfl
  · rintro ⟨i, -, rfl⟩
    exact ⟨((c.marking (LineCell.mk {p, q} x hx hc2)).number.symm i).2,
      ((c.marking (LineCell.mk {p, q} x hx hc2)).number.symm i).1.card_eq, _,
      ((c.marking (LineCell.mk {p, q} x hx hc2)).number.symm i).1.label_eq⟩

variable (w) in
/-- The entry of a map between the rotations at the two ends of the cut edge. -/
def endsFunctional (α : Slot → ℕ) : Module.End k x.carrier →ₗ[k] k :=
  x.coord (c.siteIndexAt E (α ∘ starSlot p q w) (LineCell.mk {p, q} x hx hc2)
      (head (LineCell.mk {p, q} x hx hc2))) ∘ₗ
    LinearMap.applyₗ (x.vec (c.siteIndexAt E (α ∘ starSlot p q w) (LineCell.mk {p, q} x hx hc2)
      (tail (LineCell.mk {p, q} x hx hc2)))) ∘ₗ
    LinearMap.mulRight k (rotationMap x ((x.size - 1) *
      c.turn (LineCell.mk {p, q} x hx hc2) (tail (LineCell.mk {p, q} x hx hc2)))) ∘ₗ
    LinearMap.mulLeft k (rotationMap x
      (c.turn (LineCell.mk {p, q} x hx hc2) (head (LineCell.mk {p, q} x hx hc2))))

theorem siteIndexAt_eq_of_inr {α γ : Slot → ℕ} (h : ∀ l, γ (.inr l) = α (.inr l))
    (e : LineCell A) (v : ℕ) :
    c.siteIndexAt E (γ ∘ starSlot p q w) e v = c.siteIndexAt E (α ∘ starSlot p q w) e v := by
  simp only [siteIndexAt, Function.comp_apply, starSlot_inr, h]

theorem endsFunctional_congr {α γ : Slot → ℕ} (h : ∀ l, γ (.inr l) = α (.inr l)) :
    c.endsFunctional w hx hc2 E γ = c.endsFunctional w hx hc2 E α := by
  simp only [endsFunctional, c.siteIndexAt_eq_of_inr E h]

end GraphChoices

variable (hpq : p ≠ q)
include hpq

open Classical in
/-- The factors on the complex at a cut edge of a line. -/
theorem GraphChoices.cutFactor_eq_of_line (c : GraphChoices A) (E : NetEnds k) (γ : Slot → ℕ) :
    c.cutFactor p q E (γ ∘ starSlot p q w) =
      (∏ i, c.triangleAt E (γ ∘ starSlot p q w) (c.sheetTriangle hx hc2 i)) *
        c.endsFunctional w hx hc2 E γ
          (sheetWord x fun i => γ (.inl (c.sheetTriangle hx hc2 i, {p, q}))) := by
  have hne : ∀ σ, A.label {p, q} ≠ some ⟨2, σ⟩ := fun σ hh =>
    surface_ne_line (hh.symm.trans hx)
  have hone : (∏ᶠ e : LineCell A,
      if e.cell = {p, q} then c.lineAt E (γ ∘ starSlot p q w) e else 1) =
      c.lineAt E (γ ∘ starSlot p q w) (LineCell.mk {p, q} x hx hc2) := by
    refine (finprod_eq_single _ (LineCell.mk {p, q} x hx hc2) fun e hne' =>
      if_neg fun hh => hne' (LineCell.ext_cell hh)).trans (if_pos rfl)
  rw [cutFactor, c.edgeTriangles_eq_image hx hc2,
    prod_image (c.sheetTriangle_injective hx hc2).injOn, edgeAt, if_pos (card_pair hpq),
    surfaceAt_of_ne hne, _root_.mul_one, hone]
  refine congrArg _ ?_
  have hmap : c.edgeMap (γ ∘ starSlot p q w) (LineCell.mk {p, q} x hx hc2) =
      rotationMap x (c.turn (LineCell.mk {p, q} x hx hc2) (head (LineCell.mk {p, q} x hx hc2))) *
        sheetWord x (fun i => γ (.inl (c.sheetTriangle hx hc2 i, {p, q}))) *
        rotationMap x ((x.size - 1) *
          c.turn (LineCell.mk {p, q} x hx hc2) (tail (LineCell.mk {p, q} x hx hc2))) := by
    rw [edgeMap_mk]
    refine congrArg (· * _) (congrArg _ (congrArg (sheetWord x) (funext fun i => ?_)))
    simp [starSlot_inl, flagMove, card_pair hpq, sheetTriangle]
  rw [lineAt, hmap]
  rfl

variable {E E' : NetEnds k} (hw : w ∉ A.vertices) (he : {p, q} ∈ A.faces)
  (hE : NetEnds.IsStarred A p q w E E') {c : GraphChoices A}
  {c' : GraphChoices (A.starEdge p q w)} (hc : c.IsFitting E) (hc' : c'.IsFitting E')
  (h : c.IsStarred c') (hA : A.HasFacets ↑E.faces)

include hw he hE hc hc' h hA

open Classical in
/-- The factors on the starred complex at a cut edge of a line, summed over the edges into the
triangles and the index at the new vertex. -/
theorem GraphChoices.IsStarred.indexSum_spokes_line (hend : {p, q} ∉ E.faces) (γ : Slot → ℕ) :
    indexSum (insert (.inr (∅, w)) (spokeFlags A p q w)) (netRank (A.starEdge p q w))
        (c'.starredFactor E') γ =
      (∏ i, c'.piecesAt p q w E' γ (c.sheetTriangle hx hc2 i)) *
        c.endsFunctional w hx hc2 E γ (sheetWord x (fun i => γ (.inl (insert w
            ((c.sheetTriangle hx hc2 i).erase (tail (LineCell.mk {p, q} x hx hc2))),
          {head (LineCell.mk {p, q} x hx hc2), w}))) *
          sheetWord x (fun i => γ (.inl (insert w
            ((c.sheetTriangle hx hc2 i).erase (head (LineCell.mk {p, q} x hx hc2))),
          {tail (LineCell.mk {p, q} x hx hc2), w})))) := by
  have hpw := ne_new_left hw he
  have hqw := ne_new_right hw he
  have hne : ∀ σ, A.label {p, q} ≠ some ⟨2, σ⟩ := fun σ hh =>
    surface_ne_line (hh.symm.trans hx)
  have hW : (.inr (∅, w) : Slot) ∉ spokeFlags A p q w := by simp [spokeFlags]
  have hrW : netRank (A.starEdge p q w) (.inr (∅, w)) = x.rank := by
    simp only [netRank, (label_half (A := A) hpq (.inl rfl : p = p ∨ p = q) hpw hqw).2.2, hx]
    rfl
  have hedge : ∀ u, u = p ∨ u = q → ∀ δ, edgeAt (A.starEdge p q w) E' δ {u, w} = 1 :=
    fun u hu δ => by
      rw [edgeAt, if_pos (card_pair (by rcases hu with rfl | rfl <;> assumption)),
        surfaceAt_of_ne fun σ => by
          rw [(label_half (A := A) hpq hu hpw hqw).1]; exact hne σ]
  have hpieces : ∀ j U, U ∈ edgeTriangles A {p, q} →
      c'.piecesAt p q w E' (Function.update γ (.inr (∅, w)) j) U = c'.piecesAt p q w E' γ U :=
    fun j U hU => piecesAt_congr hpq hw he hE hA hU fun s f _ _ =>
      Function.update_of_ne (by simp) _ _
  rw [indexSum_insert hW, hrW,
    sum_congr rfl fun j _ => indexSum_spokeFlags hpq hw he hE hA (c' := c') _]
  simp only [hedge p (.inl rfl), hedge q (.inr rfl), _root_.mul_one]
  rw [sum_congr rfl fun j _ => congrArg (· * _) (prod_congr rfl fun U hU => hpieces j U hU),
    ← mul_sum, h.sum_lineAt_halves hpq hw he hE hc hc' hx hc2 hend,
    c.edgeTriangles_eq_image hx hc2, prod_image (c.sheetTriangle_injective hx hc2).injOn]
  rfl

omit hc in
open Classical in
/-- One sheet on both complexes acts by one element. -/
theorem GraphChoices.IsStarred.exists_sheet (α : Slot → ℕ) (i : Fin x.size) :
    ∃ G : (x.sheet i).surface.carrier,
      (∀ (ψ : (x.sheet i).surface.carrier →ₗ[k] k) (β : Slot → ℕ),
        (∀ s f : Finset ℕ, f ≠ {p, q} → β (.inl (s, f)) = α (.inl (s, f))) →
        indexSum {.inl (c.sheetTriangle hx hc2 i, {p, q})} (netRank A) (fun γ =>
          c.triangleAt E (γ ∘ starSlot p q w) (c.sheetTriangle hx hc2 i) *
            ψ ((x.sheet i).surface.copairingVec
              (γ (.inl (c.sheetTriangle hx hc2 i, {p, q}))))) β = ψ G) ∧
      ∀ (a b : ℕ), a = tail (LineCell.mk {p, q} x hx hc2) →
        b = head (LineCell.mk {p, q} x hx hc2) →
        ∀ (ψ : (x.sheet i).surface.carrier →ₗ[k] k) (β : Slot → ℕ),
        (∀ s f : Finset ℕ, w ∉ f → β (.inl (s, f)) = α (.inl (s, f))) →
        indexSum {.inl (insert w ((c.sheetTriangle hx hc2 i).erase b), {a, w}),
            .inl (insert w ((c.sheetTriangle hx hc2 i).erase a), {b, w})}
          (netRank (A.starEdge p q w)) (fun γ =>
          c'.piecesAt p q w E' γ (c.sheetTriangle hx hc2 i) * ψ (if (x.sheet i).sign = 1
            then (x.sheet i).surface.copairingVec
                (γ (.inl (insert w ((c.sheetTriangle hx hc2 i).erase a), {b, w}))) *
              (x.sheet i).surface.copairingVec
                (γ (.inl (insert w ((c.sheetTriangle hx hc2 i).erase b), {a, w})))
            else (x.sheet i).surface.copairingVec
                (γ (.inl (insert w ((c.sheetTriangle hx hc2 i).erase b), {a, w}))) *
              (x.sheet i).surface.copairingVec
                (γ (.inl (insert w ((c.sheetTriangle hx hc2 i).erase a), {b, w}))))) β = ψ G := by
  have hpw := ne_new_left hw he
  have hqw := ne_new_right hw he
  set e₀ : LineCell A := LineCell.mk {p, q} x hx hc2
  obtain ⟨hab, ha, -⟩ := e₀.pair_tail_head (p := p) (q := q) rfl
  have hne : tail e₀ ≠ head e₀ := (head_ne_tail e₀).symm
  set t := (c.marking e₀).number.symm i with ht
  have hTt : c.sheetTriangle hx hc2 i = t.1.cell := rfl
  have hsh : x.sheet i = ⟨t.1.label, sheetSign e₀ t.1⟩ := by
    have := (c.marking e₀).sheet_eq t
    rwa [show (c.marking e₀).number t = i from Equiv.apply_symm_apply _ i] at this
  have hlabel : A.label t.1.cell = some ⟨2, (x.sheet i).surface⟩ := by
    rw [hsh]
    exact t.1.label_eq
  obtain ⟨r, hr⟩ := card_eq_one.1 (show (t.1.cell \ {p, q}).card = 1 by
    rw [card_sdiff_of_subset (show {p, q} ⊆ t.1.cell from t.2), card_pair hpq,
      show t.1.cell.card = 3 from t.1.card_eq])
  have hrn : r ∉ ({p, q} : Finset ℕ) := (mem_sdiff.1 (hr ▸ mem_singleton_self r :)).2
  have hTeq : t.1.cell = insert r {p, q} := by
    rw [← sdiff_union_of_subset (show {p, q} ⊆ t.1.cell from t.2), hr, ← insert_eq]
  have hr' : r ≠ tail e₀ ∧ r ≠ head e₀ := by
    rw [← hab] at hrn
    simpa using hrn
  have hsign : (x.sheet i).sign = natSign A.orient [tail e₀, head e₀, r] := by
    rw [hsh]
    exact sheetSign_eq_natSign e₀ t.1 hrn hTeq
  have hexp : ∀ {u v : ℕ}, CutTriangle A p q t.1.cell (x.sheet i).surface u v r →
      c'.netExponent E' {u, w, r} + c'.netExponent E' {w, v, r} - 2 =
        c.netExponent E t.1.cell := fun {u v} hC => by
    rw [h.netExponent_pieces hpq hw hE hC, finsum_eq_zero_of_forall_eq_zero fun z =>
      if_neg fun hz => ?_, add_zero]
    obtain ⟨⟨v', τ⟩, hτ⟩ := z
    obtain rfl : v' = w := hz.1
    rw [(label_half (A := A) (w := v') hpq ha hpw hqw).2.2, hx] at hτ
    exact surface_ne_line hτ.symm
  simp only [hTt]
  by_cases hs : (x.sheet i).sign = 1
  · have hpos : natSign A.orient [tail e₀, head e₀, r] = 1 := hsign.symm.trans hs
    have hC : CutTriangle A p q t.1.cell (x.sheet i).surface (head e₀) (tail e₀) r :=
      { label_eq := hlabel
        eq := by
          rw [hTeq, ← hab]
          ext
          simp
          tauto
        pair_eq := (pair_comm _ _).trans hab
        left := hr'.2.symm
        right := hr'.1.symm
        negative := by
          rw [natSign_swap_fst A.orient hne hr'.1.symm hr'.2.symm, hpos] }
    refine ⟨_, fun ψ β hβ => hC.indexSum_cut_sheet hpq hw c hβ ψ, ?_⟩
    rintro _ _ rfl rfl ψ β hβ
    have key := hC.indexSum_halves_sheet hpq hw he hE hA (c := c) (hexp hC) hβ ψ
    rw [← hC.erase_right hpq, ← hC.erase_left hpq] at key ⊢
    rw [pair_comm] at key
    simpa only [if_pos hs] using key
  · have hneg : natSign A.orient [tail e₀, head e₀, r] = -1 :=
      (Int.units_eq_one_or _).resolve_left fun h1 => hs (hsign.trans h1)
    have hC : CutTriangle A p q t.1.cell (x.sheet i).surface (tail e₀) (head e₀) r :=
      { label_eq := hlabel
        eq := by
          rw [hTeq, ← hab]
          ext
          simp
          tauto
        pair_eq := hab
        left := hr'.1.symm
        right := hr'.2.symm
        negative := hneg }
    refine ⟨_, fun ψ β hβ => hC.indexSum_cut_sheet hpq hw c hβ ψ, ?_⟩
    rintro _ _ rfl rfl ψ β hβ
    have key := hC.indexSum_halves_sheet hpq hw he hE hA (c := c) (hexp hC) hβ ψ
    rw [← hC.erase_right hpq, ← hC.erase_left hpq] at key ⊢
    simpa only [if_neg hs] using key

omit hx hc2

/-- **An edge of a line**: sheet by sheet. -/
theorem GraphChoices.IsStarred.local_line {x : LineMultimodule k}
    (hx : A.label {p, q} = some ⟨1, x⟩) (α : Slot → ℕ) :
    indexSum (cutFlags A p q) (netRank A)
        (fun γ => c.cutFactor p q E (γ ∘ starSlot p q w)) α =
      indexSum (starredSlots A p q w E') (netRank (A.starEdge p q w)) (c'.starredFactor E') α := by
  classical
  have hend : {p, q} ∉ E.faces := fun hh => by
    have := hA.card_le _ hh _ hx
    simp [card_pair hpq] at this
  have hc2 : ({p, q} : Finset ℕ).card + 0 = 2 := by simp [card_pair hpq]
  choose G hcut hhalf using h.exists_sheet hx hc2 hpq hw he hE hc' hA α
  set T := c.sheetTriangle hx hc2 with hT
  set a := tail (LineCell.mk {p, q} x hx hc2)
  set b := head (LineCell.mk {p, q} x hx hc2)
  obtain ⟨hab, ha, hb⟩ : ({a, b} : Finset ℕ) = {p, q} ∧ (a = p ∨ a = q) ∧ (b = p ∨ b = q) :=
    (LineCell.mk {p, q} x hx hc2).pair_tail_head (p := p) (q := q) rfl
  have hne : a ≠ b := (head_ne_tail (LineCell.mk {p, q} x hx hc2)).symm
  have hinj := c.sheetTriangle_injective hx hc2
  have hTri := c.edgeTriangles_eq_image hx hc2
  have hTm : ∀ i, T i ∈ edgeTriangles A {p, q} := fun i =>
    hTri ▸ mem_image_of_mem _ (mem_univ i)
  -- the complex
  have hold : indexSum (cutFlags A p q) (netRank A)
      (fun γ => c.cutFactor p q E (γ ∘ starSlot p q w)) α =
        c.endsFunctional w hx hc2 E α (List.ofFn fun i => x.act i (G i)).prod := by
    have hset : cutFlags A p q = univ.biUnion fun i => {.inl (T i, {p, q})} := by
      rw [cutFlags, hTri, image_image]
      ext l
      simp [hT, eq_comm]
    rw [hset, ← indexSum_prod_act (fun i => {.inl (T i, {p, q})})
      (fun i j hij => by simp [hT, hinj.ne hij])
      (fun i γ => c.triangleAt E (γ ∘ starSlot p q w) (T i))
      (fun i γ => (x.sheet i).surface.copairingVec (γ (.inl (T i, {p, q}))))
      ?_ G ?_ (c.endsFunctional w hx hc2 E α)]
    · refine indexSum_congr fun γ _ hγ => ?_
      rw [c.cutFactor_eq_of_line hx hc2 hpq E γ,
        c.endsFunctional_congr hx hc2 E fun l => hγ (.inr l) (by simp)]
      rfl
    · intro i γ γ' hγ
      refine ⟨?_, congrArg _ (hγ _ fun j hj hm => hj.symm (hinj (by simpa [hT] using hm)))⟩
      have hev : ∀ f : Finset ℕ, (γ ∘ starSlot p q w) (.inl (T i, f)) =
          (γ' ∘ starSlot p q w) (.inl (T i, f)) := fun f => hγ _ fun j hj hm => by
        simp only [starSlot_inl, mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at hm
        obtain ⟨h1, h2⟩ := hm
        rw [h2, flagMove, if_neg fun hh => by simp [card_pair hpq] at hh] at h1
        exact hj.symm (hinj h1)
      simp only [triangleAt, hev]
    · intro i ψ β hβ
      refine hcut i ψ β fun s f hf => hβ _ fun j hm => hf ?_
      simp only [mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at hm
      exact hm.2
  -- the starred complex
  set S : Fin x.size → Finset Slot := fun i =>
    {.inl (insert w ((T i).erase b), {a, w}), .inl (insert w ((T i).erase a), {b, w})}
  have hhalves : halfFlags A p q w = univ.biUnion S := by
    rw [halfFlags, hTri, image_biUnion]
    refine biUnion_congr rfl fun i _ => ?_
    rcases ha with ha' | ha' <;> rcases hb with hb' | hb' <;>
      first
      | exact absurd (ha'.trans hb'.symm) hne
      | (simp only [S, hT, ha', hb']; done)
      | (simp only [S, hT, ha', hb']; exact pair_comm _ _)
  have hS : ∀ (i : Fin x.size) (l : Slot), l ∈ S i → ∀ j, j ≠ i → l ∉ S j := by
    intro i l hl j hj hl'
    simp only [S, mem_insert, mem_singleton] at hl hl'
    rcases hl with rfl | rfl <;> rcases hl' with hl' | hl' <;>
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hl' <;>
      exact hj.symm (hinj (eq_of_piece_eq hw (hTm i) (hTm j) (by simp [ha, hb]) (by simp [ha, hb])
        hl'.1))
  have hnew : indexSum (starredSlots A p q w E') (netRank (A.starEdge p q w))
      (c'.starredFactor E') α =
        c.endsFunctional w hx hc2 E α (List.ofFn fun i => x.act i (G i)).prod := by
    have hd : Disjoint (halfFlags A p q w) (insert (.inr (∅, w)) (spokeFlags A p q w)) := by
      simp only [halfFlags, spokeFlags, disjoint_left, mem_biUnion, mem_insert, mem_singleton]
      rintro l ⟨T₁, -, hl₁⟩ (rfl | ⟨T₂, hT₂, hl₂⟩)
      · simp at hl₁
      · have hsp : ∀ u : ℕ, u = p ∨ u = q → ({u, w} : Finset ℕ) ≠ insert w (T₂ \ {p, q}) :=
          fun u hu hh => by
            rcases mem_insert.1 (hh.le (mem_insert_self u {w})) with h' | h'
            · exact hw (mem_vertices_of_mem he (by simpa [← h'] using hu))
            · exact (mem_sdiff.1 h').2 (by simpa using hu)
        rcases hl₁ with rfl | rfl <;> simp [hsp p (.inl rfl), hsp q (.inr rfl)] at hl₂
    rw [starredSlots_eq_of_line hpq hw he hE hx hend, ← union_insert, indexSum_union hd, hhalves,
      ← indexSum_prod_act S (fun i j hij => disjoint_left.2 fun l hl => hS i l hl j hij.symm)
      (fun i γ => c'.piecesAt p q w E' γ (T i))
      (fun i γ => if (x.sheet i).sign = 1
        then (x.sheet i).surface.copairingVec (γ (.inl (insert w ((T i).erase a), {b, w}))) *
          (x.sheet i).surface.copairingVec (γ (.inl (insert w ((T i).erase b), {a, w})))
        else (x.sheet i).surface.copairingVec (γ (.inl (insert w ((T i).erase b), {a, w}))) *
          (x.sheet i).surface.copairingVec (γ (.inl (insert w ((T i).erase a), {b, w}))))
      ?_ G ?_ (c.endsFunctional w hx hc2 E α)]
    · refine indexSum_congr fun γ _ hγ => ?_
      rw [h.indexSum_spokes_line hx hc2 hpq hw he hE hc hc' hA hend γ,
        c.endsFunctional_congr hx hc2 E fun l => hγ (.inr l) (by simp [S]), sheetWord_mul]
    · intro i γ γ' hγ
      refine ⟨piecesAt_congr hpq hw he hE hA (hTm i) fun s f hs _ => ?_, ?_⟩
      · refine hγ _ fun j hj hm => hj.symm (hinj ?_)
        simp only [S, mem_insert, mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at hm
        rcases hm with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rcases hs with rfl | rfl <;>
          exact eq_of_piece_eq hw (hTm i) (hTm j) (by simp) (by simp [ha, hb]) hm
      · rw [hγ (.inl (insert w ((T i).erase a), {b, w})) fun j hj => hS i _ (by simp [S]) j hj,
          hγ (.inl (insert w ((T i).erase b), {a, w})) fun j hj => hS i _ (by simp [S]) j hj]
    · intro i ψ β hβ
      refine hhalf i a b rfl rfl ψ β fun s f hf => hβ _ fun j hm => hf ?_
      simp only [S, mem_insert, mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  rw [hold, hnew]

end DefectTQFT
