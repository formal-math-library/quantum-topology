/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarSpokes

/-!
# A cut triangle and its two pieces

A cut triangle with a negative listing `x y r` becomes two, `x w r` and `w y r`, glued along
`w r`.  After contracting that edge the two carry the word of the triangle, the element of `x y`
replaced by the product of those of its halves.

## Main definitions

* `DefectTQFT.CutTriangle`: the triangle with its listing.

## Main results

* `DefectTQFT.CutTriangle.triangleAt_eq`: the factor of a cut triangle;
* `DefectTQFT.CutTriangle.indexSum_spoke`: the contracted factor of its pieces.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

variable {k : Type u} [Field k] {A : StratifiedComplex (trivialRTLabel k) 0} {p q w : ℕ}
  {E E' : NetEnds k} (hpq : p ≠ q) (hw : w ∉ A.vertices) (he : {p, q} ∈ A.faces)
  (hE : NetEnds.IsStarred A p q w E E')

include hpq hw he

/-- A cut triangle `T` of the surface `σ`, with a negative listing `x y r`. -/
structure CutTriangle (A : StratifiedComplex (trivialRTLabel k) 0) (p q : ℕ) (T : Finset ℕ)
    (σ : SurfaceLabel k) (x y r : ℕ) : Prop where
  label_eq : A.label T = some ⟨2, σ⟩
  eq : T = {x, y, r}
  pair_eq : ({x, y} : Finset ℕ) = {p, q}
  left : x ≠ r
  right : y ≠ r
  negative : natSign A.orient [x, y, r] = -1

namespace CutTriangle

variable {T : Finset ℕ} {σ : SurfaceLabel k} {x y r : ℕ} (hT : CutTriangle A p q T σ x y r)
include hT

omit hw he in
theorem ne : x ≠ y := fun h => by
  have := congrArg card hT.pair_eq
  simp [h, card_pair hpq] at this

omit hw he in
theorem mem : T ∈ edgeTriangles A {p, q} :=
  mem_edgeTriangles.2 ⟨by rw [hT.eq, ← hT.pair_eq]; simp [insert_subset_iff],
    card_eq_three.2 ⟨x, y, r, hT.ne hpq, hT.left, hT.right, hT.eq⟩, σ, hT.label_eq⟩

omit he in
theorem ne_new : x ≠ w ∧ y ≠ w ∧ r ≠ w := by
  have hwT := notMem_of_mem_edgeTriangles hw (hT.mem hpq)
  rw [hT.eq] at hwT
  simp only [mem_insert, mem_singleton, not_or] at hwT
  exact ⟨hwT.1 ∘ Eq.symm, hwT.2.1 ∘ Eq.symm, hwT.2.2 ∘ Eq.symm⟩

omit hw he in
theorem erase_right : insert w (T.erase y) = {x, w, r} := by
  rw [hT.eq]
  ext a
  simp only [mem_insert, mem_erase, mem_singleton]
  have := hT.ne hpq
  have := hT.right
  grind

omit hw he in
theorem erase_left : insert w (T.erase x) = {w, y, r} := by
  rw [hT.eq]
  ext a
  simp only [mem_insert, mem_erase, mem_singleton]
  have := hT.ne hpq
  have := hT.left
  grind

omit hpq hw he in
theorem spoke : insert w (T \ {p, q}) = {w, r} := by
  rw [hT.eq, ← hT.pair_eq]
  ext a
  simp only [mem_insert, mem_sdiff, mem_singleton]
  have := hT.left
  have := hT.right
  grind

omit he in
theorem label_pieces :
    (A.starEdge p q w).label {x, w, r} = some ⟨2, σ⟩ ∧
      (A.starEdge p q w).label {w, y, r} = some ⟨2, σ⟩ ∧
      (A.starEdge p q w).label {w, r} = some ⟨2, σ⟩ := by
  obtain ⟨hxw, hyw, hrw⟩ := hT.ne_new hpq hw
  have hne := hT.ne hpq
  have hpar : ∀ s : Finset ℕ, w ∈ s → s.erase w ∪ {x, y} = T → starParent p q w s = T :=
    fun s h1 h2 => by rw [starParent, if_pos h1, ← hT.pair_eq, h2]
  refine ⟨?_, ?_, ?_⟩ <;> rw [label_starEdge_eq, hpar _ (by simp) ?_, hT.label_eq]
  all_goals solve
    | (rw [← hT.pair_eq]; simp [insert_subset_iff, hne, hne.symm, hxw, hyw, hT.left, hT.right])
    | (rw [hT.eq]; ext a; simp only [mem_union, mem_erase, mem_insert, mem_singleton]; grind)

/-- The listings of the two pieces are negative. -/
theorem negative_pieces :
    natSign (A.starEdge p q w).orient [x, w, r] = -1 ∧
      natSign (A.starEdge p q w).orient [w, y, r] = -1 := by
  obtain ⟨hxw, hyw, hrw⟩ := hT.ne_new hpq hw
  obtain ⟨l1, l2, -⟩ := hT.label_pieces hpq hw
  have hne := hT.ne hpq
  have hxy : (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
    have hx : x ∈ ({p, q} : Finset ℕ) := hT.pair_eq ▸ by simp
    have hy : y ∈ ({p, q} : Finset ℕ) := hT.pair_eq ▸ by simp
    simp only [mem_insert, mem_singleton] at hx hy
    grind
  have top : ∀ (a b c : ℕ) {τ : SurfaceLabel k}, a ≠ b → a ≠ c → b ≠ c →
      (A.starEdge p q w).label {a, b, c} = some ⟨2, τ⟩ →
      (A.starEdge p q w).IsTop ([a, b, c] : List ℕ).toFinset := by
    intro a b c τ h1 h2 h3 hl
    refine ⟨⟨2, τ⟩, by simpa using hl, ?_⟩
    simp [card_insert_of_notMem, h1, h2, h3]
  constructor
  · rw [natSign_starEdge_aux (a := x) (b := y) (by simp [hxw, hT.left, hrw.symm])
      (top x w r hxw hT.left hrw.symm l1) (by simp) hT.pair_eq (by simp)
      (by simp [hne.symm, hyw, hT.right]) hxw ?_]
    · simpa [Function.update_apply, hxw, hrw] using hT.negative
    · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hne.symm, hyw, hT.right]
  · rw [natSign_starEdge_aux (a := y) (b := x) (by simp [hyw.symm, hT.right, hrw.symm])
      (top w y r hyw.symm hrw.symm hT.right l2) (by simp)
      ((pair_comm y x).trans hT.pair_eq) (by simp)
      (by simp [hne, hxw, hT.left]) hyw ?_]
    · simpa [Function.update_apply, hyw, hrw] using hT.negative
    · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hne, hxw, hT.left]

variable {c : GraphChoices A} {c' : GraphChoices (A.starEdge p q w)}

omit hpq hw he hT in
/-- The counit of a product with a power of the insertion is cyclic. -/
theorem counit_eulerPow_comm (n : ℤ) (a b : σ.carrier) :
    σ.frobenius.counit (eulerPow σ n * (a * b)) = σ.frobenius.counit (eulerPow σ n * (b * a)) := by
  rw [← mul_assoc, SameStrata.eulerPow_comm σ n a, mul_assoc, σ.frobenius.counit_mul_comm,
    mul_assoc]

omit he in
/-- **The factor of a cut triangle**, read at the places of the starred complex. -/
theorem triangleAt_eq (E : NetEnds k) (α : Slot → ℕ) :
    c.triangleAt E (α ∘ starSlot p q w) T = σ.frobenius.counit
      (eulerPow σ (c.netExponent E T) *
        (σ.vec (α (.inl ({x, w, r}, {r, x}))) * σ.vec (α (.inl ({w, y, r}, {y, r})))) *
        σ.vec (α (.inl (T, {p, q})))) := by
  obtain ⟨hxw, hyw, hrw⟩ := hT.ne_new hpq hw
  have hne := hT.ne hpq
  have hwT := notMem_of_mem_edgeTriangles hw (hT.mem hpq)
  obtain ⟨hsub, hc, -⟩ := mem_edgeTriangles.1 (hT.mem hpq)
  rw [GraphChoices.triangleAt_eq c E _ hT.label_eq hT.eq hne hT.left hT.right hT.negative]
  have hm : ∀ a : ℕ, a = x ∨ a = y → flagMove p q w {r, a} T = insert w {r, a} := fun a ha => by
    have har : r ≠ a := by rcases ha with rfl | rfl; exacts [hT.left.symm, hT.right.symm]
    refine flagMove_of_subset ?_ hwT (card_pair har) hc hsub hpq fun h => ?_
    · rw [hT.eq]
      rcases ha with rfl | rfl <;> simp [insert_subset_iff]
    · have hr : r ∈ ({x, y} : Finset ℕ) := hT.pair_eq ▸ h ▸ mem_insert_self r _
      simp [hT.left.symm, hT.right.symm] at hr
  have hpqf : flagMove p q w {p, q} T = T := by simp [flagMove, card_pair hpq]
  simp only [Function.comp_apply, starSlot_inl, pair_comm y r, hT.pair_eq, hpqf, hm x (.inl rfl),
    hm y (.inr rfl)]
  rw [show insert w ({r, x} : Finset ℕ) = {x, w, r} by ext; simp; tauto,
    show insert w ({r, y} : Finset ℕ) = {w, y, r} by ext; simp; tauto]
  rw [mul_assoc (σ.vec _) (σ.vec _) (σ.vec _), counit_eulerPow_comm, pair_comm r y,
    ← mul_assoc (eulerPow σ _)]

omit hw he in
/-- The places at the edge into the triangle. -/
theorem spoke_slots :
    ({.inl (insert w (T.erase q), insert w (T \ {p, q})),
      .inl (insert w (T.erase p), insert w (T \ {p, q}))} : Finset Slot) =
      {.inl ({x, w, r}, {w, r}), .inl ({w, y, r}, {w, r})} := by
  have hxy : (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
    have hx : x ∈ ({p, q} : Finset ℕ) := hT.pair_eq ▸ by simp
    have hy : y ∈ ({p, q} : Finset ℕ) := hT.pair_eq ▸ by simp
    have := hT.ne hpq
    simp only [mem_insert, mem_singleton] at hx hy
    grind
  rw [hT.spoke, ← hT.erase_right hpq, ← hT.erase_left hpq]
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  exact pair_comm _ _

include hE

/-- **The pieces of a cut triangle, contracted along the edge between them.** -/
theorem indexSum_spoke (hA : A.HasFacets ↑E.faces) (α : Slot → ℕ) :
    indexSum {.inl (insert w (T.erase q), insert w (T \ {p, q})),
        .inl (insert w (T.erase p), insert w (T \ {p, q}))} (netRank (A.starEdge p q w))
      (fun γ => c'.triangleAt E' γ (insert w (T.erase q)) *
        c'.triangleAt E' γ (insert w (T.erase p)) *
        edgeAt (A.starEdge p q w) E' γ (insert w (T \ {p, q}))) α =
      σ.frobenius.counit
        (eulerPow σ (c'.netExponent E' {x, w, r} + c'.netExponent E' {w, y, r} - 2) *
          (σ.vec (α (.inl ({x, w, r}, {r, x}))) * σ.vec (α (.inl ({w, y, r}, {y, r})))) *
          (σ.vec (α (.inl ({w, y, r}, {y, w}))) * σ.vec (α (.inl ({x, w, r}, {x, w}))))) := by
  obtain ⟨hxw, hyw, hrw⟩ := hT.ne_new hpq hw
  obtain ⟨l1, l2, l3⟩ := hT.label_pieces hpq hw
  obtain ⟨s1, s2⟩ := hT.negative_pieces hpq hw he
  have hne := hT.ne hpq
  have hxy : (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
    have hx : x ∈ ({p, q} : Finset ℕ) := hT.pair_eq ▸ by simp
    have hy : y ∈ ({p, q} : Finset ℕ) := hT.pair_eq ▸ by simp
    simp only [mem_insert, mem_singleton] at hx hy
    grind
  have hF : ∀ γ : Slot → ℕ, c'.triangleAt E' γ (insert w (T.erase q)) *
      c'.triangleAt E' γ (insert w (T.erase p)) =
        c'.triangleAt E' γ {x, w, r} * c'.triangleAt E' γ {w, y, r} := fun γ => by
    rw [← hT.erase_right hpq, ← hT.erase_left hpq]
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact mul_comm _ _
  rw [hT.spoke_slots hpq]
  simp only [hF, hT.spoke]
  have hsE : ({w, r} : Finset ℕ) ∉ E'.faces := fun h => by
    obtain ⟨-, h⟩ := (hE.mem_faces _).1 h
    have hpar : starParent p q w {w, r} = T := by
      rw [starParent, if_pos (by simp), ← hT.pair_eq, hT.eq]
      ext a
      simp only [mem_union, mem_erase, mem_insert, mem_singleton]
      grind
    rw [hpar] at h
    have h3 := hA.card_le _ h _ hT.label_eq
    obtain ⟨-, hc, -⟩ := mem_edgeTriangles.1 (hT.mem hpq)
    simp [hc] at h3
  have hcs : ({x, w, r} : Finset ℕ) ≠ {w, y, r} := fun h => by
    have := h.le (mem_insert_self x _)
    simp [hxw, hne, hT.left] at this
  have hET : edgeTriangles (A.starEdge p q w) {w, r} = {{x, w, r}, {w, y, r}} := by
    ext s
    rw [mem_edgeTriangles_new hw hpq (mem_insert_self w {r}), mem_insert, mem_singleton]
    constructor
    · rintro ⟨T', hT', hsub, hs⟩
      obtain ⟨hsub', hc', -⟩ := mem_edgeTriangles.1 hT'
      obtain ⟨-, hc, -⟩ := mem_edgeTriangles.1 (hT.mem hpq)
      have hrT : r ∈ T' := by
        have := hsub (show r ∈ ({w, r} : Finset ℕ) by simp)
        rcases hs with rfl | rfl <;> simp only [mem_insert, mem_erase, hrw, false_or] at this <;>
          exact this.2
      have hTT : T' = T := by
        refine (eq_of_subset_of_card_le ?_ (by omega)).symm
        rw [← hT.pair_eq] at hsub'
        rw [hT.eq]
        exact insert_subset (hsub' (by simp)) (insert_subset (hsub' (by simp))
          (singleton_subset_iff.2 hrT))
      subst hTT
      rw [← hT.erase_right hpq, ← hT.erase_left hpq]
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> tauto
    · rintro (rfl | rfl)
      · refine ⟨T, hT.mem hpq, by simp, ?_⟩
        rw [← hT.erase_right hpq]
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> tauto
      · refine ⟨T, hT.mem hpq, by simp, ?_⟩
        rw [← hT.erase_left hpq]
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> tauto
  rw [indexSum_insert (by simp [hcs]),
    show netRank (A.starEdge p q w) (.inl ({x, w, r}, {w, r})) = σ.rank by
      simp only [netRank, slotRank, Sum.elim_inl, l1]
      rfl]
  simp only [indexSum_singleton,
    show netRank (A.starEdge p q w) (.inl ({w, y, r}, {w, r})) = σ.rank by
      simp only [netRank, slotRank, Sum.elim_inl, l2]
      rfl,
    GraphChoices.triangleAt_eq c' E' _ l1 rfl hxw hT.left hrw.symm s1,
    GraphChoices.triangleAt_eq c' E' _ l2 rfl hyw.symm hrw.symm hT.right s2,
    edgeAt_pair E' _ (card_pair hrw.symm) l3 hsE hET hcs]
  have e1 : ({x, w} : Finset ℕ) ≠ {w, r} := fun h => by
    simpa [hxw, hT.left] using (h.le (mem_insert_self x _) :)
  have e2 : ({r, x} : Finset ℕ) ≠ {w, r} := fun h => by
    simpa [hxw, hT.left] using (h.le (show x ∈ ({r, x} : Finset ℕ) by simp) :)
  have e3 : ({w, y} : Finset ℕ) ≠ {w, r} := fun h => by
    simpa [hyw, hT.right] using (h.le (show y ∈ ({w, y} : Finset ℕ) by simp) :)
  have e4 : ({y, r} : Finset ℕ) ≠ {w, r} := fun h => by
    simpa [hyw, hT.right] using (h.le (mem_insert_self y _) :)
  simp only [Function.update_apply, Sum.inl.injEq, Prod.mk.injEq, hcs, hcs.symm, e1, e2, e3, e4,
    pair_comm r w, and_false, and_true, if_true, if_false]
  set z₁ := eulerPow σ (c'.netExponent E' {x, w, r})
  set z₂ := eulerPow σ (c'.netExponent E' {w, y, r})
  set vxw := σ.vec (α (.inl ({x, w, r}, {x, w})))
  set vrx := σ.vec (α (.inl ({x, w, r}, {r, x})))
  set vwy := σ.vec (α (.inl ({w, y, r}, {w, y})))
  set vyr := σ.vec (α (.inl ({w, y, r}, {y, r})))
  calc ∑ i ∈ range σ.rank, ∑ j ∈ range σ.rank,
        σ.frobenius.counit (z₁ * (vxw * vrx * σ.vec i)) *
          σ.frobenius.counit (z₂ * (vwy * σ.vec j * vyr)) *
          σ.coord j (eulerPow σ (-2) * σ.copairingVec i)
      = ∑ i ∈ range σ.rank, ∑ j ∈ range σ.rank, σ.coord j (eulerPow σ (-2) * σ.copairingVec i) *
          (σ.frobenius.counit (z₁ * (vxw * vrx) * σ.vec i * 1) *
            σ.frobenius.counit (z₂ * vwy * σ.vec j * vyr)) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        simp only [_root_.mul_one, mul_assoc]
        ring
    _ = σ.frobenius.counit (z₂ * vwy * eulerPow σ (-2) * (1 * (z₁ * (vxw * vrx))) * vyr) :=
        σ.sum_coord_counit_edge _ _ _ _ _
    _ = _ := by
        have hmove : ∀ (n : ℤ) (b : σ.carrier), vwy * (eulerPow σ n * b) =
            eulerPow σ n * (vwy * b) := fun n b => by
          rw [← mul_assoc, ← SameStrata.eulerPow_comm σ n vwy, mul_assoc]
        have hN : z₂ * eulerPow σ (-2) * z₁ = eulerPow σ
            (c'.netExponent E' {x, w, r} + c'.netExponent E' {w, y, r} - 2) := by
          rw [← eulerPow_add, ← eulerPow_add]
          congr 1
          ring
        rw [show z₂ * vwy * eulerPow σ (-2) * (1 * (z₁ * (vxw * vrx))) * vyr =
              z₂ * eulerPow σ (-2) * z₁ * ((vwy * vxw) * (vrx * vyr)) by
            simp only [z₁, _root_.one_mul, mul_assoc, hmove],
          hN, counit_eulerPow_comm, pair_comm y w]
        simp only [mul_assoc]
        rfl

end CutTriangle

end DefectTQFT
