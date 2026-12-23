/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarContract

/-!
# The two halves of a cut edge of a line

The half at the tail leads from the tail to the new vertex, the half at the head from there to
the head.  The rotations at the new vertex agree on all sheets, so they cancel, and the two maps
compose to rotations at the old ends around the actions on both halves.

## Main results

* `DefectTQFT.GraphChoices.IsStarred.sum_lineAt_halves`: the factors of the halves, summed over
  the index at the new vertex.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

variable {k : Type u} [Field k] {A : StratifiedComplex (trivialRTLabel k) 0} {p q w : ℕ}

/-- The tail and the head of an edge of a line are its two vertices. -/
theorem LineCell.pair_tail_head (e : LineCell A) (he : e.cell = {p, q}) :
    ({tail e, head e} : Finset ℕ) = {p, q} ∧
      (tail e = p ∨ tail e = q) ∧ (head e = p ∨ head e = q) := by
  refine ⟨by rw [pair_comm, ← cell_eq_head_tail e, he], ?_, ?_⟩
  · simpa [he] using tail_mem e
  · simpa [he] using head_mem e

variable (hpq : p ≠ q) (hw : w ∉ A.vertices) (he : {p, q} ∈ A.faces)
include hpq hw he

/-- A half of a cut edge runs in the direction of the edge. -/
theorem head_half {x : LineMultimodule k} (hx : A.label {p, q} = some ⟨1, x⟩) {a b : ℕ}
    (hab : ({a, b} : Finset ℕ) = {p, q}) (hsign : natSign A.orient [a, b] = 1)
    (e₁ e₂ : LineCell (A.starEdge p q w)) (h₁ : e₁.cell = {a, w}) (h₂ : e₂.cell = {b, w}) :
    head e₁ = w ∧ tail e₁ = a ∧ head e₂ = b ∧ tail e₂ = w := by
  have hpw := ne_new_left hw he
  have hqw := ne_new_right hw he
  have hne : a ≠ b := fun h => by
    have := congrArg card hab
    simp [h, card_pair hpq] at this
  have ha : a = p ∨ a = q := by simpa using (hab ▸ mem_insert_self a {b} :)
  have hb : b = p ∨ b = q := by simpa using (hab ▸ mem_insert_of_mem (mem_singleton_self b) :)
  have haw : a ≠ w := by rcases ha with rfl | rfl <;> assumption
  have hbw : b ≠ w := by rcases hb with rfl | rfl <;> assumption
  have top : ∀ (u v : ℕ) (e : LineCell (A.starEdge p q w)), e.cell = {u, v} → u ≠ v →
      (A.starEdge p q w).IsTop ([u, v] : List ℕ).toFinset := fun u v e hc huv =>
    ⟨⟨1, e.label⟩, by
      rw [show ([u, v] : List ℕ).toFinset = e.cell by simp [hc]]
      exact e.label_eq, by simp [card_pair huv]⟩
  have s₁ : natSign (A.starEdge p q w).orient [a, w] = 1 := by
    rw [natSign_starEdge_aux (a := a) (b := b) (by simp [haw]) (top a w e₁ h₁ haw) (by simp) hab
      (by simp) (by simp [hne.symm, hbw]) haw ?_]
    · simpa [Function.update_apply, haw] using hsign
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl hne | simp [hpq, hpw]
  have s₂ : natSign (A.starEdge p q w).orient [w, b] = 1 := by
    rw [natSign_starEdge_aux (a := b) (b := a) (by simp [hbw.symm])
      (top w b e₂ (h₂.trans (pair_comm _ _)) hbw.symm) (by simp)
      ((pair_comm b a).trans hab) (by simp) (by simp [hne, haw]) hbw ?_]
    · simpa [Function.update_apply, hbw] using hsign
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl hne | simp [hpq, hpw]
  obtain ⟨r1, r2⟩ := head_eq_of_natSign h₁ haw s₁
  obtain ⟨r3, r4⟩ := head_eq_of_natSign (h₂.trans (pair_comm _ _)) hbw.symm s₂
  exact ⟨r1, r2, r3, r4⟩

variable {E E' : NetEnds k} (hE : NetEnds.IsStarred A p q w E E') {c : GraphChoices A}
  {c' : GraphChoices (A.starEdge p q w)} (hc : c.IsFitting E) (hc' : c'.IsFitting E')
  (h : c.IsStarred c') {x : LineMultimodule k} (hx : A.label {p, q} = some ⟨1, x⟩)
  (hc2 : ({p, q} : Finset ℕ).card + 0 = 2)
include hE hc hc' h

/-- **The halves of a cut edge, summed over the index at the new vertex**: the rotations at the
old ends around the actions on both halves. -/
theorem GraphChoices.IsStarred.sum_lineAt_halves (hend : {p, q} ∉ E.faces) (γ : Slot → ℕ) :
    (∑ j ∈ range x.rank, ∏ᶠ e : LineCell (A.starEdge p q w),
        if w ∈ e.cell then c'.lineAt E' (Function.update γ (.inr (∅, w)) j) e else 1) =
      x.coord (c.siteIndexAt E (γ ∘ starSlot p q w) (LineCell.mk {p, q} x hx hc2)
          (head (LineCell.mk {p, q} x hx hc2)))
        ((rotationMap x (c.turn (LineCell.mk {p, q} x hx hc2)
              (head (LineCell.mk {p, q} x hx hc2))) *
            (sheetWord x (fun i => γ (.inl (insert w
                (((c.marking (LineCell.mk {p, q} x hx hc2)).number.symm i).1.cell.erase
                  (tail (LineCell.mk {p, q} x hx hc2))),
                {head (LineCell.mk {p, q} x hx hc2), w}))) *
              sheetWord x (fun i => γ (.inl (insert w
                (((c.marking (LineCell.mk {p, q} x hx hc2)).number.symm i).1.cell.erase
                  (head (LineCell.mk {p, q} x hx hc2))),
                {tail (LineCell.mk {p, q} x hx hc2), w})))) *
            rotationMap x ((x.size - 1) * c.turn (LineCell.mk {p, q} x hx hc2)
              (tail (LineCell.mk {p, q} x hx hc2))))
          (x.vec (c.siteIndexAt E (γ ∘ starSlot p q w) (LineCell.mk {p, q} x hx hc2)
            (tail (LineCell.mk {p, q} x hx hc2))))) := by
  have hpw := ne_new_left hw he
  have hqw := ne_new_right hw he
  set e₀ := LineCell.mk {p, q} x hx hc2 with he₀
  set a := tail e₀
  set b := head e₀
  obtain ⟨hab, ha, hb⟩ : ({a, b} : Finset ℕ) = {p, q} ∧ (a = p ∨ a = q) ∧ (b = p ∨ b = q) :=
    e₀.pair_tail_head (p := p) (q := q) rfl
  have hne : a ≠ b := (head_ne_tail e₀).symm
  have haw : a ≠ w := by rcases ha with h' | h' <;> rw [h'] <;> assumption
  have hbw : b ≠ w := by rcases hb with h' | h' <;> rw [h'] <;> assumption
  have hlab : ∀ u, u = p ∨ u = q → (A.starEdge p q w).label {u, w} = some ⟨1, x⟩ ∧
      ({p, q} : Finset ℕ) = starParent p q w {u, w} := fun u hu => by
    have hns : ¬ ({p, q} : Finset ℕ) ⊆ {u, w} := by
      rcases hu with rfl | rfl <;> simp [insert_subset_iff, hpq, hpq.symm, hpw, hqw]
    have hpar : starParent p q w {u, w} = {p, q} := by
      rw [starParent, if_pos (by simp)]
      ext v
      simp only [mem_union, mem_erase, mem_insert, mem_singleton]
      grind
    exact ⟨by rw [label_starEdge_eq hns, hpar, hx], hpar.symm⟩
  obtain ⟨la, pa⟩ := hlab a ha
  obtain ⟨lb, pb⟩ := hlab b hb
  have ca : ({a, w} : Finset ℕ).card + 0 = 2 := by simp [card_pair haw]
  have cb : ({b, w} : Finset ℕ).card + 0 = 2 := by simp [card_pair hbw]
  set ea : LineCell (A.starEdge p q w) := LineCell.mk {a, w} x la ca with hea
  set eb : LineCell (A.starEdge p q w) := LineCell.mk {b, w} x lb cb with heb
  have hpiece : ∀ u v : ℕ, ({u, v} : Finset ℕ) = {p, q} → ∀ T ∈ edgeTriangles A {p, q},
      insert w (T.erase v) ∈ edgeTriangles (A.starEdge p q w) {u, w} ∧
        starParent p q w (insert w (T.erase v)) = T := fun u v huv T hT => by
    have hsub := (mem_edgeTriangles.1 hT).1
    refine ⟨child_mem_edgeTriangles hw hT huv ?_,
      starParent_insert_erase huv (notMem_of_mem_edgeTriangles hw hT) hsub⟩
    have hu : u ≠ v := fun hh => by
      have := congrArg card huv
      simp [hh, card_pair hpq] at this
    simp [insert_subset_iff, hu, hsub (huv ▸ mem_insert_self u {v})]
  -- the two maps
  obtain ⟨ra, hra, hturna, hnuma, hmapa⟩ := h.exists_edgeMap_eq hc' hx hc2 la ca pa
  obtain ⟨rb, hrb, hturnb, hnumb, hmapb⟩ := h.exists_edgeMap_eq hc' hx hc2 lb cb pb
  obtain ⟨ha1, ha2, hb1, hb2⟩ := head_half hpq hw he hx hab (natSign_tail_head e₀) ea eb rfl rfl
  have hperm : finRotate x.size ^ (c'.turn ea w + ra) = finRotate x.size ^ (c'.turn eb w + rb) := by
    refine Equiv.ext fun i => Fin.ext ?_
    set t := (c.marking e₀).number.symm i with ht
    have hT : t.1.cell ∈ edgeTriangles A {p, q} :=
      mem_edgeTriangles.2 ⟨t.2, t.1.card_eq, _, t.1.label_eq⟩
    obtain ⟨ga, pga⟩ := hpiece a b hab _ hT
    obtain ⟨gb, pgb⟩ := hpiece b a ((pair_comm b a).trans hab) _ hT
    obtain ⟨sa, ca3, σa, hσa⟩ := mem_edgeTriangles.1 ga
    obtain ⟨sb, cb3, σb, hσb⟩ := mem_edgeTriangles.1 gb
    let ta : {t : SurfaceCell (A.starEdge p q w) // ea.cell ⊆ t.cell} :=
      ⟨SurfaceCell.mk _ σa hσa ca3, sa⟩
    let tb : {t : SurfaceCell (A.starEdge p q w) // eb.cell ⊆ t.cell} :=
      ⟨SurfaceCell.mk _ σb hσb cb3, sb⟩
    have hwE : {w} ∉ E'.faces := fun hh => hend (by
      simpa [starParent] using ((hE.mem_faces _).1 hh).2)
    have hlw : (A.starEdge p q w).label {w} = some ⟨1, x⟩ := by
      rw [label_starEdge_eq (not_pair_subset_singleton hpq w), starParent,
        if_pos (mem_singleton_self w)]
      simpa using hx
    have hjoin : SurfaceJoined (A.starEdge p q w) {w} ta.1 tb.1 := by
      obtain ⟨σ, r, hr⟩ := CutTriangle.exists_or hpq hT
      obtain ⟨u, v, hT'⟩ : ∃ u v, CutTriangle A p q t.1.cell σ u v r :=
        hr.elim (fun h => ⟨_, _, h⟩) fun h => ⟨_, _, h⟩
      obtain ⟨-, -, hrw⟩ := hT'.ne_new hpq hw
      have hrT : r ∈ t.1.cell := by rw [hT'.eq]; simp
      have hr' : r ∉ ({a, b} : Finset ℕ) := by
        rw [hab, ← hT'.pair_eq]
        simp [hT'.left.symm, hT'.right.symm]
      simp only [mem_insert, mem_singleton, not_or] at hr'
      exact Relation.ReflTransGen.single ⟨{w, r}, σ, by simp,
        insert_subset (mem_insert_self _ _)
          (singleton_subset_iff.2 (mem_insert_of_mem (mem_erase.2 ⟨hr'.2, hrT⟩))),
        insert_subset (mem_insert_self _ _)
          (singleton_subset_iff.2 (mem_insert_of_mem (mem_erase.2 ⟨hr'.1, hrT⟩))),
        by simp [card_pair hrw.symm], (hT'.label_pieces hpq hw).2.2⟩
    have key := hc'.turn_line w x hlw hwE ea eb ta tb (by simp [hea]) (by simp [heb]) hjoin
    rw [hnuma t ta pga.symm, hnumb t tb pgb.symm,
      show (c.marking e₀).number t = i from Equiv.apply_symm_apply _ i] at key
    rw [pow_add, pow_add]
    exact key
  -- the sum
  have hlines : ∀ δ : Slot → ℕ, (∏ᶠ e : LineCell (A.starEdge p q w),
      if w ∈ e.cell then c'.lineAt E' δ e else 1) = c'.lineAt E' δ ea * c'.lineAt E' δ eb :=
    fun δ => by
    classical
    have := Fintype.ofFinite (LineCell (A.starEdge p q w))
    rw [finprod_eq_prod_of_fintype, prod_ite, prod_const_one, _root_.mul_one]
    have hset : univ.filter (fun e : LineCell (A.starEdge p q w) => w ∈ e.cell) = {ea, eb} := by
      ext e
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      refine ⟨fun hh => ?_, ?_⟩
      · have hcell : e.cell = {a, w} ∨ e.cell = {b, w} := by
          have h1 := (lineCell_new hpq e hh).1
          rcases ha with ha' | ha' <;> rcases hb with hb' | hb' <;>
            first | exact absurd (ha'.trans hb'.symm) hne | (rw [ha', hb']; tauto)
        exact hcell.imp (fun hc => (LineCell.ext_cell hc : e = ea))
          fun hc => (LineCell.ext_cell hc : e = eb)
      · rintro (rfl | rfl) <;> simp [hea, heb]
    rw [hset, prod_pair fun hh => hne (by
      have := (congrArg LineCell.cell hh).le (show a ∈ ea.cell by simp [hea])
      simpa [heb, haw] using this)]
  have hsite : ∀ (u : ℕ) (e' : LineCell (A.starEdge p q w)), e₀.cell = starParent p q w e'.cell →
      u ∈ e'.cell → u ≠ w → ∀ j, c'.siteIndexAt E' (Function.update γ (.inr (∅, w)) j) e' u =
        c.siteIndexAt E (γ ∘ starSlot p q w) e₀ u := fun u e' hpar hu huw j => by
    rw [h.siteIndexAt_eq hE e₀ e' hpar _ hu huw]
    simp only [siteIndexAt, Function.comp_apply, starSlot_inr,
      Function.update_of_ne (show (Sum.inr (c.siteKey e₀ u, u) : Slot) ≠ .inr (∅, w) by simp [huw])]
  have hwsite : ∀ (e' : LineCell (A.starEdge p q w)), ∀ j,
      c'.siteIndexAt E' (Function.update γ (.inr (∅, w)) j) e' w = j := fun e' j => by
    have hwE : {w} ∉ E'.faces := fun hh => hend (by
      simpa [starParent] using ((hE.mem_faces _).1 hh).2)
    have hkey : c'.siteKey e' w = ∅ := dif_neg fun hex => by
      obtain ⟨z, hz, -⟩ := hex
      have hl := z.1.2
      rw [hz, label_starEdge_eq (not_pair_subset_singleton hpq w), starParent,
        if_pos (mem_singleton_self w)] at hl
      have h0 := A.card_le hl
      simp [card_pair hpq] at h0
    rw [siteIndexAt, if_neg hwE, hkey, Function.update_self]
  have hword : ∀ (j : ℕ) (F : Finset ℕ) (T : Fin x.size → Finset ℕ),
      sheetWord x (fun i => Function.update γ (.inr (∅, w)) j (.inl (T i, F))) =
        sheetWord x fun i => γ (.inl (T i, F)) := fun j F T =>
    congrArg _ (funext fun i => Function.update_of_ne (by simp) _ _)
  have gA := fun T hT => hpiece a b hab T hT
  have gB := fun T hT => hpiece b a ((pair_comm b a).trans hab) T hT
  have sa : x.IsSymmetry (c'.turn ea w + ra) :=
    (hc'.isSymmetry ea w (by simp [hea])).add hra
  have sb : x.IsSymmetry (c'.turn eb w + rb) :=
    (hc'.isSymmetry eb w (by simp [heb])).add hrb
  have ta' : x.IsSymmetry (c'.turn ea a + ra) :=
    (hc'.isSymmetry ea a (by simp [hea])).add hra
  have tb' : x.IsSymmetry (c'.turn eb b + rb) :=
    (hc'.isSymmetry eb b (by simp [heb])).add hrb
  have oa : x.IsSymmetry (c.turn e₀ a) := hc.isSymmetry e₀ a (tail_mem e₀)
  have ob : x.IsSymmetry (c.turn e₀ b) := hc.isSymmetry e₀ b (head_mem e₀)
  have hmid : rotationMap x ((x.size - 1) * (c'.turn eb w + rb)) *
      rotationMap x (c'.turn ea w + ra) = 1 := by
    rw [rotationMap_mul (sb.mul_left _) sa]
    refine rotationMap_eq_one ((sb.mul_left _).add sa) ?_
    rw [pow_add, hperm, ← pow_add, add_comm, finRotate_pow_add_pred_mul]
  have hRh : rotationMap x (c'.turn eb b + rb) = rotationMap x (c.turn e₀ b) :=
    rotationMap_eq_of_pow_eq tb' ob (hturnb b (by simp) hbw)
  have hRt : rotationMap x ((x.size - 1) * (c'.turn ea a + ra)) =
      rotationMap x ((x.size - 1) * c.turn e₀ a) :=
    rotationMap_eq_of_pow_eq (ta'.mul_left _) (oa.mul_left _)
      (by rw [mul_comm (x.size - 1), pow_mul, hturna a (by simp) haw, ← pow_mul, mul_comm])
  set WA := sheetWord x fun i =>
    γ (.inl (insert w (((c.marking e₀).number.symm i).1.cell.erase b), {a, w}))
  set WB := sheetWord x fun i =>
    γ (.inl (insert w (((c.marking e₀).number.symm i).1.cell.erase a), {b, w}))
  set MA := rotationMap x (c'.turn ea w + ra) * WA *
    rotationMap x ((x.size - 1) * c.turn e₀ a)
  set MB := rotationMap x (c.turn e₀ b) * WB *
    rotationMap x ((x.size - 1) * (c'.turn eb w + rb))
  have hEA : ∀ j, c'.edgeMap (Function.update γ (.inr (∅, w)) j) ea = MA := fun j => by
    refine (hmapa _ (g := fun T => insert w (T.erase b)) gA).trans ?_
    rw [show head (LineCell.mk {a, w} x la ca) = w from ha1,
      show tail (LineCell.mk {a, w} x la ca) = a from ha2]
    exact congrArg₂ (· * ·) (congrArg _ (hword j _ _)) hRt
  have hEB : ∀ j, c'.edgeMap (Function.update γ (.inr (∅, w)) j) eb = MB := fun j => by
    refine (hmapb _ (g := fun T => insert w (T.erase a)) gB).trans ?_
    rw [show head (LineCell.mk {b, w} x lb cb) = b from hb1,
      show tail (LineCell.mk {b, w} x lb cb) = w from hb2]
    exact congrArg (· * _) (congrArg₂ (· * ·) hRh (hword j _ _))
  simp only [hlines]
  simp only [lineAt, hwsite, ha1, ha2, hb1, hb2, hEA, hEB,
    hsite a ea pa (by simp [hea]) haw, hsite b eb pb (by simp [heb]) hbw]
  refine (sum_congr rfl fun j _ => mul_comm _ _).trans ?_
  refine (sum_coord_comp (x := x) (c.siteIndexAt E (γ ∘ starSlot p q w) e₀ b) MB MA
    (x.vec (c.siteIndexAt E (γ ∘ starSlot p q w) e₀ a))).trans ?_
  congr 1
  have hassoc : ∀ R W M N V S : Module.End k x.carrier, M * N = 1 →
      R * W * M * (N * V * S) = R * (W * V) * S := fun R W M N V S hMN => by
    rw [show R * W * M * (N * V * S) = R * W * (M * N) * V * S by simp only [mul_assoc], hMN]
    simp only [_root_.mul_one, mul_assoc]
  exact LinearMap.congr_fun (hassoc _ _ _ _ _ _ hmid) _

end DefectTQFT
