/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.Glue

/-!
# The cells at the common end of glued complexes

The weights of simplices, the edges inside surfaces and the vertices inside lines of a glued
complex come from those of the parts and from the common surface.

## Main results

* `DefectTQFT.IsGluing.regionWeight_eq`: the factors of the regions multiply;
* `DefectTQFT.IsGluing.edgePair_bijective`, `DefectTQFT.IsGluing.lineVertex_bijective`: the edges
  inside surfaces and the vertices inside lines.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

variable {k : Type u} [Field k]

/-- The vertex at a point of a surface. -/
def endPoint {O : StratifiedComplex (trivialRTLabel k) 1} (p : LineCell O) : ℕ :=
  (card_eq_one.1 (show p.cell.card = 1 by have := p.card_eq; omega)).choose

theorem cell_eq_endPoint {O : StratifiedComplex (trivialRTLabel k) 1} (p : LineCell O) :
    p.cell = {endPoint p} :=
  (card_eq_one.1 (show p.cell.card = 1 by have := p.card_eq; omega)).choose_spec

namespace IsGluing

variable {A B K : StratifiedComplex (trivialRTLabel k) 0}
  {M C P : StratifiedComplex (trivialRTLabel k) 1} {fi g fo : ℕ → ℕ}
  (h : IsGluing A B K M C P fi g fo) {μ : ObjectMarking M} {ν : ObjectMarking C}
  {π : ObjectMarking P} (d : Decoration A fi g μ ν) (d' : Decoration B g fo ν π)

/-! ### The weights of simplices -/

include h in
theorem not_mem_in {s : Finset ℕ} (hs : s ∈ B.faces) : s ∉ (·.image fi) '' M.faces := by
  rintro ⟨r, hr, rfl⟩
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces hr
  exact (h.in_mem v (mem_vertices_of_mem hr hv)).2
    (mem_vertices_of_mem hs (mem_image_of_mem fi hv))

include h in
theorem not_mem_out {s : Finset ℕ} (hs : s ∈ A.faces) : s ∉ (·.image fo) '' P.faces := by
  rintro ⟨r, hr, rfl⟩
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces hr
  exact (h.out_mem v (mem_vertices_of_mem hr hv)).2
    (mem_vertices_of_mem hs (mem_image_of_mem fo hv))

include h in
theorem image_mid_mem {s : Finset ℕ} (hs : s ∈ C.faces) :
    s.image g ∈ A.faces ∧ s.image g ∈ B.faces :=
  ⟨mem_faces.2 (by rw [h.label_mid_left s hs]; exact hs),
    mem_faces.2 (by rw [h.label_mid_right s hs]; exact hs)⟩

include h in
theorem simplexWeight_left {s : Finset ℕ} (hA : s ∈ A.faces) (hB : s ∉ B.faces) :
    simplexWeight M P fi fo s = simplexWeight M C fi g s := by
  classical
  refine if_congr (or_congr Iff.rfl (iff_of_false (h.not_mem_out hA) ?_)) rfl rfl
  rintro ⟨r, hr, rfl⟩
  exact hB (h.image_mid_mem hr).2

include h in
theorem simplexWeight_right {s : Finset ℕ} (hB : s ∈ B.faces) (hA : s ∉ A.faces) :
    simplexWeight M P fi fo s = simplexWeight C P g fo s := by
  classical
  refine if_congr (or_congr (iff_of_false (h.not_mem_in hB) ?_) Iff.rfl) rfl rfl
  rintro ⟨r, hr, rfl⟩
  exact hA (h.image_mid_mem hr).1

include h in
theorem simplexWeight_mid {s : Finset ℕ} (hA : s ∈ A.faces) (hB : s ∈ B.faces) :
    simplexWeight M P fi fo s = 2 ∧ simplexWeight M C fi g s = 1 ∧
      simplexWeight C P g fo s = 1 := by
  classical
  obtain ⟨t, ht, hts⟩ := h.exists_common s hA hB
  exact ⟨if_neg (not_or.2 ⟨h.not_mem_in hB, h.not_mem_out hA⟩), if_pos (.inr ⟨t, ht, hts⟩),
    if_pos (.inl ⟨t, ht, hts⟩)⟩

include h in
/-- The factors of the regions multiply. -/
theorem regionWeight_eq (c : GraphChoices K) (cA : GraphChoices A) (cB : GraphChoices B) :
    c.regionWeight M P fi fo = cA.regionWeight M C fi g * cB.regionWeight C P g fo := by
  let S (X : StratifiedComplex (trivialRTLabel k) 0) : Set (Finset ℕ × kˣ) :=
    {p | X.label p.1 = some (regionLabel p.2)}
  let w (M N : StratifiedComplex (trivialRTLabel k) 1) (i o : ℕ → ℕ) (p : Finset ℕ × kˣ) : k :=
    ((p.2 ^ ((-1) ^ p.1.card * simplexWeight M N i o p.1) : kˣ) : k)
  have hfin : ∀ X : StratifiedComplex (trivialRTLabel k) 0, (S X).Finite := fun X =>
    Set.Finite.of_finite_image (f := Prod.fst)
      (X.finite_faces.subset fun s ⟨p, hp, hps⟩ => hps ▸ (show (X.label p.1).isSome by
        rw [show X.label p.1 = _ from hp]; rfl))
      fun p hp q hq he => by
        have := (show X.label p.1 = _ from hp).symm.trans ((congrArg X.label he).trans hq)
        exact Prod.ext he (congrArg ULift.down
          (eq_of_heq (Sigma.ext_iff.1 (Option.some.inj this)).2))
  have hmem : ∀ p, p ∈ S A → p.1 ∈ A.faces := fun p hp =>
    mem_faces.2 (by rw [show A.label p.1 = _ from hp]; rfl)
  have hmem' : ∀ p, p ∈ S B → p.1 ∈ B.faces := fun p hp =>
    mem_faces.2 (by rw [show B.label p.1 = _ from hp]; rfl)
  have hboth : ∀ p, p ∈ S A → p.1 ∈ B.faces → p ∈ S B := fun p hp hB =>
    (h.sub_right.label_eq _ hB).symm.trans ((h.sub_left.label_eq _ (hmem p hp)).trans hp)
  have hboth' : ∀ p, p ∈ S B → p.1 ∈ A.faces → p ∈ S A := fun p hp hA =>
    (h.sub_left.label_eq _ hA).symm.trans ((h.sub_right.label_eq _ (hmem' p hp)).trans hp)
  have hK : S K = (S A \ S B ∪ S B \ S A) ∪ (S A ∩ S B) := by
    ext p
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · have hpK : p.1 ∈ K.faces := mem_faces.2 (by rw [show K.label p.1 = _ from hp]; rfl)
      rcases h.cover hpK with hA | hB
      · have : p ∈ S A := (h.sub_left.label_eq _ hA).symm.trans hp
        by_cases hB : p ∈ S B
        · exact .inr ⟨this, hB⟩
        · exact .inl (.inl ⟨this, hB⟩)
      · have : p ∈ S B := (h.sub_right.label_eq _ hB).symm.trans hp
        by_cases hA : p ∈ S A
        · exact .inr ⟨hA, this⟩
        · exact .inl (.inr ⟨this, hA⟩)
    · rcases hp with (⟨hp, -⟩ | ⟨hp, -⟩) | ⟨hp, -⟩
      exacts [(h.sub_left.label_eq _ (hmem p hp)).trans hp,
        (h.sub_right.label_eq _ (hmem' p hp)).trans hp,
        (h.sub_left.label_eq _ (hmem p hp)).trans hp]
  have hAB : Disjoint (S A \ S B) (S B \ S A) :=
    Set.disjoint_left.2 fun p hp hp' => hp'.2 hp.1
  have hmid : Disjoint (S A \ S B ∪ S B \ S A) (S A ∩ S B) :=
    Set.disjoint_left.2 fun p hp hp' => hp.elim (fun hp => hp.2 hp'.2) fun hp => hp.2 hp'.1
  simp only [regionWeight]
  change (∏ᶠ s : S K, w M P fi fo s.1) = (∏ᶠ s : S A, w M C fi g s.1) * ∏ᶠ s : S B, w C P g fo s.1
  rw [finprod_set_coe_eq_finprod_mem (f := w M P fi fo),
    finprod_set_coe_eq_finprod_mem (f := w M C fi g),
    finprod_set_coe_eq_finprod_mem (f := w C P g fo), hK,
    finprod_mem_union hmid ((hfin A).sdiff.union (hfin B).sdiff) ((hfin A).inter_of_left _),
    finprod_mem_union hAB (hfin A).sdiff (hfin B).sdiff,
    ← finprod_mem_inter_mul_sdiff (S B) (f := w M C fi g) (hfin A),
    ← finprod_mem_inter_mul_sdiff (S A) (f := w C P g fo) (hfin B), Set.inter_comm (S B) (S A),
    finprod_mem_congr rfl (s := S A ∩ S B) (f := w M P fi fo)
      (g := fun p => w M C fi g p * w C P g fo p) fun p hp => ?_,
    finprod_mem_mul_distrib ((hfin A).inter_of_left _),
    finprod_mem_congr rfl (g := w M C fi g) (s := S A \ S B) (f := w M P fi fo) fun p hp => ?_,
    finprod_mem_congr rfl (g := w C P g fo) (s := S B \ S A) (f := w M P fi fo) fun p hp => ?_]
  · ring
  · simp only [w]
    rw [h.simplexWeight_right (hmem' p hp.1) fun hA => hp.2 (hboth' p hp.1 hA)]
  · simp only [w]
    rw [h.simplexWeight_left (hmem p hp.1) fun hB => hp.2 (hboth p hp.1 hB)]
  · obtain ⟨h₁, h₂, h₃⟩ := h.simplexWeight_mid (hmem p hp.1) (hmem' p hp.2)
    simp only [w]
    rw [h₁, h₂, h₃, ← Units.val_mul, ← zpow_add, mul_one, mul_two]

/-! ### The triangles, edges and points at the common surface -/

/-- The triangle of the first part at an edge of the common surface. -/
def midLeft (s : SurfaceCell C) : SurfaceCell A :=
  (exists_surfaceCell_of_end h.cone_left s).choose

/-- The triangle of the second part at an edge of the common surface. -/
def midRight (s : SurfaceCell C) : SurfaceCell B :=
  (exists_surfaceCell_of_end h.cone_right s).choose

theorem midLeft_spec (s : SurfaceCell C) :
    s.cell.image g ⊆ (h.midLeft s).cell ∧ (h.midLeft s).label = s.label ∧
      ∀ t : SurfaceCell A, s.cell.image g ⊆ t.cell → t = h.midLeft s :=
  (exists_surfaceCell_of_end h.cone_left s).choose_spec

theorem midRight_spec (s : SurfaceCell C) :
    s.cell.image g ⊆ (h.midRight s).cell ∧ (h.midRight s).label = s.label ∧
      ∀ t : SurfaceCell B, s.cell.image g ⊆ t.cell → t = h.midRight s :=
  (exists_surfaceCell_of_end h.cone_right s).choose_spec

include h in
theorem card_image_mid (s : SurfaceCell C) : (s.cell.image g).card = 2 := by
  rw [card_image_of_injOn (h.injOn_mid.mono fun v hv => mem_vertices_of_mem s.mem_faces hv)]
  have := s.card_eq
  omega

include h in
theorem image_mid_injective {s s' : SurfaceCell C} (he : s.cell.image g = s'.cell.image g) :
    s = s' := by
  refine SurfaceCell.ext_cell (Finset.coe_injective ((h.injOn_mid.image_eq_image_iff ?_ ?_).1 ?_))
  · exact fun v hv => mem_vertices_of_mem s.mem_faces hv
  · exact fun v hv => mem_vertices_of_mem s'.mem_faces hv
  · rw [← coe_image, ← coe_image, he]

include h in
/-- An edge inside a surface that lies in both parts is one of the common surface. -/
theorem exists_mid_of_edge {e : Finset ℕ} {σ : SurfaceLabel k} (hA : e ∈ A.faces)
    (hB : e ∈ B.faces) (hc : e.card = 2) (hσ : K.label e = some ⟨2, σ⟩) :
    ∃ s : SurfaceCell C, s.cell.image g = e := by
  obtain ⟨r, hr, rfl⟩ := h.exists_common e hA hB
  refine ⟨SurfaceCell.mk r σ ?_ ?_, rfl⟩
  · rw [← h.label_mid_left r hr, ← h.sub_left.label_eq _ hA, hσ]
  · rw [card_image_of_injOn (h.injOn_mid.mono fun v hv => mem_vertices_of_mem hr hv)] at hc
    omega

include h in
/-- An edge with two triangles in the first part is not in the second. -/
theorem notMem_of_pair (q : SameStrata.EdgePair A) : q.1.2.2 ∉ B.faces := by
  intro hB
  obtain ⟨⟨t, t', e⟩, hc, ht, ht', ⟨σ, hσ⟩, hlt⟩ := q
  have hA : e ∈ A.faces := mem_faces.2 (by rw [hσ]; rfl)
  obtain ⟨s, rfl⟩ := h.exists_mid_of_edge hA hB hc ((h.sub_left.label_eq _ hA).trans hσ)
  obtain rfl : t = t' := ((h.midLeft_spec s).2.2 t ht).trans ((h.midLeft_spec s).2.2 t' ht').symm
  exact lt_irrefl _ hlt

include h in
/-- An edge with two triangles in the second part is not in the first. -/
theorem notMem_of_pair_right (q : SameStrata.EdgePair B) : q.1.2.2 ∉ A.faces := by
  intro hA
  obtain ⟨⟨t, t', e⟩, hc, ht, ht', ⟨σ, hσ⟩, hlt⟩ := q
  have hB : e ∈ B.faces := mem_faces.2 (by rw [hσ]; rfl)
  obtain ⟨s, rfl⟩ := h.exists_mid_of_edge hA hB hc ((h.sub_right.label_eq _ hB).trans hσ)
  obtain rfl : t = t' :=
    ((h.midRight_spec s).2.2 t ht).trans ((h.midRight_spec s).2.2 t' ht').symm
  exact lt_irrefl _ hlt

end IsGluing

/-- An edge with two triangles in a part of a split complex, in the whole. -/
def IsSplitComplex.edgePair {A B K : StratifiedComplex (trivialRTLabel k) 0}
    (h : IsSplitComplex A B K) (q : SameStrata.EdgePair A) : SameStrata.EdgePair K :=
  ⟨(h.surfaceCell q.1.1, h.surfaceCell q.1.2.1, q.1.2.2), q.2.1, q.2.2.1, q.2.2.2.1,
    q.2.2.2.2.1.imp fun _ hσ =>
      (h.sub_left.label_eq _ (mem_faces.2 (by rw [hσ]; rfl))).trans hσ,
    q.2.2.2.2.2⟩

theorem IsSplitComplex.edgePair_injective {A B K : StratifiedComplex (trivialRTLabel k) 0}
    (h : IsSplitComplex A B K) : Function.Injective h.edgePair := fun q q' he => by
  have h1 := congrArg (fun r : SameStrata.EdgePair K => r.1) he
  simp only [IsSplitComplex.edgePair, Prod.mk.injEq] at h1
  exact Subtype.ext (Prod.ext (h.surfaceCell_injective h1.1)
    (Prod.ext (h.surfaceCell_injective h1.2.1) h1.2.2))

namespace IsGluing

variable {A B K : StratifiedComplex (trivialRTLabel k) 0}
  {M C P : StratifiedComplex (trivialRTLabel k) 1} {fi g fo : ℕ → ℕ}
  (h : IsGluing A B K M C P fi g fo) {μ : ObjectMarking M} {ν : ObjectMarking C}
  {π : ObjectMarking P} (d : Decoration A fi g μ ν) (d' : Decoration B g fo ν π)

open Classical in
/-- An edge of the common surface with its two triangles. -/
def midPair (s : SurfaceCell C) : SameStrata.EdgePair K :=
  have hσ : K.label (s.cell.image g) = some ⟨2, s.label⟩ :=
    (h.sub_left.label_eq _ (h.image_mid_mem s.mem_faces).1).trans
      ((h.label_mid_left _ s.mem_faces).trans s.label_eq)
  if hlt : ((h.surfaceCell (h.midLeft s)).cell \ s.cell.image g).sum id <
      ((h.symm.surfaceCell (h.midRight s)).cell \ s.cell.image g).sum id then
    ⟨(h.surfaceCell (h.midLeft s), h.symm.surfaceCell (h.midRight s), s.cell.image g),
      h.card_image_mid s, (h.midLeft_spec s).1, (h.midRight_spec s).1, ⟨_, hσ⟩, hlt⟩
  else
    ⟨(h.symm.surfaceCell (h.midRight s), h.surfaceCell (h.midLeft s), s.cell.image g),
      h.card_image_mid s, (h.midRight_spec s).1, (h.midLeft_spec s).1, ⟨_, hσ⟩,
      lt_of_le_of_ne (not_lt.1 hlt) fun he => absurd (h.surfaceCell_bijective.1
        (a₁ := .inl (h.midLeft s)) (a₂ := .inr (h.midRight s))
        (SameStrata.cell_eq_of_sum_sdiff_eq (h.card_image_mid s) (h.midLeft_spec s).1
          (h.midRight_spec s).1 he.symm)) (by simp)⟩

theorem midPair_eq (s : SurfaceCell C) :
    (h.midPair s).1 =
        (h.surfaceCell (h.midLeft s), h.symm.surfaceCell (h.midRight s), s.cell.image g) ∨
      (h.midPair s).1 =
        (h.symm.surfaceCell (h.midRight s), h.surfaceCell (h.midLeft s), s.cell.image g) := by
  unfold midPair
  split_ifs
  exacts [.inl rfl, .inr rfl]

include h in
/-- The edges inside surfaces are those of the parts and of the common surface. -/
theorem edgePair_bijective :
    Function.Bijective (Sum.elim (Sum.elim h.edgePair h.symm.edgePair) h.midPair) := by
  have hd : ∀ (x : SurfaceCell A) (y : SurfaceCell B), h.surfaceCell x ≠ h.symm.surfaceCell y :=
    fun x y he => absurd (h.surfaceCell_bijective.1 (a₁ := .inl x) (a₂ := .inr y) he) (by simp)
  refine ⟨Function.Injective.sumElim (Function.Injective.sumElim h.edgePair_injective
    h.symm.edgePair_injective fun q q' he => hd _ _
      (congrArg (fun r : SameStrata.EdgePair K => r.1.1) he))
    (fun s s' he => h.image_mid_injective ?_) fun q s he => ?_, fun q => ?_⟩
  · have h1 := congrArg (fun r : SameStrata.EdgePair K => r.1.2.2) he
    rcases h.midPair_eq s with h₂ | h₂ <;> rcases h.midPair_eq s' with h₃ | h₃ <;>
      simpa [h₂, h₃] using h1
  · have h1 : _ = (h.midPair s).1.2.2 := congrArg (fun r : SameStrata.EdgePair K => r.1.2.2) he
    have hs : (h.midPair s).1.2.2 = s.cell.image g := by
      rcases h.midPair_eq s with h₂ | h₂ <;> rw [h₂]
    rcases q with q | q
    · exact h.notMem_of_pair q (h1.trans hs ▸ (h.image_mid_mem s.mem_faces).2)
    · exact h.notMem_of_pair_right q (h1.trans hs ▸ (h.image_mid_mem s.mem_faces).1)
  · obtain ⟨⟨t, t', e⟩, hc, ht, ht', ⟨σ, hσ⟩, hlt⟩ := q
    have hne : e.Nonempty := card_pos.1 (lt_of_lt_of_eq two_pos hc.symm)
    have cross : ∀ (x : SurfaceCell A) (y : SurfaceCell B), e ⊆ x.cell → e ⊆ y.cell →
        ∃ s, h.midLeft s = x ∧ h.midRight s = y ∧ s.cell.image g = e := fun x y hx hy => by
      obtain ⟨s, rfl⟩ := h.exists_mid_of_edge (A.isSome_of_subset x.mem_faces hx hne)
        (B.isSome_of_subset y.mem_faces hy hne) hc hσ
      exact ⟨s, ((h.midLeft_spec s).2.2 x hx).symm, ((h.midRight_spec s).2.2 y hy).symm, rfl⟩
    obtain ⟨x | x, rfl⟩ := h.surfaceCell_bijective.2 t <;>
      obtain ⟨y | y, rfl⟩ := h.surfaceCell_bijective.2 t'
    · exact ⟨.inl (.inl ⟨(x, y, e), hc, ht, ht', ⟨σ, (h.sub_left.label_eq _
        (A.isSome_of_subset x.mem_faces ht hne)).symm.trans hσ⟩, hlt⟩), rfl⟩
    · obtain ⟨s, rfl, rfl, rfl⟩ := cross x y ht ht'
      refine ⟨.inr s, Subtype.ext ?_⟩
      simp only [Sum.elim_inr, Sum.elim_inl, midPair]
      rw [dif_pos]
      exact hlt
    · obtain ⟨s, rfl, rfl, rfl⟩ := cross y x ht' ht
      refine ⟨.inr s, Subtype.ext ?_⟩
      simp only [Sum.elim_inr, Sum.elim_inl, midPair]
      rw [dif_neg]
      exact lt_asymm hlt
    · exact ⟨.inl (.inr ⟨(x, y, e), hc, ht, ht', ⟨σ, (h.sub_right.label_eq _
        (B.isSome_of_subset x.mem_faces ht hne)).symm.trans hσ⟩, hlt⟩), rfl⟩

/-- A vertex inside a line of the first part, in the whole. -/
def lineVertex (z : LineVertex A M C fi g) : LineVertex K M P fi fo :=
  ⟨z.1, (h.sub_left.label_eq _ (mem_faces.2 (by rw [z.2.1]; rfl))).trans z.2.1, z.2.2.1,
    h.not_mem_out (mem_faces.2 (by rw [z.2.1]; rfl))⟩

/-- A vertex inside a line of the second part, in the whole. -/
def lineVertexRight (z : LineVertex B C P g fo) : LineVertex K M P fi fo :=
  ⟨z.1, (h.sub_right.label_eq _ (mem_faces.2 (by rw [z.2.1]; rfl))).trans z.2.1,
    h.not_mem_in (mem_faces.2 (by rw [z.2.1]; rfl)), z.2.2.2⟩

/-- A point of the common surface as a vertex inside a line. -/
def midVertex (p : LineCell C) : LineVertex K M P fi fo :=
  have hp : ({g (endPoint p)} : Finset ℕ) = p.cell.image g := by
    rw [cell_eq_endPoint p, image_singleton]
  ⟨(g (endPoint p), p.label),
    (congrArg K.label hp).trans ((h.sub_left.label_eq _ (h.image_mid_mem p.mem_faces).1).trans
      ((h.label_mid_left _ p.mem_faces).trans p.label_eq)),
    hp ▸ h.not_mem_in (h.image_mid_mem p.mem_faces).2,
    hp ▸ h.not_mem_out (h.image_mid_mem p.mem_faces).1⟩

include h in
theorem lineVertex_notMem (z : LineVertex A M C fi g) : z.1.1 ∉ B.vertices := fun hB => by
  obtain ⟨r, hr, hrz⟩ := h.exists_common {z.1.1} (mem_faces.2 (by rw [z.2.1]; rfl)) hB
  exact z.2.2.2 ⟨r, hr, hrz⟩

include h in
theorem lineVertexRight_notMem (z : LineVertex B C P g fo) : z.1.1 ∉ A.vertices := fun hA => by
  obtain ⟨r, hr, hrz⟩ := h.exists_common {z.1.1} hA (mem_faces.2 (by rw [z.2.1]; rfl))
  exact z.2.2.1 ⟨r, hr, hrz⟩

include h in
/-- The vertices inside lines are those of the parts and the points of the common surface. -/
theorem lineVertex_bijective :
    Function.Bijective (Sum.elim (Sum.elim h.lineVertex h.lineVertexRight) h.midVertex) := by
  have hA : ∀ z : LineVertex A M C fi g, z.1.1 ∈ A.vertices := fun z =>
    mem_faces.2 (by rw [z.2.1]; rfl)
  have hB : ∀ z : LineVertex B C P g fo, z.1.1 ∈ B.vertices := fun z =>
    mem_faces.2 (by rw [z.2.1]; rfl)
  have hmid : ∀ p : LineCell C, g (endPoint p) ∈ A.vertices ∧ g (endPoint p) ∈ B.vertices :=
    fun p => h.mid_mem (mem_vertices_of_mem p.mem_faces
      (cell_eq_endPoint p ▸ mem_singleton_self _))
  refine ⟨Function.Injective.sumElim (Function.Injective.sumElim
    (fun z z' he => Subtype.ext (congrArg (fun w : LineVertex K M P fi fo => w.1) he))
    (fun z z' he => Subtype.ext (congrArg (fun w : LineVertex K M P fi fo => w.1) he))
    fun z z' he => ?_) (fun p p' he => ?_) fun z p he => ?_, fun z => ?_⟩
  · refine h.lineVertex_notMem z ?_
    rw [show z.1.1 = z'.1.1 from congrArg (fun w : LineVertex K M P fi fo => w.1.1) he]
    exact hB z'
  · have h1 : g (endPoint p) = g (endPoint p') :=
      congrArg (fun w : LineVertex K M P fi fo => w.1.1) he
    refine LineCell.ext_cell ?_
    rw [cell_eq_endPoint p, cell_eq_endPoint p', h.injOn_mid
      (mem_vertices_of_mem p.mem_faces (cell_eq_endPoint p ▸ mem_singleton_self _))
      (mem_vertices_of_mem p'.mem_faces (cell_eq_endPoint p' ▸ mem_singleton_self _)) h1]
  · have h1 : _ = g (endPoint p) := congrArg (fun w : LineVertex K M P fi fo => w.1.1) he
    rcases z with z | z
    · exact h.lineVertex_notMem z (h1 ▸ (hmid p).2)
    · exact h.lineVertexRight_notMem z (h1 ▸ (hmid p).1)
  · obtain ⟨⟨v, x⟩, hv, hi, ho⟩ := z
    rcases h.cover (mem_faces.2 (by rw [hv]; rfl) : {v} ∈ K.faces) with hvA | hvB
    · by_cases hg : {v} ∈ (·.image g) '' C.faces
      · obtain ⟨r, hr, hrv⟩ := hg
        simp only at hrv
        obtain ⟨a, ha⟩ := nonempty_of_mem_faces hr
        have haV := mem_vertices_of_mem hr ha
        obtain rfl : g a = v := mem_singleton.1 (hrv ▸ mem_image_of_mem g ha)
        let p : LineCell C := LineCell.mk {a} x (by
          rw [← h.label_mid_left _ haV, image_singleton, ← h.sub_left.label_eq _ hvA, hv])
          (by rw [card_singleton])
        have hp : endPoint p = a := (singleton_inj.1 (cell_eq_endPoint p)).symm
        exact ⟨.inr p, Subtype.ext (Prod.ext (congrArg g hp) rfl)⟩
      · exact ⟨.inl (.inl ⟨(v, x), (h.sub_left.label_eq _ hvA).symm.trans hv, hi, hg⟩), rfl⟩
    · by_cases hvA : {v} ∈ A.faces
      · obtain ⟨r, hr, hrv⟩ := h.exists_common _ hvA hvB
        obtain ⟨a, ha⟩ := nonempty_of_mem_faces hr
        have haV := mem_vertices_of_mem hr ha
        obtain rfl : g a = v := mem_singleton.1 (hrv ▸ mem_image_of_mem g ha)
        let p : LineCell C := LineCell.mk {a} x (by
          rw [← h.label_mid_left _ haV, image_singleton, ← h.sub_left.label_eq _ hvA, hv])
          (by rw [card_singleton])
        have hp : endPoint p = a := (singleton_inj.1 (cell_eq_endPoint p)).symm
        exact ⟨.inr p, Subtype.ext (Prod.ext (congrArg g hp) rfl)⟩
      · refine ⟨.inl (.inr ⟨(v, x), (h.sub_right.label_eq _ hvB).symm.trans hv, ?_, ho⟩), rfl⟩
        rintro ⟨r, hr, hrv⟩
        exact hvA (hrv ▸ (h.image_mid_mem hr).1)

end IsGluing

end DefectTQFT

end
