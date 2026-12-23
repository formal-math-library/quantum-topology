/-
Mates of crossings in a tetrahedron.
-/
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Steps
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Quadrant
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Normal
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset

/-!
# Mates of crossings

In a tetrahedron two curves of two reduced patterns cross twice or four times. Two crossings are
mates of each other. Four are paired through a shared edge: both curves meet it and the opposite
edge, and the mate of a crossing lies in the other triangle at the one of these edges in its
triangle.

## Main definitions

* `SmithConjecture.Exchange.curveAt`, `SmithConjecture.Exchange.mateFamily`,
  `SmithConjecture.Exchange.mate`: mates.

## Main results

* `SmithConjecture.Exchange.Setting.mate_mate`, `SmithConjecture.Exchange.Setting.mate_flip`:
  mates come in pairs, alike from both patterns.
-/

open Finset

noncomputable section

namespace SmithConjecture.Exchange

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P Q : K.Pattern}
  {t s : Finset V × ℤ → ℝ} {T F : Finset V} {C C' : Finset (Finset V × ℤ)} {x z : Finset V × ℤ}
  {c d : ArcPair V}

/-- An end that stands for its arc. -/
theorem exists_rep (hx : P.IsIncidence F x) :
    ∃ y, (F, y) ∈ P.arcs ∧ (x = y ∨ x = P.partner F y) := by
  by_cases h : (F, x) ∈ P.arcs
  · exact ⟨x, h, Or.inl rfl⟩
  · exact ⟨_, (Pattern.mem_arcs_partner_iff hx).2 h, Or.inr hx.partner_partner.symm⟩

open Classical in
/-- The curve of a pattern through a point of a tetrahedron. -/
def curveAt (P : K.Pattern) (T : Finset V) (x : Finset V × ℤ) : Finset (Finset V × ℤ) :=
  if h : T ∈ K.tets ∧ x ∈ P.ptsIn T then P.curve h.1 ⟨x, h.2⟩ else ∅

/-- The curve through a point is a curve and contains it. -/
theorem curveAt_spec (hT : T ∈ K.tets) (hx : x ∈ P.pts) (hxT : x.1 ⊆ T) :
    curveAt P T x ∈ P.curvesIn T ∧ x ∈ curveAt P T x := by
  have h : x ∈ P.ptsIn T := Finset.mem_filter.2 ⟨hx, hxT⟩
  rw [curveAt, dif_pos ⟨hT, h⟩]
  exact ⟨(Pattern.mem_curvesIn hT).2 ⟨_, rfl⟩, Pattern.self_mem_curve hT _⟩

/-- A curve is the curve through each of its points. -/
theorem curveAt_eq (hT : T ∈ K.tets) (hC : C ∈ P.curvesIn T) (hx : x ∈ C) :
    curveAt P T x = C :=
  have hcl := isClosedIn_of_mem hT hC
  have h := curveAt_spec hT (hcl.mem_pts x hx) (hcl.subset x hx)
  curves_eq_of_mem hT h.1 hC h.2 hx

/-- The crossings of the two curves through a crossing. -/
def mateFamily (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (T : Finset V) (c : ArcPair V) : Finset (ArcPair V) :=
  crossingsOn P t Q s T (curveAt P T c.2.1) (curveAt Q T c.2.2)

/-- The edges of a tetrahedron that two curves both meet. -/
def commonEdges (T : Finset V) (C C' : Finset (Finset V × ℤ)) : Finset (Finset V) :=
  {e ∈ T.powersetCard 2 | e ∈ C.image Prod.fst ∧ e ∈ C'.image Prod.fst}

/-- One edge out of a set. -/
def sharedEdge (S : Finset (Finset V)) : Finset V := if h : S.Nonempty then h.choose else ∅

/-- The relation of mates: other crossings of the same curves, for four crossings across the
shared edge or its opposite. -/
def IsMate (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (T : Finset V) (c d : ArcPair V) : Prop :=
  d ∈ mateFamily P t Q s T c ∧ d ≠ c ∧ ((mateFamily P t Q s T c).card = 4 →
    ∃ e, (e = sharedEdge (commonEdges T (curveAt P T c.2.1) (curveAt Q T c.2.2)) ∨
        e = T \ sharedEdge (commonEdges T (curveAt P T c.2.1) (curveAt Q T c.2.2))) ∧
      e ⊆ c.1 ∧ e ⊆ d.1)

open Classical in
/-- The mate of a crossing in a tetrahedron. -/
def mate (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (T : Finset V) (c : ArcPair V) : ArcPair V :=
  if h : ∃ d, IsMate P t Q s T c d then h.choose else c

/-- The curves at a crossing in a tetrahedron. -/
theorem curves_at (hT : T ∈ K.tets) (hc : c ∈ crossings P t Q s) (hcT : c.1 ⊆ T) :
    (curveAt P T c.2.1 ∈ P.curvesIn T ∧ c.2.1 ∈ curveAt P T c.2.1) ∧
      curveAt Q T c.2.2 ∈ Q.curvesIn T ∧ c.2.2 ∈ curveAt Q T c.2.2 :=
  have h := mem_crossings.1 hc
  ⟨curveAt_spec hT h.1.2.1 (h.1.2.2.trans hcT), curveAt_spec hT h.2.1.2.1 (h.2.1.2.2.trans hcT)⟩

/-- A crossing is in its family. -/
theorem mem_mateFamily_self (hT : T ∈ K.tets) (hc : c ∈ crossings P t Q s) (hcT : c.1 ⊆ T) :
    c ∈ mateFamily P t Q s T c :=
  Finset.mem_filter.2 ⟨hc, hcT, (curves_at hT hc hcT).1.2, (curves_at hT hc hcT).2.2⟩

/-- The members of a family have the same curves. -/
theorem curveAt_of_mem_mateFamily (hT : T ∈ K.tets) (hc : c ∈ crossings P t Q s) (hcT : c.1 ⊆ T)
    (hd : d ∈ mateFamily P t Q s T c) :
    curveAt P T d.2.1 = curveAt P T c.2.1 ∧ curveAt Q T d.2.2 = curveAt Q T c.2.2 :=
  have h := Finset.mem_filter.1 hd
  ⟨curveAt_eq hT (curves_at hT hc hcT).1.1 h.2.2.1,
    curveAt_eq hT (curves_at hT hc hcT).2.1 h.2.2.2⟩

/-- Two triangles of a tetrahedron contain an edge, and only one contains it and not its
opposite. -/
theorem subset_or_subset_sdiff {e : Finset V} (hT : T.card = 4) (hF : F ⊆ T) (hF3 : F.card = 3)
    (he : e ⊆ T) :
    (e ⊆ F ∧ ¬ T \ e ⊆ F) ∨ (¬ e ⊆ F ∧ T \ e ⊆ F) := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (T \ F).card = 1 by
    rw [Finset.card_sdiff_of_subset hF, hT, hF3])
  have key : ∀ u ∈ T, u ∈ F ↔ u ≠ v := fun u hu => by
    have := Finset.ext_iff.1 hv u
    simp only [Finset.mem_sdiff, hu, true_and, Finset.mem_singleton] at this
    rw [Ne, ← this, not_not]
  have hvT : v ∈ T := (Finset.mem_sdiff.1 (hv.symm ▸ Finset.mem_singleton_self v)).1
  have sub : ∀ {f : Finset V}, f ⊆ T → (f ⊆ F ↔ v ∉ f) := fun {f} hf =>
    ⟨fun h hvf => (key v hvT).1 (h hvf) rfl,
      fun h u hu => (key u (hf hu)).2 fun e => h (e ▸ hu)⟩
  rw [sub he, sub Finset.sdiff_subset]
  by_cases hve : v ∈ e <;> simp [hve, hvT]

/-- A curve with arcs in all four triangles has four points. -/
theorem card_eq_four (hR : P.IsReduced) (hT : T ∈ K.tets) (hC : C ∈ P.curvesIn T)
    (h : ∀ F ∈ T.powersetCard 3, (arcEnds P C F).Nonempty) : C.card = 4 := by
  have hcl := isClosedIn_of_mem hT hC
  have h4 := K.card_of_mem T hT
  have hrim : ∀ F ∈ T.powersetCard 3, {w ∈ C | w.1 ⊆ F}.card = 2 := by
    intro F hF
    obtain ⟨hFT, hF3⟩ := Finset.mem_powersetCard.1 hF
    have hFt : F ∈ K.triangles := K.mem_triangles.2 ⟨T, hT, hFT, hF3⟩
    obtain ⟨x, hx⟩ := h F hF
    obtain ⟨hxC, hxa⟩ := mem_arcEnds.1 hx
    have hi := isIncidence_of_mem_arcs hxa
    refine Finset.card_eq_two.2 ⟨x, P.partner F x, hi.partner_ne.symm, Finset.ext fun w => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, hwF⟩
      obtain ⟨y, hy, e⟩ := exists_rep (P := P) ⟨hFt, hcl.mem_pts w hw, hwF⟩
      have iy := isIncidence_of_mem_arcs hy
      have hyC : y ∈ C := by
        rcases e with rfl | e
        · exact hw
        · rw [e] at hw
          simpa [iy.partner_partner] using
            hcl.partner_mem _ hw F (Finset.mem_filter.2 ⟨hFt, iy.partner.2.2⟩) hFT
      rwa [eq_of_mem_arcEnds hR hT hC hFT hx (mem_arcEnds.2 ⟨hyC, hy⟩)]
    · rintro (rfl | rfl)
      exacts [⟨hxC, hi.2.2⟩, ⟨hcl.partner_mem x hxC F (Finset.mem_filter.2 ⟨hFt, hi.2.2⟩) hFT,
        hi.partner.2.2⟩]
  have h₁ := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (r := fun (F : Finset V) (w : Finset V × ℤ) => w.1 ⊆ F) (s := T.powersetCard 3) (t := C)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h₁
  rw [Finset.sum_congr rfl hrim, Finset.sum_const, Finset.card_powersetCard, h4,
    Finset.sum_congr rfl (g := fun _ => 2) fun w hw => ?_, Finset.sum_const] at h₁
  · simp at h₁
    omega
  · rw [← sum_trianglesAt_in (Finset.mem_filter.2 ⟨hT, hcl.subset w hw⟩)
      (P.card_fst (hcl.mem_pts w hw))]
    refine congrArg Finset.card (Finset.ext fun F => ?_)
    simp only [Finset.mem_filter, Finset.mem_powersetCard, TetraComplex.trianglesAt]
    exact ⟨fun h => ⟨⟨K.mem_triangles.2 ⟨T, hT, h.1.1, h.1.2⟩, h.2⟩, h.1.1⟩,
      fun h => ⟨⟨h.2, card_of_mem_triangles h.1.1⟩, h.1.2⟩⟩

/-- A curve of four points cuts off two vertices and meets the edges separating them. -/
theorem curvePart_of_card_four (hR : P.IsReduced) (hT : T ∈ K.tets) (hC : C ∈ P.curvesIn T)
    (h : C.card = 4) :
    (Pattern.curvePart T C).card = 2 ∧ ∀ e ⊆ T, e.card = 2 →
      (e ∈ C.image Prod.fst ↔ (Pattern.curvePart T C ∩ e).card = 1) := by
  obtain ⟨y, rfl⟩ := (Pattern.mem_curvesIn hT).1 hC
  have meets : ∀ e ⊆ T, e.card = 2 → (e ∈ (P.curve hT y).image Prod.fst ↔
      (Pattern.curvePart T (P.curve hT y) ∩ e).card = 1) := by
    intro e he he2
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 he2
    have hp : p ∈ T := he (by simp)
    have hq : q ∈ T := he (by simp)
    rw [Pattern.separates_curvePart_iff _ hp hq hpq, ← hR.exists_mem_curve_iff hT y hp hq hpq,
      Finset.mem_image]
  refine ⟨?_, meets⟩
  rcases (Finset.mem_filter.1 (hR.curvePart_mem hT y)).2 with h1 | h2
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h1
    have hcl := Pattern.isClosedIn_curve (P := P) hT y
    have hle : (P.curve hT y).card ≤ ((T.erase v).image fun u => ({v, u} : Finset V)).card := by
      rw [← Finset.card_image_of_injOn (s := P.curve hT y) (f := Prod.fst) fun a ha b hb e =>
        eq_of_mem_curve hR hT hC ha hb e]
      refine Finset.card_le_card fun e he => ?_
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 he
      have hw2 := P.card_fst (hcl.mem_pts w hw)
      have hm := (meets w.1 (hcl.subset w hw) hw2).1 (Finset.mem_image_of_mem _ hw)
      obtain ⟨u, u', huu, e'⟩ := Finset.card_eq_two.1 hw2
      rw [hv, e', card_inter_pair_eq_one huu] at hm
      simp only [Finset.mem_singleton] at hm
      have hsub := hcl.subset w hw
      rw [e'] at hsub ⊢
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
      refine Finset.mem_image.2 ?_
      by_cases hu : u = v
      · exact ⟨u', Finset.mem_erase.2 ⟨fun e => huu (hu.trans e.symm), hsub.2⟩, by rw [hu]⟩
      · have hu' : u' = v := by tauto
        exact ⟨u, Finset.mem_erase.2 ⟨hu, hsub.1⟩, by rw [hu', Finset.pair_comm]⟩
    have hvT : v ∈ T := Finset.mem_powerset.1 (Finset.mem_filter.1 (hR.curvePart_mem hT y)).1
      (hv ▸ Finset.mem_singleton_self v)
    have := hle.trans Finset.card_image_le
    rw [h, Finset.card_erase_of_mem hvT, K.card_of_mem T hT] at this
    omega
  · exact h2.1

/-- Two curves of four points of one pattern meet the same edges. -/
theorem meets_eq_of_card_four (hR : P.IsReduced) (hT : T ∈ K.tets) (hC : C ∈ P.curvesIn T)
    (hC' : C' ∈ P.curvesIn T) (h : C.card = 4) (h' : C'.card = 4) :
    ∀ e ∈ T.powersetCard 2, e ∈ C.image Prod.fst ↔ e ∈ C'.image Prod.fst := by
  classical
  obtain ⟨hU, hm⟩ := curvePart_of_card_four hR hT hC h
  obtain ⟨hW, hm'⟩ := curvePart_of_card_four hR hT hC' h'
  have mem : ∀ {D}, D ∈ P.curvesIn T → Pattern.curvePart T D ∈ discParts T ∧
      P.coord T (Pattern.curvePart T D) ≠ 0 := fun {D} hD => by
    obtain ⟨y, rfl⟩ := (Pattern.mem_curvesIn hT).1 hD
    exact ⟨hR.curvePart_mem hT y, Finset.card_ne_zero.2 ⟨_, Finset.mem_filter.2 ⟨hD, rfl⟩⟩⟩
  intro e he
  obtain ⟨he, he2⟩ := Finset.mem_powersetCard.1 he
  rw [hm e he he2, hm' e he he2,
    hR.coord_quad hT (mem hC).1 (mem hC').1 hU hW (mem hC).2 (mem hC').2]

/-- A family has two or four crossings; if four, one in each triangle. -/
theorem Setting.card_mateFamily (h : Setting P t Q s) (hT : T ∈ K.tets)
    (hc : c ∈ crossings P t Q s) (hcT : c.1 ⊆ T) :
    ((mateFamily P t Q s T c).card = 2 ∨ (mateFamily P t Q s T c).card = 4) ∧
      ((mateFamily P t Q s T c).card = 4 →
        (curveAt P T c.2.1).card = 4 ∧ (curveAt Q T c.2.2).card = 4 ∧
          ∀ F ∈ T.powersetCard 3, ∃ d ∈ mateFamily P t Q s T c, d.1 = F) := by
  classical
  obtain ⟨⟨hC, -⟩, hC', -⟩ := curves_at hT hc hcT
  set S := mateFamily P t Q s T c with hS
  have hinj : Set.InjOn Prod.fst (S : Set (ArcPair V)) := fun a ha b hb e =>
    h.crossingsOn_inj hT hC hC' ha hb e
  have hsub : S.image Prod.fst ⊆ T.powersetCard 3 := by
    intro F hF
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hF
    obtain ⟨hd, hdT, -⟩ := Finset.mem_filter.1 hd
    exact Finset.mem_powersetCard.2 ⟨hdT, card_of_mem_triangles (mem_crossings.1 hd).1.1⟩
  have h4 : (T.powersetCard 3).card = 4 := by
    rw [Finset.card_powersetCard, K.card_of_mem T hT]
    rfl
  have hle : S.card ≤ 4 := by
    rw [← Finset.card_image_of_injOn hinj, ← h4]
    exact Finset.card_le_card hsub
  have hpos : 0 < S.card := Finset.card_pos.2 ⟨c, mem_mateFamily_self hT hc hcT⟩
  obtain ⟨k, hk⟩ := ZMod.natCast_eq_zero_iff_even.1
    (show (S.card : ZMod 2) = 0 from h.even_crossingsOn hT hC hC')
  refine ⟨by omega, fun e => ?_⟩
  have hall := Finset.eq_of_subset_of_card_le hsub
    (by rw [h4, Finset.card_image_of_injOn hinj, e])
  have face : ∀ F ∈ T.powersetCard 3, ∃ d ∈ S, d.1 = F := fun F hF =>
    Finset.mem_image.1 (hall.symm ▸ hF)
  refine ⟨card_eq_four h.left_reduced hT hC fun F hF => ?_,
    card_eq_four h.right_reduced hT hC' fun F hF => ?_, face⟩ <;>
    obtain ⟨d, hd, rfl⟩ := face F hF <;> obtain ⟨hd, -, h₁, h₂⟩ := Finset.mem_filter.1 hd <;>
    obtain ⟨-, -, a₁, a₂, -⟩ := mem_crossings.1 hd
  exacts [⟨_, mem_arcEnds.2 ⟨h₁, a₁⟩⟩, ⟨_, mem_arcEnds.2 ⟨h₂, a₂⟩⟩]

/-- Two curves of four points meet a common edge and its opposite. -/
theorem sharedEdge_spec (hR : P.IsReduced) (hR' : Q.IsReduced) (hT : T ∈ K.tets)
    (hC : C ∈ P.curvesIn T) (hC' : C' ∈ Q.curvesIn T) (h : C.card = 4) (h' : C'.card = 4) :
    sharedEdge (commonEdges T C C') ⊆ T ∧ (sharedEdge (commonEdges T C C')).card = 2 ∧
      ∀ e, e = sharedEdge (commonEdges T C C') ∨ e = T \ sharedEdge (commonEdges T C C') →
        e ⊆ T ∧ e.card = 2 ∧ e ∈ C.image Prod.fst ∧ e ∈ C'.image Prod.fst := by
  classical
  have img : ∀ {R : K.Pattern} {D}, R.IsReduced → D ∈ R.curvesIn T →
      (D.image Prod.fst).card = D.card ∧ D.image Prod.fst ⊆ T.powersetCard 2 := by
    intro R D hRr hD
    have hcl := isClosedIn_of_mem hT hD
    exact ⟨Finset.card_image_of_injOn fun a ha b hb e => eq_of_mem_curve hRr hT hD ha hb e,
      Finset.image_subset_iff.2 fun w hw => Finset.mem_powersetCard.2
        ⟨hcl.subset w hw, R.card_fst (hcl.mem_pts w hw)⟩⟩
  obtain ⟨i₁, j₁⟩ := img hR hC
  obtain ⟨i₂, j₂⟩ := img hR' hC'
  have hne : (commonEdges T C C').Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    have hd : Disjoint (C.image Prod.fst) (C'.image Prod.fst) := Finset.disjoint_left.2
      fun e he he' => Finset.notMem_empty e (hn ▸ Finset.mem_filter.2 ⟨j₁ he, he, he'⟩)
    have := Finset.card_le_card (Finset.union_subset j₁ j₂)
    rw [Finset.card_union_of_disjoint hd, i₁, i₂, h, h', Finset.card_powersetCard,
      K.card_of_mem T hT] at this
    simp [Nat.choose] at this
  have hmem : sharedEdge (commonEdges T C C') ∈ commonEdges T C C' := by
    rw [sharedEdge, dif_pos hne]
    exact hne.choose_spec
  set e₀ := sharedEdge (commonEdges T C C')
  obtain ⟨he, m₁, m₂⟩ := Finset.mem_filter.1 hmem
  obtain ⟨he, he2⟩ := Finset.mem_powersetCard.1 he
  have opp : (T \ e₀).card = 2 := by
    rw [Finset.card_sdiff_of_subset he, K.card_of_mem T hT, he2]
  have op : ∀ {R : K.Pattern} {D}, R.IsReduced → D ∈ R.curvesIn T → D.card = 4 →
      e₀ ∈ D.image Prod.fst → T \ e₀ ∈ D.image Prod.fst := by
    intro R D hRr hD hD4 hm
    obtain ⟨hU, hiff⟩ := curvePart_of_card_four hRr hT hD hD4
    rw [hiff _ he he2] at hm
    rw [hiff _ Finset.sdiff_subset opp]
    have hUT : Pattern.curvePart T D ⊆ T := by
      unfold Pattern.curvePart
      split_ifs
      exacts [Finset.sdiff_subset, Finset.filter_subset _ _]
    have := Finset.card_sdiff_add_card_inter (Pattern.curvePart T D) e₀
    have e' : Pattern.curvePart T D ∩ (T \ e₀) = Pattern.curvePart T D \ e₀ := by
      rw [← Finset.inter_sdiff_assoc, Finset.inter_eq_left.2 hUT]
    rw [e']
    omega
  refine ⟨he, he2, ?_⟩
  rintro e (rfl | rfl)
  exacts [⟨he, he2, m₁, m₂⟩,
    ⟨Finset.sdiff_subset, opp, op hR hC h m₁, op hR' hC' h' m₂⟩]

/-- Mates are mates of each other. -/
theorem IsMate.symm (hT : T ∈ K.tets) (hc : c ∈ crossings P t Q s) (hcT : c.1 ⊆ T)
    (hd : IsMate P t Q s T c d) : IsMate P t Q s T d c := by
  obtain ⟨hm, hne, hh⟩ := hd
  obtain ⟨e₁, e₂⟩ := curveAt_of_mem_mateFamily hT hc hcT hm
  have hfam : mateFamily P t Q s T d = mateFamily P t Q s T c := by rw [mateFamily, e₁, e₂]; rfl
  refine ⟨hfam ▸ mem_mateFamily_self hT hc hcT, hne.symm, fun h4 => ?_⟩
  obtain ⟨e, he, h₁, h₂⟩ := hh (hfam ▸ h4)
  exact ⟨e, by rw [e₁, e₂]; exact he, h₂, h₁⟩

/-- Every crossing has exactly one mate in every tetrahedron at it. -/
theorem Setting.existsUnique_mate (h : Setting P t Q s) (hT : T ∈ K.tets)
    (hc : c ∈ crossings P t Q s) (hcT : c.1 ⊆ T) : ∃! d, IsMate P t Q s T c d := by
  classical
  have hself := mem_mateFamily_self hT hc hcT
  obtain ⟨⟨hC, -⟩, hC', -⟩ := curves_at hT hc hcT
  obtain ⟨hcard, hfour⟩ := h.card_mateFamily hT hc hcT
  rcases hcard with h2 | h4
  · obtain ⟨d, hd⟩ := Finset.card_eq_one.1 (show ((mateFamily P t Q s T c).erase c).card = 1 by
      rw [Finset.card_erase_of_mem hself, h2])
    have hd' : d ∈ (mateFamily P t Q s T c).erase c := hd.symm ▸ Finset.mem_singleton_self d
    refine ⟨d, ⟨Finset.mem_of_mem_erase hd', Finset.ne_of_mem_erase hd', fun e => by omega⟩,
      fun d' hd'' => Finset.mem_singleton.1 (hd ▸ Finset.mem_erase.2 ⟨hd''.2.1, hd''.1⟩)⟩
  obtain ⟨k₁, k₂, face⟩ := hfour h4
  obtain ⟨he, he2, hedge⟩ := sharedEdge_spec h.left_reduced h.right_reduced hT hC hC' k₁ k₂
  set e₀ := sharedEdge (commonEdges T (curveAt P T c.2.1) (curveAt Q T c.2.2))
  have hc3 := card_of_mem_triangles (mem_crossings.1 hc).1.1
  obtain ⟨e, heT, hec, honly⟩ : ∃ e, (e = e₀ ∨ e = T \ e₀) ∧ e ⊆ c.1 ∧
      ∀ f, f = e₀ ∨ f = T \ e₀ → f ⊆ c.1 → f = e := by
    rcases subset_or_subset_sdiff (K.card_of_mem T hT) hcT hc3 he with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨e₀, Or.inl rfl, a, fun f hf hfc => hf.resolve_right fun e => b (e ▸ hfc)⟩
    · exact ⟨T \ e₀, Or.inr rfl, b, fun f hf hfc => hf.resolve_left fun e => a (e ▸ hfc)⟩
  obtain ⟨hesub, he2', -⟩ := hedge e heT
  have two := sum_trianglesAt_in (Finset.mem_filter.2 ⟨hT, hesub⟩) he2'
  have hcin : c.1 ∈ {F ∈ K.trianglesAt e | F ⊆ T} :=
    Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(mem_crossings.1 hc).1.1, hec⟩, hcT⟩
  obtain ⟨G, hG⟩ := Finset.card_eq_one.1
    (show ({F ∈ K.trianglesAt e | F ⊆ T}.erase c.1).card = 1 by
      rw [Finset.card_erase_of_mem hcin, two])
  obtain ⟨hGne, hG'⟩ := Finset.mem_erase.1
    (show G ∈ {F ∈ K.trianglesAt e | F ⊆ T}.erase c.1 from hG.symm ▸ Finset.mem_singleton_self G)
  obtain ⟨hGe, hGT⟩ := Finset.mem_filter.1 hG'
  obtain ⟨hGtri, hGsub⟩ := Finset.mem_filter.1 hGe
  obtain ⟨d, hd, hdG⟩ := face G (Finset.mem_powersetCard.2 ⟨hGT, card_of_mem_triangles hGtri⟩)
  refine ⟨d, ⟨hd, fun e => hGne (hdG.symm.trans (congrArg Prod.fst e)), fun _ => ⟨e, heT, hec,
    hdG.symm ▸ hGsub⟩⟩, fun d' hd' => ?_⟩
  obtain ⟨hm, hne, hh⟩ := hd'
  obtain ⟨f, hf, hfc, hfd⟩ := hh h4
  have hinj := fun {a b} => h.crossingsOn_inj hT hC hC' (c := a) (c' := b)
  refine hinj hm hd ?_
  rw [hdG]
  refine Finset.mem_singleton.1 (hG ▸ Finset.mem_erase.2 ⟨fun e => hne (hinj hm hself e),
    Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(mem_crossings.1 (Finset.mem_filter.1 hm).1).1.1,
      honly f hf hfc ▸ hfd⟩, (Finset.mem_filter.1 hm).2.1⟩⟩)

/-- The mate is a mate. -/
theorem Setting.mate_spec (h : Setting P t Q s) (hT : T ∈ K.tets) (hc : c ∈ crossings P t Q s)
    (hcT : c.1 ⊆ T) : IsMate P t Q s T c (mate P t Q s T c) := by
  rw [mate, dif_pos (h.existsUnique_mate hT hc hcT).exists]
  exact (h.existsUnique_mate hT hc hcT).exists.choose_spec

/-- A mate is the mate. -/
theorem Setting.eq_mate (h : Setting P t Q s) (hT : T ∈ K.tets) (hc : c ∈ crossings P t Q s)
    (hcT : c.1 ⊆ T) (hd : IsMate P t Q s T c d) : d = mate P t Q s T c :=
  (h.existsUnique_mate hT hc hcT).unique hd (h.mate_spec hT hc hcT)

/-- The mate is a crossing in the same tetrahedron of the same curves. -/
theorem Setting.mate_mem (h : Setting P t Q s) (hT : T ∈ K.tets) (hc : c ∈ crossings P t Q s)
    (hcT : c.1 ⊆ T) :
    mate P t Q s T c ∈ crossings P t Q s ∧ (mate P t Q s T c).1 ⊆ T ∧ mate P t Q s T c ≠ c ∧
      curveAt P T (mate P t Q s T c).2.1 = curveAt P T c.2.1 :=
  have hm := h.mate_spec hT hc hcT
  ⟨(Finset.mem_filter.1 hm.1).1, (Finset.mem_filter.1 hm.1).2.1, hm.2.1,
    (curveAt_of_mem_mateFamily hT hc hcT hm.1).1⟩

/-- **Mates come in pairs.** -/
theorem Setting.mate_mate (h : Setting P t Q s) (hT : T ∈ K.tets) (hc : c ∈ crossings P t Q s)
    (hcT : c.1 ⊆ T) : mate P t Q s T (mate P t Q s T c) = c :=
  have hm := h.mate_mem hT hc hcT
  (h.eq_mate hT hm.1 hm.2.1 ((h.mate_spec hT hc hcT).symm hT hc hcT)).symm

/-- **Mates are alike from both patterns.** -/
theorem Setting.mate_flip (h : Setting P t Q s) (hT : T ∈ K.tets) (hc : c ∈ crossings P t Q s)
    (hcT : c.1 ⊆ T) : mate Q s P t T (flipPair c) = flipPair (mate P t Q s T c) := by
  refine (h.symm.eq_mate hT (h.flipPair_mem_crossings.2 hc) hcT ?_).symm
  obtain ⟨hm, hne, hh⟩ := h.mate_spec hT hc hcT
  have hflip : Function.Injective (flipPair (V := V)) := fun a b e => by
    simpa [flipPair] using congrArg flipPair e
  have hfam : mateFamily Q s P t T (flipPair c) =
      (mateFamily P t Q s T c).image flipPair := by
    ext d
    simp only [mateFamily, crossingsOn, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      exact ⟨flipPair d, ⟨h.symm.flipPair_mem_crossings.2 h₁, h₂, h₄, h₃⟩, rfl⟩
    · rintro ⟨a, ⟨h₁, h₂, h₃, h₄⟩, rfl⟩
      exact ⟨h.flipPair_mem_crossings.2 h₁, h₂, h₄, h₃⟩
  refine ⟨hfam ▸ Finset.mem_image_of_mem _ hm, fun e => hne (hflip e), fun h4 => ?_⟩
  rw [hfam, Finset.card_image_of_injective _ hflip] at h4
  obtain ⟨e, he, h₁, h₂⟩ := hh h4
  have hcomm : commonEdges T (curveAt Q T c.2.2) (curveAt P T c.2.1) =
      commonEdges T (curveAt P T c.2.1) (curveAt Q T c.2.2) :=
    Finset.filter_congr fun _ _ => and_comm
  exact ⟨e, by simp only [flipPair, hcomm]; exact he, h₁, h₂⟩

end SmithConjecture.Exchange
