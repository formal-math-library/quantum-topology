/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Farey.CuspModel
import Canon.Lemmas.Cluster.Farey.LabelledChart

/-!
# The chart of a triangulated surface and the pairs with the variable of an edge

The table of the sides of a triangulated surface gives a chart, and every lift of the table to a
Farey set has a cusp model.  A pair of tagged cusps whose variable is that of an edge is a lifted
edge, and a notched end of it is a cusp with one corner only, inside a self-folded triangle: the
integer length of any other pair is at least two.

## Main definitions

* `Cluster.Farey.partner`: the side glued to a side, or the side itself on the boundary.
* `Cluster.Farey.sideChart`: the chart of a table of sides with labelled inner edges.

## Main results

* `Cluster.Farey.exists_cuspModel`: every lift has a cusp model.
* `Cluster.Farey.CuspModel.label_eq_of_period_eq_one`: a cusp with one corner is enclosed.
-/

namespace Cluster.Farey

open ClusterAlgebra FareySet FareySet.IdealTriangulation FareySet.Development

section Table

variable {F κ ι : Type*} (side : F → Fin 3 → κ)

open Classical in
/-- The side glued to a side; a side on the boundary is its own partner. -/
noncomputable def partner (a : F × Fin 3) : F × Fin 3 :=
  if h : ∃ b, Glued side a b then h.choose else a

variable {side}

/-- A glued side is the partner. -/
theorem partner_eq_of_glued (hs : Surface.SideLeTwo side) {a b : F × Fin 3} (h : Glued side a b) :
    partner side a = b := by
  have h' : ∃ b, Glued side a b := ⟨b, h⟩
  rw [partner, dif_pos h']
  exact h'.choose_spec.eq_of_glued hs h

/-- The partner of the partner is the side itself. -/
theorem partner_partner (hs : Surface.SideLeTwo side) (a : F × Fin 3) :
    partner side (partner side a) = a := by
  by_cases h : ∃ b, Glued side a b
  · obtain ⟨b, hb⟩ := h
    rw [partner_eq_of_glued hs hb, partner_eq_of_glued hs hb.symm]
  · rw [show partner side a = a from dif_neg h]
    exact dif_neg h

/-- The partner has the same label. -/
theorem side_partner (a : F × Fin 3) :
    side (partner side a).1 (partner side a).2 = side a.1 a.2 := by
  by_cases h : ∃ b, Glued side a b
  · rw [partner, dif_pos h]
    exact h.choose_spec.1.symm
  · rw [partner, dif_neg h]

/-- The chart of a table of sides: the inner labels, those sent to some index by `edge`, carry
the variables and coefficients. -/
noncomputable def sideChart (hs : Surface.SideLeTwo side) (edge : κ → Option ι) :
    Chart (F × Fin 3) (RationalFunctions (ι ⊕ ι)) :=
  Chart.ofEdges next (partner side) next_next_next (partner_partner hs)
    (fun a => edge (side a.1 a.2)) fun a => congrArg edge (side_partner a)

/-- A cusp with one corner is the corner of a self-folded triangle between its folded sides. -/
theorem side_eq_of_period_sideChart_eq_one (hs : Surface.SideLeTwo side) (edge : κ → Option ι)
    {a : F × Fin 3} (h : (sideChart hs edge).period a = 1) :
    side a.1 (a.2 + 1) = side a.1 a.2 := by
  have hfix : partner side (next a) = a := by
    have := (sideChart hs edge).dest_wordPow_period a
    rw [h] at this
    simpa [wordPow, turn, Chart.dest, sideChart, Chart.ofEdges] using this
  have := side_partner (side := side) (next a)
  rw [hfix] at this
  exact this.symm

end Table

/-- **Every lift of a table of sides has a cusp model** for the chart of the table. -/
theorem exists_cuspModel {n : ℕ} {κ ι : Type*} {side : Fin n → Fin 3 → κ}
    (hs : Surface.SideLeTwo side) (edge : κ → Option ι)
    (hconn : ∀ f g, Relation.ReflTransGen (Surface.FaceLinked side) f g)
    {G C : Type*} [Group G] [CircularOrder C] [MulAction G C] [IsFareyAction G C]
    {label : Sym2 C → Option κ} {π : C × C × C → Fin n × Fin 3} (hT : IsLabelling G label)
    (hπ : IsCornerMap G label side π) :
    Nonempty (CuspModel (sideChart hs edge) G label π) := by
  obtain ⟨v, x, y, h⟩ := hT.exists_isCorner
  obtain ⟨word, h1, h2, h3, h4⟩ := (sideChart hs edge).exists_cuspWord (fun _ => rfl)
    (fun _ _ h => partner_eq_of_glued hs h) hs hconn hT hπ (π (v, x, y))
  exact ⟨⟨π (v, x, y), word, h1, h2, h3, h4⟩⟩

namespace CuspModel

variable {D L : Type*} [Field L] {H : Chart D L} {G C κ : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {label : Sym2 C → Option κ} {π : C × C × C → D} (M : CuspModel H G label π)
  [Finite D]

/-- The plain ends of a lifted edge have determinant of absolute value one. -/
theorem natAbs_intLength_edge (hT : IsLabelling G label) {a b : C}
    (h : (label s(a, b)).isSome) :
    (H.intLength M.base (M.tagged (a, false)) (M.tagged (b, false))).natAbs = 1 := by
  suffices key : ∀ v x y, IsCorner label v x y →
      (H.intLength M.base (M.tagged (v, false)) (M.tagged (x, false))).natAbs = 1 by
    obtain ⟨z, hz | hz⟩ := hT.exists_isCorner_of_isSome h
    · exact key _ _ _ hz
    · rw [H.natAbs_intLength_comm]
      exact key _ _ _ hz
  intro v x y hc
  obtain ⟨w, -, h0, h1, -⟩ := M.exists_corner_word v x y hc
  obtain ⟨-, hside⟩ := H.exists_length_side M.base w
  have hv : Chart.SameTagged ⟨w ++ [.glue], false⟩ (M.tagged (v, false)) := by
    refine ⟨?_, rfl⟩
    have := actInt_linear w (-1) 0 (1, 0) (1, 0)
    simp only [tagged, actInt_append]
    simp [actInt] at this ⊢
    rw [this]
    simp only [det₂] at h0 ⊢
    linear_combination -h0
  have hx : Chart.SameTagged ⟨w, false⟩ (M.tagged (x, false)) := ⟨h1, rfl⟩
  obtain ⟨ε, hε, _, -, he⟩ := hv.exists_length_eq (C := H) M.base
  obtain ⟨δ, hδ, _, -, hd⟩ := hx.exists_length_eq (C := H) M.base
  rw [(he _).2, Int.natAbs_mul, H.natAbs_intLength_comm, (hd _).2, Int.natAbs_mul,
    H.natAbs_intLength_comm, hside]
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> rfl

/-- The number of corners around a cusp may be read at any of them. -/
theorem period_corner {v x y : C} (hc : IsCorner label v x y) :
    H.period (π (v, x, y)) = H.period (H.dest M.base (M.word x)) := by
  obtain ⟨w, hw, -, h1, -⟩ := M.exists_corner_word v x y hc
  have key : ∀ p q : Tagged, Chart.SameTagged p q → H.mult M.base p ∣ H.mult M.base q := by
    intro p q hpq
    obtain ⟨ε, hε, m, -, -, hi⟩ := hpq.exists_vec_eq (C := H) M.base
    refine ⟨-(ε * det₂ (actInt p.word (0, 1)) (actInt q.word (1, 0))), ?_⟩
    rw [H.intVec_eq, H.intVec_eq, Prod.mk.injEq] at hi
    have hd := det₂_actInt q.word (0, 1) (1, 0)
    simp only [det₂] at hd ⊢
    linear_combination (actInt q.word (1, 0)).1 * hi.2 - (actInt q.word (1, 0)).2 * hi.1 +
      H.mult M.base q * hd
  have hs : Chart.SameTagged ⟨w, true⟩ (M.tagged (x, true)) := ⟨h1, rfl⟩
  have h := Int.dvd_antisymm (H.mult_pos M.base _).le (H.mult_pos M.base _).le (key _ _ hs)
    (key _ _ hs.symm)
  simpa [Chart.mult, tagged, hw] using h

/-- A pair of tagged cusps with integer length one is a lifted edge, and a notched end of it has
one corner. -/
theorem isSome_label_of_natAbs_intLength (hT : IsLabelling G label) {p q : C × Bool}
    (hne : p.1 ≠ q.1) (h : (H.intLength M.base (M.tagged p) (M.tagged q)).natAbs = 1) :
    (label s(p.1, q.1)).isSome ∧
      (p.2 = true → H.period (H.dest M.base (M.word p.1)) = 1) ∧
      (q.2 = true → H.period (H.dest M.base (M.word q.1)) = 1) := by
  have hfactor : (H.mult M.base (M.tagged p)).natAbs * (H.mult M.base (M.tagged q)).natAbs *
      (det₂ (actInt (M.word p.1) (0, 1)) (actInt (M.word q.1) (0, 1))).natAbs = 1 := by
    rw [← h, ← Int.natAbs_mul, ← Int.natAbs_mul, Chart.intLength, H.intVec_eq, H.intVec_eq]
    simp only [det₂, tagged]
    ring_nf
  obtain ⟨hpq, -⟩ := mul_eq_one.1 hfactor
  obtain ⟨hp, hq⟩ := mul_eq_one.1 hpq
  have hone : ∀ r : C × Bool, (H.mult M.base (M.tagged r)).natAbs = 1 → r.2 = true →
      H.period (H.dest M.base (M.word r.1)) = 1 := by
    intro r hr hr2
    simpa [Chart.mult, tagged, hr2] using hr
  refine ⟨?_, hone p hp, hone q hq⟩
  by_contra hno
  rw [Option.not_isSome_iff_eq_none] at hno
  obtain ⟨t, ht, hcr⟩ := hT.exists_crosses s(p.1, q.1) (by simpa using hne) hno
  induction t using Sym2.ind with
  | _ a b =>
    have key : ∀ a b, (label s(a, b)).isSome → sbtw p.1 a q.1 → sbtw q.1 b p.1 → False := by
      intro a b hab h1 h2
      have hpl := H.natAbs_plucker (M.crosses (p := p) (q := (a, false)) (r := q)
        (s := (b, false)) h1 h2)
      rw [h, M.natAbs_intLength_edge hT hab] at hpl
      have hpos : ∀ u v : C × Bool, u.1 ≠ v.1 →
          0 < (H.intLength M.base (M.tagged u) (M.tagged v)).natAbs := fun u v huv =>
        Int.natAbs_pos.2 (H.intLength_ne_zero (M.apart huv))
      have n1 : p.1 ≠ a := fun e => by subst e; exact sbtw_irrefl_left h1
      have n2 : q.1 ≠ b := fun e => by subst e; exact sbtw_irrefl_left h2
      have n3 : p.1 ≠ b := fun e => by subst e; exact sbtw_irrefl_right h2
      have n4 : a ≠ q.1 := fun e => by subst e; exact sbtw_irrefl_right h1
      have := Nat.mul_pos (hpos p (a, false) n1) (hpos q (b, false) n2)
      have := Nat.mul_pos (hpos p (b, false) n3) (hpos (a, false) q n4)
      omega
    rcases crosses_iff.1 hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact key a b ht h1 h2
    · exact key b a (by rwa [Sym2.eq_swap]) h1 h2

/-- On the chart of a table of sides, the two sides at a cusp with one corner lie over one
edge. -/
theorem label_eq_of_period_eq_one {n : ℕ} {κ ι : Type*} {side : Fin n → Fin 3 → κ}
    {hs : Surface.SideLeTwo side} {edge : κ → Option ι} {label : Sym2 C → Option κ}
    {π : C × C × C → Fin n × Fin 3} (M : CuspModel (sideChart hs edge) G label π)
    (hπ : IsCornerMap G label side π) {v x y : C} (hc : IsCorner label v x y)
    (h : (sideChart hs edge).period ((sideChart hs edge).dest M.base (M.word x)) = 1) :
    label s(x, y) = label s(v, x) := by
  rw [hπ.label_eq _ _ _ hc.rotate, hπ.rotate _ _ _ hc, hπ.label_eq _ _ _ hc]
  rw [← M.period_corner hc] at h
  exact congrArg some (side_eq_of_period_sideChart_eq_one hs edge h)

end CuspModel

end Cluster.Farey
