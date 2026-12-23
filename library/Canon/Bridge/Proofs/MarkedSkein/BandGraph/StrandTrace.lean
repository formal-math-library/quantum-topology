/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.EdgeVectorTurn
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.LoopStates
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.StrandPath
import Canon.Lemmas.MarkedSurface.BandGraph.TurnTrace
import Canon.Lemmas.Surface.TriangulationOfSides

/-!
# The states of a strand and the band of its path

The signs at the spots of a colouring of one closed strand that make no segment bad correspond to
the signs at the crossings of its path that give non-zero products of entries of turn matrices,
and the exponent of the first is the sum of the signed crossed edges.  So with the shifted edges
as weights the value of the band graph of the path is the sum over these states.

## Main results

* `Canon.TriangleGluing.IsStrandPath.bandValue_eq_sum_spotStates`
-/

noncomputable section

open Finset Function

namespace Canon.TriangleGluing

open Cluster.Farey

variable {E F : Type*} {G : TriangleGluing E F} {c : F × Fin 3 → ℕ}

/-- The two spots of a segment are on different sides of one face, and which of them is the far
one is told by the turn. -/
theorem exists_strandEnd_of_spot (x : Spot c) :
    (otherEnd c x).1.1 = x.1.1 ∧ x.1.2 ≠ (otherEnd c x).1.2 ∧
      ∃ k : Strand c,
        (decide ((otherEnd c x).1.2 ≠ x.1.2 + 1) = false ∧
          x = strandEnd c (k, false) ∧ otherEnd c x = strandEnd c (k, true)) ∨
        (decide ((otherEnd c x).1.2 ≠ x.1.2 + 1) = true ∧
          x = strandEnd c (k, true) ∧ otherEnd c x = strandEnd c (k, false)) := by
  obtain ⟨⟨k, b⟩, rfl⟩ := (bijective_strandEnd c).2 x
  have h3 : ∀ a : Fin 3, a + 1 ≠ a ∧ a + 1 + 1 ≠ a := by decide
  cases b with
  | false =>
    rw [otherEnd_strandEnd]
    exact ⟨rfl, (h3 k.1.2).1.symm, k, .inl ⟨decide_eq_false (not_not.2 rfl), rfl, rfl⟩⟩
  | true =>
    rw [otherEnd_strandEnd]
    exact ⟨rfl, (h3 k.1.2).1, k, .inr ⟨decide_eq_true (h3 k.1.2).2.symm, rfl, rfl⟩⟩

variable {F' ι E' : Type*} {side : F' → Fin 3 → ι ⊕ E'} [Fintype E] [Fintype F]

open scoped Classical in
/-- **The states of a strand give the value of its band.** With the shifted edges as weights the
value of the band graph of the path of a strand is the sum over the states of the strand. -/
theorem IsStrandPath.bandValue_eq_sum_spotStates
    (hcyc : ∀ x, ¬Relation.TransGen G.NextCorner x x) {hc : G.IsCornerData fun k => (c k : ℤ)}
    {φ : F' → F} (lab : ι ⊕ E' → E) (hlab : ∀ g k, G.side (φ g) k = lab (side g k)) {d : ℕ}
    {p : _root_.MarkedSurface.CrossingPath side d} (hp : IsStrandPath hc φ p) {K : Type*}
    [Field K] (χ : Multiplicative (E → ℤ) →* K) :
    p.bandValue (fun l => χ (Multiplicative.ofAdd (G.edgeVector (lab l)))) =
      ∑ s ∈ Finset.univ.filter (IsSpotState hc),
        χ (Multiplicative.ofAdd (spotExponent G s)) := by
  obtain ⟨q, hq, hpq⟩ := hp
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := hq.pos; omega⟩
  -- the spot on which a crossing is arrived at and the one from which it is left
  set into : Fin (n + 1) → Spot c := fun j => q j.succ with hinto
  have hpred : ∀ j : Fin (n + 1), q j.castSucc = into (j - 1) := fun j => by
    induction j using Fin.cases with
    | zero =>
      rw [hinto, Fin.castSucc_zero, ← hq.closed]
      exact congrArg q (Fin.ext (by simp))
    | succ j => exact congrArg q (Fin.ext (by simp [Fin.coe_sub_one]))
  have hexit : ∀ j, (φ (p.face j.castSucc), p.exit j) = (otherEnd c (q j.castSucc)).1 :=
    fun j => (hpq j).1
  have hentry : ∀ j, (φ (p.face j.succ), p.entry j) = (into j).1 := fun j => (hpq j).2
  have hglue : ∀ j, G.glueSide (otherEnd c (q j.castSucc)).1 = (into j).1 := fun j => by
    rw [hinto]
    simp only [hq.step j, strandStep, glueSpot_fst]
  -- the path in the gluing itself
  let p' : _root_.MarkedSurface.CrossingPath (fun f k => (Sum.inl (G.side f k) : E ⊕ Empty))
      (n + 1) :=
    { exists_triangulation := by
        have : Finite F := Finite.of_fintype F
        refine Surface.exists_idealTriangulation_side ?_ fun a b r h h' => ?_
        · rintro (e | e)
          · obtain ⟨g, hg⟩ : {g : F × Fin 3 | G.side g.1 g.2 = e}.Nonempty :=
              Set.nonempty_of_ncard_ne_zero (by rcases G.ncard_incidences e with h | h <;> omega)
            exact ⟨g.1, g.2, congrArg Sum.inl hg⟩
          · exact e.elim
        · by_cases hab : a = b
          · exact Or.inl hab
          by_cases hbr : b = r
          · exact Or.inr (Or.inl hbr)
          exact Or.inr (Or.inr ((glueSide_eq_of_side_eq hab (Sum.inl_injective h)).symm.trans
            (glueSide_eq_of_side_eq (Ne.symm hbr) (Sum.inl_injective h').symm)))
      face := fun i => φ (p.face i)
      exit := p.exit
      entry := p.entry
      label := fun j => G.side (φ (p.face j.castSucc)) (p.exit j)
      side_exit := fun j => rfl
      side_entry := fun j => by
        have h := side_glueSide (G := G) (otherEnd c (q j.castSucc)).1
        rw [hglue, ← hentry, ← hexit] at h
        exact congrArg Sum.inl h
      exit_ne_entry := fun j h => by
        rw [hexit, hentry, ← hglue] at h
        exact hq.interior _ (glueSide_eq_self_iff.1 h.symm)
      entry_ne_exit := p.entry_ne_exit }
  have hclosed : p'.IsClosed := by
    refine ⟨n.succ_pos, ?_, fun j j' hj hj' h => ?_⟩
    · have h₁ := congrArg Prod.fst (hexit 0)
      have h₂ := congrArg Prod.fst (hentry (Fin.last n))
      rw [(exists_strandEnd_of_spot _).1] at h₁
      simp only [hinto, Fin.succ_last, hq.closed] at h₂
      exact h₁.trans h₂.symm
    · obtain rfl : j = Fin.last n := Fin.ext (by simpa using hj)
      obtain rfl : j' = 0 := Fin.ext hj'
      have h₁ := congrArg Prod.snd (hexit 0)
      have h₂ := congrArg Prod.snd (hentry (Fin.last n))
      simp only [hinto, Fin.succ_last, hq.closed] at h₂
      exact (exists_strandEnd_of_spot _).2.1 (h₂.symm.trans (h.trans h₁))
  set u : E ⊕ Empty → Multiplicative (E → ℤ) := fun l =>
    Multiplicative.ofAdd (G.edgeVector (Sum.elim id (fun e => e.elim) l)) with hu
  have hvalue : p.bandValue (fun l => χ (Multiplicative.ofAdd (G.edgeVector (lab l)))) =
      p'.bandValue fun l => χ (u l) := by
    have hl : ∀ e : p.SnakeEdge, G.edgeVector (lab (p.edgeLabel e)) =
        G.edgeVector (Sum.elim id (fun e => e.elim) (p'.edgeLabel e)) := fun e => by
      obtain ⟨⟨j, k⟩, he⟩ := e
      fin_cases k <;> exact congrArg G.edgeVector (hlab _ _).symm
    refine congrArg₂ (· / ·) (sum_congr rfl fun Q _ => prod_congr rfl fun e _ =>
      congrArg (fun v => χ (Multiplicative.ofAdd v)) (hl e)) (congrArg₂ (· * ·) ?_
        (prod_congr rfl fun j _ => ?_))
    · exact congrArg (fun v => χ (Multiplicative.ofAdd (G.edgeVector v))) (hlab _ _).symm
    · refine congrArg (fun v => χ (Multiplicative.ofAdd (G.edgeVector v))) ?_
      exact (congrArg lab (p.side_exit j)).symm.trans (hlab _ _).symm
  -- the square roots of the cross ratios
  let δ : E → Multiplicative (E → ℤ) := fun e => Multiplicative.ofAdd (Pi.single e 1)
  let ζ : F × Fin 3 → Multiplicative (E → ℤ) := fun a =>
    if G.IsBoundarySide a then Multiplicative.ofAdd
      (G.edgeVector (G.side a.1 (a.2 + 1)) - G.edgeVector (G.side a.1 (a.2 + 2)))
    else δ (G.side a.1 a.2)
  have hA : Injective fun a : Multiplicative (E → ℤ) => a ^ 2 := fun a b h => by
    refine Multiplicative.toAdd.injective (funext fun e => ?_)
    have := congrFun (congrArg Multiplicative.toAdd h) e
    simp only [toAdd_pow, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at this
    omega
  rw [hvalue, p'.bandValue_eq_sum_turnMatrix hclosed (glue := G.glueSide)
    (fun j => by
      show G.glueSide (φ (p.face j.castSucc), p.exit j) = (φ (p.face j.succ), p.entry j)
      rw [hexit, hentry, hglue]) χ u hA
    (fun a => by simp only [hu, Sum.elim_inl, id, side_glueSide])
    ζ fun a => ?_]
  swap
  · -- the cross ratio
    simp only [hu, Sum.elim_inl, id, ζ]
    by_cases hb : G.IsBoundarySide a
    · rw [glueSide_eq_self_iff.2 hb, if_pos hb, ← ofAdd_nsmul, ← ofAdd_add, ← ofAdd_add,
        ← ofAdd_add]
      congr 1
      abel
    · have hb' : ¬G.IsBoundarySide (G.glueSide a) := fun h => hb (by
        rw [← glueSide_eq_self_iff, involutive_glueSide] at h
        exact glueSide_eq_self_iff.1 h.symm)
      rw [if_neg hb']
      simp only [δ, side_glueSide, ← ofAdd_nsmul, ← ofAdd_add]
      exact congrArg _ (G.two_smul_single_add_edgeVector hcyc hb)
  -- signs at spots from signs at crossings
  set Q : Fin (n + 1) × Bool → Spot c := fun z =>
    bif z.2 then otherEnd c (q z.1.castSucc) else q z.1.castSucc with hQ
  let spots : Fin (n + 1) × Bool ≃ Spot c := Equiv.ofBijective Q hq.bijective
  let sgn : Fin 2 → ℤˣ := fun i => if i = 1 then 1 else -1
  have hsgn : Injective sgn := by decide
  let S : (Fin (n + 1) → Fin 2) → Spot c → ℤˣ := fun σ x =>
    sgn (bif (spots.symm x).2 then σ (spots.symm x).1 else σ ((spots.symm x).1 - 1))
  have hSQ : ∀ σ z, S σ (Q z) = sgn (bif z.2 then σ z.1 else σ (z.1 - 1)) := fun σ z => by
    simp only [S, show spots.symm (Q z) = z from spots.symm_apply_apply z]
  have hSleft : ∀ σ j, S σ (otherEnd c (q j.castSucc)) = sgn (σ j) := fun σ j => hSQ σ (j, true)
  have hSinto : ∀ σ j, S σ (into j) = sgn (σ j) := fun σ j => by
    have := hSQ σ (j + 1, false)
    simp only [hQ, cond_false, hpred, add_sub_cancel_right] at this
    exact this
  have hleft : ∀ j, glueSpot hc (otherEnd c (q j.castSucc)) = into j := fun j =>
    (hq.step j).symm
  have hinv : ∀ σ x, S σ (glueSpot hc x) = S σ x := fun σ x => by
    obtain ⟨⟨j, _ | _⟩, rfl⟩ := hq.bijective.2 x
    · simp only [cond_false, hpred]
      rw [hSinto, ← hleft, involutive_glueSpot hc _, hSleft]
    · simp only [cond_true]
      rw [hleft, hSinto, hSleft]
  -- no bad segment
  set t : Fin (n + 1) → Bool := fun j => decide (p.exit j ≠ p.entry (j - 1) + 1) with ht
  let bad : (Fin (n + 1) → Fin 2) → Fin (n + 1) → Prop := fun σ j =>
    bif t j then σ (j - 1) = 0 ∧ σ j = 1 else σ j = 0 ∧ σ (j - 1) = 1
  have hseg : ∀ j, ∃ k, (∀ σ, bad σ j ↔
      (S σ (strandEnd c (k, true)) = -1 ∧ S σ (strandEnd c (k, false)) = 1)) ∧
      (q j.castSucc = strandEnd c (k, false) ∨ q j.castSucc = strandEnd c (k, true)) := fun j => by
    obtain ⟨-, -, k, hk⟩ := exists_strandEnd_of_spot (q j.castSucc)
    have h₁ : (q j.castSucc).1.2 = p.entry (j - 1) := by
      rw [hpred, ← hentry]
    have h₂ : (otherEnd c (q j.castSucc)).1.2 = p.exit j := by rw [← hexit]
    have hm : ∀ i : Fin 2, (sgn i = -1 ↔ i = 0) ∧ (sgn i = 1 ↔ i = 1) := by decide
    rw [h₁, h₂] at hk
    refine ⟨k, fun σ => ?_, hk.imp (fun h => h.2.1) fun h => h.2.1⟩
    rcases hk with ⟨htj, hx, hy⟩ | ⟨htj, hx, hy⟩
    · rw [← hy, ← hx, hSleft, hpred, hSinto, (hm _).1, (hm _).2]
      simp only [bad, ht, htj, cond_false]
    · rw [← hy, ← hx, hSleft, hpred, hSinto, (hm _).1, (hm _).2]
      simp only [bad, ht, htj, cond_true]
  choose seg hseg hsegq using hseg
  have hsegsurj : ∀ k : Strand c, ∃ j, seg j = k := fun k => by
    obtain ⟨⟨j, b⟩, hz⟩ := hq.bijective.2 (strandEnd c (k, false))
    refine ⟨j, ?_⟩
    rcases b with _ | _ <;> rcases hsegq j with h | h <;>
      simp only [cond_false, cond_true, h, otherEnd_strandEnd] at hz <;>
      exact congrArg Prod.fst ((bijective_strandEnd c).1 hz)
  have hgood : ∀ σ, IsSpotState hc (S σ) ↔ ∀ j, ¬bad σ j := fun σ =>
    ⟨fun h j => by rw [hseg]; exact h.2 _, fun h => ⟨hinv σ, fun k => by
      obtain ⟨j, rfl⟩ := hsegsurj k
      exact (hseg j σ).not.1 (h j)⟩⟩
  -- the exponent of signs at spots
  set crossed : Fin (n + 1) → E := fun j => G.side (φ (p.face j.castSucc)) (p.exit j) with hcrossed
  have hcross : ∀ j, G.side (otherEnd c (q j.castSucc)).1.1 (otherEnd c (q j.castSucc)).1.2 =
        crossed j ∧ G.side (into j).1.1 (into j).1.2 = crossed j := fun j => by
    refine ⟨by rw [← hexit], ?_⟩
    rw [← hglue, side_glueSide, ← hexit]
  have hexp : ∀ σ, spotExponent G (S σ) =
      ∑ j, (sgn (σ j) : ℤ) • (Pi.single (crossed j) 1 : E → ℤ) := fun σ => by
    funext e
    set h := (G.exists_side_eq e).choose with hh
    have he : G.side h.1 h.2 = e := (G.exists_side_eq e).choose_spec
    rw [Finset.sum_apply]
    by_cases hb : G.IsBoundarySide h
    · refine (Finset.sum_eq_zero fun x _ => ?_).trans (Finset.sum_eq_zero fun j _ => ?_).symm
      · exact absurd hb (hq.interior ⟨h, x⟩)
      · rw [Pi.smul_apply, Pi.single_eq_of_ne (fun q' => hq.interior (into j) ?_), smul_zero]
        rw [IsBoundarySide, (hcross j).2, ← q', ← he]
        exact hb
    -- twice the exponent is the sum over all spots over the edge
    refine mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) ?_
    have hne : G.glueSide h ≠ h := fun q' => hb (glueSide_eq_self_iff.1 q')
    have hS : ∀ a : F × Fin 3, G.side a.1 a.2 = e ↔ a = h ∨ a = G.glueSide h := fun a => by
      refine ⟨fun ha => or_iff_not_imp_left.2 fun hah =>
        (glueSide_eq_of_side_eq hah (ha.trans he.symm)).symm, ?_⟩
      rintro (rfl | rfl)
      exacts [he, (side_glueSide h).trans he]
    have hall : ∑ x : Spot c, (if G.side x.1.1 x.1.2 = e then (S σ x : ℤ) else 0) =
        2 * spotExponent G (S σ) e := by
      rw [Fintype.sum_sigma, ← Finset.sum_subset (Finset.subset_univ {h, G.glueSide h})
        fun a _ ha => Finset.sum_eq_zero fun x _ =>
          if_neg fun q' => ha (by simpa using (hS a).1 q'),
        Finset.sum_pair hne.symm, two_mul]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [← he, spotExponent_side (hinv σ) h]
        exact Finset.sum_congr rfl fun x _ => if_pos rfl
      · rw [← he, ← side_glueSide h, spotExponent_side (hinv σ) (G.glueSide h)]
        exact Finset.sum_congr rfl fun x _ => if_pos rfl
    rw [← hall, ← spots.sum_comp, Fintype.sum_prod_type, two_mul]
    simp only [Fintype.sum_bool, spots, Equiv.ofBijective_apply, hQ, cond_true, cond_false, hSleft,
      (hcross _).1]
    simp only [hpred, hSinto, Finset.sum_add_distrib]
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1)))
      fun j => if G.side (into (j - 1)).1.1 (into (j - 1)).1.2 = e then (sgn (σ (j - 1)) : ℤ)
        else 0]
    simp [(hcross _).2, Pi.single_apply, eq_comm (a := e)]
  -- the entries of the turn matrices
  have hentryM : ∀ σ j, Cluster.Farey.turnMatrix χ (ζ (p'.entryDart j)) (t j) (σ j) (σ (j - 1)) =
      if bad σ j then 0 else
        χ (Multiplicative.ofAdd ((sgn (σ j) : ℤ) • (Pi.single (crossed j) 1 : E → ℤ))) := by
    intro σ j
    have hz : ζ (p'.entryDart j) = δ (crossed j) := by
      have hd : p'.entryDart j = (into j).1 := hentry j
      rw [hd]
      simp only [ζ, if_neg (hq.interior (into j)), (hcross j).2]
    rw [hz]
    simp only [bad, δ]
    have key : ∀ (v : E → ℤ) (a b : Fin 2) (tj : Bool),
        Cluster.Farey.turnMatrix χ (Multiplicative.ofAdd v) tj a b =
          if bif tj then b = 0 ∧ a = 1 else a = 0 ∧ b = 1 then 0 else
            χ (Multiplicative.ofAdd ((sgn a : ℤ) • v)) := by
      intro v a b tj
      fin_cases a <;> fin_cases b <;> cases tj <;>
        simp [Cluster.Farey.turnMatrix, sgn, ← ofAdd_neg]
    exact key _ _ _ _
  have hprod : ∀ σ, ∏ j, Cluster.Farey.turnMatrix χ (ζ (p'.entryDart j)) (t j) (σ j) (σ (j - 1)) =
      if IsSpotState hc (S σ) then χ (Multiplicative.ofAdd (spotExponent G (S σ))) else 0 :=
    fun σ => by
      rw [Finset.prod_congr rfl fun j _ => hentryM σ j]
      by_cases h : IsSpotState hc (S σ)
      · rw [if_pos h, hexp, ofAdd_sum, map_prod]
        exact Finset.prod_congr rfl fun j _ => if_neg ((hgood σ).1 h j)
      · rw [if_neg h]
        obtain ⟨j, hj⟩ := not_forall.1 (mt (hgood σ).2 h)
        exact Finset.prod_eq_zero (Finset.mem_univ j) (if_pos (not_not.1 hj))
  refine (Finset.sum_congr rfl fun σ _ => hprod σ).trans ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun σ _ => S σ) (fun σ hσ => ?_) (fun σ _ σ' _ h => ?_) (fun s hs => ?_)
    fun σ _ => rfl
  · simpa using hσ
  · funext j
    exact hsgn (by rw [← hSinto, ← hSinto, h])
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    refine ⟨fun j => if s (into j) = 1 then 1 else 0, ?_⟩
    have hm : ∀ v : ℤˣ, sgn (if v = 1 then 1 else 0) = v := fun v => by
      rcases Int.units_eq_one_or v with rfl | rfl <;> decide
    have hSs : S (fun j => if s (into j) = 1 then 1 else 0) = s := funext fun x => by
      obtain ⟨⟨j, _ | _⟩, rfl⟩ := hq.bijective.2 x
      · simp only [cond_false, hpred, hSinto, hm]
      · simp only [cond_true, hSleft, hm, ← hleft, hs.1]
    exact ⟨by rw [hSs]; exact hs, hSs⟩

end Canon.TriangleGluing

end
