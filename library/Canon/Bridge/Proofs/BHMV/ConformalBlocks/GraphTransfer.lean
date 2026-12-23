import Canon.Manifold3.TrivalentGraph
import Canon.Other.Proofs.TQFT.BHMV.ConformalBlocks
import Canon.WRT.Colouring
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Trivalent graphs as parametrised trivalent graphs

A topological trivalent graph with finitely many edges is the point set of a parametrised one,
whose circles can be started off a prescribed point, and the colourings are the same.

## Main results

* `Manifold3.IsTrivalentGraph.image`
* `Manifold3.IsTrivalentGraph.exists_embedded`
-/

noncomputable section

open Set Function Topology

namespace Manifold3.IsTrivalentGraph

variable {X : Type*} [TopologicalSpace X] {V E : Type*} {ends : V → Fin 3 → E} {vert : V → X}
  {edge : E → Set X}

/-- An embedding carries a trivalent graph to a trivalent graph. -/
theorem image (h : IsTrivalentGraph ends vert edge) {Y : Type*} [TopologicalSpace Y] {j : X → Y}
    (hj : IsEmbedding j) : IsTrivalentGraph ends (j ∘ vert) fun e => j '' edge e := by
  obtain ⟨hv, hmem, hmeet, hedge⟩ := h
  refine ⟨hj.injective.comp hv, fun v e => hj.injective.mem_set_image.trans (hmem v e),
    fun e e' he => ?_, fun e => ?_⟩
  · rw [← image_inter hj.injective, range_comp]
    exact image_mono (hmeet e e' he)
  · rcases hedge e with ⟨he, γ, hγ, hγe⟩ | ⟨p, q, hpq, he, c, hc, h0, h1, hinj⟩
    · exact .inl ⟨he, j ∘ γ, hj.comp hγ, by rw [range_comp, hγe]⟩
    · refine .inr ⟨p, q, hpq, he, ⟨j ∘ c, hj.continuous.comp c.continuous⟩, ?_, ?_, ?_,
        fun s t hst => hinj s t (hj.injective hst)⟩
      · simp only [ContinuousMap.coe_mk, range_comp, hc]
      · simp [h0]
      · simp [h1]

/-- A trivalent graph with finitely many edges has finitely many vertices. -/
theorem finite_vertices [Finite E] (h : IsTrivalentGraph ends vert edge) : Finite V := by
  suffices Finite (V × Fin 3) from Finite.prod_left (Fin 3)
  refine finite_univ_iff.1 ((finite_iUnion fun e : E => ?_).subset
    (fun r _ => mem_iUnion.2 ⟨ends r.1 r.2, rfl⟩ :
      univ ⊆ ⋃ e, {r : V × Fin 3 | ends r.1 r.2 = e}))
  rcases h.2.2.2 e with ⟨he, -⟩ | ⟨p, q, -, he, -⟩
  · exact (finite_empty).subset fun r hr => (he r.1 r.2 hr).elim
  · exact (toFinite {p, q}).subset fun r hr => by simpa using (he r).1 hr

/-- Every vertex lies on an edge. -/
theorem range_vert_subset (h : IsTrivalentGraph ends vert edge) : range vert ⊆ ⋃ e, edge e := by
  rintro _ ⟨v, rfl⟩
  exact mem_iUnion.2 ⟨_, (h.2.1 v _).2 ⟨0, rfl⟩⟩

/-- A trivalent graph with finitely many edges is the point set of a parametrised trivalent graph
with the same colourings, the parameter of a circle not starting at a prescribed point of it. -/
theorem exists_embedded [Finite E] (h : IsTrivalentGraph ends vert edge) (a : E → X) :
    ∃ (Γ : Canon.EmbeddedTrivalentGraph X) (ε : Fin Γ.numEdges ≃ E),
      (∀ i, range (Γ.edge i) = edge (ε i)) ∧ Γ.carrier = ⋃ e, edge e ∧
      (∀ i t, Γ.edge i t = a (ε i) → a (ε i) ∉ range vert → t ≠ 0 ∧ t ≠ 1) ∧
      ∀ p, 3 ≤ p → Odd p → ∀ σ : E → ℕ, Γ.IsEvenAdmissibleColouring p (fun i => σ (ε i)) ↔
        σ ∈ WRT.colourings p ends Empty.elim Empty.elim := by
  classical
  have := h.finite_vertices
  obtain ⟨hv, hmem, hmeet, hedge⟩ := id h
  -- a parameter of every edge, with its two half-edges
  have hdata : ∀ e, ∃ (c : C(unitInterval, X))
      (o : Option ((V × Fin 3) × V × Fin 3)), range c = edge e ∧
      (∀ r : V × Fin 3, ends r.1 r.2 = e ↔ ∃ pq ∈ o, r = pq.1 ∨ r = pq.2) ∧
      (∀ pq ∈ o, pq.1 ≠ pq.2 ∧ c 0 = vert pq.1.1 ∧ c 1 = vert pq.2.1) ∧
      (o = none → c 0 = c 1) ∧
      (∀ s t, c s = c t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧
      ∀ t, c t = a e → a e ∉ range vert → t ≠ 0 ∧ t ≠ 1 := by
    intro e
    rcases hedge e with ⟨he, γ, hγ, hγe⟩ | ⟨p, q, hpq, he, c, hc, h0, h1, hinj⟩
    · obtain ⟨z₀, hz₀⟩ : ∃ z, γ z ≠ a e := by
        by_contra hno
        push Not at hno
        have := congrArg Subtype.val (hγ.injective ((hno 1).trans (hno (Circle.exp Real.pi)).symm))
        simp [Circle.coe_exp, Complex.exp_pi_mul_I] at this
        norm_num at this
      let c : C(unitInterval, X) := ⟨fun t => γ (z₀ * Circle.exp (2 * Real.pi * t)),
        hγ.continuous.comp (by fun_prop)⟩
      refine ⟨c, none, Subset.antisymm ?_ ?_, fun r => iff_of_false (he r.1 r.2) (by simp),
        by simp, fun _ => by simp [c], fun s t hst => ?_, fun t ht _ => ⟨?_, ?_⟩⟩
      · rintro _ ⟨t, rfl⟩
        exact hγe ▸ mem_range_self _
      · rw [← hγe]
        rintro _ ⟨z, rfl⟩
        obtain ⟨θ, hθ⟩ := Circle.exp_surjective (z / z₀)
        refine ⟨⟨Int.fract (θ / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
        show γ _ = γ z
        congr 1
        rw [show 2 * Real.pi * Int.fract (θ / (2 * Real.pi)) =
          θ + ((-⌊θ / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) by
            rw [Int.fract]; push_cast; field_simp; ring,
          Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hθ]
        simp
      · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (mul_left_cancel (hγ.injective hst))
        have hst' : (s : ℝ) = t + m :=
          mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
        have h1 : -1 ≤ m := by
          have : ((-1 : ℤ) : ℝ) ≤ m := by push_cast; linarith [s.2.1, t.2.2]
          exact_mod_cast this
        have h2 : m ≤ 1 := by
          have : (m : ℝ) ≤ ((1 : ℤ) : ℝ) := by push_cast; linarith [s.2.2, t.2.1]
          exact_mod_cast this
        interval_cases m <;> push_cast at hst'
        · exact .inr (.inl ⟨Subtype.ext (show (s : ℝ) = 0 by linarith [s.2.1, t.2.2]),
            Subtype.ext (show (t : ℝ) = 1 by linarith [s.2.1, t.2.2])⟩)
        · exact .inl (Subtype.ext (by linarith))
        · exact .inr (.inr ⟨Subtype.ext (show (s : ℝ) = 1 by linarith [s.2.2, t.2.1]),
            Subtype.ext (show (t : ℝ) = 0 by linarith [s.2.2, t.2.1])⟩)
      · rintro rfl
        exact hz₀ (by simpa [c] using ht)
      · rintro rfl
        exact hz₀ (by simpa [c] using ht)
    · refine ⟨c, some (p, q), hc, fun r => by simpa using he r, ?_, by simp, hinj,
        fun t ht ha => ⟨?_, ?_⟩⟩
      · rintro pq ⟨⟩
        exact ⟨hpq, h0, h1⟩
      · rintro rfl
        exact ha ⟨p.1, h0 ▸ ht⟩
      · rintro rfl
        exact ha ⟨q.1, h1 ▸ ht⟩
  choose c o hc hfib hends hclosed hinj hoff using hdata
  let ε := (Finite.equivFin E).symm
  let εV := (Finite.equivFin V).symm
  let half : Fin (Nat.card E) × Bool → Option (V × Fin 3) := fun b =>
    (o (ε b.1)).map fun pq => bif b.2 then pq.2 else pq.1
  have hhalf : ∀ b r, half b = some r → ends r.1 r.2 = ε b.1 := fun b r hb => by
    obtain ⟨pq, hpq, rfl⟩ := Option.map_eq_some_iff.1 hb
    exact (hfib _ _).2 ⟨pq, hpq, by cases b.2 <;> simp⟩
  have hhalfi : ∀ b b' r, half b = some r → half b' = some r → b = b' := by
    rintro ⟨i, u⟩ ⟨i', u'⟩ r hb hb'
    obtain rfl : i = i' := ε.injective ((hhalf _ _ hb).symm.trans (hhalf _ _ hb'))
    obtain ⟨pq, hpq, h1⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨pq', hpq', h2⟩ := Option.map_eq_some_iff.1 hb'
    obtain rfl : pq = pq' := Option.some_injective _ (hpq.symm.trans hpq')
    have hne := (hends _ pq hpq).1
    cases u <;> cases u' <;> first | rfl | exact absurd (h1.trans h2.symm) hne |
      exact absurd (h2.trans h1.symm) hne
  have hhalfs : ∀ r : V × Fin 3, ∃ b, half b = some r := fun r => by
    obtain ⟨i, hi⟩ := ε.surjective (ends r.1 r.2)
    obtain ⟨pq, hpq, hr⟩ := (hfib (ε i) r).1 hi.symm
    rcases hr with rfl | rfl
    · exact ⟨(i, false), Option.map_eq_some_iff.2 ⟨pq, hpq, rfl⟩⟩
    · exact ⟨(i, true), Option.map_eq_some_iff.2 ⟨pq, hpq, rfl⟩⟩
  choose slot hslot using hhalfs
  have hat : ∀ b (v : Fin (Nat.card V)), ((o (ε b.1)).map fun pq =>
      (εV.symm pq.1.1, εV.symm pq.2.1)).map (fun p => bif b.2 then p.2 else p.1) = some v ↔
      ∃ k, b = slot (εV v, k) := by
    intro b v
    rw [Option.map_map, Option.map_eq_some_iff]
    constructor
    · rintro ⟨pq, hpq, hv'⟩
      obtain ⟨r, hr⟩ : ∃ r, half b = some r := ⟨_, Option.map_eq_some_iff.2 ⟨pq, hpq, rfl⟩⟩
      refine ⟨r.2, hhalfi b _ r hr ?_⟩
      obtain ⟨pq', hpq', rfl⟩ := Option.map_eq_some_iff.1 hr
      obtain rfl : pq = pq' := Option.some_injective _ (hpq.symm.trans hpq')
      rw [hslot, ← hv']
      cases b.2 <;> simp
    · rintro ⟨k, rfl⟩
      obtain ⟨pq, hpq, he⟩ := Option.map_eq_some_iff.1 (hslot (εV v, k))
      refine ⟨pq, hpq, ?_⟩
      cases hb : (slot (εV v, k)).2 <;> simp only [hb] at he <;> simp [comp_apply] at he ⊢ <;>
        simp [he]
  have hint : ∀ e s v, s ≠ 1 → (s = 0 → o e = none) → c e s ≠ vert v := fun e s v h1 h0 he => by
    obtain ⟨i, hi⟩ := (hmem v e).1 (by rw [← hc, ← he]; exact mem_range_self s)
    obtain ⟨pq, hpq, hor⟩ := (hfib e (v, i)).1 hi
    obtain ⟨-, hp, hq⟩ := hends e pq hpq
    have hs0 : s ≠ 0 := fun h => by simp [h0 h] at hpq
    rcases hor with hor | hor
    · rcases hinj e s 0 (by rw [hp, ← hor, he]) with h | h | h
      exacts [hs0 h, hs0 h.1, h1 h.1]
    · rcases hinj e s 1 (by rw [hq, ← hor, he]) with h | h | h
      exacts [h1 h, hs0 h.1, h1 h.1]
  let Γ : Canon.EmbeddedTrivalentGraph X :=
    { numVertices := Nat.card V
      numEdges := Nat.card E
      vertex := vert ∘ εV
      edge := fun i => c (ε i)
      ends := fun i => (o (ε i)).map fun pq => (εV.symm pq.1.1, εV.symm pq.2.1)
      vertex_injective := hv.comp εV.injective
      edge_ends := fun i u v huv => by
        obtain ⟨pq, hpq, he⟩ := Option.map_eq_some_iff.1 huv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        simpa using (hends _ pq hpq).2
      edge_closed := fun i hi => hclosed _ (Option.map_eq_none_iff.1 hi)
      injective := fun i i' s s' h1 h0 h1' h0' he => by
        have hI : ∀ {i} {t : unitInterval}, (t = 0 → (o (ε i)).map (fun pq =>
            (εV.symm pq.1.1, εV.symm pq.2.1)) = none) → t = 0 → o (ε i) = none :=
          fun hn ht => Option.map_eq_none_iff.1 (hn ht)
        by_cases hii : i = i'
        · subst hii
          rcases hinj _ s s' he with h | h | h
          exacts [⟨rfl, h⟩, absurd h.2 h1', absurd h.1 h1]
        · obtain ⟨v, hv'⟩ := hmeet _ _ (ε.injective.ne hii)
            ⟨(hc _).le (mem_range_self s), (hc _).le (by rw [he]; exact mem_range_self s')⟩
          exact absurd hv'.symm (hint _ s v h1 (hI h0))
      vertex_notMem := fun i s v h1 h0 =>
        hint _ s _ h1 fun hs => Option.map_eq_none_iff.1 (h0 hs)
      trivalent := fun v => by
        refine Eq.trans (Nat.card_congr (Equiv.ofBijective
          (fun k : Fin 3 => ⟨slot (εV v, k),
              (hat _ v).2 ⟨k, rfl⟩⟩) ⟨fun k k' hk => ?_, ?_⟩)).symm (Nat.card_fin 3)
        · have := (hslot (εV v, k)).symm.trans
            ((congrArg half (congrArg Subtype.val hk)).trans (hslot (εV v, k')))
          simpa using this
        · rintro ⟨b, hb⟩
          obtain ⟨k, rfl⟩ := (hat b v).1 hb
          exact ⟨k, rfl⟩ }
  refine ⟨Γ, ε, fun i => hc _, ?_, fun i t => hoff _ t, fun p hp hodd σ => ?_⟩
  · show range (vert ∘ εV) ∪ ⋃ i, range (c (ε i)) = _
    rw [EquivLike.range_comp, ε.surjective.iUnion_comp (fun e => range (c e))]
    simp only [hc]
    exact union_eq_right.2 h.range_vert_subset
  -- the colours round a vertex are those of its half-edges
  have hcol : ∀ r : V × Fin 3, σ (ε (slot r).1) = σ (ends r.1 r.2) := fun r =>
    congrArg σ (hhalf _ r (hslot r)).symm
  have hlevel : WRT.colourLevel p = p := if_pos hodd
  simp only [WRT.colourings, hlevel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, hev, htri⟩
    refine ⟨fun e => ?_, fun v => ?_, fun x => x.elim⟩
    · obtain ⟨i, rfl⟩ := ε.surjective e
      exact ⟨by have : σ (ε i) ≤ p - 2 := (hev i).2; omega, fun _ => (hev i).1⟩
    · have hs : Injective fun k : Fin 3 => slot (v, k) := fun k k' hk => by
        simpa using (hslot (v, k)).symm.trans ((congrArg half hk).trans (hslot (v, k')))
      have := htri (εV.symm v) _ hs fun k => (hat _ _).2 ⟨k, by simp⟩
      simp only [hcol] at this
      obtain ⟨⟨hc0, hc1, hc2⟩, ⟨h2, h3, h4⟩, hpar, h5⟩ := this
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hpar, by omega⟩
  · rintro ⟨hev', htri', -⟩
    have hev : ∀ e, Even (σ e) ∧ σ e + 2 ≤ p := fun e => ⟨(hev' e).2 hodd, (hev' e).1⟩
    have htri : ∀ v, σ (ends v 0) ≤ σ (ends v 1) + σ (ends v 2) ∧
        σ (ends v 1) ≤ σ (ends v 0) + σ (ends v 2) ∧
        σ (ends v 2) ≤ σ (ends v 0) + σ (ends v 1) ∧
        σ (ends v 0) + σ (ends v 1) + σ (ends v 2) + 4 ≤ 2 * p := fun v => by
      obtain ⟨-, -, -, h1, h2, h3, -, h4⟩ := htri' v
      omega
    refine ⟨⟨hp, hodd⟩, fun i => ⟨(hev _).1, by
      have := (hev (ε i)).2
      show σ (ε i) ≤ p - 2
      omega⟩,
      fun v b hb hbv => ?_⟩
    choose π hπ using fun k => (hat (b k) v).1 (hbv k)
    have hπi : Injective π := fun k k' hk => hb (by rw [hπ k, hπ k', hk])
    simp only [hπ, hcol]
    obtain ⟨h2, h3, h4, h5⟩ := htri (εV v)
    have := (hev (ends (εV v) (π 0))).2
    have := (hev (ends (εV v) (π 1))).2
    have := (hev (ends (εV v) (π 2))).2
    refine ⟨⟨by omega, by omega, by omega⟩, ?_,
      ((hev _).1.add (hev _).1).add (hev _).1, ?_⟩ <;>
    · have h01 : π 0 ≠ π 1 := hπi.ne (by decide)
      have h02 : π 0 ≠ π 2 := hπi.ne (by decide)
      have h12 : π 1 ≠ π 2 := hπi.ne (by decide)
      generalize π 0 = x at *
      generalize π 1 = y at *
      generalize π 2 = z at *
      fin_cases x <;> fin_cases y <;> fin_cases z <;> simp at h01 h02 h12 ⊢ <;> omega

end Manifold3.IsTrivalentGraph

end
