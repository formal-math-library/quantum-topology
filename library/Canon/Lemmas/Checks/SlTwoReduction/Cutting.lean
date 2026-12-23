/-
Every trivalent graph with vertices has a portion shaped like the letter H.
-/
import Canon.Lemmas.Checks.SlTwoReduction.Portions
import Canon.Lemmas.Jacobi.GlueLegCount
import Canon.Lemmas.Jacobi.Kirchhoff

/-!
# Cutting a letter H out of a trivalent graph

A trivalent graph with a vertex has an edge between two different vertices, because the three
half-edges of a vertex cannot be paired among themselves.  This edge with its two vertices is a
portion shaped like the letter H, and what is left of the graph has two vertices less.

## Main results

* `Checks.SlTwoReduction.exists_pair_ne`: an edge between different vertices.
* `Checks.SlTwoReduction.exists_fill_letterH`: the graph is closed up by the letter H.
-/

open Jacobi Jacobi.Diagram

noncomputable section

namespace Checks.SlTwoReduction

/-- A graph on some of the half-edges of another, if these are paired among themselves. -/
theorem exists_restrict {V L W M : Type*} [Finite W] [Finite M] (D : Diagram V L)
    {j : HalfEdge W M → HalfEdge V L} (hj : Function.Injective j)
    (h : ∀ z, ∃ z', j z' = D.pair (j z)) :
    ∃ E : Diagram W M, ∀ z, j (E.pair z) = D.pair (j z) := by
  choose p hp using h
  have hpp : Function.Involutive p := fun z => hj (by rw [hp, hp, D.pair_pair])
  exact ⟨⟨hpp.toPerm, hpp, fun z e => D.pair_ne (j z) ((hp z).symm.trans (congrArg j e))⟩, hp⟩

variable {V : Type*}

/-- The place of a half-edge of the rest of a graph when the portion H is put back. -/
def place {V' : Type*} : HalfEdge V' (Fin 4) → (V' ⊕ Fin 2) × Fin 3 :=
  Sum.elim (fun x => (Sum.inl x.1, x.2)) ![(Sum.inr 0, 1), (Sum.inr 0, 2), (Sum.inr 1, 1),
    (Sum.inr 1, 2)]

/-- All half-edges have such a place, apart from those of the bar. -/
theorem exists_place_eq {V' : Type*} (p : (V' ⊕ Fin 2) × Fin 3) :
    (∃ z, place z = p) ∨ p = (Sum.inr 0, 0) ∨ p = (Sum.inr 1, 0) := by
  obtain ⟨u | a, i⟩ := p
  · exact .inl ⟨Sum.inl (u, i), rfl⟩
  · fin_cases a <;> fin_cases i
    · exact .inr (.inl rfl)
    · exact .inl ⟨Sum.inr 0, rfl⟩
    · exact .inl ⟨Sum.inr 1, rfl⟩
    · exact .inr (.inr rfl)
    · exact .inl ⟨Sum.inr 2, rfl⟩
    · exact .inl ⟨Sum.inr 3, rfl⟩

/-- The half-edges of the bar are not the place of a half-edge of the rest. -/
theorem place_ne {V' : Type*} (z : HalfEdge V' (Fin 4)) (a : Fin 2) :
    place z ≠ (Sum.inr a, 0) := by
  rcases z with x | l
  · exact fun h => nomatch h
  · fin_cases l <;> exact fun h => by simp [place] at h

/-- Different half-edges have different places. -/
theorem place_injective {V' : Type*} :
    Function.Injective (place : HalfEdge V' (Fin 4) → (V' ⊕ Fin 2) × Fin 3) := by
  rintro (x | l) (y | l') h
  · exact congrArg Sum.inl (Prod.ext (Sum.inl_injective (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2)
  · fin_cases l' <;> exact (nomatch h)
  · fin_cases l <;> exact (nomatch h)
  · fin_cases l <;> fin_cases l' <;> first | rfl | simp [place] at h

variable [Fintype V] (R : Type*) [CommRing R] (δ : R)

/-- A graph is closed up by the letter H if the edges of the rest are those of the graph. -/
theorem fill_letterH {V' : Type*} [Fintype V'] [DecidableEq V'] (D : Diagram V Empty)
    (g : V' ⊕ Fin 2 ≃ V) (h : D.pair (Sum.inl (g (Sum.inr 0), 0)) = Sum.inl (g (Sum.inr 1), 0))
    (E : Diagram V' (Fin 4)) (hE : ∀ z, D.pair (Sum.inl (g (place z).1, (place z).2)) =
      Sum.inl (g (place (E.pair z)).1, (place (E.pair z)).2)) :
    fill R δ (E.cls R) (letterH.cls R) = D.cls R := by
  let G := E.sum letterH
  let m := pairLegs (Equiv.refl (Fin 4))
  have hm : ∀ l, m (m l) = l := pairLegs_pairLegs _
  have hvalid : G.GlueValid m := G.glueValid_of_involutive hm
  have hH : ∀ l, G.pair (Sum.inr (Sum.inr l)) = Sum.inl (place (Sum.inr l)) := fun l => by
    fin_cases l <;> rfl
  -- the place of a half-edge is joined to it
  have hplace : ∀ z, G.Reach m (sumEquiv V' (Fin 2) (Fin 4) (Fin 4) (Sum.inl z))
      (Sum.inl (place z)) := by
    rintro (x | l)
    · exact Reach.refl G m _
    · rw [← hH]
      exact (reach_legMap G m _).trans (reach_pair G m _)
  have hproper : G.GlueProper m := (glueProper_iff_reach G hm).2 <| by
    rintro (l | l)
    · exact ⟨_, rfl, hplace (Sum.inr l)⟩
    · exact ⟨Sum.inl (place (Sum.inr l)), rfl, hH l ▸ reach_pair G m _⟩
  have hg : ∀ p q : (V' ⊕ Fin 2) × Fin 3,
      (Sum.inl (g p.1, p.2) : HalfEdge V Empty) = Sum.inl (g q.1, q.2) → p = q := fun p q e => by
    have e' := Sum.inl_injective e
    exact Prod.ext (g.injective (Prod.ext_iff.1 e').1) (Prod.ext_iff.1 e').2
  have hreach : ∀ p q : (V' ⊕ Fin 2) × Fin 3, D.pair (Sum.inl (g p.1, p.2)) =
      Sum.inl (g q.1, q.2) → G.Reach m (Sum.inl p) (Sum.inl q) := by
    intro p q hpq
    obtain ⟨z, rfl⟩ | rfl | rfl := exists_place_eq p
    · obtain rfl := hg _ _ ((hE z).symm.trans hpq)
      refine ((hplace z).symm hm).trans (Reach.trans ?_ (hplace (E.pair z)))
      rw [← sum_pair_inl]
      exact reach_pair G m _
    · obtain rfl := hg (Sum.inr 1, 0) _ (h.symm.trans hpq)
      exact reach_pair G m _
    · obtain rfl := hg (Sum.inr 0, 0) _ ((D.pair_eq_iff.1 h).trans hpq)
      exact reach_pair G m _
  have hgraph : ((G.glue m hvalid).relabelLegs (Equiv.equivEmpty _)).relabel g = D := by
    ext x
    rcases x with ⟨v, i⟩ | l
    · obtain ⟨p, rfl⟩ := g.surjective v
      rw [relabel_pair_inl]
      obtain ⟨q, hq⟩ : ∃ q : (V' ⊕ Fin 2) × Fin 3,
          D.pair (Sum.inl (g p, i)) = Sum.inl (g q.1, q.2) := by
        rcases hx : D.pair (Sum.inl (g p, i)) with ⟨u, k⟩ | l
        · exact ⟨(g.symm u, k), by simp⟩
        · exact l.elim
      have hne : q ≠ (p, i) := by
        rintro rfl
        exact D.pair_ne _ hq
      have hglue : (G.glue m hvalid).pair (Sum.inl (p, i)) = Sum.inl q :=
        glueIncl_injective m ((glueIncl_glue_pair G hvalid _).trans (G.glueEnd_eq_of_reach hm rfl
          rfl (fun e => hne (Sum.inl_injective e)) (hreach (p, i) q hq)))
      rw [relabelLegs_pair_inl, hglue, hq]
      rfl
    · exact l.elim
  rw [fill_cls_cls, glueLoops_eq_zero_of_glueProper hproper, pow_zero, one_smul, ← hgraph,
    cls_relabel]

omit [Fintype V] in
/-- **An edge between different vertices.** -/
theorem exists_pair_ne [Nonempty V] (D : Diagram V Empty) :
    ∃ v w i j, v ≠ w ∧ D.pair (Sum.inl (v, i)) = Sum.inl (w, j) := by
  by_contra hcon
  obtain ⟨v⟩ := ‹Nonempty V›
  have h : ∀ i, ∃ j, D.pair (Sum.inl (v, i)) = Sum.inl (v, j) := fun i => by
    rcases hx : D.pair (Sum.inl (v, i)) with ⟨w, j⟩ | l
    · by_cases hvw : v = w
      · exact ⟨j, hvw ▸ rfl⟩
      · exact absurd ⟨v, w, i, j, hvw, hx⟩ hcon
    · exact l.elim
  choose f hf using h
  have key : ∀ f : Fin 3 → Fin 3, (∀ i, f (f i) = i) → ∃ i, f i = i := by decide
  obtain ⟨i, hi⟩ := key f fun i => by
    have h1 := D.pair_pair (Sum.inl (v, i))
    rw [hf, hf] at h1
    exact (Prod.ext_iff.1 (Sum.inl_injective h1)).2
  exact D.pair_ne _ ((hf i).trans (by rw [hi]))

/-- A bijection that puts two given points last. -/
theorem exists_equiv_two {v w : V} (hvw : v ≠ w) :
    ∃ (n : ℕ) (g : Fin n ⊕ Fin 2 ≃ V), g (Sum.inr 0) = v ∧ g (Sum.inr 1) = w := by
  classical
  have hinj : Function.Injective ![v, w] := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h hvw | exact absurd h.symm hvw
  let s : Set V := Set.range ![v, w]
  refine ⟨Fintype.card (sᶜ : Set V), (Equiv.sumComm _ _).trans ((Equiv.sumCongr
    (Equiv.ofInjective _ hinj) (Fintype.equivFin (sᶜ : Set V)).symm).trans
      (Equiv.Set.sumCompl s)), rfl, rfl⟩

/-- **A trivalent graph with vertices is closed up by the letter H**, up to sign, and the rest has
two vertices less. -/
theorem exists_fill_letterH [Nonempty V] (D : Diagram V Empty) :
    ∃ (n : ℕ) (E : Diagram (Fin n) (Fin 4)) (ε : ℤ), n + 2 = Fintype.card V ∧
      ∀ δ : R, D.cls R = ε • fill R δ (E.cls R) (letterH.cls R) := by
  classical
  obtain ⟨v, w, i, j, hvw, hD⟩ := exists_pair_ne D
  obtain ⟨n, g, rfl, rfl⟩ := exists_equiv_two hvw
  -- turn the two vertices so that the edge is in the first place
  let D' := (D.conj (slotPerm Empty (g (Sum.inr 0)) (Equiv.swap i 0))).conj
    (slotPerm Empty (g (Sum.inr 1)) (Equiv.swap j 0))
  have hD' : D'.pair (Sum.inl (g (Sum.inr 0), 0)) = Sum.inl (g (Sum.inr 1), 0) := by
    have h1 := map_pair_apply (slotPerm Empty (g (Sum.inr 0)) (Equiv.swap i 0)) D
      (Sum.inl (g (Sum.inr 0), i))
    rw [hD, slotPerm_inl_self, slotPerm_inl_of_ne hvw.symm, Equiv.swap_apply_left] at h1
    have h2 := map_pair_apply (slotPerm Empty (g (Sum.inr 1)) (Equiv.swap j 0))
      (D.conj (slotPerm Empty (g (Sum.inr 0)) (Equiv.swap i 0))) (Sum.inl (g (Sum.inr 0), 0))
    rwa [h1, slotPerm_inl_self, slotPerm_inl_of_ne hvw, Equiv.swap_apply_left] at h2
  have hg : ∀ p q : (Fin n ⊕ Fin 2) × Fin 3,
      (Sum.inl (g p.1, p.2) : HalfEdge V Empty) = Sum.inl (g q.1, q.2) → p = q := fun p q e => by
    have e' := Sum.inl_injective e
    exact Prod.ext (g.injective (Prod.ext_iff.1 e').1) (Prod.ext_iff.1 e').2
  obtain ⟨E, hE⟩ := exists_restrict D' (W := Fin n) (M := Fin 4)
    (j := fun z => Sum.inl (g (place z).1, (place z).2)) (fun z z' h => place_injective (hg _ _ h))
    fun z => by
      rcases hx : D'.pair (Sum.inl (g (place z).1, (place z).2)) with ⟨u, k⟩ | l
      · obtain ⟨p, rfl⟩ := g.surjective u
        obtain ⟨z', hz'⟩ | hp | hp := exists_place_eq (p, k)
        · exact ⟨z', by rw [hz']⟩
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
          exact absurd (hg _ (Sum.inr 1, 0) ((D'.pair_eq_iff.1 hx).trans hD')) (place_ne z 1)
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
          exact absurd (hg _ (Sum.inr 0, 0) ((D'.pair_eq_iff.1 hx).trans
            (D'.pair_eq_iff.1 hD').symm)) (place_ne z 0)
      · exact l.elim
  refine ⟨n, E, Equiv.Perm.sign (Equiv.swap i 0) * Equiv.Perm.sign (Equiv.swap j 0), ?_,
    fun δ => ?_⟩
  · rw [← Fintype.card_congr g, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  · rw [fill_letterH R δ D' g hD' E fun z => (hE z).symm, cls_conj_slotPerm, cls_conj_slotPerm,
      smul_smul, smul_smul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap i 0)) with h | h <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap j 0)) with h' | h' <;> simp [h, h']

end Checks.SlTwoReduction

end
