import Mathlib.Topology.Connected.Clopen
import Mathlib.Logic.Relation
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.Pieces

section

/-
A finite union of closed connected sets is connected exactly when its intersection graph is.
-/

/-!
# Connectedness of a finite union of closed connected sets

Let `s i` be finitely many closed connected subsets of a topological space.  Their union is
connected exactly when there is at least one of them and any two of them are joined by a chain in
which each set meets the next one: `isConnected_iUnion_iff_reflTransGen`.
-/

open Set

variable {X ι : Type*} [TopologicalSpace X]

/-- A finite union of closed connected sets is connected exactly when the family is not empty and
any two of its members are joined by a chain of members each of which meets the next. -/
theorem isConnected_iUnion_iff_reflTransGen [Finite ι] {s : ι → Set X}
    (hc : ∀ i, IsConnected (s i)) (hcl : ∀ i, IsClosed (s i)) :
    IsConnected (⋃ i, s i) ↔ Nonempty ι ∧
      ∀ i j, Relation.ReflTransGen (fun a b => (s a ∩ s b).Nonempty) i j := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.nonempty
    obtain ⟨i₀, -⟩ := mem_iUnion.1 hx
    refine ⟨⟨i₀⟩, fun i j => ?_⟩
    by_contra hij
    set S : Set ι := {a | Relation.ReflTransGen (fun a b => (s a ∩ s b).Nonempty) i a} with hS
    set A : Set X := ⋃ a ∈ S, s a with hA
    set B : Set X := ⋃ a ∈ Sᶜ, s a with hB
    have hAc : IsClosed A := (toFinite S).isClosed_biUnion fun a _ => hcl a
    have hBc : IsClosed B := (toFinite Sᶜ).isClosed_biUnion fun a _ => hcl a
    have hcover : (⋃ a, s a) ⊆ A ∪ B := by
      intro x hx
      obtain ⟨a, ha⟩ := mem_iUnion.1 hx
      by_cases haS : a ∈ S
      · exact Or.inl (mem_biUnion haS ha)
      · exact Or.inr (mem_biUnion haS ha)
    have hdisj : (⋃ a, s a) ∩ (A ∩ B) = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
      rintro ⟨-, hxA, hxB⟩
      obtain ⟨a, haS, hxa⟩ := mem_iUnion₂.1 hxA
      obtain ⟨b, hbS, hxb⟩ := mem_iUnion₂.1 hxB
      exact hbS (Relation.ReflTransGen.tail haS ⟨x, hxa, hxb⟩)
    obtain ⟨xi, hxi⟩ := (hc i).nonempty
    obtain ⟨xj, hxj⟩ := (hc j).nonempty
    have hi : xi ∈ A := mem_biUnion (Relation.ReflTransGen.refl : i ∈ S) hxi
    have hj : xj ∈ B := mem_biUnion (show j ∈ Sᶜ from hij) hxj
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 h.isPreconnected A B hAc hBc hcover hdisj
      with h1 | h1
    · have hjA : xj ∈ A := h1 (mem_iUnion.2 ⟨j, hxj⟩)
      have : xj ∈ (⋃ a, s a) ∩ (A ∩ B) := ⟨mem_iUnion.2 ⟨j, hxj⟩, hjA, hj⟩
      rw [hdisj] at this
      exact this
    · have hiB : xi ∈ B := h1 (mem_iUnion.2 ⟨i, hxi⟩)
      have : xi ∈ (⋃ a, s a) ∩ (A ∩ B) := ⟨mem_iUnion.2 ⟨i, hxi⟩, hi, hiB⟩
      rw [hdisj] at this
      exact this
  · rintro ⟨hn, h⟩
    exact IsConnected.iUnion_of_reflTransGen hc h


end

section

/-
The code of a plane diagram is in one piece exactly when the curves form a connected set.
-/

/-!
# Connected codes and connected plane diagrams

Let the code `P` be read off the plane diagram `D` (`Diagram.PD.Presents`).  Then the picture of
`P` is in one piece, which for a code means `P.numPieces + P.loops = 1`, exactly when the union of
the curves of `D` is a connected subset of the plane:

* `Diagram.PD.IsMarking.numPieces_add_loops_eq_one_iff`, for a given marking;
* `Diagram.PD.Presents.numPieces_add_loops_eq_one_iff`.

Both sides are spelled out, so that the statement links the two notions of a connected diagram
without resting on either definition.
-/

open Set

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- Darts on one strand component of a code sit at crossings that are joined by a chain of
arcs. -/
theorem reflTransGen_adj_of_circleSetoid (P : PD) {d d' : P.Dart}
    (h : StateCircles.circleSetoid P.edge P.opp d d') : Relation.ReflTransGen P.Adj d.1 d'.1 := by
  have hle : StateCircles.circleSetoid P.edge P.opp ≤ Setoid.comap Prod.fst P.pieceSetoid :=
    StateCircles.circleSetoid_le (fun x => Relation.ReflTransGen.single ⟨x.2, rfl⟩)
      (fun x => Relation.ReflTransGen.refl)
  exact hle h

/-- Two darts that sit on the same curve of the plane diagram are at crossings joined by a chain
of arcs of the code. -/
theorem IsMarking.reflTransGen_adj_of_comp_eq (h : P.IsMarking o D comp par) {d d' : P.Dart}
    (hc : comp d = comp d') : Relation.ReflTransGen P.Adj d.1 d'.1 :=
  P.reflTransGen_adj_of_circleSetoid (h.rel_of_comp_eq hc)

/-- The curves through the darts of one crossing meet, or are the same curve. -/
theorem IsMarking.meets_of_fst_eq (h : P.IsMarking o D comp par) {d d' : P.Dart}
    (hd : d.1 = d'.1) : (range (D (comp d)) ∩ range (D (comp d'))).Nonempty := by
  refine ⟨D (comp d) (par d), ⟨par d, rfl⟩, par d', ?_⟩
  rw [h.apply_dart_eq d, h.apply_dart_eq d', hd]

/-- If two different curves of the plane diagram meet, some crossing of the code has a dart on
each of them. -/
theorem IsMarking.exists_darts_of_meets (h : P.IsMarking o D comp par) {i j : Fin k}
    (hij : i ≠ j) (hm : (range (D i) ∩ range (D j)).Nonempty) :
    ∃ d d' : P.Dart, d.1 = d'.1 ∧ comp d = i ∧ comp d' = j := by
  obtain ⟨p, ⟨s, hs⟩, t, ht⟩ := hm
  have hp : p ∈ D.crossings := ⟨i, j, s, t, hs, ht, fun hsp => hij hsp.1⟩
  obtain ⟨c, -, hc⟩ := h.2.2.2.2.1.surjOn hp
  have key : ∀ (a : Fin k) (u : ℝ), D a u = p → ∃ d : P.Dart, d.1 = c ∧ comp d = a := by
    intro a u hu
    have hc' : D a u = D (comp (c, 0)) (par (c, 0)) := hu.trans hc.symm
    rcases D.sameParam_or_sameParam (h.2.1 c).1 hc' (h.2.1 c).2 with h1 | h1
    · exact ⟨(c, 0), rfl, h1.1.symm⟩
    · exact ⟨(c, 1), rfl, h1.1.symm⟩
  obtain ⟨d, hd, hdi⟩ := key i s hs
  obtain ⟨d', hd', hdj⟩ := key j t ht
  exact ⟨d, d', hd.trans hd'.symm, hdi, hdj⟩

/-- **A code is in one piece exactly when the curves of its plane diagram form a connected set.**
Let the darts of the code `P` be placed on the plane diagram `D` by a marking.  Then `P` has
exactly one piece, counting each component without crossings as a piece, if and only if the union
of the curves of `D` is connected. -/
theorem IsMarking.numPieces_add_loops_eq_one_iff (h : P.IsMarking o D comp par) :
    P.numPieces + P.loops = 1 ↔ IsConnected (⋃ i, range (D i)) := by
  have hcl : ∀ i, IsClosed (range (D i)) := fun i => by
    rw [← (D.periodic i).image_Icc (by positivity : (0 : ℝ) < 2 * Real.pi) 0]
    exact (isCompact_Icc.image (D.contDiff i).continuous).isClosed
  have hco : ∀ i, IsConnected (range (D i)) := fun i =>
    isConnected_range (D.contDiff i).continuous
  rw [isConnected_iUnion_iff_reflTransGen hco hcl]
  have hloops : P.loops = Nat.card {i : Fin k // ∀ t, D i t ∉ D.crossings} := h.2.2.2.2.2.2
  have hmaps : ∀ c : P.Crossing, D (comp (c, 0)) (par (c, 0)) ∈ D.crossings := fun c =>
    h.2.2.2.2.1.mapsTo (mem_univ c)
  constructor
  · intro h1
    rcases Nat.eq_zero_or_pos P.numPieces with h0 | h0
    · -- no crossing: a single curve
      have hn : P.numCrossings = 0 := P.numPieces_eq_zero_iff.1 h0
      have hempty : D.crossings = ∅ := by
        ext p
        simp only [mem_empty_iff_false, iff_false]
        intro hp
        obtain ⟨c, -, -⟩ := h.2.2.2.2.1.surjOn hp
        exact (hn ▸ c : Fin 0).elim0
      have hk : k = 1 := by
        have e : {i : Fin k // ∀ t, D i t ∉ D.crossings} ≃ Fin k :=
          Equiv.subtypeUnivEquiv fun i t => by rw [hempty]; exact notMem_empty _
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin] at hloops
        omega
      subst hk
      exact ⟨⟨0⟩, fun i j => by rw [Subsingleton.elim i j]⟩
    · -- one piece with crossings, and every curve passes through a crossing
      have hpieces : P.numPieces = 1 := by omega
      have hl : P.loops = 0 := by omega
      have hdart : ∀ i : Fin k, ∃ d : P.Dart, comp d = i := by
        intro i
        by_contra hno
        have hi : ∀ t, D i t ∉ D.crossings := fun t ht => hno (h.exists_comp_eq ht)
        have : Nonempty {i : Fin k // ∀ t, D i t ∉ D.crossings} := ⟨⟨i, hi⟩⟩
        rw [hloops] at hl
        exact (Nat.card_pos (α := {i : Fin k // ∀ t, D i t ∉ D.crossings})).ne' hl
      have hc0 : 0 < P.numCrossings := P.numPieces_pos_iff.1 h0
      have hchain : ∀ c c' : P.Crossing, Relation.ReflTransGen P.Adj c c' →
          ∀ d d' : P.Dart, d.1 = c → d'.1 = c' → Relation.ReflTransGen
            (fun a b => (range (D a) ∩ range (D b)).Nonempty) (comp d) (comp d') := by
        intro c c' hcc
        induction hcc with
        | refl =>
          intro d d' hd hd'
          exact Relation.ReflTransGen.single (h.meets_of_fst_eq (hd.trans hd'.symm))
        | @tail b c'' _ hbc ih =>
          intro d d' hd hd'
          obtain ⟨i, hi⟩ := hbc
          have h1 := ih d (b, i) hd rfl
          have h2 : comp (P.edge (b, i)) = comp (b, i) := h.comp_edge (b, i)
          have h3 := h.meets_of_fst_eq (d := P.edge (b, i)) (d' := d') (hi.trans hd'.symm)
          rw [h2] at h3
          exact h1.tail h3
      refine ⟨⟨comp (⟨0, hc0⟩, 0)⟩, fun i j => ?_⟩
      obtain ⟨d, rfl⟩ := hdart i
      obtain ⟨d', rfl⟩ := hdart j
      exact hchain d.1 d'.1 (P.reachable_of_numPieces_eq_one hpieces d.1 d'.1) d d' rfl rfl
  · rintro ⟨⟨i₀⟩, hchain⟩
    by_cases hempty : D.crossings = ∅
    · -- no crossing: the curves are disjoint, so there is only one
      have hn : P.numCrossings = 0 := by
        by_contra hne
        have := hmaps ⟨0, Nat.pos_of_ne_zero hne⟩
        rw [hempty] at this
        exact this
      have hsub : ∀ i j : Fin k, Relation.ReflTransGen
          (fun a b => (range (D a) ∩ range (D b)).Nonempty) i j → i = j := by
        intro i j hij
        induction hij with
        | refl => rfl
        | @tail b c _ hbc ih =>
          rw [ih]
          by_contra hne
          obtain ⟨p, ⟨s, hs⟩, t, ht⟩ := hbc
          have hp : p ∈ D.crossings := ⟨b, c, s, t, hs, ht, fun hsp => hne hsp.1⟩
          rw [hempty] at hp
          exact hp
      have hk : Nat.card {i : Fin k // ∀ t, D i t ∉ D.crossings} = 1 := by
        rw [Nat.card_eq_one_iff_unique]
        exact ⟨⟨fun a b => Subtype.ext ((hsub a.1 i₀ (hchain _ _)).trans
          (hsub b.1 i₀ (hchain _ _)).symm)⟩, ⟨⟨i₀, fun t => by rw [hempty]; exact notMem_empty _⟩⟩⟩
      rw [P.numPieces_eq_zero_iff.2 hn, hloops, hk]
    · -- crossings: every curve passes through one, and the crossings are joined
      obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.2 hempty
      obtain ⟨c₀, -, -⟩ := h.2.2.2.2.1.surjOn hp
      have hc0 : 0 < P.numCrossings := c₀.pos
      have hcross : ∀ i : Fin k, ∃ t, D i t ∈ D.crossings := by
        intro i
        have hhead : ∀ j : Fin k, Relation.ReflTransGen
            (fun a b => (range (D a) ∩ range (D b)).Nonempty) i j →
            i = j ∨ ∃ t, D i t ∈ D.crossings := by
          intro j hij
          induction hij using Relation.ReflTransGen.head_induction_on with
          | refl => exact Or.inl rfl
          | @head a b hab _ ih =>
            by_cases hne : a = b
            · rw [hne]; exact ih
            · obtain ⟨q, ⟨s, hs⟩, t, ht⟩ := hab
              exact Or.inr ⟨s, hs ▸ ⟨a, b, s, t, hs, ht, fun hsp => hne hsp.1⟩⟩
        obtain ⟨i', j', s, t, hs, ht, hne⟩ := hp
        by_cases hi : i = i'
        · by_cases hj : i = j'
          · exact ⟨s, hi ▸ hs ▸ ⟨i', j', s, t, hs, ht, hne⟩⟩
          · rcases hhead j' (hchain i j') with h1 | h1
            · exact absurd h1 hj
            · exact h1
        · rcases hhead i' (hchain i i') with h1 | h1
          · exact absurd h1 hi
          · exact h1
      have hl : P.loops = 0 := by
        rw [hloops, Nat.card_eq_zero]
        exact Or.inl ⟨fun a => by
          obtain ⟨t, ht⟩ := hcross a.1
          exact a.2 t ht⟩
      have hreach : ∀ i j : Fin k, Relation.ReflTransGen
          (fun a b => (range (D a) ∩ range (D b)).Nonempty) i j →
          ∀ d d' : P.Dart, comp d = i → comp d' = j → Relation.ReflTransGen P.Adj d.1 d'.1 := by
        intro i j hij
        induction hij with
        | refl =>
          intro d d' hd hd'
          exact h.reflTransGen_adj_of_comp_eq (hd.trans hd'.symm)
        | @tail b c _ hbc ih =>
          intro d d' hd hd'
          by_cases hne : b = c
          · exact ih d d' hd (hd'.trans hne.symm)
          · obtain ⟨e, e', hee, he, he'⟩ := h.exists_darts_of_meets hne hbc
            have h1 := ih d e hd he
            have h2 := h.reflTransGen_adj_of_comp_eq (he'.trans hd'.symm)
            rw [hee] at h1
            exact h1.trans h2
      have hpieces : P.numPieces = 1 :=
        P.numPieces_eq_one_of_reachable hc0 fun c c' =>
          hreach _ _ (hchain (comp (c, 0)) (comp (c', 0))) (c, 0) (c', 0) rfl rfl
      rw [hpieces, hl]

/-- **A code is in one piece exactly when the curves of its plane diagram form a connected set.**
If the oriented code `(P, o)` is read off the plane diagram `D`, then `P` has exactly one piece,
counting each component without crossings as a piece, if and only if the union of the curves of
`D` is connected. -/
theorem Presents.numPieces_add_loops_eq_one_iff (h : P.Presents o D) :
    P.numPieces + P.loops = 1 ↔ IsConnected (⋃ i, range (D i)) := by
  obtain ⟨comp, par, hm⟩ := h
  exact hm.numPieces_add_loops_eq_one_iff

end PD

end Diagram


end
