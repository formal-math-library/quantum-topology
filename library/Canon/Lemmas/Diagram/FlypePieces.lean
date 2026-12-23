/-
Flypes keep the connected pieces of a diagram.
-/
import Canon.Diagram.Flype
import Canon.Lemmas.Diagram.FlypeLabels
import Canon.Lemmas.Diagram.Pieces
import Canon.Lemmas.Diagram.Reduced
import Canon.Lemmas.Diagram.StraightenedSingleton

/-!
# Flypes keep the connected pieces of a diagram

A flype along a curve that runs through three faces of one piece does not change which crossings
are joined by chains of arcs: the crossing that the flype carries across the second tangle stays
in its piece, and no other piece is touched.  Hence such a flype keeps the number of connected
pieces, and takes connected diagrams to connected diagrams.

A flype along a curve that crosses another piece, or a component without crossings, exists only for
a diagram in several pieces, and its result is in several pieces as well.

## Main results

* `Diagram.PD.IsFlypeVia.reflTransGen_adj_iff`: two crossings are joined by a chain of arcs in the
  flyped diagram exactly when they are in the diagram.
* `Diagram.PD.IsFlypeVia.numPieces_eq`: the two diagrams have the same number of pieces.
* `Diagram.PD.IsFlypeAcross.not_isConnected`, `Diagram.PD.IsFlypeAcrossLoop.not_isConnected`: the
  other flypes join diagrams in several pieces.
* `Diagram.PD.IsFlype.exists_isFlypeVia`: a flype of a connected diagram, or of a reduced one, is
  along a curve that runs through three faces of one piece.

## The proof

The arcs of the flyped diagram are read off the arcs of the diagram: an arc that the curve does
not cross and that does not end at the crossing `c` is kept; the ends of the crossed arcs are
joined to the new crossing; the two arcs on a strand through `c` are joined into one.  All of
these stay in the pieces of the diagram, because the curve runs through faces of the piece of `c`
(`Diagram.PD.reflTransGen_adj_of_sameCycle_face`).

Conversely, let `W` be the set of the crossings of the piece of `c` that no chain of arcs of the
flyped diagram joins to the new crossing.  No end of a crossed arc lies at a crossing of `W`, and
an arc from `W` leads to `W` or to `c`.  If every arc from `c` leads to `W` or back to `c`, the
piece of `c` has no crossed arc at all, against the face condition.  Otherwise the crossings of
`W` hang on `c` by two opposite darts only, and those of them on the side of one of the two darts
hang on `c` by a single arc; the arcs pair the darts at these crossings except one, and four times
the number of these crossings would be odd.
-/

namespace Diagram

namespace PD

variable {D : PD}

/-- The darts along the boundary of one face lie at crossings of one connected piece. -/
theorem reflTransGen_adj_of_sameCycle_face {a b : D.Dart}
    (h : (D.rotPerm * D.edgePerm).SameCycle a b) : Relation.ReflTransGen D.Adj a.1 b.1 := by
  have key : ∀ n : ℕ,
      Relation.ReflTransGen D.Adj a.1 (((D.rotPerm * D.edgePerm) ^ n) a).1 := by
    intro n
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.tail ⟨(((D.rotPerm * D.edgePerm) ^ n) a).2, rfl⟩
  obtain ⟨n, -, rfl⟩ := h.exists_pow_eq'
  exact key n

/-- A finite set with an involution without fixed points has an even number of elements. -/
private theorem even_card_of_involution {α : Type*} (s : Finset α) (g : α → α)
    (hg : ∀ a ∈ s, g a ∈ s) (hgg : ∀ a ∈ s, g (g a) = a) (hne : ∀ a ∈ s, g a ≠ a) :
    Even s.card := by
  have h := Finset.sum_involution (s := s) (f := fun _ => (1 : ZMod 2)) (fun a _ => g a)
    (fun a ha => by decide) (fun a ha _ => hne a ha) hg hgg
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

section

variable (D) (c : D.Crossing) (j : ZMod 4) (y₁ y₂ : D.Dart) (b : Bool)

/-- The dart `d` is an end of an arc that the curve crosses. -/
private def IsCrossed (d : D.Dart) : Prop := d = y₁ ∨ d = D.edge y₁ ∨ d = y₂ ∨ d = D.edge y₂

/-- The two ends of an arc are crossed together. -/
private theorem isCrossed_edge (d : D.Dart) :
    IsCrossed D y₁ y₂ (D.edge d) ↔ IsCrossed D y₁ y₂ d := by
  have key : ∀ x : D.Dart, D.edge d = x ↔ d = D.edge x := fun x =>
    ⟨fun h => by rw [← h, D.edge_edge], fun h => by rw [h, D.edge_edge]⟩
  unfold IsCrossed
  rw [key, key, key, key, D.edge_edge, D.edge_edge]
  tauto

/-- An end of a crossed arc is joined to the new crossing. -/
private theorem flypeInsert_of_isCrossed {d : D.Dart} (hd : IsCrossed D y₁ y₂ d) :
    ∃ a, D.flypeInsert j y₁ y₂ b (Sum.inl d) = Sum.inr a :=
  D.flypeInsert_inl_of_mem j b hd

/-- An arc that is not crossed is kept when the new crossing is put in. -/
private theorem flypeInsert_of_not_isCrossed {d : D.Dart} (hd : ¬ IsCrossed D y₁ y₂ d) :
    D.flypeInsert j y₁ y₂ b (Sum.inl d) = Sum.inl (D.edge d) := by
  unfold IsCrossed at hd
  simp only [not_or] at hd
  exact D.flypeInsert_inl_of_ne j b hd.1 hd.2.1 hd.2.2.1 hd.2.2.2

/-- In the flyped diagram an end of a crossed arc, not at `c`, is joined to the new crossing. -/
private theorem flypeEdge_of_isCrossed {d : D.Dart} (hd : IsCrossed D y₁ y₂ d) (hc : d.1 ≠ c) :
    (D.flypeEdge c j y₁ y₂ b d).1 = c := by
  obtain ⟨a, ha⟩ := flypeInsert_of_isCrossed D j y₁ y₂ b hd
  simp [flypeEdge, hc, ha, flypeThrough]

/-- In the flyped diagram an arc that is not crossed and does not end at `c` is kept. -/
private theorem flypeEdge_of_ne {d : D.Dart} (hd : ¬ IsCrossed D y₁ y₂ d) (hc : d.1 ≠ c)
    (hc' : (D.edge d).1 ≠ c) : D.flypeEdge c j y₁ y₂ b d = D.edge d := by
  simp [flypeEdge, hc, flypeInsert_of_not_isCrossed D j y₁ y₂ b hd, flypeThrough, hc']

/-- The path from a dart whose arc ends at the dart `a` of `c`: it goes on along the arc that
leaves `c` at the opposite dart. -/
private theorem flypeEdge_of_edge_eq {d : D.Dart} (hd : ¬ IsCrossed D y₁ y₂ d) (hc : d.1 ≠ c)
    {a : ZMod 4} (ha : D.edge d = (c, a)) :
    D.flypeEdge c j y₁ y₂ b d = Sum.elim id (fun a => (c, a))
      (D.flypeThrough c j y₁ y₂ b (D.flypeInsert j y₁ y₂ b (Sum.inl (c, a + 2)))) := by
  simp [flypeEdge, hc, flypeInsert_of_not_isCrossed D j y₁ y₂ b hd, flypeThrough, ha, opp]

variable (S : Finset D.Crossing)

/-- The side of a dart that is not at `c` is the side of its crossing. -/
private theorem flypeSide_of_ne {d : D.Dart} (hd : d.1 ≠ c) :
    D.flypeSide c j S d = decide (d.1 ∈ S) := by
  have h1 : d ≠ (c, j + 1) := fun h => hd (by rw [h])
  have h2 : d ≠ (c, j + 2) := fun h => hd (by rw [h])
  simp [flypeSide, h1, h2]

/-- Opposite darts of `c` lie on different sides. -/
private theorem flypeSide_add_two (hS : c ∉ S) (a : ZMod 4) :
    D.flypeSide c j S (c, a + 2) = !D.flypeSide c j S (c, a) := by
  have key : ∀ j a : ZMod 4, (decide (a + 2 = j + 1) || decide (a + 2 = j + 2)) =
      !(decide (a = j + 1) || decide (a = j + 2)) := by decide
  simpa [flypeSide, hS] using key j a

/-- Every crossing of the piece of `c` is joined to the new crossing in the flyped diagram, for
any relation `Q` on the crossings that contains the arcs of the flyped diagram. -/
private theorem reflTransGen_of_flypeEdge {Q : D.Crossing → D.Crossing → Prop}
    (hQ : ∀ d : D.Dart, Q d.1 (D.flypeEdge c j y₁ y₂ b d).1)
    (hY : ∀ d, IsCrossed D y₁ y₂ d → Relation.ReflTransGen D.Adj c d.1)
    (hS : c ∉ S)
    (hside : ∀ d, ¬ IsCrossed D y₁ y₂ d → D.flypeSide c j S (D.edge d) = D.flypeSide c j S d)
    {x : D.Crossing} (hx : Relation.ReflTransGen D.Adj c x) : Relation.ReflTransGen Q x c := by
  classical
  by_contra hx0
  -- the crossings of the piece of `c` that the new crossing does not reach
  obtain ⟨W, hW⟩ : ∃ W : D.Crossing → Prop, ∀ z, W z ↔
      (Relation.ReflTransGen D.Adj c z ∧ ¬ Relation.ReflTransGen Q z c) := ⟨_, fun _ => Iff.rfl⟩
  have hQ' : ∀ (d : D.Dart) (z : D.Crossing), (D.flypeEdge c j y₁ y₂ b d).1 = z → Q d.1 z := by
    intro d z h
    subst h
    exact hQ d
  have hWc : ¬ W c := fun h => ((hW c).1 h).2 Relation.ReflTransGen.refl
  have hne : ∀ d : D.Dart, W d.1 → d.1 ≠ c := fun d hd h => hWc (h ▸ hd)
  have hstep : ∀ d : D.Dart, W d.1 → ¬ Q d.1 c := fun d hd h =>
    ((hW d.1).1 hd).2 (Relation.ReflTransGen.single h)
  have hstep' : ∀ (d : D.Dart) (z : D.Crossing), W d.1 → Relation.ReflTransGen D.Adj c z →
      Q d.1 z → W z := fun d z hd hz h =>
    (hW z).2 ⟨hz, fun hr => ((hW d.1).1 hd).2 (Relation.ReflTransGen.head h hr)⟩
  -- no end of a crossed arc lies at such a crossing
  have w1 : ∀ d : D.Dart, W d.1 → ¬ IsCrossed D y₁ y₂ d := by
    intro d hd hcr
    exact hstep d hd (hQ' d c (flypeEdge_of_isCrossed D c j y₁ y₂ b hcr (hne d hd)))
  -- an arc from such a crossing leads to such a crossing or to `c`
  have w2 : ∀ d : D.Dart, W d.1 → (D.edge d).1 ≠ c → W (D.edge d).1 := by
    intro d hd hc'
    have h := flypeEdge_of_ne D c j y₁ y₂ b (w1 d hd) (hne d hd) hc'
    exact hstep' d _ hd (((hW d.1).1 hd).1.tail ⟨d.2, rfl⟩) (hQ' d _ (by rw [h]))
  -- the strand through `c` that starts at such a crossing
  have w3 : ∀ a : ZMod 4, W (D.edge (c, a)).1 →
      ¬ IsCrossed D y₁ y₂ (c, a) ∧ ¬ IsCrossed D y₁ y₂ (c, a + 2) ∧
        (W (D.edge (c, a + 2)).1 ∨ ∃ a', D.edge (c, a + 2) = (c, a') ∧
          ¬ IsCrossed D y₁ y₂ (c, a' + 2) ∧ W (D.edge (c, a' + 2)).1) := by
    intro a ha
    have hd1 : ¬ IsCrossed D y₁ y₂ (D.edge (c, a)) := w1 _ ha
    have hdc : (D.edge (c, a)).1 ≠ c := hne _ ha
    have h0 : ¬ IsCrossed D y₁ y₂ (c, a) := fun h => hd1 ((isCrossed_edge D y₁ y₂ (c, a)).2 h)
    have hfe := flypeEdge_of_edge_eq D c j y₁ y₂ b hd1 hdc (D.edge_edge (c, a))
    have hadj : ∀ k : ZMod 4, Relation.ReflTransGen D.Adj c (D.edge (c, k)).1 := fun k =>
      Relation.ReflTransGen.single ⟨k, rfl⟩
    have h2 : ¬ IsCrossed D y₁ y₂ (c, a + 2) := by
      intro h
      obtain ⟨a', ha'⟩ := flypeInsert_of_isCrossed D j y₁ y₂ b h
      rw [ha'] at hfe
      have h' : (D.flypeEdge c j y₁ y₂ b (D.edge (c, a))).1 = c := by rw [hfe]; rfl
      exact hstep _ ha (hQ' _ c h')
    refine ⟨h0, h2, ?_⟩
    rw [flypeInsert_of_not_isCrossed D j y₁ y₂ b h2] at hfe
    by_cases h3 : (D.edge (c, a + 2)).1 = c
    · right
      obtain ⟨a', ha'⟩ : ∃ a', D.edge (c, a + 2) = (c, a') :=
        ⟨(D.edge (c, a + 2)).2, Prod.ext h3 rfl⟩
      rw [ha'] at hfe
      have hfe' : D.flypeEdge c j y₁ y₂ b (D.edge (c, a)) = Sum.elim id (fun a => (c, a))
          (D.flypeInsert j y₁ y₂ b (Sum.inl (c, a' + 2))) := by
        rw [hfe]; simp [flypeThrough, opp]
      have h4 : ¬ IsCrossed D y₁ y₂ (c, a' + 2) := by
        intro h
        obtain ⟨a'', ha''⟩ := flypeInsert_of_isCrossed D j y₁ y₂ b h
        rw [ha''] at hfe'
        have h' : (D.flypeEdge c j y₁ y₂ b (D.edge (c, a))).1 = c := by rw [hfe']; rfl
        exact hstep _ ha (hQ' _ c h')
      rw [flypeInsert_of_not_isCrossed D j y₁ y₂ b h4] at hfe'
      have hfe'' : D.flypeEdge c j y₁ y₂ b (D.edge (c, a)) = D.edge (c, a' + 2) := hfe'
      exact ⟨a', ha', h4, hstep' _ _ ha (hadj _) (hQ' _ _ (by rw [hfe'']))⟩
    · left
      have hfe' : D.flypeEdge c j y₁ y₂ b (D.edge (c, a)) = D.edge (c, a + 2) := by
        rw [hfe]; simp [flypeThrough, h3]
      exact hstep' _ _ ha (hadj _) (hQ' _ _ (by rw [hfe']))
  -- some arc from `c` leads to such a crossing
  have w4 : ∀ z, Relation.ReflTransGen D.Adj c z → W z → ∃ a, W (D.edge (c, a)).1 := by
    intro z hz
    induction hz with
    | refl => exact fun h => absurd h hWc
    | @tail u v _ huv ih =>
      intro hv
      by_cases hu' : W u
      · exact ih hu'
      · obtain ⟨i, hi⟩ := huv
        by_cases huc : u = c
        · rw [huc] at hi
          exact ⟨i, by rw [hi]; exact hv⟩
        · exfalso
          have h := w2 (D.edge (u, i)) (by rw [hi]; exact hv) (by rw [D.edge_edge]; exact huc)
          rw [D.edge_edge] at h
          exact hu' h
  obtain ⟨a, ha⟩ := w4 x hx ((hW x).2 ⟨hx, hx0⟩)
  by_cases case1 : ∀ k : ZMod 4, ¬ IsCrossed D y₁ y₂ (c, k) ∧
      (W (D.edge (c, k)).1 ∨ (D.edge (c, k)).1 = c)
  · -- every arc from `c` leads to such a crossing or back to `c`: the piece has no crossed arc
    have hcl : ∀ z, Relation.ReflTransGen D.Adj c z → z = c ∨ W z := by
      intro z hz
      induction hz with
      | refl => exact Or.inl rfl
      | @tail u v _ huv ih =>
        obtain ⟨i, hi⟩ := huv
        rcases ih with hu | hu
        · rw [hu] at hi
          rcases (case1 i).2 with h | h
          · exact Or.inr (by rw [← hi]; exact h)
          · exact Or.inl (by rw [← hi]; exact h)
        · by_cases hc' : (D.edge (u, i)).1 = c
          · exact Or.inl (by rw [← hi]; exact hc')
          · exact Or.inr (by rw [← hi]; exact w2 (u, i) hu hc')
    rcases hcl y₁.1 (hY y₁ (Or.inl rfl)) with h | h
    · exact (case1 y₁.2).1 (Or.inl (by rw [← h]))
    · exact w1 y₁ h (Or.inl rfl)
  · -- otherwise such crossings hang on `c` by two opposite arcs only
    have hA : ∀ k : ZMod 4, W (D.edge (c, k)).1 → W (D.edge (c, k + 2)).1 := by
      intro k hk
      obtain ⟨n0, n2, h | ⟨a', ha', n4, hw⟩⟩ := w3 k hk
      · exact h
      · exfalso
        apply case1
        have hab : a' ≠ k := by
          rintro rfl
          have h : D.edge (c, a') = (c, a' + 2) := by rw [← ha', D.edge_edge]
          rw [h] at hk
          exact hWc hk
        have hab2 : a' ≠ k + 2 := by
          rintro rfl
          exact D.edge_ne _ ha'
        have hcov : ∀ a' k m : ZMod 4, a' ≠ k → a' ≠ k + 2 →
            m = k ∨ m = k + 2 ∨ m = a' ∨ m = a' + 2 := by decide
        intro m
        rcases hcov a' k m hab hab2 with rfl | rfl | rfl | rfl
        · exact ⟨n0, Or.inl hk⟩
        · exact ⟨n2, Or.inr (by rw [ha'])⟩
        · have h : D.edge (c, m) = (c, k + 2) := by rw [← ha', D.edge_edge]
          refine ⟨?_, Or.inr (by rw [h])⟩
          rw [← ha', isCrossed_edge]
          exact n2
        · exact ⟨n4, Or.inl hw⟩
    have ha2 : W (D.edge (c, a + 2)).1 := hA a ha
    have hodd : ∀ k : ZMod 4, W (D.edge (c, k)).1 → k = a ∨ k = a + 2 := by
      intro k hk
      by_contra hk'
      apply case1
      have hk2 := hA k hk
      have hcov : ∀ a k m : ZMod 4, ¬ (k = a ∨ k = a + 2) →
          m = a ∨ m = a + 2 ∨ m = k ∨ m = k + 2 := by decide
      intro m
      rcases hcov a k m hk' with rfl | rfl | rfl | rfl
      · exact ⟨(w3 _ ha).1, Or.inl ha⟩
      · exact ⟨(w3 _ ha2).1, Or.inl ha2⟩
      · exact ⟨(w3 _ hk).1, Or.inl hk⟩
      · exact ⟨(w3 _ hk2).1, Or.inl hk2⟩
    -- the darts at such crossings on the side of the dart `a` of `c` are paired by the arcs,
    -- except the one at the other end of the arc from that dart
    let T : Finset D.Dart := Finset.univ.filter fun d =>
      W d.1 ∧ decide (d.1 ∈ S) = D.flypeSide c j S (c, a)
    have hT : ∀ d, d ∈ T ↔ W d.1 ∧ decide (d.1 ∈ S) = D.flypeSide c j S (c, a) := fun d => by
      simp [T]
    have hT4 : 4 ∣ T.card := by
      have h : T = (Finset.univ.filter fun z : D.Crossing =>
          W z ∧ decide (z ∈ S) = D.flypeSide c j S (c, a)) ×ˢ (Finset.univ : Finset (ZMod 4)) := by
        ext d
        simp [hT]
      rw [h, Finset.card_product]
      exact Dvd.intro_left _ rfl
    have hd₀ : D.edge (c, a) ∈ T := by
      refine (hT _).2 ⟨ha, ?_⟩
      rw [← flypeSide_of_ne D c j S (hne _ ha)]
      exact hside _ (w3 _ ha).1
    have hev : Even (T.erase (D.edge (c, a))).card := by
      refine even_card_of_involution _ D.edge (fun d hd => ?_) (fun d _ => D.edge_edge d)
        (fun d _ => D.edge_ne d)
      obtain ⟨hd0, hdT⟩ := Finset.mem_erase.1 hd
      obtain ⟨hdW, hds⟩ := (hT d).1 hdT
      have hs : D.flypeSide c j S (D.edge d) = D.flypeSide c j S (c, a) := by
        rw [hside d (w1 d hdW), flypeSide_of_ne D c j S (hne d hdW), hds]
      have hc' : (D.edge d).1 ≠ c := by
        intro h
        have hk : D.edge d = (c, (D.edge d).2) := by rw [← h]
        have hk' : D.edge (c, (D.edge d).2) = d := by rw [← hk, D.edge_edge]
        rcases hodd (D.edge d).2 (by rw [hk']; exact hdW) with h1 | h1
        · rw [h1] at hk'
          exact hd0 hk'.symm
        · rw [hk, h1, flypeSide_add_two D c j S hS] at hs
          cases hb : D.flypeSide c j S (c, a) <;> simp [hb] at hs
      refine Finset.mem_erase.2 ⟨fun h => ?_, (hT _).2 ⟨w2 d hdW hc', ?_⟩⟩
      · have h' : d = (c, a) := by rw [← D.edge_edge d, h, D.edge_edge]
        exact hne d hdW (by rw [h'])
      · rw [← flypeSide_of_ne D c j S hc']
        exact hs
    have hcard := Finset.card_erase_add_one hd₀
    obtain ⟨m, hm⟩ := hT4
    obtain ⟨r, hr⟩ := hev
    omega

/-- The crossing of a dart of the picture with the new crossing: the new crossing stands at the
place of `c`. -/
private def tokenCrossing (t : D.Dart ⊕ ZMod 4) : D.Crossing :=
  Sum.elim (fun d => d.1) (fun _ => c) t

/-- A dart of the new crossing is joined to another dart of the new crossing or to an end of a
crossed arc. -/
private theorem flypeInsert_inr (a : ZMod 4) :
    (∃ a', D.flypeInsert j y₁ y₂ b (Sum.inr a) = Sum.inr a') ∨
      ∃ d, IsCrossed D y₁ y₂ d ∧ D.flypeInsert j y₁ y₂ b (Sum.inr a) = Sum.inl d := by
  simp only [flypeInsert]
  split_ifs <;> simp [IsCrossed]

/-- The arcs of the flyped diagram stay in the connected pieces of the diagram, if the ends of
the crossed arcs lie in the piece of `c`. -/
private theorem reflTransGen_adj_flypeEdge
    (hY : ∀ d, IsCrossed D y₁ y₂ d → Relation.ReflTransGen D.Adj c d.1) (d : D.Dart) :
    Relation.ReflTransGen D.Adj d.1 (D.flypeEdge c j y₁ y₂ b d).1 := by
  have ins : ∀ t, Relation.ReflTransGen D.Adj (tokenCrossing D c t)
      (tokenCrossing D c (D.flypeInsert j y₁ y₂ b t)) := by
    rintro (d | a)
    · by_cases hd : IsCrossed D y₁ y₂ d
      · obtain ⟨a, ha⟩ := flypeInsert_of_isCrossed D j y₁ y₂ b hd
        rw [ha]
        exact D.reflTransGen_adj_symm (hY d hd)
      · rw [flypeInsert_of_not_isCrossed D j y₁ y₂ b hd]
        exact Relation.ReflTransGen.single ⟨d.2, rfl⟩
    · rcases flypeInsert_inr D j y₁ y₂ b a with ⟨a', ha'⟩ | ⟨d, hd, ha'⟩
      · rw [ha']
        exact Relation.ReflTransGen.refl
      · rw [ha']
        exact hY d hd
  have thr : ∀ t, Relation.ReflTransGen D.Adj (tokenCrossing D c t)
      (tokenCrossing D c (D.flypeThrough c j y₁ y₂ b t)) := by
    rintro (d | a)
    · by_cases hd : d.1 = c
      · have h := ins (Sum.inl (D.opp d))
        simp only [flypeThrough, hd, if_true]
        exact hd ▸ h
      · simp only [flypeThrough, hd, if_false]
        exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.refl
  have h0 : tokenCrossing D c (if d.1 = c then Sum.inr d.2 else Sum.inl d) = d.1 := by
    split_ifs with h
    · exact h.symm
    · rfl
  have h1 : ∀ t, (Sum.elim id (fun a => (c, a)) t : D.Dart).1 = tokenCrossing D c t := by
    rintro (d | a) <;> rfl
  unfold flypeEdge
  rw [h1]
  have h := ((ins (if d.1 = c then Sum.inr d.2 else Sum.inl d)).trans (thr _)).trans (thr _)
  rw [h0] at h
  exact h

end

/-- **A flype keeps the connected pieces of a diagram.**  Two crossings are joined by a chain of
arcs in the flyped diagram exactly when they are in the diagram. -/
theorem IsFlypeVia.reflTransGen_adj_iff {D D' : PD} {e : D.Crossing ≃ D'.Crossing}
    {c : D.Crossing} {j : ZMod 4} {y₁ y₂ : D.Dart} {S : Finset D.Crossing}
    (h : D.IsFlypeVia D' e c j y₁ y₂ S) (x x' : D.Crossing) :
    Relation.ReflTransGen D'.Adj (e x) (e x') ↔ Relation.ReflTransGen D.Adj x x' := by
  obtain ⟨⟨-, f₁, -, f₃⟩, ⟨hS, hside, -⟩, -, he, -⟩ := h
  have hY : ∀ d, IsCrossed D y₁ y₂ d → Relation.ReflTransGen D.Adj c d.1 := by
    have h1 : Relation.ReflTransGen D.Adj c y₁.1 := reflTransGen_adj_of_sameCycle_face f₁
    have h2 : Relation.ReflTransGen D.Adj c (D.edge y₂).1 :=
      D.reflTransGen_adj_symm (reflTransGen_adj_of_sameCycle_face f₃)
    rintro d (rfl | rfl | rfl | rfl)
    · exact h1
    · exact h1.tail ⟨_, rfl⟩
    · exact h2.tail ⟨(D.edge d).2, by rw [D.edge_edge]⟩
    · exact h2
  have hside' : ∀ d, ¬ IsCrossed D y₁ y₂ d →
      D.flypeSide c j S (D.edge d) = D.flypeSide c j S d := fun d hd =>
    hside d (fun h => hd (Or.inl h)) (fun h => hd (Or.inr (Or.inr (Or.inl h))))
      (fun h => hd (Or.inr (Or.inl h))) (fun h => hd (Or.inr (Or.inr (Or.inr h))))
  have hr : ∀ d : D.Dart, (D.flypeReflect S d).1 = d.1 := fun d => by
    unfold flypeReflect
    split_ifs <;> rfl
  -- the arcs of `D'` are those of the flyped diagram
  have q1 : ∀ d : D.Dart,
      D'.Adj (e d.1) (e (D.flypeEdge c j y₁ y₂ (D.flypeSide c j S y₁) d).1) := fun d =>
    ⟨(D.flypeReflect S d).2, by rw [← hr d, he d, hr]⟩
  have q2 : ∀ (u : D'.Crossing) (i : ZMod 4), ∃ d : D.Dart, d.1 = e.symm u ∧
      (D'.edge (u, i)).1 = e (D.flypeEdge c j y₁ y₂ (D.flypeSide c j S y₁) d).1 := by
    intro u i
    refine ⟨D.flypeReflect S (e.symm u, i), hr _, ?_⟩
    have h := he (D.flypeReflect S (e.symm u, i))
    have hrr : D.flypeReflect S (D.flypeReflect S (e.symm u, i)) = (e.symm u, i) := by
      unfold flypeReflect
      by_cases hu : e.symm u ∈ S <;> simp [hu]
    rw [hrr, Equiv.apply_symm_apply] at h
    rw [h, hr]
  constructor
  · intro hx
    have h : Relation.ReflTransGen D.Adj (e.symm (e x)) (e.symm (e x')) :=
      Relation.ReflTransGen.lift' (p := D.Adj) e.symm (fun u v huv => ?_) _ _ hx
    · rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    · change Relation.ReflTransGen D.Adj (e.symm u) (e.symm v)
      obtain ⟨i, rfl⟩ := huv
      obtain ⟨d, hd, hd'⟩ := q2 u i
      rw [hd', Equiv.symm_apply_apply, ← hd]
      exact reflTransGen_adj_flypeEdge D c j y₁ y₂ _ hY d
  · intro hx
    refine Relation.ReflTransGen.lift' e (fun u v huv => ?_) _ _ hx
    change Relation.ReflTransGen D'.Adj (e u) (e v)
    have key : ∀ z, Relation.ReflTransGen D.Adj c z →
        Relation.ReflTransGen D'.Adj (e z) (e c) := fun z hz =>
      Relation.ReflTransGen.lift e (fun _ _ hab => hab) _ _
        (reflTransGen_of_flypeEdge D c j y₁ y₂ (D.flypeSide c j S y₁) S
          (Q := fun u v => D'.Adj (e u) (e v)) q1 hY hS hside' hz)
    by_cases hu : Relation.ReflTransGen D.Adj c u
    · exact (key u hu).trans (D'.reflTransGen_adj_symm (key v (hu.tail huv)))
    · obtain ⟨i, rfl⟩ := huv
      have hd : ¬ IsCrossed D y₁ y₂ (u, i) := fun hd => hu (hY _ hd)
      have hc : u ≠ c := fun hc => hu (hc ▸ Relation.ReflTransGen.refl)
      have hc' : (D.edge (u, i)).1 ≠ c := fun hc' =>
        hu (Relation.ReflTransGen.single (D.adj_symm ⟨i, hc'⟩))
      have h := q1 (u, i)
      rw [flypeEdge_of_ne D c j y₁ y₂ _ hd hc hc'] at h
      exact Relation.ReflTransGen.single h

/-- **A flype keeps the number of connected pieces of a diagram.** -/
theorem IsFlypeVia.numPieces_eq {D D' : PD} {e : D.Crossing ≃ D'.Crossing}
    {c : D.Crossing} {j : ZMod 4} {y₁ y₂ : D.Dart} {S : Finset D.Crossing}
    (h : D.IsFlypeVia D' e c j y₁ y₂ S) : D'.numPieces = D.numPieces := by
  rw [D'.numPieces_eq_card, D.numPieces_eq_card]
  exact (Nat.card_congr (Quotient.congr e fun x x' => (h.reflTransGen_adj_iff x x').symm)).symm

/-! ### Flypes that carry the crossing to another piece -/

/-- If the curve of a flype crosses another piece than that of its crossing `c`, no chain of arcs
joins `c` to an end of an arc that the curve crosses. -/
theorem IsFlypeAcross.not_reflTransGen_adj {D D' : PD} {e : D.Crossing ≃ D'.Crossing}
    {c : D.Crossing} {j : ZMod 4} {y₁ y₂ : D.Dart} {S : Finset D.Crossing}
    (h : D.IsFlypeAcross D' e c j y₁ y₂ S) {d : D.Dart}
    (hd : d = y₁ ∨ d = D.edge y₁ ∨ d = y₂ ∨ d = D.edge y₂) :
    ¬ Relation.ReflTransGen D.Adj c d.1 := by
  obtain ⟨⟨-, hball, -, f₁, -⟩, -⟩ := h
  rw [D.mem_ball_iff] at hball
  have hedge : ∀ d : D.Dart, Relation.ReflTransGen D.Adj (D.edge d).1 d.1 := fun d =>
    Relation.ReflTransGen.single ⟨(D.edge d).2, by rw [D.edge_edge]⟩
  have h2 : Relation.ReflTransGen D.Adj y₂.1 y₁.1 :=
    (D.reflTransGen_adj_symm (reflTransGen_adj_of_sameCycle_face f₁)).trans (hedge y₁)
  rcases hd with rfl | rfl | rfl | rfl
  · exact hball
  · exact fun h => hball (h.trans (hedge y₁))
  · exact fun h => hball (h.trans h2)
  · exact fun h => hball ((h.trans (hedge y₂)).trans h2)

/-- The path along an arc and straight across `c` stays in one piece. -/
theorem reflTransGen_adj_goStraight (D : PD) (c : D.Crossing) (d : D.Dart) :
    Relation.ReflTransGen D.Adj d.1 (D.goStraight c (D.goStraight c (D.edge d))).1 := by
  have h : ∀ x : D.Dart, Relation.ReflTransGen D.Adj x.1 (D.goStraight c x).1 := fun x => by
    unfold goStraight
    split_ifs
    · exact Relation.ReflTransGen.single ⟨(D.opp x).2, rfl⟩
    · exact Relation.ReflTransGen.refl
  exact (Relation.ReflTransGen.single ⟨d.2, rfl⟩).trans ((h _).trans (h _))

/-- If the arcs of the piece of `c` are joined straight across `c` and the crossing goes elsewhere,
the diagram that results is not connected. -/
private theorem IsFlypeResult.not_isConnected {D D' : PD} {e : D.Crossing ≃ D'.Crossing}
    {c : D.Crossing} {S : Finset D.Crossing} {f : D.Dart → D.Dart} {n : ℕ}
    (h : D.IsFlypeResult D' e S f n) (hn : D.closedStrands [c] ≤ n)
    (hf : ∀ d : D.Dart, Relation.ReflTransGen D.Adj c d.1 → d.1 ≠ c →
      f d = D.goStraight c (D.goStraight c (D.edge d))) : ¬ D'.IsConnected := by
  obtain ⟨-, he, hl⟩ := h
  rw [D'.isConnected_iff_numPieces_add_loops]
  intro h1
  have h0 : 0 < D'.numPieces := D'.numPieces_pos_iff.2 (e c).pos
  by_cases hc : ∀ i, (D.edge (c, i)).1 = c
  · rw [D.closedStrands_singleton_eq_ite, if_pos hc] at hn
    omega
  · obtain ⟨i, hi⟩ := not_forall.1 hc
    have hr := D'.reachable_of_numPieces_eq_one (by omega) (e (D.edge (c, i)).1) (e c)
    -- the crossings of the piece of `c` other than `c` are joined to each other only
    have key : ∀ u v : D'.Crossing, Relation.ReflTransGen D'.Adj u v →
        (Relation.ReflTransGen D.Adj c (e.symm u) ∧ e.symm u ≠ c) →
        (Relation.ReflTransGen D.Adj c (e.symm v) ∧ e.symm v ≠ c) := by
      intro u v huv hu
      induction huv with
      | refl => exact hu
      | @tail v w _ hvw ih =>
        obtain ⟨a, rfl⟩ := hvw
        have hr : ∀ d : D.Dart, (D.flypeReflect S d).1 = d.1 := fun d => by
          unfold flypeReflect
          split_ifs <;> rfl
        have hrr : D.flypeReflect S (D.flypeReflect S (e.symm v, a)) = (e.symm v, a) := by
          unfold flypeReflect
          by_cases hu : e.symm v ∈ S <;> simp [hu]
        have h := he (D.flypeReflect S (e.symm v, a))
        rw [hrr, Equiv.apply_symm_apply] at h
        rw [h, hr, Equiv.symm_apply_apply, hf _ (by rw [hr]; exact ih.1) (by rw [hr]; exact ih.2)]
        refine ⟨ih.1.trans ?_, D.fst_goStraight_goStraight_edge_ne (by rw [hr]; exact ih.2)⟩
        have := D.reflTransGen_adj_goStraight c (D.flypeReflect S (e.symm v, a))
        rwa [hr] at this
    have := key _ _ hr (by
      rw [Equiv.symm_apply_apply]
      exact ⟨Relation.ReflTransGen.single ⟨i, rfl⟩, hi⟩)
    rw [Equiv.symm_apply_apply] at this
    exact this.2 rfl

/-- Off the crossing `c`, a flype along a curve that crosses another piece joins the arcs of the
piece of `c` straight across `c`. -/
theorem IsFlypeAcross.flypeEdge_eq {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {c : D.Crossing}
    {j : ZMod 4} {y₁ y₂ : D.Dart} {S : Finset D.Crossing} (h : D.IsFlypeAcross D' e c j y₁ y₂ S)
    (b : Bool) {d : D.Dart} (hd : Relation.ReflTransGen D.Adj c d.1) (hc : d.1 ≠ c) :
    D.flypeEdge c j y₁ y₂ b d = D.goStraight c (D.goStraight c (D.edge d)) := by
  have hins : ∀ x : D.Dart, Relation.ReflTransGen D.Adj c x.1 →
      D.flypeInsert j y₁ y₂ b (Sum.inl x) = Sum.inl (D.edge x) := fun x hx =>
    flypeInsert_of_not_isCrossed D j y₁ y₂ b fun hx' => h.not_reflTransGen_adj hx' hx
  have hthr : ∀ x : D.Dart,
      D.flypeThrough c j y₁ y₂ b (Sum.inl x) = Sum.inl (D.goStraight c x) := by
    intro x
    by_cases hx : x.1 = c
    · have hx' : (D.opp x).1 = c := hx
      simp only [flypeThrough, goStraight, if_pos hx]
      exact hins _ (hx' ▸ Relation.ReflTransGen.refl)
    · simp only [flypeThrough, goStraight, if_neg hx]
  rw [flypeEdge, if_neg hc, hins d hd, hthr, hthr]
  rfl

/-- A flype along a curve that crosses another piece leads from a diagram in several pieces to a
diagram in several pieces. -/
theorem IsFlypeAcross.not_isConnected {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {c : D.Crossing}
    {j : ZMod 4} {y₁ y₂ : D.Dart} {S : Finset D.Crossing} (h : D.IsFlypeAcross D' e c j y₁ y₂ S) :
    ¬ D.IsConnected ∧ ¬ D'.IsConnected := by
  refine ⟨fun hD => ?_, h.2.2.not_isConnected (Nat.le_add_left _ _)
    fun d hd hc => h.flypeEdge_eq _ hd hc⟩
  have h0 : 0 < D.numPieces := D.numPieces_pos_iff.2 c.pos
  rw [D.isConnected_iff_numPieces_add_loops] at hD
  exact h.not_reflTransGen_adj (Or.inl rfl) (D.reachable_of_numPieces_eq_one (by omega) c y₁.1)

/-- A flype along a curve that crosses a component without crossings leads from a diagram in several
pieces to a diagram in several pieces. -/
theorem IsFlypeAcrossLoop.not_isConnected {D D' : PD} {e : D.Crossing ≃ D'.Crossing}
    {c : D.Crossing} {j : ZMod 4} {S : Finset D.Crossing} (h : D.IsFlypeAcrossLoop D' e c j S) :
    ¬ D.IsConnected ∧ ¬ D'.IsConnected := by
  refine ⟨fun hD => ?_, h.2.2.not_isConnected (Nat.le_add_left _ _) fun d _ hc =>
    D.flypeEdgeLoop_of_ne j hc⟩
  have h0 : 0 < D.numPieces := D.numPieces_pos_iff.2 c.pos
  have h1 := h.1.1
  rw [D.isConnected_iff_numPieces_add_loops] at hD
  omega

/-- A crossing that a flype carries over to another piece or to a component without crossings is
nugatory: the curve passes through two of its corners in one face. -/
theorem IsFlypeAcross.isNugatory {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {c : D.Crossing}
    {j : ZMod 4} {y₁ y₂ : D.Dart} {S : Finset D.Crossing} (h : D.IsFlypeAcross D' e c j y₁ y₂ S) :
    D.IsNugatory c :=
  ⟨j + 1, j + 3, (by decide : ∀ j : ZMod 4, j + 1 ≠ j + 3) j, h.1.2.2.1⟩

/-- A crossing that a flype carries over to a component without crossings is nugatory. -/
theorem IsFlypeAcrossLoop.isNugatory {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {c : D.Crossing}
    {j : ZMod 4} {S : Finset D.Crossing} (h : D.IsFlypeAcrossLoop D' e c j S) : D.IsNugatory c :=
  ⟨j + 1, j + 3, (by decide : ∀ j : ZMod 4, j + 1 ≠ j + 3) j, h.1.2⟩

/-- A flype of a connected diagram, or of a reduced one, is a flype along a curve that runs through
three faces of one piece. -/
theorem IsFlype.exists_isFlypeVia {D D' : PD} (h : D.IsFlype D')
    (hD : D.IsConnected ∨ D.IsReduced) :
    ∃ (D₁ : PD) (e : D.Crossing ≃ D₁.Crossing) (c : D.Crossing) (j : ZMod 4) (y₁ y₂ : D.Dart)
      (S : Finset D.Crossing), D.IsFlypeVia D₁ e c j y₁ y₂ S ∧ D₁.Iso D' := by
  obtain ⟨-, -, D₁, e, c, j, S, ⟨y₁, y₂, h | h⟩ | h, hi⟩ := h
  · exact ⟨D₁, e, c, j, y₁, y₂, S, h, hi⟩
  · exact (hD.elim h.not_isConnected.1 fun hD => hD c h.isNugatory).elim
  · exact (hD.elim h.not_isConnected.1 fun hD => hD c h.isNugatory).elim

end PD

end Diagram
