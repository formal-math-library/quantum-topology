import Canon.Jacobi.Primitive
import Canon.Jacobi.WheelDiagram.Sanity
import Canon.Lemmas.Jacobi.SO3Weight
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Lemmas.Jacobi.Kirchhoff
import Canon.Lemmas.Jacobi.LegBound
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.SplitSumSTU
import Canon.Lemmas.Jacobi.SplitSumValues
import Canon.Lemmas.Jacobi.TwoChords
import Canon.Jacobi.TangleLift
import Canon.Lemmas.ChordDiagram.Code
import Canon.Lemmas.Jacobi.ClosedPrimitive
import Canon.Lemmas.Jacobi.OneLeg
import Canon.ChordDiagram.Primitive.Sanity
import Canon.Lemmas.Checks.ClosedWheel
import Canon.Lemmas.Checks.Jacobi.CompletedChordSpace
import Canon.Lemmas.FiniteTypeBound.PrimitiveDecomposition
import Canon.Lemmas.Jacobi.OneLoop.GroupLike
import Canon.Lemmas.Jacobi.InsertAtConnected
import Canon.Lemmas.Jacobi.LinkRelation
import Canon.Lemmas.Jacobi.StateSumInsert

/-!
# Tests for the chord diagrams as closed diagrams and for the filtration of the primitive space

The values of the filtration in low degree, its bound `j ≤ n + 1`, and that it lies in
the primitive space of the coproduct of closed diagrams, which two separate chords do not.  The last
section has the facts that are known in every degree, `P_n^n = P_n` and, for odd `n`, even
`P_n^(n-1) = P_n`, while for even `n` the wheel with `n` spokes is missing there, and the dimensions
of all terms up to degree four.
-/

namespace Jacobi.PrimitiveSanity

open Diagram TangleDiagram TangleSpace WheelSanity

/-- The filtration grows with the bound on the number of legs. -/
theorem primitiveFiltration_mono (k : Type*) [CommRing k] (n : ℕ) {i j : ℕ} (h : i ≤ j) :
    primitiveFiltration k n i ≤ primitiveFiltration k n j := by
  refine Submodule.span_mono ?_
  rintro x ⟨D, hc, hd, hl, rfl⟩
  exact ⟨D, hc, hd, hl.trans h, rfl⟩

/-- Every term of the filtration of `P_n` lies in the part of degree `n`. -/
theorem primitiveFiltration_le_degreePart (k : Type*) [CommRing k] (n j : ℕ) :
    primitiveFiltration k n j ≤ degreePart k (fun _ : Unit => SiteKind.circle) n := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨D, -, hd, -, rfl⟩
  exact hd ▸ of_mem_degreePart k _ D

/-- The class of a connected closed diagram lies in the term given by its degree and the number
of its legs. -/
theorem of_mem_primitiveFiltration (k : Type*) [CommRing k] (D : TangleDiagram Unit)
    (h : D.graph.Connected) :
    of k _ D ∈ primitiveFiltration k D.degree (D.numLegs ()) :=
  Submodule.subset_span ⟨D, h, rfl, le_rfl, rfl⟩

/-- The number of legs of a diagram with one site is the length of its list of legs. -/
theorem card_legs_eq_numLegs (D : TangleDiagram Unit) : Fintype.card D.L = D.numLegs () := by
  have h : (D.legs ()).toFinset = Finset.univ := by
    ext l
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    obtain ⟨s, hs⟩ := D.legs_cover l
    exact hs
  rw [← Finset.card_univ, ← h, List.toFinset_card_of_nodup (D.legs_nodup ())]
  rfl

/-- There is no connected diagram of degree zero: the filtration of `P_0` is zero. -/
theorem primitiveFiltration_zero_left (k : Type*) [CommRing k] (j : ℕ) :
    primitiveFiltration k 0 j = ⊥ := by
  refine le_bot_iff.mp (Submodule.span_le.mpr ?_)
  rintro x ⟨D, hc, hd, -, rfl⟩
  exfalso
  have h2 := D.two_dvd_card
  have h0 : Fintype.card D.V + Fintype.card D.L = 0 := by
    unfold TangleDiagram.degree at hd
    omega
  obtain ⟨a⟩ := hc.1
  rcases a with v | l
  · have := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  · have := Fintype.card_pos_iff.mpr ⟨l⟩
    omega

/-- A connected diagram has a leg: no term of the filtration bounds the number of legs by
zero, `P_n^0 = 0`. -/
theorem primitiveFiltration_zero_right (k : Type*) [CommRing k] (n : ℕ) :
    primitiveFiltration k n 0 = ⊥ := by
  refine le_bot_iff.mp (Submodule.span_le.mpr ?_)
  rintro x ⟨D, hc, -, hl, rfl⟩
  exfalso
  have h0 : Fintype.card D.L = 0 := by rw [card_legs_eq_numLegs]; omega
  have hL : IsEmpty D.L := Fintype.card_eq_zero_iff.mp h0
  obtain ⟨a⟩ := hc.1
  rcases a with v | l
  · obtain ⟨l, -⟩ := D.linked_leg v
    exact hL.false l
  · exact hL.false l

/-- A connected closed diagram of degree `n` has at most `n + 1` legs: a connected graph with
`v` trivalent vertices has at most `v + 2` univalent ones. -/
theorem numLegs_le_degree_add_one (D : TangleDiagram Unit) (h : D.graph.Connected) :
    D.numLegs () ≤ D.degree + 1 := by
  have h1 := D.graph.card_legs_le_of_connected h
  rw [← card_legs_eq_numLegs]
  unfold TangleDiagram.degree
  omega

/-- The filtration of `P_n` by the number of legs stops at `n + 1` legs: `P_n^j = P_n^(n+1)` for
all `j ≥ n + 1`, so that `P_n^(n+1)` is the span of all connected closed diagrams of degree
`n`. -/
theorem primitiveFiltration_eq_of_le (k : Type*) [CommRing k] (n : ℕ) {j : ℕ} (h : n + 1 ≤ j) :
    primitiveFiltration k n j = primitiveFiltration k n (n + 1) := by
  refine le_antisymm (Submodule.span_mono ?_) (primitiveFiltration_mono k n h)
  rintro x ⟨D, hc, hd, -, rfl⟩
  exact ⟨D, hc, hd, hd ▸ numLegs_le_degree_add_one D hc, rfl⟩

/-- A diagram with an edge joining two half-edges of one trivalent vertex has class zero when
`2` is invertible: exchanging the two half-edges does not change the diagram. -/
theorem of_eq_zero_of_pair_slots (k : Type*) [CommRing k] [Invertible (2 : k)] {S : Type}
    (κ : S → SiteKind) (D : TangleDiagram S) (v : D.V) {j m : Fin 3} (hjm : j ≠ m)
    (h : D.graph.pair (Sum.inl (v, j)) = Sum.inl (v, m)) : of k κ D = 0 := by
  have hG : D.graph.conj (Equiv.swap (Sum.inl (v, j)) (Sum.inl (v, m))) = D.graph := by
    rw [← h]
    exact conj_swap_self_pair D.graph _
  have hiso : Iso κ D (D.swapSlots v j m) := by
    obtain ⟨V, L, G, legs, h1, h2, h3, h4⟩ := D
    exact Iso.of_same hG (fun _ => rfl) ..
  have h1 : of k κ (D.swapSlots v j m) = of k κ D := of_iso hiso
  have h2 : of k κ (D.swapSlots v j m) = - of k κ D := of_swapSlots D v hjm
  have h3 : (2 : k) • of k κ D = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    rw [h2, neg_add_cancel]
  have h4 := congrArg (fun x => (⅟ (2 : k)) • x) h3
  simpa using h4

/-- A connected closed diagram of degree one with at most one leg is a trivalent vertex with a
loop, joined to the Wilson loop by one edge; its class is zero. So `P_1^1 = 0`. -/
theorem primitiveFiltration_one_one (k : Type*) [CommRing k] [Invertible (2 : k)] :
    primitiveFiltration k 1 1 = ⊥ := by
  refine le_bot_iff.mp (Submodule.span_le.mpr ?_)
  rintro x ⟨D, -, hd, hl, rfl⟩
  have h2 := D.two_dvd_card
  have hL := card_legs_eq_numLegs D
  have hVL : Fintype.card D.V + Fintype.card D.L = 2 := by
    unfold TangleDiagram.degree at hd
    omega
  have hL1 : Fintype.card D.L = 1 := by
    rcases Nat.eq_zero_or_pos (Fintype.card D.L) with h0 | hpos
    · exfalso
      have hV : 0 < Fintype.card D.V := by omega
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp hV
      obtain ⟨l, -⟩ := D.linked_leg v
      have := Fintype.card_pos_iff.mpr ⟨l⟩
      omega
    · omega
  have hV1 : Fintype.card D.V = 1 := by omega
  obtain ⟨ℓ, hℓ⟩ := Fintype.card_eq_one_iff.mp hL1
  obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.mp hV1
  -- the slot of the vertex that carries the edge to the leg
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, D.graph.pair (Sum.inr ℓ) = Sum.inl (v, i) := by
    rcases hp : D.graph.pair (Sum.inr ℓ) with ⟨v', i⟩ | l'
    · exact ⟨i, by rw [hv v']⟩
    · exact absurd (by rw [hp, hℓ l']) (D.graph.pair_ne (Sum.inr ℓ))
  have hi' : D.graph.pair (Sum.inl (v, i)) = Sum.inr ℓ := by rw [← hi, D.graph.pair_pair]
  have hcases : ∀ a m : Fin 3, m = a ∨ m = a + 1 ∨ m = a + 2 := by decide
  have hne : ∀ a : Fin 3, a + 1 ≠ a ∧ a + 1 ≠ a + 2 := by decide
  have hloop : D.graph.pair (Sum.inl (v, i + 1)) = Sum.inl (v, i + 2) := by
    rcases hp : D.graph.pair (Sum.inl (v, i + 1)) with ⟨v', m⟩ | l'
    · rw [hv v']
      rcases hcases i m with hm | hm | hm
      · exfalso
        have := congrArg D.graph.pair hp
        rw [D.graph.pair_pair, hv v', hm, hi'] at this
        exact Sum.inl_ne_inr this
      · exact absurd (by rw [hp, hv v', hm]) (D.graph.pair_ne (Sum.inl (v, i + 1)))
      · rw [hm]
    · exfalso
      have := congrArg D.graph.pair hp
      rw [D.graph.pair_pair, hℓ l', hi] at this
      exact (hne i).1 (congrArg Prod.snd (Sum.inl_injective this))
  exact of_eq_zero_of_pair_slots k _ D v (hne i).2 hloop

/-- The closed wheel with `n ≥ 1` spokes lies in the term `P_n^n` of the filtration. -/
theorem closedWheel_mem_primitiveFiltration (k : Type*) [CommRing k] (n : ℕ) :
    closedWheel k (n + 1) ∈ primitiveFiltration k (n + 1) (n + 1) :=
  Submodule.subset_span ⟨wheelDiagram (n + 1), wheelGraph_connected n, wheelDiagram_degree _,
    (wheelDiagram_numLegs _).le, rfl⟩

/-- The term `P_2^2` of the filtration is not zero: it contains the wheel with two spokes. -/
theorem primitiveFiltration_two_two_ne_bot : primitiveFiltration ℚ 2 2 ≠ ⊥ := by
  intro h
  have h1 := closedWheel_mem_primitiveFiltration ℚ 1
  rw [h] at h1
  exact closedWheel_two_ne_zero ((Submodule.mem_bot ℚ).mp h1)

/-- The diagram of one chord is connected. -/
theorem chordTangle_zero_zero_connected :
    (chordTangle [0, 0] (by decide)).graph.Connected := by
  have h01 : (chordTangle [0, 0] (by decide)).graph.Linked (Sum.inr (0 : Fin 2))
      (Sum.inr (1 : Fin 2)) :=
    (chordTangle [0, 0] (by decide)).graph.linked_pair (Sum.inr (0 : Fin 2))
  have key : ∀ a : Fin 0 ⊕ Fin 2, (chordTangle [0, 0] (by decide)).graph.Linked
      (Sum.inr (0 : Fin 2)) a := by
    rintro (v | i)
    · exact v.elim0
    · fin_cases i
      · exact Linked.refl _ _
      · exact h01
  exact ⟨⟨Sum.inr (0 : Fin 2)⟩, fun a b => (key a).symm.trans (key b)⟩

/-- The chord diagram with one chord, read as a closed diagram, lies in `P_1^2`. -/
theorem of_chordTangle_mem_primitiveFiltration (k : Type*) [CommRing k] :
    of k _ (chordTangle [0, 0] (by decide)) ∈ primitiveFiltration k 1 2 :=
  Submodule.subset_span ⟨_, chordTangle_zero_zero_connected, rfl, le_rfl, rfl⟩

/-- The chord diagram with one chord does not lie in `P_1^1`: the bound on the number of legs
matters. -/
theorem of_chordTangle_not_mem_primitiveFiltration :
    of ℚ _ (chordTangle [0, 0] (by decide)) ∉ primitiveFiltration ℚ 1 1 := by
  rw [primitiveFiltration_one_one]
  intro h
  exact of_ne_zero_of_card_eq_zero ℚ _ (chordTangle [0, 0] (by decide)) rfl
    ((Submodule.mem_bot ℚ).mp h)

/-- The diagrams of two words are identified when a bijection of their places respects the
relation of carrying the same letter and carries the places of the first word, in order, to a
rotation of the places of the second. -/
theorem chordTangle_iso {u u' : List ℕ} (h : ∀ a ∈ u, u.count a = 2)
    (h' : ∀ a ∈ u', u'.count a = 2) (e : Fin u.length ≃ Fin u'.length)
    (he : ∀ i j, u.get i = u.get j → u'.get (e i) = u'.get (e j))
    (hl : (List.finRange u'.length).IsRotated ((List.finRange u.length).map e)) :
    Iso (fun _ : Unit => SiteKind.circle) (chordTangle u h) (chordTangle u' h') := by
  refine Iso.of_pair (D := chordTangle u h) (E := chordTangle u' h') (Equiv.refl (Fin 0)) e
    ?_ (fun _ => hl)
  rintro (⟨v, _⟩ | i)
  · exact v.elim0
  · change Sum.inr (chordPartner u' (e i)) = Sum.inr (e (chordPartner u i))
    congr 1
    have hs := (chordPartner_spec h i _).mp rfl
    exact (chordPartner_spec h' (e i) _).mpr
      ⟨fun hh => hs.1 (e.injective hh), he _ _ hs.2⟩

/-- The places of a list, read through a list of the same length as its places. -/
theorem map_get_cast_finRange {α : Type*} (l : List α) {n : ℕ} (hn : n = l.length) :
    (List.finRange n).map (fun j => l.get (Fin.cast hn j)) = l := by
  subst hn
  exact List.map_get_finRange l

/-- Rotating a word and renaming its letters injectively gives an identified diagram. -/
theorem chordTangle_iso_rotate_map {u : List ℕ} (h : ∀ a ∈ u, u.count a = 2) (r : ℕ)
    (f : ℕ → ℕ) (h' : ∀ a ∈ (u.rotate r).map f, ((u.rotate r).map f).count a = 2) :
    Iso (fun _ : Unit => SiteKind.circle) (chordTangle u h)
      (chordTangle ((u.rotate r).map f) h') := by
  set u' := (u.rotate r).map f with hu'
  set P := (List.finRange u.length).rotate r with hP
  have hlen : u'.length = P.length := by simp [hu', hP]
  have hPnd : P.Nodup := List.nodup_rotate.mpr (List.nodup_finRange _)
  -- the place of the first word that a place of the second word comes from
  let ginv : Fin u'.length → Fin u.length := fun j => P.get (Fin.cast hlen j)
  have hinj : Function.Injective ginv := fun a b hab =>
    Fin.cast_injective hlen (List.nodup_iff_injective_get.mp hPnd hab)
  have hbij : Function.Bijective ginv :=
    (Fintype.bijective_iff_injective_and_card ginv).mpr
      ⟨hinj, by simp [hu']⟩
  let e : Fin u.length ≃ Fin u'.length := (Equiv.ofBijective ginv hbij).symm
  have hmap : (List.finRange u'.length).map ginv = P := map_get_cast_finRange P hlen
  -- the letter at a place of the second word
  have hget : ∀ j : Fin u'.length, u'.get j = f (u.get (ginv j)) := by
    intro j
    have h1 : u.rotate r = P.map u.get := by
      rw [hP, List.map_rotate, List.map_get_finRange]
    have h2 : u' = P.map (fun i => f (u.get i)) := by
      rw [hu', h1, List.map_map]
      rfl
    simp only [List.get_eq_getElem, ginv]
    simp [h2]
  refine chordTangle_iso h h' e (fun i j hij => ?_) ?_
  · rw [hget, hget]
    have hi : ginv (e i) = i := (Equiv.ofBijective ginv hbij).apply_symm_apply i
    have hj : ginv (e j) = j := (Equiv.ofBijective ginv hbij).apply_symm_apply j
    rw [hi, hj, hij]
  · have h3 : (List.finRange u'.length) = P.map e := by
      rw [← hmap, List.map_map]
      have : (e ∘ ginv) = id := by
        funext j
        exact (Equiv.ofBijective ginv hbij).symm_apply_apply j
      rw [this, List.map_id]
    rw [h3]
    exact List.IsRotated.map ⟨r, rfl⟩ e |>.symm

/-- Equal words have equal diagrams. -/
theorem chordTangle_congr {u u' : List ℕ} (e : u = u') (h : ∀ a ∈ u, u.count a = 2)
    (h' : ∀ a ∈ u', u'.count a = 2) : chordTangle u h = chordTangle u' h' := by
  subst e
  rfl

/-- The closed diagram of a chord diagram does not depend on the Gauss code that presents the
chord diagram: the closed diagram of every Gauss code of the chord diagram is identified with
it, so the cut of the circle used in the definition does not matter. -/
theorem iso_chordTangle_ofChordDiagram_mk {w : Fin 1 → List ℕ} (hw : ChordDiagram.IsCode w) :
    Iso (fun _ : Unit => SiteKind.circle) (chordTangle (w 0) (count_eq_two_of_isCode hw))
      (ofChordDiagram (ChordDiagram.OnCircles.mk w hw)) := by
  unfold ofChordDiagram
  obtain ⟨w', hw', h1, h0⟩ := exists_mk_leastCode (ChordDiagram.OnCircles.mk w hw)
  obtain ⟨r, g, -, h⟩ := (ChordDiagram.OnCircles.mk_eq_mk_iff hw hw').mp h1
  have h2 : ∀ a ∈ ((w 0).rotate (r 0)).map g, (((w 0).rotate (r 0)).map g).count a = 2 := by
    rw [← h 0]
    exact count_eq_two_of_isCode hw'
  rw [chordTangle_congr (h0.symm.trans (h 0)) _ h2]
  exact chordTangle_iso_rotate_map (count_eq_two_of_isCode hw) (r 0) g h2

/-- The closed diagram of a chord diagram is the diagram of one of the Gauss codes of the chord
diagram. -/
theorem exists_ofChordDiagram_eq_chordTangle (D : ChordDiagram.OnCircles 1) :
    ∃ (w : Fin 1 → List ℕ) (hw : ChordDiagram.IsCode w), ChordDiagram.OnCircles.mk w hw = D ∧
      ofChordDiagram D = chordTangle (w 0) (count_eq_two_of_isCode hw) := by
  obtain ⟨w, hw, hD, h0⟩ := exists_mk_leastCode D
  exact ⟨w, hw, hD, chordTangle_congr h0.symm _ _⟩

/-- The end points of the chords stand on the circle in the order of the Gauss code, not in the
opposite one.  A closed diagram without trivalent vertices is the closed diagram of the chord
diagram with Gauss code `w` as soon as the letters of `w` name its legs, in their order along the
circle, so that legs joined by an edge have the same letter. -/
theorem iso_ofChordDiagram_mk_of_legs (D : TangleDiagram Unit) [IsEmpty D.V]
    {w : Fin 1 → List ℕ} (hw : ChordDiagram.IsCode w) (c : D.L → ℕ)
    (hc : (D.legs ()).map c = w 0)
    (hpair : ∀ l m, D.graph.pair (Sum.inr l) = Sum.inr m → c l = c m) :
    Iso (fun _ : Unit => SiteKind.circle) D
      (ofChordDiagram (ChordDiagram.OnCircles.mk w hw)) := by
  refine Iso.trans ?_ (iso_chordTangle_ofChordDiagram_mk hw)
  have hlen : (D.legs ()).length = (w 0).length := by rw [← hc, List.length_map]
  let e : Fin (w 0).length → D.L := fun i => (D.legs ()).get (Fin.cast hlen.symm i)
  have he : Function.Bijective e := by
    refine ⟨fun i j h => Fin.cast_injective _ (List.nodup_iff_injective_get.mp (D.legs_nodup ()) h),
      fun l => ?_⟩
    obtain ⟨⟨⟩, hl⟩ := D.legs_cover l
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hl
    exact ⟨Fin.cast hlen i, hi⟩
  have hce : ∀ i, (w 0).get i = c (e i) := by
    intro i
    simp only [e, List.get_eq_getElem, ← hc, List.getElem_map, Fin.val_cast]
  let g : D.L ≃ Fin (w 0).length := (Equiv.ofBijective e he).symm
  have hge : ∀ i, g (e i) = i := (Equiv.ofBijective e he).symm_apply_apply
  refine Iso.of_pair (D := D) (E := chordTangle (w 0) (count_eq_two_of_isCode hw))
    (Equiv.equivOfIsEmpty D.V (Fin 0)) g ?_ fun s => ?_
  · rintro (⟨v, _⟩ | l)
    · exact isEmptyElim v
    · obtain ⟨m, hm⟩ : ∃ m, D.graph.pair (Sum.inr l) = Sum.inr m := by
        rcases hp : D.graph.pair (Sum.inr l) with ⟨v, _⟩ | m
        · exact isEmptyElim v
        · exact ⟨m, rfl⟩
      obtain ⟨i, rfl⟩ := he.2 l
      obtain ⟨j, rfl⟩ := he.2 m
      rw [hm]
      change Sum.inr (chordPartner (w 0) (g (e i))) = Sum.inr (g (e j))
      rw [hge, hge]
      refine congrArg Sum.inr ((chordPartner_spec (count_eq_two_of_isCode hw) i j).mpr ⟨?_, ?_⟩)
      · rintro rfl
        exact D.graph.pair_ne _ hm
      · rw [hce, hce, hpair _ _ hm]
  · have h1 : (D.legs s).map g = List.finRange (w 0).length := by
      have h2 : D.legs s = (List.finRange (w 0).length).map e := (map_get_cast_finRange _ _).symm
      rw [h2, List.map_map]
      exact (List.map_congr_left fun i _ => hge i).trans (List.map_id _)
    exact h1 ▸ List.IsRotated.refl _

/-- The circle is cut at a definite point. The chord diagram of two chords side by side has two
standard codes, `0 1 1 0` and `0 0 2 2` (each chord is named by the place where it is first met);
whatever code presents it, here `1 0 0 1`, its closed diagram is the diagram of the word
`0 0 2 2`. -/
theorem ofChordDiagram_mk_parallel :
    ofChordDiagram (ChordDiagram.OnCircles.mk ![[1, 0, 0, 1]] (by decide)) =
      chordTangle [0, 0, 2, 2] (by decide) :=
  chordTangle_congr (by decide) _ _

/-- The class of the closed diagram of a chord diagram, in the space of closed diagrams, can be
computed from any of its Gauss codes. -/
theorem ofChordDiagram_mk (k : Type*) [CommRing k] {w : Fin 1 → List ℕ}
    (hw : ChordDiagram.IsCode w) :
    of k (fun _ : Unit => SiteKind.circle) (ofChordDiagram (ChordDiagram.OnCircles.mk w hw)) =
      of k _ (chordTangle (w 0) (count_eq_two_of_isCode hw)) :=
  of_iso (iso_chordTangle_ofChordDiagram_mk hw)

/-- The closed diagram of a chord diagram has no trivalent vertices. -/
theorem card_V_ofChordDiagram (D : ChordDiagram.OnCircles 1) :
    Fintype.card (ofChordDiagram D).V = 0 :=
  Fintype.card_fin 0

/-- A word in which every letter occurs twice has even length. -/
theorem two_mul_length_div_two {u : List ℕ} (h : ∀ a ∈ u, u.count a = 2) :
    2 * (u.length / 2) = u.length := by
  have h1 : u.length = ∑ a ∈ u.toFinset, u.count a := (List.sum_toFinset_count_eq_length u).symm
  rw [Finset.sum_congr rfl fun a ha => h a (List.mem_toFinset.mp ha), Finset.sum_const,
    smul_eq_mul] at h1
  omega

/-- A chord diagram with `n` chords is a closed diagram with `2n` legs, the end points of the
chords. -/
theorem numLegs_ofChordDiagram (D : ChordDiagram.OnCircles 1) :
    (ofChordDiagram D).numLegs () = 2 * D.order := by
  obtain ⟨w, hw, hD, h0⟩ := exists_mk_leastCode D
  have h1 : (ofChordDiagram D).numLegs () = (leastCode D).length :=
    List.length_finRange
  rw [h1, ← h0]
  conv_rhs => rw [← hD]
  rw [ChordDiagram.OnCircles.order_mk, Fin.sum_univ_one,
    two_mul_length_div_two (count_eq_two_of_isCode hw)]

/-- A chord diagram of order `n` is a closed diagram of degree `n`. -/
theorem degree_ofChordDiagram (D : ChordDiagram.OnCircles 1) :
    (ofChordDiagram D).degree = D.order := by
  have h1 : (ofChordDiagram D).degree =
      (Fintype.card (ofChordDiagram D).V + Fintype.card (ofChordDiagram D).L) / 2 := rfl
  rw [h1, card_V_ofChordDiagram, card_legs_eq_numLegs, numLegs_ofChordDiagram]
  omega

/-- The class of a chord diagram in the space of closed diagrams is not zero. -/
theorem ofChordDiagram_ne_zero (k : Type*) [CommRing k] [Nontrivial k]
    (D : ChordDiagram.OnCircles 1) :
    of k (fun _ : Unit => SiteKind.circle) (ofChordDiagram D) ≠ 0 :=
  of_ne_zero_of_card_eq_zero k _ _ rfl

/-- The class of a chord diagram of order `n` lies in the part of degree `n` of the space of
closed diagrams. -/
theorem ofChordDiagram_mem_degreePart (k : Type*) [CommRing k] (D : ChordDiagram.OnCircles 1) :
    of k _ (ofChordDiagram D) ∈ degreePart k (fun _ : Unit => SiteKind.circle) D.order :=
  degree_ofChordDiagram D ▸ of_mem_degreePart k _ (ofChordDiagram D)

/-- Two words in which every letter occurs twice differ by a rotation and an injective renaming of
the letters when their closed diagrams are identified. -/
theorem exists_rotate_map_of_iso {u u' : List ℕ} (h : ∀ a ∈ u, u.count a = 2)
    (h' : ∀ a ∈ u', u'.count a = 2)
    (hiso : Iso (fun _ : Unit => SiteKind.circle) (chordTangle u h) (chordTangle u' h')) :
    ∃ (m : ℕ) (f : ℕ → ℕ), (∀ a ∈ u, ∀ b ∈ u, f a = f b → a = b) ∧ u' = (u.rotate m).map f := by
  obtain ⟨e, g₀, hgraph, hlegs⟩ := hiso
  obtain ⟨g, rfl⟩ : ∃ g : Fin u.length ≃ Fin u'.length, g = g₀ := ⟨g₀, rfl⟩
  have hg : ∀ i : Fin u.length, chordPartner u' (g i) = g (chordPartner u i) := fun i =>
    Sum.inr_injective (Iso.pair_eq hgraph (Sum.inr i))
  obtain ⟨m, hm⟩ : ((List.finRange u.length).map g).IsRotated (List.finRange u'.length) :=
    (hlegs ()).symm
  -- the letter of the second word at the place that corresponds to a place of the first word
  -- depends only on the letter at that place
  have hletter : ∀ i j : Fin u.length, u.get i = u.get j → u'.get (g i) = u'.get (g j) := by
    intro i j hij
    by_cases hne : j = i
    · rw [hne]
    · have hj : chordPartner u i = j := (chordPartner_spec h i j).mpr ⟨hne, hij.symm⟩
      rw [← hj, ← hg]
      exact ((chordPartner_spec h' (g i) _).mp rfl).2.symm
  let f : ℕ → ℕ := fun a =>
    if ha : a ∈ u then u'.get (g ⟨u.idxOf a, List.idxOf_lt_length_of_mem ha⟩) else 0
  have hf : ∀ i : Fin u.length, f (u.get i) = u'.get (g i) := by
    intro i
    have hmem : u.get i ∈ u := List.get_mem u i
    change (if ha : u.get i ∈ u then u'.get (g ⟨u.idxOf (u.get i), _⟩) else 0) = _
    rw [dif_pos hmem]
    refine hletter _ _ ?_
    simp
  refine ⟨m, f, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hb
    rw [hf, hf] at hab
    by_cases hne : g j = g i
    · rw [g.injective hne]
    · have hj : chordPartner u' (g i) = g j :=
        (chordPartner_spec h' (g i) (g j)).mpr ⟨hne, hab.symm⟩
      rw [hg] at hj
      exact (((chordPartner_spec h i j).mp (g.injective hj)).2).symm
  · calc u' = (List.finRange u'.length).map u'.get := (List.map_get_finRange u').symm
      _ = (((List.finRange u.length).map g).rotate m).map u'.get := by rw [hm]
      _ = (((List.finRange u.length).map g).map u'.get).rotate m :=
          (List.map_rotate _ _ _).symm ▸ rfl
      _ = ((List.finRange u.length).map fun i => f (u.get i)).rotate m := by
          rw [List.map_map]
          congr 1
          exact List.map_congr_left fun i _ => (hf i).symm
      _ = (((List.finRange u.length).map u.get).map f).rotate m := by rw [List.map_map]; rfl
      _ = (u.map f).rotate m := by rw [List.map_get_finRange]
      _ = (u.rotate m).map f := (List.map_rotate _ _ _).symm

/-- The map `λ` is an inclusion: two chord diagrams whose closed diagrams are identified are
equal. -/
theorem ofChordDiagram_injective {D D' : ChordDiagram.OnCircles 1}
    (h : Iso (fun _ : Unit => SiteKind.circle) (ofChordDiagram D) (ofChordDiagram D')) :
    D = D' := by
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  obtain ⟨w', hw', rfl⟩ := D'.exists_mk
  have h1 := ((iso_chordTangle_ofChordDiagram_mk hw).trans h).trans
    (iso_chordTangle_ofChordDiagram_mk hw').symm
  obtain ⟨m, f, hf, hwf⟩ := exists_rotate_map_of_iso _ _ h1
  refine ((ChordDiagram.OnCircles.mk_eq_mk_iff hw hw').mpr ⟨fun _ => m, f, ?_, ?_⟩).symm
  · intro a ha b hb
    obtain ⟨c, hc⟩ := ChordDiagram.mem_flat.mp ha
    obtain ⟨c', hc'⟩ := ChordDiagram.mem_flat.mp hb
    obtain rfl : c = 0 := Subsingleton.elim _ _
    obtain rfl : c' = 0 := Subsingleton.elim _ _
    exact hf a hc b hc'
  · intro c
    obtain rfl : c = 0 := Subsingleton.elim _ _
    exact hwf

/-- The edge of the diagram of a word with two letters to which a half-edge belongs. -/
def chordEdge (u : List ℕ) : HalfEdge (Fin 0) (Fin u.length) → Fin 2
  | Sum.inl (v, _) => v.elim0
  | Sum.inr i => if u.get i = 0 then 0 else 1

/-- The weight system of the cross product on the chord diagram with one chord. -/
theorem so3Closed_ofChordDiagram_chord :
    so3Closed ℚ (of ℚ _ (ofChordDiagram (ChordDiagram.OnCircles.mk ![[0, 0]] (by decide)))) =
      -6 := by
  rw [ofChordDiagram_mk, so3Closed_of_intCast]
  have hq : Function.Surjective (fun _ : HalfEdge (Fin 0) (Fin 2) => (0 : Fin 1)) := by decide
  have hq' : ∀ x y : HalfEdge (Fin 0) (Fin 2), (0 : Fin 1) = 0 ↔
      y = x ∨ y = chordFun [0, 0] x := by decide
  have h : (chordTangle [0, 0] (by decide)).so3Sum (fun _ => so3Loop ℤ) = -6 := by
    rw [TangleDiagram.so3Sum_eq_sum_comp _ (chordTangle [0, 0] (by decide)) _ hq hq']
    simp only [sum_fin_succ_fun, sum_fin_zero_fun]
    decide
  exact (congrArg (Int.cast : ℤ → ℚ) h).trans (by norm_num)

/-- The weight system of the cross product on the chord diagram with two parallel chords. -/
theorem so3Closed_ofChordDiagram_parallel :
    so3Closed ℚ
      (of ℚ _ (ofChordDiagram (ChordDiagram.OnCircles.mk ![[0, 0, 1, 1]] (by decide)))) = 12 := by
  rw [ofChordDiagram_mk, so3Closed_of_intCast]
  have hq : Function.Surjective (chordEdge [0, 0, 1, 1]) := by decide
  have hq' : ∀ x y : HalfEdge (Fin 0) (Fin 4), chordEdge [0, 0, 1, 1] x =
      chordEdge [0, 0, 1, 1] y ↔
      y = x ∨ y = chordFun [0, 0, 1, 1] x := by decide
  have h : (chordTangle [0, 0, 1, 1] (by decide)).so3Sum (fun _ => so3Loop ℤ) = 12 := by
    rw [TangleDiagram.so3Sum_eq_sum_comp _ (chordTangle [0, 0, 1, 1] (by decide)) _ hq hq']
    simp only [sum_fin_succ_fun, sum_fin_zero_fun]
    decide
  exact (congrArg (Int.cast : ℤ → ℚ) h).trans (by norm_num)

/-- The closed diagram of the chord diagram with two crossing chords has the class of the closed
diagram of the word `0101`, whose legs are read in the order of the word; the integral state sum
of the cross product on this closed diagram is `6`, the value of two chords that cross. -/
theorem ofChordDiagram_crossed_eq_of_chordTangle :
    of ℚ (fun _ : Unit => SiteKind.circle)
        (ofChordDiagram (ChordDiagram.OnCircles.mk ![[0, 1, 0, 1]] (by decide))) =
        of ℚ _ (chordTangle [0, 1, 0, 1] (by decide)) ∧
      (chordTangle [0, 1, 0, 1] (by decide)).so3Sum (fun _ => so3Loop ℤ) = 6 := by
  refine ⟨ofChordDiagram_mk ℚ _, ?_⟩
  have hq : Function.Surjective (chordEdge [0, 1, 0, 1]) := by decide
  have hq' : ∀ x y : HalfEdge (Fin 0) (Fin 4), chordEdge [0, 1, 0, 1] x =
      chordEdge [0, 1, 0, 1] y ↔ y = x ∨ y = chordFun [0, 1, 0, 1] x := by decide
  rw [TangleDiagram.so3Sum_eq_sum_comp _ (chordTangle [0, 1, 0, 1] (by decide)) _ hq hq']
  simp only [sum_fin_succ_fun, sum_fin_zero_fun]
  decide

/-- The weight system of the cross product on the chord diagram with two crossing chords. -/
theorem so3Closed_ofChordDiagram_crossed :
    so3Closed ℚ
      (of ℚ _ (ofChordDiagram (ChordDiagram.OnCircles.mk ![[0, 1, 0, 1]] (by decide)))) = 6 := by
  rw [ofChordDiagram_mk, so3Closed_of_intCast]
  exact (congrArg (Int.cast : ℤ → ℚ) ofChordDiagram_crossed_eq_of_chordTangle.2).trans
    (by norm_num)

/-- The order of the end points of the chords on the circle matters: two parallel chords and two
crossing chords have different classes in the space of closed diagrams. -/
theorem ofChordDiagram_parallel_ne_crossed :
    of ℚ (fun _ : Unit => SiteKind.circle)
        (ofChordDiagram (ChordDiagram.OnCircles.mk ![[0, 0, 1, 1]] (by decide))) ≠
      of ℚ _ (ofChordDiagram (ChordDiagram.OnCircles.mk ![[0, 1, 0, 1]] (by decide))) := by
  intro h
  have h1 := so3Closed_ofChordDiagram_parallel
  rw [h, so3Closed_ofChordDiagram_crossed] at h1
  norm_num at h1

/-- The inclusion separates the chord diagram of two parallel chords from that of two crossing
chords: their closed diagrams are not identified. -/
theorem not_iso_ofChordDiagram_parallel_crossed :
    ¬ Iso (fun _ : Unit => SiteKind.circle)
      (ofChordDiagram (ChordDiagram.OnCircles.mk ![[0, 0, 1, 1]] (by decide)))
      (ofChordDiagram (ChordDiagram.OnCircles.mk ![[0, 1, 0, 1]] (by decide))) :=
  fun h => ofChordDiagram_parallel_ne_crossed (of_iso h).symm

/-- A connected diagram without trivalent vertices is a single edge: it has at most two legs. -/
theorem card_legs_le_two_of_connected {V L : Type*} [Fintype L] [IsEmpty V] (G : Diagram V L)
    (h : G.Connected) : Fintype.card L ≤ 2 := by
  classical
  obtain ⟨⟨a⟩, hall⟩ := h
  rcases a with v | l
  · exact isEmptyElim v
  obtain ⟨l', hl'⟩ : ∃ l', G.pair (Sum.inr l) = Sum.inr l' := by
    rcases hp : G.pair (Sum.inr l) with ⟨v, _⟩ | l'
    · exact isEmptyElim v
    · exact ⟨l', rfl⟩
  have hl : G.pair (Sum.inr l') = Sum.inr l := by rw [← hl', G.pair_pair]
  have key : ∀ b : V ⊕ L, G.Linked (Sum.inr l) b → b = Sum.inr l ∨ b = Sum.inr l' := by
    intro b hb
    induction hb with
    | refl => exact Or.inl rfl
    | tail _ hadj ih =>
      obtain ⟨x, hx, hx'⟩ := hadj
      rcases x with ⟨v, _⟩ | m
      · exact isEmptyElim v
      · have hm : (Sum.inr m : V ⊕ L) = _ := hx
        rcases ih with h1 | h1
        · rw [h1] at hm
          obtain rfl : m = l := Sum.inr_injective hm
          rw [hl'] at hx'
          exact Or.inr hx'.symm
        · rw [h1] at hm
          obtain rfl : m = l' := Sum.inr_injective hm
          rw [hl] at hx'
          exact Or.inl hx'.symm
  have hsub : (Finset.univ : Finset L) ⊆ {l, l'} := by
    intro m _
    rcases key (Sum.inr m) (hall _ _) with h1 | h1
    · rw [Sum.inr_injective h1]; simp
    · rw [Sum.inr_injective h1]; simp
  calc Fintype.card L = (Finset.univ : Finset L).card := Finset.card_univ.symm
    _ ≤ ({l, l'} : Finset L).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-- The functional that counts the diagrams without trivalent vertices and with `m ≥ 3` legs
vanishes on every term of the filtration: a connected diagram without trivalent vertices has at
most two legs. -/
theorem vertexFree_eq_zero_of_mem_primitiveFiltration (k : Type*) [CommRing k] {m : ℕ}
    (hm : 3 ≤ m) (n j : ℕ) {x : ClosedSpace k} (hx : x ∈ primitiveFiltration k n j) :
    vertexFree k (fun _ : Unit => SiteKind.circle) m x = 0 := by
  have hle : primitiveFiltration k n j ≤
      LinearMap.ker (vertexFree k (fun _ : Unit => SiteKind.circle) m) := by
    refine Submodule.span_le.mpr ?_
    rintro y ⟨D, hc, -, -, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, vertexFree_of]
    refine if_neg fun hD => ?_
    have : IsEmpty D.V := Fintype.card_eq_zero_iff.mp hD.1
    have := card_legs_le_two_of_connected D.graph hc
    omega
  exact LinearMap.mem_ker.mp (hle hx)

/-- A chord diagram with at least two chords, read as a closed diagram, lies in no term of the
filtration of any `P_n`: its graph is not connected, and only connected diagrams span the
filtration. -/
theorem ofChordDiagram_notMem_primitiveFiltration (k : Type*) [CommRing k] [Nontrivial k]
    (D : ChordDiagram.OnCircles 1) (hD : 2 ≤ D.order) (n j : ℕ) :
    of k _ (ofChordDiagram D) ∉ primitiveFiltration k n j := by
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [ChordDiagram.OnCircles.order_mk, Fin.sum_univ_one] at hD
  intro hmem
  have h0 := vertexFree_eq_zero_of_mem_primitiveFiltration k (m := (w 0).length) (by omega) n j
    hmem
  rw [ofChordDiagram_mk, vertexFree_of, if_pos ⟨Fintype.card_fin 0, Fintype.card_fin _⟩] at h0
  exact one_ne_zero h0

/-- Two chords side by side form a closed diagram of degree two that is not connected: it lies
in no term of the filtration of `P_2`. -/
theorem ofChordDiagram_parallel_notMem_primitiveFiltration (j : ℕ) :
    of ℚ _ (ofChordDiagram (ChordDiagram.OnCircles.mk ![[0, 0, 1, 1]] (by decide))) ∉
      primitiveFiltration ℚ 2 j :=
  ofChordDiagram_notMem_primitiveFiltration ℚ _
    (by rw [ChordDiagram.OnCircles.order_mk, Fin.sum_univ_one]; decide) 2 j

/-- The diagram of the word `0 0 1 1` is the diagram of two chords side by side. -/
theorem iso_parallelChords_chordTangle :
    Iso (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords
      (chordTangle [0, 0, 1, 1] (by decide)) := by
  refine Iso.of_pair (D := SmallDiagram.parallelChords) (E := chordTangle [0, 0, 1, 1] (by decide))
    (Equiv.equivEmpty (Fin 0)).symm (Equiv.refl (Fin 4)) ?_ fun _ => SiteKind.SameLegs.of_eq _ rfl
  rintro (⟨v, _⟩ | l)
  · exact v.elim
  · fin_cases l <;> rfl

/-- The diagram of the word `0 1 0 1` is the diagram of two crossing chords. -/
theorem iso_crossedChords_chordTangle :
    Iso (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords
      (chordTangle [0, 1, 0, 1] (by decide)) := by
  refine Iso.of_pair (D := SmallDiagram.crossedChords) (E := chordTangle [0, 1, 0, 1] (by decide))
    (Equiv.equivEmpty (Fin 0)).symm (Equiv.refl (Fin 4)) ?_ fun _ => SiteKind.SameLegs.of_eq _ rfl
  rintro (⟨v, _⟩ | l)
  · exact v.elim
  · fin_cases l <;> rfl

/-- The closed diagram of the chord diagram `0011` is the diagram of two chords side by side. -/
theorem iso_parallelChords_ofChordDiagram :
    Iso (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords
      (ofChordDiagram (ChordDiagram.OnCircles.mk ![[0, 0, 1, 1]] (by decide))) :=
  iso_parallelChords_chordTangle.trans (iso_chordTangle_ofChordDiagram_mk _)

/-- The closed diagram of the chord diagram `0101` is the diagram of two crossing chords. -/
theorem iso_crossedChords_ofChordDiagram :
    Iso (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords
      (ofChordDiagram (ChordDiagram.OnCircles.mk ![[0, 1, 0, 1]] (by decide))) :=
  iso_crossedChords_chordTangle.trans (iso_chordTangle_ofChordDiagram_mk _)

/-- The wheel with two spokes, rewritten through chord diagrams by the STU relation at its two
vertices: it is twice the difference of the chord diagram with two chords side by side and the
chord diagram with two crossing chords. -/
theorem closedWheel_two_eq :
    closedWheel ℚ 2 =
      2 • (of ℚ _ (ofChordDiagram (ChordDiagram.OnCircles.mk ![[0, 0, 1, 1]] (by decide))) -
        of ℚ _ (ofChordDiagram (ChordDiagram.OnCircles.mk ![[0, 1, 0, 1]] (by decide)))) := by
  rw [ofChordDiagram_mk, ofChordDiagram_mk]
  have h1 : of ℚ (fun _ : Unit => SiteKind.circle) (chordTangle [0, 0, 1, 1] (by decide)) =
      of ℚ _ SmallDiagram.parallelChords := of_iso iso_parallelChords_chordTangle
  have h2 : of ℚ (fun _ : Unit => SiteKind.circle) (chordTangle [0, 1, 0, 1] (by decide)) =
      of ℚ _ SmallDiagram.crossedChords := of_iso iso_crossedChords_chordTangle
  exact (of_wheelDiagram_two (k := ℚ)).trans (by rw [← h1, ← h2]; rfl)

open TensorProduct in
/-- The filtration lies in the primitive space.  The space of closed diagrams has the coproduct
that sends a diagram to the sum, over the ways of sharing out the components of its graph, of
the tensor products of the two parts; for it every element of every term `P_n^j` is primitive,
and the chord diagram of two chords side by side is not. -/
theorem exists_coproduct_primitiveFiltration (k : Type*) [CommRing k] :
    ∃ δ : ClosedSpace k →ₗ[k] ClosedSpace k ⊗[k] ClosedSpace k,
      (∀ D : TangleDiagram Unit, δ (of k _ D) =
        splitSum (TensorProduct.mk k (ClosedSpace k) (ClosedSpace k)) D) ∧
      (∀ (n j : ℕ), ∀ x ∈ primitiveFiltration k n j,
        δ x = x ⊗ₜ[k] of k _ (TangleDiagram.empty Unit) +
          of k _ (TangleDiagram.empty Unit) ⊗ₜ[k] x) ∧
      ((2 : k) ≠ 0 → δ (of k _ (chordTangle [0, 0, 1, 1] (by decide))) ≠
        of k _ (chordTangle [0, 0, 1, 1] (by decide)) ⊗ₜ[k] of k _ (TangleDiagram.empty Unit) +
          of k _ (TangleDiagram.empty Unit) ⊗ₜ[k]
            of k _ (chordTangle [0, 0, 1, 1] (by decide))) := by
  let β := TensorProduct.mk k (ClosedSpace k) (ClosedSpace k)
  let δ : ClosedSpace k →ₗ[k] ClosedSpace k ⊗[k] ClosedSpace k :=
    TangleSpace.lift (splitSum β) (fun _ _ h => splitSum_iso β h)
      (fun D v i j hij => splitSum_swapSlots β D v i j hij)
      (fun D v w hD hvw => splitSum_ihx β D v w hD hvw)
      (fun D s l₁ l₂ p q hpq hs hl => splitSum_stu β D s l₁ l₂ p q hpq hs hl)
      (fun _ _ _ h => absurd h (by simp))
  have hδ : ∀ D : TangleDiagram Unit, δ (of k _ D) = splitSum β D := fun D =>
    lift_of _ _ _ _ _ _ D
  refine ⟨δ, hδ, fun n j x hx => ?_, fun h2 h => ?_⟩
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨D, hc, -, -, rfl⟩ := hx
      rw [hδ, splitSum_of_connected _ D hc]
      rfl
    | zero => rw [map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
    | add x y _ _ hx hy =>
      rw [map_add, hx, hy, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel
    | smul a x _ hx =>
      rw [map_smul, hx, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  · -- read off the terms with one chord on each side
    have h' := congrArg (TensorProduct.lift ((LinearMap.mul k k).compl₁₂
      (vertexFree k (fun _ : Unit => SiteKind.circle) 2)
      (vertexFree k (fun _ : Unit => SiteKind.circle) 2))) h
    rw [hδ, splitSum, map_sum] at h'
    simp only [apply_dite (TensorProduct.lift ((LinearMap.mul k k).compl₁₂
      (vertexFree k (fun _ : Unit => SiteKind.circle) 2)
      (vertexFree k (fun _ : Unit => SiteKind.circle) 2))), map_zero, map_add, β,
      TensorProduct.mk_apply, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
      LinearMap.mul_apply', vertexFree_of] at h'
    have key : (∑ x : (chordTangle [0, 0, 1, 1] (by decide)).V ⊕
        (chordTangle [0, 0, 1, 1] (by decide)).L → Fin 2,
        if h : (chordTangle [0, 0, 1, 1] (by decide)).IsNodeColoring x then
          (if Fintype.card ((chordTangle [0, 0, 1, 1] (by decide)).part x h 0).V = 0 ∧
              Fintype.card ((chordTangle [0, 0, 1, 1] (by decide)).part x h 0).L = 2
            then 1 else 0) *
          (if Fintype.card ((chordTangle [0, 0, 1, 1] (by decide)).part x h 1).V = 0 ∧
              Fintype.card ((chordTangle [0, 0, 1, 1] (by decide)).part x h 1).L = 2
            then 1 else 0) else 0 : ℕ) = 2 := by
      decide
    have key' := congrArg (Nat.cast : ℕ → k) key
    simp only [Nat.cast_sum, apply_dite (Nat.cast : ℕ → k), apply_ite (Nat.cast : ℕ → k),
      Nat.cast_mul, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] at key'
    rw [key'] at h'
    have e : Fintype.card (chordTangle [0, 0, 1, 1] (by decide)).L = 4 := Fintype.card_fin _
    rw [if_neg (fun hh => by rw [e] at hh; exact absurd hh.2 (by decide)), zero_mul, mul_zero,
      add_zero] at h'
    exact h2 h'

/-- A closed diagram with a single leg is zero, so the first term of the filtration vanishes in
every degree, `P_n^1 = 0`, over any ring of scalars. -/
theorem primitiveFiltration_one_right (k : Type*) [CommRing k] (n : ℕ) :
    primitiveFiltration k n 1 = ⊥ := by
  refine le_bot_iff.mp (Submodule.span_le.mpr ?_)
  rintro x ⟨D, hc, hd, hl, rfl⟩
  rcases Nat.lt_or_ge (D.numLegs ()) 1 with h0 | h1
  · have h := of_mem_primitiveFiltration k D hc
    rw [Nat.lt_one_iff.mp h0, primitiveFiltration_zero_right] at h
    exact h
  · exact of_eq_zero_of_numLegs_eq_one D (Nat.le_antisymm hl h1)

open TensorProduct in
/-- The filtration exhausts the primitive space, Theorem 5.5.1: over a field of characteristic
zero an element of degree `n` is primitive for the coproduct of closed diagrams exactly when it
lies in the last term `P_n^(n+1)` of the filtration. -/
theorem primitive_iff_mem_primitiveFiltration (K : Type*) [Field K] [CharZero K]
    (δ : ClosedSpace K →ₗ[K] ClosedSpace K ⊗[K] ClosedSpace K)
    (hδ : ∀ D : TangleDiagram Unit, δ (of K _ D) =
      splitSum (TensorProduct.mk K (ClosedSpace K) (ClosedSpace K)) D)
    (n : ℕ) {x : ClosedSpace K} (hx : x ∈ degreePart K (fun _ : Unit => SiteKind.circle) n) :
    δ x = x ⊗ₜ[K] of K _ (TangleDiagram.empty Unit) +
        of K _ (TangleDiagram.empty Unit) ⊗ₜ[K] x ↔ x ∈ primitiveFiltration K n (n + 1) := by
  rw [ClosedSpace.coproduct_eq_iff_mem_primitiveFiltration hδ hx]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [primitiveFiltration_zero_left, primitiveFiltration_zero_left]
  · rw [primitiveFiltration_eq_of_le K n (show n + 1 ≤ 2 * n by omega)]

/-! ### The known dimensions -/

/-- From degree two on the last step of the filtration is an equality, `P_n^n = P_n`. -/
theorem primitiveFiltration_self_eq (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) :
    primitiveFiltration K n n = primitiveFiltration K n (n + 1) := by
  refine le_antisymm (primitiveFiltration_mono K n n.le_succ) ?_
  rw [Checks.primitiveFiltration_self hn]
  exact Submodule.span_mono fun _ ⟨D, hc, hd, _, hx⟩ => ⟨D, hc, hd, hx⟩

/-- In odd degree `n ≥ 3` the filtration stabilises one step earlier, `P_n^(n-1) = P_n`. -/
theorem primitiveFiltration_sub_one_eq_of_odd (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (hn : Odd n) (h3 : 3 ≤ n) :
    primitiveFiltration K n (n - 1) = primitiveFiltration K n (n + 1) := by
  rw [← primitiveFiltration_self_eq K (by omega), Checks.primitiveFiltration_self (by omega),
    Checks.primitiveFiltration_sub_one_of_odd hn h3]

/-- In even degree `n ≥ 2` the quotient `P_n^n / P_n^(n-1)` has dimension one, and the wheel with
`n` spokes generates it. -/
theorem quotient_primitiveFiltration_of_even (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (hn : Even n) (h2 : 2 ≤ n) :
    Module.finrank K (primitiveFiltration K n n ⧸
        (primitiveFiltration K n (n - 1)).submoduleOf (primitiveFiltration K n n)) = 1 ∧
      Submodule.span K {(Submodule.Quotient.mk
        ⟨closedWheel K n, Checks.closedWheel_mem (by omega)⟩ : primitiveFiltration K n n ⧸
          (primitiveFiltration K n (n - 1)).submoduleOf (primitiveFiltration K n n))} = ⊤ :=
  ⟨Checks.finrank_quotient_primitiveFiltration hn h2, Checks.span_closedWheel_quotient (by omega)⟩

/-- In every degree `n ≥ 2` there is a connected closed diagram with two legs whose class is not
zero: the wheel with two spokes, with triangles in place of a vertex. -/
theorem exists_two_legs (n : ℕ) : ∃ D : TangleDiagram Unit, D.graph.Connected ∧
    D.degree = n + 2 ∧ D.numLegs () = 2 ∧ so3Closed ℚ (of ℚ _ D) ≠ 0 := by
  have key (d : Fin 3 → Fin 3) :
      triangle.stateSum (epsilon ℚ) d = -1 * epsilon ℚ (d 0) (d 1) (d 2) := by
    have h : triangle.stateSum (fun i j k => -epsilonInt i j k) d =
        -triangle.stateSum epsilonInt d := by
      unfold stateSum
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs
      · simp only [vertexProd, Fin.prod_univ_three]
        ring
      · exact neg_zero.symm
    have h' : triangle.stateSum epsilonInt d = -1 * epsilonInt (d 0) (d 1) (d 2) := by
      linarith [h.symm.trans (stateSum_neg_epsilonInt_triangle d)]
    refine (stateSum_ringHom (Int.castRingHom ℚ) epsilonInt triangle d).trans ?_
    rw [h', map_mul, map_neg, map_one]
    rfl
  induction n with
  | zero => exact ⟨wheelDiagram 2, wheelGraph_connected 1, wheelDiagram_degree 2,
      wheelDiagram_numLegs 2, by rw [so3Closed_wheelDiagram_two]; norm_num⟩
  | succ n ih =>
    obtain ⟨D, hD, hdeg, hl, h⟩ := ih
    have hL : Fintype.card D.L = 2 := (card_legs_eq_numLegs D).trans hl
    have hV : 0 < Fintype.card D.V := by
      unfold TangleDiagram.degree at hdeg
      omega
    obtain ⟨v⟩ := Fintype.card_pos_iff.1 hV
    obtain ⟨l⟩ : Nonempty D.L := Fintype.card_pos_iff.1 (by omega)
    have hC := hD.replaceVertex v triangle_connected
    refine ⟨D.withGraph _ (fun _ => ⟨l, hC.2 _ _⟩), hC, ?_, hl, ?_⟩
    · have h1 : Fintype.card (Fin 3 ⊕ {u : D.V // u ≠ v}) = Fintype.card D.V + 2 := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl (· = v),
          Fintype.card_subtype_eq]
        omega
      unfold TangleDiagram.degree at hdeg ⊢
      change (Fintype.card (Fin 3 ⊕ {u : D.V // u ≠ v}) + Fintype.card D.L) / 2 = _
      omega
    · rw [so3Closed_of] at h ⊢
      have h2 : (D.withGraph _ (fun _ => ⟨l, hC.2 _ _⟩)).so3Sum (fun _ => so3Loop ℚ) =
          -1 * D.so3Sum fun _ => so3Loop ℚ := by
        unfold TangleDiagram.so3Sum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← mul_assoc]
        exact congrArg (· * _) (stateSum_replaceVertex_of_forall _ D.graph v triangle
          triangle_connected.legsOnVertices (-1) key c)
      rw [h2]
      exact mul_ne_zero (by norm_num) h

/-- The term `P_n^2` is not zero in any degree `n ≥ 1`. -/
theorem primitiveFiltration_two_right_ne_bot {n : ℕ} (hn : 1 ≤ n) :
    primitiveFiltration ℚ n 2 ≠ ⊥ := by
  intro h
  obtain rfl | ⟨m, rfl⟩ : n = 1 ∨ ∃ m, n = m + 2 :=
    hn.eq_or_lt.imp Eq.symm fun h => ⟨n - 2, by omega⟩
  · have h1 := of_chordTangle_mem_primitiveFiltration ℚ
    rw [h, Submodule.mem_bot] at h1
    exact of_ne_zero_of_card_eq_zero ℚ _ _ rfl h1
  · obtain ⟨D, hD, hdeg, hl, h0⟩ := exists_two_legs m
    have h1 : of ℚ _ D ∈ primitiveFiltration ℚ (m + 2) 2 :=
      Submodule.subset_span ⟨D, hD, hdeg, hl.le, rfl⟩
    rw [h, Submodule.mem_bot] at h1
    exact h0 (by rw [h1, map_zero])

open TensorProduct in
/-- The map from chord diagrams to closed diagrams carries the primitive elements of degree `n` of
the framed algebra onto `P_n`. -/
theorem map_ofChordSpace_primitiveComponent (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (GradedBialgebra.primitiveComponent (ChordDiagram.Space.degree K 1) n).map (ofChordSpace K) =
      primitiveFiltration K n (n + 1) := by
  let f := ofChordSpace K
  have h1 : f 1 = of K _ (TangleDiagram.empty Unit) := ofChordSpace_one K
  have hf : Function.Injective (TensorProduct.map f f) := by
    obtain ⟨ρ, hρ⟩ := exists_leftInverse_ofChordSpace K
    have e : (TensorProduct.map ρ ρ).comp (TensorProduct.map f f) = LinearMap.id := by
      rw [← TensorProduct.map_comp, LinearMap.ext (f := ρ.comp f) (g := LinearMap.id) hρ,
        TensorProduct.map_id]
    exact Function.LeftInverse.injective (LinearMap.congr_fun e)
  have key : ∀ x ∈ ChordDiagram.Space.degree K 1 n,
      x ∈ GradedBialgebra.primitiveComponent (ChordDiagram.Space.degree K 1) n ↔
        f x ∈ primitiveFiltration K n (n + 1) := by
    intro x hx
    rw [← primitive_iff_mem_primitiveFiltration K _ (splitMap_of circle_ne_circledAsterisk
      (TensorProduct.mk K (ClosedSpace K) (ClosedSpace K))) n
        (ofChordSpace_mem_degreePart K n x hx), splitMap_ofChordSpace, TensorProduct.lift_mk,
      LinearMap.id_apply, ← h1, ← TensorProduct.map_tmul, ← TensorProduct.map_tmul, ← map_add,
      hf.eq_iff, add_comm]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (key x hx.1).1 hx
  · have hy' := primitiveFiltration_le_degreePart K n (n + 1) hy
    rw [← Checks.ChordSeries.map_degree] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'
    exact ⟨x, (key x hx).2 hy, rfl⟩

/-- From degree two on `P_n` has the dimension of the space of primitive unframed chord diagrams. -/
theorem finrank_primitiveFiltration_last (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank K (primitiveFiltration K n (n + 1)) =
      Module.finrank K (ChordDiagram.ReducedSpace.primitivePart K n) := by
  have h := ChordDiagram.PrimitiveSanity.bijOn_primitiveComponent (K := K) hn
  rw [← map_ofChordSpace_primitiveComponent,
    ← (Submodule.equivMapOfInjective _ (ofChordSpace_injective K) _).finrank_eq]
  exact (LinearEquiv.ofBijective ((ChordDiagram.Space.toReduced K 1).restrict h.mapsTo)
    ⟨fun x y e => Subtype.ext (h.injOn x.2 y.2 (congrArg Subtype.val e)), fun y =>
      let ⟨x, hx, e⟩ := h.surjOn y.2
      ⟨⟨x, hx⟩, Subtype.ext e⟩⟩).finrank_eq

open ChordDiagram SpaceSanity in
/-- The primitive unframed chord diagrams of degree four form a space of dimension two. -/
theorem finrank_primitivePart_four :
    Module.finrank ℚ (ReducedSpace.primitivePart ℚ 4) = 2 := by
  let 𝒜 := ReducedSpace.degree ℚ 1
  let P := ReducedSpace.primitivePart ℚ 4
  let W := Bialgebra.posPower 𝒜 2 4
  let X := ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))
  have hX : 𝒜 2 ≤ Submodule.span ℚ {X} := Submodule.span_le.2 (by
    rintro _ ⟨D, hD, rfl⟩
    rcases (order_eq_two_iff D).1 hD with rfl | rfl
    · exact Submodule.mem_span_singleton_self _
    · rw [reduced_of_eq_zero (D := OnCircles.mk ![[0, 0, 1, 1]] (by decide)) (by decide)]
      exact Submodule.zero_mem _)
  have h0 : X ^ 2 ≠ 0 := fun h =>
    PrimitiveSanity.cross_sq_not_mem_primitivePart.2 (h ▸ Submodule.zero_mem _)
  have hsup : P ⊔ W = 𝒜 4 := Bialgebra.primitive_sup_posPower_two 𝒜
    comul_sub_mem_posTensor (by norm_num) P fun x => mem_primitivePart ℚ
  have hinf : P ⊓ W = ⊥ := (Bialgebra.disjoint_primitive_posPower_two 𝒜
    comul_sub_mem_posTensor (by norm_num) P fun x => mem_primitivePart ℚ).eq_bot
  -- the decomposable elements are the multiples of the square
  have hW : W = Submodule.span ℚ {X ^ 2} := by
    refine le_antisymm (Bialgebra.posPower_succ_le 𝒜 fun i j y z hi hij hy hz => ?_) ?_
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [Bialgebra.posPower_eq_bot 𝒜 Nat.zero_lt_one, Submodule.mem_bot] at hz
        simp [hz]
      rw [Bialgebra.posPower_one 𝒜 hj] at hz
      obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      · have : y = 0 := by simpa [𝒜, reduced_degree_one] using hy
        simp [this]
      · obtain rfl : j = 2 := by omega
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hX hy)
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 (hX hz)
        exact Submodule.mem_span_singleton.2 ⟨a * b, by rw [smul_mul_smul_comm, sq]⟩
      · obtain rfl : j = 1 := by omega
        have : z = 0 := by simpa [𝒜, reduced_degree_one] using hz
        simp [this]
    · rw [Submodule.span_singleton_le_iff_mem, sq]
      exact Bialgebra.mul_mem_posPower_succ 𝒜 (i := 2) (j := 2) (by norm_num)
        reduced_of_cross_mem_degree ((Bialgebra.posPower_one 𝒜 (n := 2) (by norm_num)).symm ▸
          reduced_of_cross_mem_degree)
  have h4 : Module.finrank ℚ (𝒜 4) = 3 := finrank_reduced_degree_four
  have : Module.Finite ℚ (𝒜 4) := Module.finite_of_finrank_pos (by omega)
  have : Module.Finite ℚ P := Submodule.finiteDimensional_of_le (hsup ▸ le_sup_left : P ≤ 𝒜 4)
  have : Module.Finite ℚ W := Submodule.finiteDimensional_of_le (hsup ▸ le_sup_right : W ≤ 𝒜 4)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq P W
  rw [hsup, hinf, finrank_bot, add_zero, h4, hW, finrank_span_singleton h0] at h1
  exact (Nat.succ_injective h1).symm

/-- **The dimensions in low degree.**  For `1 ≤ n ≤ 4` all terms `P_n^j` with `j ≥ 2` have dimension
one, except that `P_4^4 = P_4` has dimension two. -/
theorem finrank_primitiveFiltration_of_le_four {n j : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 4) (hj : 2 ≤ j) :
    Module.finrank ℚ (primitiveFiltration ℚ n j) = if n = 4 ∧ 4 ≤ j then 2 else 1 := by
  have hle (n j : ℕ) : primitiveFiltration ℚ n j ≤ primitiveFiltration ℚ n (n + 1) :=
    (le_total j (n + 1)).elim (primitiveFiltration_mono ℚ n)
      fun h => (primitiveFiltration_eq_of_le ℚ n h).le
  have one {U : Submodule ℚ (ClosedSpace ℚ)} (hU : Module.finrank ℚ U = 1)
      (h : primitiveFiltration ℚ n j ≤ U) : Module.finrank ℚ (primitiveFiltration ℚ n j) = 1 := by
    have : Module.Finite ℚ U := Module.finite_of_finrank_pos (by omega)
    have : Module.Finite ℚ (primitiveFiltration ℚ n j) := Submodule.finiteDimensional_of_le h
    refine le_antisymm ((Submodule.finrank_mono h).trans hU.le) ?_
    rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    exact fun h0 => primitiveFiltration_two_right_ne_bot hn
      (le_bot_iff.1 (h0 ▸ primitiveFiltration_mono ℚ n hj))
  obtain rfl | rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  · refine one ?_ (primitiveFiltration_le_degreePart ℚ 1 j)
    rw [← Checks.ChordSeries.map_degree,
      ← (Submodule.equivMapOfInjective _ (ofChordSpace_injective ℚ) _).finrank_eq]
    exact ChordDiagram.SpaceSanity.finrank_degree_one
  · exact one ((finrank_primitiveFiltration_last ℚ le_rfl).trans
      ChordDiagram.PrimitiveSanity.finrank_primitivePart_two) (hle 2 j)
  · exact one ((finrank_primitiveFiltration_last ℚ (by norm_num)).trans
      ChordDiagram.PrimitiveSanity.finrank_primitivePart_three) (hle 3 j)
  · have h4 : Module.finrank ℚ (primitiveFiltration ℚ 4 4) = 2 := by
      rw [primitiveFiltration_self_eq ℚ (by norm_num),
        finrank_primitiveFiltration_last ℚ (by norm_num), finrank_primitivePart_four]
    by_cases h : 4 ≤ j
    · rw [if_pos ⟨rfl, h⟩, le_antisymm ((hle 4 j).trans (primitiveFiltration_self_eq ℚ
        (by norm_num)).ge) (primitiveFiltration_mono ℚ 4 h), h4]
    · rw [if_neg fun h' => h h'.2]
      refine one (U := primitiveFiltration ℚ 4 3) ?_ (primitiveFiltration_mono ℚ 4 (by omega))
      have : Module.Finite ℚ (primitiveFiltration ℚ 4 4) := Module.finite_of_finrank_pos (by omega)
      have h := Submodule.finrank_quotient_add_finrank
        ((primitiveFiltration ℚ 4 3).submoduleOf (primitiveFiltration ℚ 4 4))
      rw [h4, (Submodule.submoduleOfEquivOfLe
        (primitiveFiltration_mono ℚ 4 (by norm_num))).finrank_eq,
        Checks.finrank_quotient_primitiveFiltration (n := 4) (by decide) (by norm_num)] at h
      omega

end Jacobi.PrimitiveSanity
