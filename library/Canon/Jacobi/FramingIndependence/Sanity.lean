import Canon.Jacobi.FramingIndependence
import Canon.Jacobi.Product
import Canon.Lemmas.Jacobi.ChordDegree
import Canon.Lemmas.Jacobi.CodeDiagram.Crossed
import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Lemmas.Jacobi.SupportConnSumLaws
import Canon.Lemmas.Jacobi.SupportDiagrams
import Canon.Lemmas.Jacobi.SupportReindex
import Canon.Lemmas.Jacobi.SupportSpace
import Canon.Lemmas.Jacobi.TangleSpace
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.FinCases

/-!
# Tests for the framing independence relation

Isolated chords. The single chord, two chords side by side, two nested chords and a chord beside
a tripod contain an isolated chord; two crossing chords and the tripod do not. The two ends of an
isolated chord may lie on either side of the starting point chosen on the circle. Containing an
isolated chord does not depend on the presentation of the diagram.

The quotient. The class of a diagram with an isolated chord vanishes in `A(S¹; R)(d)/FI`, the
kernel of the quotient map is spanned by these classes, and the linear maps out of the quotient
are the linear maps on `A(S¹; R)(d)` that vanish on them. In degree `0` nothing is divided out
and the empty diagram does not vanish. The quotient of degree `1` is zero, although the chord is
not zero in `A(S¹; R)(1)`. The quotient of degree `2` is free of rank one on two crossing chords
over every ring: the Alexander–Conway weight system vanishes on every diagram that contains an
isolated chord and is `1` on two crossing chords. The diagram with one trivalent vertex obtained
from them by STU has the same class as they have. In degree `3` the chord beside a tripod and
three chords of which one has its ends on either side of the starting point are killed.
-/

namespace Jacobi

namespace FramingIndependenceTest

open TangleDiagram ClosedSpace SmallDiagram

/-! ### Test diagrams -/

/-- The involution of the ends of three chords: `0 — 5`, `1 — 3` and `2 — 4`. -/
def wrapPerm : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 5 * Equiv.swap 1 3 * Equiv.swap 2 4

/-- Three chords on the circle, with ends `0, 1, 2, 3, 4, 5` in this order from the starting
point: `0 — 5`, whose ends are neighbours across the starting point, and the crossing chords
`1 — 3` and `2 — 4`. -/
def wrapChord : TangleDiagram Unit :=
  { V := Empty
    L := Fin 6
    graph :=
      { pair := Equiv.sumCongr (Equiv.refl _) wrapPerm
        pair_pair := by
          have h : ∀ l : Fin 6, wrapPerm (wrapPerm l) = l := by decide
          rintro (⟨v, _⟩ | l) <;> simp [h]
        pair_ne := by
          have h : ∀ l : Fin 6, wrapPerm l ≠ l := by decide
          rintro (⟨v, _⟩ | l)
          · exact v.elim
          · simpa using h l }
    legs := fun _ => [0, 1, 2, 3, 4, 5]
    legs_nodup := fun _ => by decide
    legs_disjoint := fun x y h => absurd (Subsingleton.elim x y) h
    legs_cover := fun l => ⟨(), by fin_cases l <;> simp⟩
    linked_leg := fun v => v.elim }

/-- The pairing of a chord `0 — 1` beside a tripod whose slot `i` is joined to the end `i + 2`. -/
def chordBesideTripodPair : HalfEdge (Fin 1) (Fin 5) → HalfEdge (Fin 1) (Fin 5)
  | Sum.inl (_, i) => Sum.inr (![2, 3, 4] i)
  | Sum.inr l => ![Sum.inr 1, Sum.inr 0, Sum.inl (0, 0), Sum.inl (0, 1), Sum.inl (0, 2)] l

/-- A chord on the circle beside a tripod: a diagram of degree `3` with a trivalent vertex. -/
def chordBesideTripod : TangleDiagram Unit where
  V := Fin 1
  L := Fin 5
  graph :=
    { pair := ⟨chordBesideTripodPair, chordBesideTripodPair, by decide, by decide⟩
      pair_pair := by decide
      pair_ne := by decide }
  legs := fun _ => [0, 1, 2, 3, 4]
  legs_nodup := fun _ => by decide
  legs_disjoint := fun x y h => absurd (Subsingleton.elim x y) h
  legs_cover := fun l => ⟨(), by fin_cases l <;> simp⟩
  linked_leg := fun v =>
    ⟨2, Relation.ReflTransGen.single ⟨Sum.inl (v, 0), rfl, by fin_cases v; rfl⟩⟩

/-! ### Isolated chords -/

/-- The single chord is an isolated chord. -/
theorem hasIsolatedChord_strut : strut.HasIsolatedChord :=
  ⟨(0 : Fin 2), (1 : Fin 2), [], rfl, List.IsRotated.refl _⟩

/-- Of two chords side by side, `0 — 1` and `2 — 3`, the first is isolated. -/
theorem hasIsolatedChord_parallelChords : parallelChords.HasIsolatedChord :=
  ⟨(0 : Fin 4), (1 : Fin 4), [(2 : Fin 4), (3 : Fin 4)], rfl, List.IsRotated.refl _⟩

/-- Of two nested chords, `0 — 3` and `1 — 2`, the inner one is isolated. -/
theorem hasIsolatedChord_nestedChords : nestedChords.HasIsolatedChord :=
  ⟨(1 : Fin 4), (2 : Fin 4), [(3 : Fin 4), (0 : Fin 4)], rfl, ⟨1, rfl⟩⟩

/-- The circle has no first point: the chord `0 — 5`, whose ends are the first and the last
univalent vertex from the starting point, is isolated, while `1 — 3` and `2 — 4` cross. -/
theorem hasIsolatedChord_wrapChord : wrapChord.HasIsolatedChord :=
  ⟨(5 : Fin 6), (0 : Fin 6), [(1 : Fin 6), (2 : Fin 6), (3 : Fin 6), (4 : Fin 6)], rfl, ⟨5, rfl⟩⟩

/-- A diagram with trivalent vertices may contain an isolated chord: the chord beside a tripod. -/
theorem hasIsolatedChord_chordBesideTripod : chordBesideTripod.HasIsolatedChord :=
  ⟨(0 : Fin 5), (1 : Fin 5), [(2 : Fin 5), (3 : Fin 5), (4 : Fin 5)], rfl, List.IsRotated.refl _⟩

/-- Two crossing chords, `0 — 2` and `1 — 3`: neither is isolated, each arc between the ends of
one chord carries an end of the other. -/
theorem not_hasIsolatedChord_crossedChords : ¬ crossedChords.HasIsolatedChord := by
  rintro ⟨p, q, l, hpq, hr⟩
  have key : ∀ p : Fin 4, ∀ n : Fin 4,
      [(0 : Fin 4), 1, 2, 3].rotate n = [p, (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm _) p] ++
        ([(0 : Fin 4), 1, 2, 3].rotate n).drop 2 → False := by decide
  obtain ⟨n, hn⟩ := hr
  rw [← List.rotate_mod] at hn
  have hq : q = (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) p :=
    (Sum.inr_injective hpq).symm
  refine key p ⟨n % 4, Nat.mod_lt _ (by norm_num)⟩ ?_
  change ([(0 : Fin 4), 1, 2, 3].rotate (n % 4)) = _
  change ([(0 : Fin 4), 1, 2, 3].rotate (n % 4)) = p :: q :: l at hn
  rw [hn, hq]
  rfl

/-- In the tripod no edge joins two univalent vertices: there is no isolated chord. -/
theorem not_hasIsolatedChord_tripod : ¬ tripod.HasIsolatedChord := by
  rintro ⟨p, q, l, h, -⟩
  cases h

/-- An isolated chord is an edge between two distinct univalent vertices. -/
theorem exists_pair_of_hasIsolatedChord {D : TangleDiagram Unit} (h : D.HasIsolatedChord) :
    ∃ p q : D.L, p ≠ q ∧ D.graph.pair (Sum.inr p) = Sum.inr q ∧
      D.graph.pair (Sum.inr q) = Sum.inr p := by
  obtain ⟨p, q, l, hpq, -⟩ := h
  refine ⟨p, q, fun h' => D.graph.pair_ne (Sum.inr p) (by rw [hpq, h']), hpq, ?_⟩
  rw [← hpq, D.graph.pair_pair]

/-- A diagram that contains an isolated chord has positive degree. -/
theorem one_le_degree_of_hasIsolatedChord {D : TangleDiagram Unit} (h : D.HasIsolatedChord) :
    1 ≤ D.degree := by
  obtain ⟨p, q, hpq, -⟩ := exists_pair_of_hasIsolatedChord h
  have h2 : 1 < Fintype.card D.L := Fintype.one_lt_card_iff.mpr ⟨p, q, hpq⟩
  unfold TangleDiagram.degree
  omega

/-- Containing an isolated chord is a property of the diagram, not of the names of its vertices
or of the starting point chosen on the circle. -/
theorem hasIsolatedChord_of_iso {D E : TangleDiagram Unit}
    (h : TangleDiagram.Iso (fun _ => SiteKind.circle) D E) (hD : D.HasIsolatedChord) :
    E.HasIsolatedChord := by
  obtain ⟨f, g, hg, hl⟩ := h
  obtain ⟨p, q, l, hpq, hr⟩ := hD
  refine ⟨g p, g q, l.map g, ?_, ?_⟩
  · rw [hg, Diagram.map_pair]
    simp [hpq]
  · have h1 : (E.legs ()).IsRotated ((D.legs ()).map g) := hl ()
    exact h1.trans (by simpa using hr.map g)

/-! ### Chord diagrams of degree one and two -/

/-- The list of the univalent vertices of a diagram on the circle contains all of them. -/
theorem mem_legs_unit (D : TangleDiagram Unit) (l : D.L) : l ∈ D.legs () := by
  obtain ⟨x, hx⟩ := D.legs_cover l
  exact hx

/-- The list of the univalent vertices of a diagram on the circle has each of them once. -/
theorem length_legs_unit (D : TangleDiagram Unit) : (D.legs ()).length = Fintype.card D.L := by
  classical
  rw [← List.toFinset_card_of_nodup (D.legs_nodup ()), ← Finset.card_univ]
  congr 1
  ext l
  simp [mem_legs_unit D l]

/-- An involution without fixed points of a set of four elements `p`, `q`, `x`, `y` exchanges `p`
with one of the three others, and the remaining two with each other. -/
theorem involution_four {α : Type*} {p q x y : α} (hcov : ∀ l, l = p ∨ l = q ∨ l = x ∨ l = y)
    (hpq : p ≠ q) (hpx : p ≠ x) (hpy : p ≠ y) (hqx : q ≠ x) (hqy : q ≠ y) (hxy : x ≠ y)
    (τ : α → α) (hτ : ∀ l, τ (τ l) = l) (hτ' : ∀ l, τ l ≠ l) :
    (τ p = q ∧ τ q = p ∧ τ x = y ∧ τ y = x) ∨ (τ p = x ∧ τ x = p ∧ τ q = y ∧ τ y = q) ∨
      (τ p = y ∧ τ y = p ∧ τ q = x ∧ τ x = q) := by
  have key : ∀ {a b c d : α}, (∀ l, l = a ∨ l = b ∨ l = c ∨ l = d) → a ≠ c → a ≠ d → b ≠ c →
      b ≠ d → τ a = b → τ c = d := by
    intro a b c d hc hac had hbc hbd hab
    have hba : τ b = a := by rw [← hab, hτ]
    rcases hc (τ c) with h | h | h | h
    · exact absurd (by rw [← hτ c, h, hab]) hbc.symm
    · exact absurd (by rw [← hτ c, h, hba]) hac.symm
    · exact absurd h (hτ' c)
    · exact h
  rcases hcov (τ p) with h | h | h | h
  · exact absurd h (hτ' p)
  · have h1 : τ q = p := by rw [← h, hτ]
    have h2 : τ x = y := key hcov hpx hpy hqx hqy h
    exact Or.inl ⟨h, h1, h2, by rw [← h2, hτ]⟩
  · have h1 : τ x = p := by rw [← h, hτ]
    have h2 : τ q = y := key (fun l => by rcases hcov l with h' | h' | h' | h' <;> simp [h'])
      hpq hpy hqx.symm hxy h
    exact Or.inr (Or.inl ⟨h, h1, h2, by rw [← h2, hτ]⟩)
  · have h1 : τ y = p := by rw [← h, hτ]
    have h2 : τ q = x := key (fun l => by rcases hcov l with h' | h' | h' | h' <;> simp [h'])
      hpq hpx hqy.symm hxy.symm h
    exact Or.inr (Or.inr ⟨h, h1, h2, by rw [← h2, hτ]⟩)

/-- In a diagram without trivalent vertices every edge joins two univalent vertices. -/
theorem exists_pair_inr (E : TangleDiagram Unit) [IsEmpty E.V] (l : E.L) :
    ∃ m : E.L, E.graph.pair (Sum.inr l) = Sum.inr m := by
  rcases h : E.graph.pair (Sum.inr l) with ⟨v, i⟩ | m
  · exact isEmptyElim v
  · exact ⟨m, rfl⟩

/-- A diagram of degree `1` without trivalent vertices is a single chord, and the chord is
isolated. -/
theorem hasIsolatedChord_of_isEmpty_of_degree_one (E : TangleDiagram Unit) [IsEmpty E.V]
    (hd : E.degree = 1) : E.HasIsolatedChord := by
  have hV : Fintype.card E.V = 0 := Fintype.card_eq_zero
  have hL : Fintype.card E.L = 2 := by
    obtain ⟨r, hr⟩ : Even (Fintype.card E.V + Fintype.card E.L) := E.toSupport.even_card_add_card
    unfold TangleDiagram.degree at hd
    omega
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp ((length_legs_unit E).trans hL)
  have hnd := E.legs_nodup ()
  rw [hab] at hnd
  obtain ⟨m, hm⟩ := exists_pair_inr E a
  have hma : m ≠ a := fun h => E.graph.pair_ne (Sum.inr a) (by rw [hm, h])
  have hmem := mem_legs_unit E m
  rw [hab] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h
  · exact absurd h hma
  · subst h
    exact ⟨a, m, [], hm, by rw [hab]⟩

/-- A diagram of degree `2` without trivalent vertices consists of two chords: either one of
them is isolated, or the two chords cross, and the diagram is the diagram of two crossing
chords. -/
theorem hasIsolatedChord_or_iso_crossedChords (E : TangleDiagram Unit) [IsEmpty E.V]
    (hd : E.degree = 2) :
    E.HasIsolatedChord ∨ TangleDiagram.Iso (fun _ => SiteKind.circle) crossedChords E := by
  have hV : Fintype.card E.V = 0 := Fintype.card_eq_zero
  have hL : Fintype.card E.L = 4 := by
    obtain ⟨r, hr⟩ : Even (Fintype.card E.V + Fintype.card E.L) := E.toSupport.even_card_add_card
    unfold TangleDiagram.degree at hd
    omega
  have hlen := (length_legs_unit E).trans hL
  obtain ⟨a, b, c, d, h4⟩ : ∃ a b c d, E.legs () = [a, b, c, d] := by
    match hl : E.legs (), hlen with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  have hnd := E.legs_nodup ()
  rw [h4] at hnd
  have hcov : ∀ l, l = a ∨ l = b ∨ l = c ∨ l = d := fun l => by
    have := mem_legs_unit E l
    rw [h4] at this
    simpa using this
  choose τ hτ using exists_pair_inr E
  have hτ2 : ∀ l, τ (τ l) = l := fun l => by
    have := E.graph.pair_pair (Sum.inr l)
    rw [hτ, hτ] at this
    exact Sum.inr_injective this
  have hτ' : ∀ l, τ l ≠ l := fun l h => E.graph.pair_ne (Sum.inr l) (by rw [hτ, h])
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hnd
  rcases involution_four hcov hab hac had hbc hbd hcd τ hτ2 hτ' with h | h | h
  · exact Or.inl ⟨a, b, [c, d], by rw [hτ, h.1], by rw [h4]⟩
  · right
    have hinj : Function.Injective ![a, b, c, d] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have hsurj : Function.Surjective ![a, b, c, d] := by
      intro l
      rcases hcov l with rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
    let g : Fin 4 ≃ E.L := Equiv.ofBijective ![a, b, c, d] ⟨hinj, hsurj⟩
    have key : ∀ i : Fin 4,
        τ (g i) = g ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) i) := by
      intro i
      fin_cases i
      · exact h.1
      · exact h.2.2.1
      · exact h.2.1
      · exact h.2.2.2
    have : IsEmpty crossedChords.V := inferInstanceAs (IsEmpty Empty)
    refine ⟨Equiv.equivOfIsEmpty crossedChords.V E.V, g, ?_, fun x => ?_⟩
    · refine Diagram.ext fun y => ?_
      rcases y with ⟨v, i⟩ | l
      · exact isEmptyElim v
      · obtain ⟨i, rfl⟩ := g.surjective l
        rw [hτ, key]
        exact (Diagram.map_pair_apply
          (Equiv.sumCongr ((Equiv.equivOfIsEmpty crossedChords.V E.V).prodCongr
            (Equiv.refl (Fin 3))) g) crossedChords.graph (Sum.inr i)).symm
    · change (E.legs ()).IsRotated _
      rw [h4]
      exact List.IsRotated.refl _
  · exact Or.inl ⟨d, a, [b, c], by rw [hτ, h.2.1], by rw [h4]; exact ⟨3, rfl⟩⟩

/-! ### The quotient -/

section Quotient

variable (k : Type*) [CommRing k]

/-- The class in `A(S¹; R)(d)` of a diagram of degree `d` on the circle. -/
noncomputable def cls (D : TangleDiagram Unit) (d : ℕ) (hd : D.degree = d) :
    TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) d :=
  ⟨TangleSpace.of k (fun _ : Unit => SiteKind.circle) D,
    Submodule.subset_span ⟨D, hd, rfl⟩⟩

/-- The FI relation: a diagram that contains an isolated chord vanishes in the quotient. -/
theorem mk_cls_eq_zero_of_hasIsolatedChord (D : TangleDiagram Unit) {d : ℕ}
    (hd : D.degree = d) (h : D.HasIsolatedChord) : FIQuotient.mk k d (cls k D d hd) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨D, hd, h, rfl⟩)

/-- Nothing else is divided out: the kernel of the quotient map is the submodule spanned by the
diagrams of degree `d` that contain an isolated chord. -/
theorem ker_mk (d : ℕ) : LinearMap.ker (FIQuotient.mk k d) = isolatedChordSpan k d :=
  Submodule.ker_mkQ _

/-- Every element of the quotient comes from `A(S¹; R)(d)`. -/
theorem mk_surjective (d : ℕ) : Function.Surjective (FIQuotient.mk k d) :=
  Submodule.mkQ_surjective _

/-- Two elements of `A(S¹; R)(d)` have the same class in the quotient exactly when they differ
by a combination of diagrams that contain an isolated chord. -/
theorem mk_eq_mk_iff {d : ℕ} (a b : TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) d) :
    FIQuotient.mk k d a = FIQuotient.mk k d b ↔ a - b ∈ isolatedChordSpan k d :=
  Submodule.Quotient.eq _

/-- The universal property: a linear map on `A(S¹; R)(d)` that vanishes on the diagrams
containing an isolated chord factors in exactly one way through the quotient. -/
theorem existsUnique_lift {M : Type*} [AddCommGroup M] [Module k M] {d : ℕ}
    (φ : TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) d →ₗ[k] M)
    (hφ : ∀ (D : TangleDiagram Unit) (hd : D.degree = d), D.HasIsolatedChord →
      φ (cls k D d hd) = 0) :
    ∃! ψ : FIQuotient k d →ₗ[k] M, ψ ∘ₗ FIQuotient.mk k d = φ := by
  have hle : isolatedChordSpan k d ≤ LinearMap.ker φ := by
    refine Submodule.span_le.mpr ?_
    rintro a ⟨D, hd, hD, ha⟩
    have : a = cls k D d hd := Subtype.ext ha
    rw [SetLike.mem_coe, LinearMap.mem_ker, this]
    exact hφ D hd hD
  refine ⟨Submodule.liftQ _ φ hle, Submodule.liftQ_mkQ _ _ _, fun ψ hψ => ?_⟩
  refine Submodule.linearMap_qext _ ?_
  rw [Submodule.liftQ_mkQ]
  exact hψ

/-- The Alexander–Conway weight system on `A(S¹; R)`: a diagram goes to the sum of the signs of
the states of its trivalent vertices in which the boundary of the ribbon graph is one circle. -/
noncomputable def conway : ClosedSpace k →ₗ[k] k :=
  SupportSpace.conwayFunctional k ∘ₗ
    SupportSpace.reindex (fun _ : Unit => true) finOneEquiv ∘ₗ SupportSpace.ofClosedSpace k

/-- The value of the Alexander–Conway weight system on the class of a diagram. -/
theorem conway_of (D : TangleDiagram Unit) :
    conway k (TangleSpace.of k (fun _ : Unit => SiteKind.circle) D)
      = ((D.toSupport.comap finOneEquiv).conwaySum : k) := by
  rw [conway, LinearMap.comp_apply, LinearMap.comp_apply, SupportSpace.ofClosedSpace_of,
    SupportSpace.reindex_of]
  exact SupportSpace.conwayFunctional_of k _

/-! ### Degree zero -/

/-- No diagram of degree `0` contains an isolated chord: nothing is divided out. -/
theorem isolatedChordSpan_zero : isolatedChordSpan k 0 = ⊥ := by
  rw [isolatedChordSpan, Submodule.span_eq_bot]
  rintro a ⟨D, hd, h, -⟩
  have := one_le_degree_of_hasIsolatedChord h
  omega

/-- In degree `0` the quotient map is injective. -/
theorem mk_injective_zero : Function.Injective (FIQuotient.mk k 0) := by
  rw [← LinearMap.ker_eq_bot, ker_mk, isolatedChordSpan_zero]

/-- The empty diagram does not vanish in the quotient of degree `0`. -/
theorem mk_cls_empty_ne_zero [Nontrivial k] :
    FIQuotient.mk k 0 (cls k (TangleDiagram.empty Unit) 0 (by decide)) ≠ 0 := by
  intro h
  rw [← map_zero (FIQuotient.mk k 0)] at h
  have h1 := congrArg Subtype.val (mk_injective_zero k h)
  refine SupportSpace.of_ne_zero_of_isEmpty (k := k)
    (closed := fun _ : Unit => true) (TangleDiagram.empty Unit).toSupport
    (inferInstanceAs (IsEmpty Empty)) ?_
  rw [← SupportSpace.ofClosedSpace_of]
  exact (congrArg (SupportSpace.ofClosedSpace k) h1).trans (map_zero _)

/-! ### The generators -/

/-- By STU the chord diagrams span `A(S¹; R)(d)`. -/
theorem span_chords_eq_top (d : ℕ) :
    Submodule.span k {a | ∃ (D : TangleDiagram Unit) (hd : D.degree = d),
      IsEmpty D.V ∧ a = cls k D d hd} = ⊤ := by
  refine top_le_iff.mp ?_
  rintro ⟨a, ha⟩ -
  have hle : TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) d ≤
      (Submodule.span k {a | ∃ (D : TangleDiagram Unit) (hd : D.degree = d),
        IsEmpty D.V ∧ a = cls k D d hd}).map
          (TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) d).subtype := by
    rw [Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro x ⟨D, hd, rfl⟩
    refine Submodule.span_mono ?_ (TangleSpace.of_mem_span_isEmpty_degree
      (κ := fun _ : Unit => SiteKind.circle) (fun _ => Or.inr rfl) D)
    rintro y ⟨E, hV, hE, rfl⟩
    exact ⟨cls k E d (hE.trans hd), ⟨E, hE.trans hd, hV, rfl⟩, rfl⟩
  obtain ⟨b, hb, hba⟩ := hle ha
  rwa [show (⟨a, ha⟩ : TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) d) = b from
    Subtype.ext hba.symm]

/-! ### Degree one -/

/-- The chord is killed by the FI relation. -/
theorem mk_cls_strut_eq_zero : FIQuotient.mk k 1 (cls k strut 1 (by decide)) = 0 :=
  mk_cls_eq_zero_of_hasIsolatedChord k _ _ hasIsolatedChord_strut

/-- The chord is not zero in `A(S¹; R)(1)`: the FI relation is a new relation. -/
theorem cls_strut_ne_zero [Nontrivial k] : cls k strut 1 (by decide) ≠ 0 := by
  intro h
  refine SupportSpace.of_ne_zero_of_isEmpty (k := k)
    (closed := fun _ : Unit => true) strut.toSupport
    (inferInstanceAs (IsEmpty Empty)) ?_
  rw [← SupportSpace.ofClosedSpace_of]
  exact (congrArg (SupportSpace.ofClosedSpace k) (congrArg Subtype.val h)).trans (map_zero _)

/-- `A(S¹; R)(1)/FI` is zero, a chord diagram of degree `1` being the isolated chord. -/
theorem subsingleton_FIQuotient_one : Subsingleton (FIQuotient k 1) := by
  have h : isolatedChordSpan k 1 = ⊤ := by
    rw [← top_le_iff, ← span_chords_eq_top k 1, Submodule.span_le]
    rintro a ⟨D, hd, hV, rfl⟩
    exact Submodule.subset_span ⟨D, hd, hasIsolatedChord_of_isEmpty_of_degree_one D hd, rfl⟩
  exact Submodule.Quotient.subsingleton_iff.mpr h

/-! ### Degree two -/

/-- Two chords side by side are killed by the FI relation. -/
theorem mk_cls_parallelChords_eq_zero :
    FIQuotient.mk k 2 (cls k parallelChords 2 (by decide)) = 0 :=
  mk_cls_eq_zero_of_hasIsolatedChord k _ _ hasIsolatedChord_parallelChords

/-- Two nested chords are killed by the FI relation. -/
theorem mk_cls_nestedChords_eq_zero :
    FIQuotient.mk k 2 (cls k nestedChords 2 (by decide)) = 0 :=
  mk_cls_eq_zero_of_hasIsolatedChord k _ _ hasIsolatedChord_nestedChords

/-- The Alexander–Conway weight system vanishes on everything that the FI relation divides
out: the boundary of the ribbon graph has a circle of its own at an isolated chord. -/
theorem conway_eq_zero_of_mem_isolatedChordSpan {d : ℕ}
    {a : TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) d}
    (ha : a ∈ isolatedChordSpan k d) : conway k (a : ClosedSpace k) = 0 := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨D, -, ⟨p, q, l, hpq, hl⟩, h⟩ := ha
    rw [h, conway_of, (D.toSupport.comap finOneEquiv).conwaySum_eq_zero_of_pair_next (x := 0)
      (p := p) (q := q) (l := l) hl hpq, Int.cast_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [Submodule.coe_add, map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [Submodule.coe_smul, map_smul, ha, smul_zero]

/-- A permutation that moves each term of a finite sequence to the next one, and the last to the
first, has a single cycle when the sequence runs through all points. -/
theorem sameCycle_of_apply_add_one {α : Type*} (f : Equiv.Perm α) {n : ℕ} (e : Fin (n + 1) → α)
    (he : Function.Surjective e) (hf : ∀ i, f (e i) = e (i + 1)) (x y : α) : f.SameCycle x y := by
  have key : ∀ i : Fin (n + 1), f.SameCycle (e 0) (e i) := by
    intro i
    induction i using Fin.induction with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ i ih =>
      rw [← Fin.coeSucc_eq_succ, ← hf]
      exact ih.apply_right
  obtain ⟨i, rfl⟩ := he x
  obtain ⟨j, rfl⟩ := he y
  exact (key i).symm.trans (key j)

/-- The Alexander–Conway weight system is `1` on two crossing chords: the boundary of the ribbon
graph goes from each of the four ends to the next one on the circle, so it is one circle. -/
theorem conway_of_crossedChords :
    conway k (TangleSpace.of k (fun _ : Unit => SiteKind.circle) crossedChords) = 1 := by
  have hA : (crossedChords.toSupport.comap finOneEquiv).AllLinked := fun v => Empty.elim v
  rw [conway_of, ListedDiagram.conwaySum_eq _ hA]
  set T := (crossedChords.toSupport.comap finOneEquiv).toClosedTangle hA
  have : IsEmpty T.V := inferInstanceAs (IsEmpty Empty)
  have hform : ∀ i : Fin 4, ([0, 1, 2, 3] : List (Fin 4)).formPerm⁻¹
      ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) i) = i + 1 := by decide
  have hface : ∀ (s : T.V → Bool) (i : Fin 4),
      T.ribbonFace s (Sum.inr i) = Sum.inr (i + 1) := fun s i => congrArg Sum.inr (hform i)
  have hsurj : Function.Surjective (fun i : Fin 4 => (Sum.inr i : HalfEdge T.V T.L)) := by
    rintro (⟨v, -⟩ | i)
    · exact isEmptyElim v
    · exact ⟨i, rfl⟩
  rw [TangleDiagram.conwayState, Fintype.sum_unique,
    if_pos (sameCycle_of_apply_add_one _ _ hsurj (hface _))]
  simp [TangleDiagram.stateSign]

/-- Over every ring, a multiple of the class of two crossing chords vanishes in the quotient of
degree `2` only when the scalar is zero: the Alexander–Conway weight system vanishes on
everything that is divided out and is `1` on the two crossing chords. -/
theorem smul_mk_cls_crossedChords_eq_zero_iff (r : k) :
    r • FIQuotient.mk k 2 (cls k crossedChords 2 (by decide)) = 0 ↔ r = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  rw [← map_smul] at h
  have h1 : r • cls k crossedChords 2 (by decide) ∈ isolatedChordSpan k 2 := by
    rw [← ker_mk]
    exact h
  have h2 := conway_eq_zero_of_mem_isolatedChordSpan k h1
  change conway k (r • TangleSpace.of k (fun _ : Unit => SiteKind.circle) crossedChords) = 0 at h2
  rwa [map_smul, conway_of_crossedChords, smul_eq_mul, mul_one] at h2

/-- Two crossing chords survive in the quotient of degree `2` over every ring that is not the
zero ring. -/
theorem mk_cls_crossedChords_ne_zero [Nontrivial k] :
    FIQuotient.mk k 2 (cls k crossedChords 2 (by decide)) ≠ 0 := fun h =>
  one_ne_zero ((smul_mk_cls_crossedChords_eq_zero_iff k 1).mp (by rw [one_smul, h]))

/-- `A(S¹; R)(2)/FI` is free of rank one on two crossing chords, over every ring: a chord diagram
of degree `2` contains an isolated chord or is the diagram of two crossing chords. -/
theorem existsUnique_smul_crossedChords (a : FIQuotient k 2) :
    ∃! r : k, a = r • FIQuotient.mk k 2 (cls k crossedChords 2 (by decide)) := by
  obtain ⟨b, rfl⟩ := mk_surjective k 2 a
  have hb : FIQuotient.mk k 2 b ∈
      Submodule.span k {FIQuotient.mk k 2 (cls k crossedChords 2 (by decide))} := by
    have hmem : b ∈ (⊤ : Submodule k _) := Submodule.mem_top
    rw [← span_chords_eq_top] at hmem
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨D, hd, hV, rfl⟩ := hx
      rcases hasIsolatedChord_or_iso_crossedChords D hd with h | h
      · rw [mk_cls_eq_zero_of_hasIsolatedChord k D hd h]
        exact Submodule.zero_mem _
      · have h1 : cls k D 2 hd = cls k crossedChords 2 (by decide) :=
          Subtype.ext (TangleSpace.of_iso h)
        rw [h1]
        exact Submodule.subset_span rfl
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hb
  refine ⟨r, hr.symm, fun s hs => ?_⟩
  have h2 : (s - r) • FIQuotient.mk k 2 (cls k crossedChords 2 (by decide)) = 0 := by
    rw [sub_smul, ← hs, hr, sub_self]
  exact sub_eq_zero.mp ((smul_mk_cls_crossedChords_eq_zero_iff k (s - r)).mp h2)

/-- The diagram in which the first two ends of two crossing chords have exchanged places
contains an isolated chord. -/
theorem hasIsolatedChord_permLegs_crossedChords :
    (crossedChords.permLegs (Equiv.swap (0 : Fin 4) (1 : Fin 4))).HasIsolatedChord :=
  ⟨(0 : Fin 4), (2 : Fin 4), [(3 : Fin 4), (1 : Fin 4)], rfl, ⟨1, rfl⟩⟩

/-- Modulo FI, the diagram with one trivalent vertex that STU makes from two crossing chords, by
merging their first two ends, has the class of the crossing chords: the third diagram of the
relation contains an isolated chord. -/
theorem mk_cls_fuse_crossedChords :
    FIQuotient.mk k 2
        (cls k (crossedChords.fuse (0 : Fin 4) (1 : Fin 4) (by decide : (0 : Fin 4) ≠ 1)) 2
          (by decide))
      = FIQuotient.mk k 2 (cls k crossedChords 2 (by decide)) := by
  rw [mk_eq_mk_iff]
  have h1 : cls k (crossedChords.fuse (0 : Fin 4) (1 : Fin 4) (by decide : (0 : Fin 4) ≠ 1)) 2
        (by decide) - cls k crossedChords 2 (by decide)
      = - cls k (crossedChords.permLegs (Equiv.swap (0 : Fin 4) (1 : Fin 4))) 2 (by decide) := by
    refine Subtype.ext ?_
    change TangleSpace.of k _ _ - TangleSpace.of k _ _ = - TangleSpace.of k _ _
    rw [TangleSpace.of_stu (κ := fun _ : Unit => SiteKind.circle) crossedChords (s := ())
      (l₁ := []) (l₂ := [(2 : Fin 4), (3 : Fin 4)]) (p := (0 : Fin 4)) (q := (1 : Fin 4))
      (by decide : (0 : Fin 4) ≠ 1) (Or.inr rfl) rfl]
    abel
  rw [h1]
  exact Submodule.neg_mem _
    (Submodule.subset_span ⟨_, by decide, hasIsolatedChord_permLegs_crossedChords, rfl⟩)

/-! ### Degree three -/

/-- The FI relation reaches beyond chord diagrams: the chord beside a tripod, a diagram with a
trivalent vertex, contains an isolated chord, and this is why it is killed. -/
theorem hasIsolatedChord_chordBesideTripod_and_mk_cls_eq_zero :
    chordBesideTripod.HasIsolatedChord ∧
      FIQuotient.mk k 3 (cls k chordBesideTripod 3 (by decide)) = 0 :=
  ⟨hasIsolatedChord_chordBesideTripod,
    mk_cls_eq_zero_of_hasIsolatedChord k _ _ hasIsolatedChord_chordBesideTripod⟩

/-- The FI relation does not depend on the starting point chosen on the circle: of the three
chords `0 — 5`, `1 — 3` and `2 — 4` the first is isolated, its ends being neighbours across the
starting point, and so the diagram is killed. -/
theorem hasIsolatedChord_wrapChord_and_mk_cls_eq_zero :
    wrapChord.HasIsolatedChord ∧ FIQuotient.mk k 3 (cls k wrapChord 3 (by decide)) = 0 :=
  ⟨hasIsolatedChord_wrapChord,
    mk_cls_eq_zero_of_hasIsolatedChord k _ _ hasIsolatedChord_wrapChord⟩

end Quotient

end FramingIndependenceTest

end Jacobi
