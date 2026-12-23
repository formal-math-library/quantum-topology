/-
Tests: Gauss diagrams with a dashed arrow and the virtual Vassiliev skein relation.
-/
import Canon.GaussDiagram.DashedArrow
import Canon.GaussDiagram.CircleGaussDiagram.Sanity

/-!
# Tests: Gauss diagrams with a dashed arrow

A Gauss diagram with a dashed arrow is the class of a cyclic word with numbered arrows and a
marked arrow.  The tests say when two of these are the same, on kinks, on two kinks in a row, on
two crossed arrows and on the trefoil diagram: the marked arrow, its sign and its direction
count, the numbering does not.  Every Gauss diagram with at least one arrow underlies a Gauss
diagram with a dashed arrow, and the Gauss diagram without arrows does not.

The two Gauss diagrams of the skein relation are computed in the examples, and the combination
`solid - deleted` is tested through its coefficients and through two functionals: the number of
arrows of the combination is `1`, and its writhe is the sign of the dashed arrow.  The
combination determines the two Gauss diagrams, and with them the Gauss diagram with a dashed
arrow in the case of two equal kinks, where the numbering is the only choice; it does not
determine it in general, as three kinks show.
-/

namespace DashedGaussDiagram

open GaussDiagramB CircleGaussDiagram

/-! ### Equality of Gauss diagrams with a dashed arrow -/

/-- Every cyclic word with a marked arrow is related to itself. -/
theorem Rel.refl (p : Σ D : GaussDiagramB 1, Fin D.arrows) : Rel p p := by
  refine ⟨Equiv.refl _, ?_, fun _ => rfl, rfl⟩
  have h : (Prod.map (Equiv.refl (Fin p.1.arrows)) id : Fin p.1.arrows × Bool → _) = id := by
    funext x
    rfl
  rw [h, cycle_map_id]

/-- The relation between cyclic words with a marked arrow is symmetric. -/
theorem Rel.symm {p q : Σ D : GaussDiagramB 1, Fin D.arrows} (h : Rel p q) : Rel q p := by
  obtain ⟨σ, h₁, h₂, h₃⟩ := h
  refine ⟨σ.symm, ?_, fun x => ?_, ?_⟩
  · rw [← h₁, cycle_map_map]
    have h : (Prod.map σ.symm id ∘ Prod.map σ id : Fin p.1.arrows × Bool → _) = id := by
      funext x
      exact Prod.ext (σ.symm_apply_apply _) rfl
    rw [h, cycle_map_id]
  · rw [h₂, Equiv.apply_symm_apply]
  · rw [← h₃, Equiv.symm_apply_apply]

/-- The relation between cyclic words with a marked arrow is transitive. -/
theorem Rel.trans {p q r : Σ D : GaussDiagramB 1, Fin D.arrows} (h : Rel p q) (h' : Rel q r) :
    Rel p r := by
  obtain ⟨σ, h₁, h₂, h₃⟩ := h
  obtain ⟨σ', h₁', h₂', h₃'⟩ := h'
  refine ⟨σ.trans σ', ?_, fun x => ?_, ?_⟩
  · rw [← h₁', ← h₁, cycle_map_map]
    rfl
  · rw [h₂, h₂']
    rfl
  · rw [Equiv.trans_apply, h₃, h₃']

/-- Two cyclic words with a marked arrow give the same Gauss diagram with a dashed arrow exactly
if a bijection between the arrows carries the cyclic word of the first to that of the second,
keeps the signs and sends the marked arrow to the marked arrow. -/
theorem mk_eq_iff {D D' : GaussDiagramB 1} {a : Fin D.arrows} {a' : Fin D'.arrows} :
    mk D a = mk D' a' ↔
      ∃ σ : Fin D.arrows ≃ Fin D'.arrows,
        (D.circle 0).map (Prod.map σ id) = D'.circle 0 ∧ (∀ x, D.sign x = D'.sign (σ x)) ∧
          σ a = a' :=
  ⟨fun h => (Equivalence.eqvGen_iff ⟨Rel.refl, Rel.symm, Rel.trans⟩).1 (Quot.eqvGen_exact h),
    fun h => Quot.sound h⟩

/-- Every Gauss diagram with a dashed arrow is given by a cyclic word with a marked arrow. -/
theorem exists_mk_eq (G : DashedGaussDiagram) :
    ∃ (D : GaussDiagramB 1) (a : Fin D.arrows), mk D a = G := by
  obtain ⟨⟨D, a⟩, rfl⟩ := Quot.exists_rep G
  exact ⟨D, a, rfl⟩

/-- The Gauss diagram in which the dashed arrow is an ordinary arrow is the Gauss diagram of the
word, the marking forgotten. -/
theorem solid_mk (D : GaussDiagramB 1) (a : Fin D.arrows) : (mk D a).solid = ofDiagram D :=
  rfl

/-- The Gauss diagram without the dashed arrow is the Gauss diagram of the word without the
ends of the marked arrow. -/
theorem deleted_mk (D : GaussDiagramB 1) (a : Fin D.arrows) :
    (mk D a).deleted = ofDiagram (D.deleteArrow a) :=
  rfl

/-! ### What counts and what does not -/

/-- The numbering does not count: of two kinks of the same sign in a row, either may be the
dashed one. -/
theorem mk_twoKinks_zero_eq_one :
    mk (twoKinksDiagram 1 1) 0 = mk (twoKinksDiagram 1 1) 1 :=
  mk_eq_iff.2 (by decide)

/-- The dashed arrow counts: two kinks of signs `1` and `-1` in a row with the first kink
dashed, and the same with the second kink dashed, are different, although the Gauss diagram is
the same. -/
theorem mk_twoKinks_zero_ne_one :
    mk (twoKinksDiagram 1 (-1)) 0 ≠ mk (twoKinksDiagram 1 (-1)) 1 ∧
      (mk (twoKinksDiagram 1 (-1)) 0).solid = (mk (twoKinksDiagram 1 (-1)) 1).solid :=
  ⟨fun h => absurd (mk_eq_iff.1 h) (by decide), rfl⟩

/-- The sign of the dashed arrow counts. -/
theorem mk_kink_ne_kink_neg : mk (kinkDiagram 1) 0 ≠ mk (kinkDiagram (-1)) 0 :=
  fun h => absurd (mk_eq_iff.1 h) (by decide)

/-- The signs of the other arrows count. -/
theorem mk_twoKinks_ne_twoKinks_neg :
    mk (twoKinksDiagram 1 1) 0 ≠ mk (twoKinksDiagram 1 (-1)) 0 :=
  fun h => absurd (mk_eq_iff.1 h) (by decide)

/-- The direction of the dashed arrow counts: two kinks in a row with the first one dashed, and
the same with the dashed arrow turned around, are different. -/
theorem mk_twoKinks_ne_turned :
    mk (twoKinksDiagram 1 1) 0 ≠
      mk ({ arrows := 2, circle := fun _ => ↑[head (0 : Fin 2), tail 0, tail 1, head 1],
            sign := ![1, 1], nodup := by decide, mem_iff := by decide } : GaussDiagramB 1) 0 :=
  fun h => absurd (mk_eq_iff.1 h) (by decide)

/-- The position of the dashed arrow with respect to the other arrows counts. -/
theorem mk_crossedBigon_ne_twoKinks :
    mk (crossedBigonDiagram 1 1) 0 ≠ mk (twoKinksDiagram 1 1) 0 :=
  fun h => absurd (mk_eq_iff.1 h) (by decide)

/-- Three kinks of signs `s`, `t` and `u`, one after the other on one circle. -/
abbrev threeKinksDiagram (s t u : ℤˣ) : GaussDiagramB 1 where
  arrows := 3
  circle := fun _ => ↑[tail (0 : Fin 3), head 0, tail 1, head 1, tail 2, head 2]
  sign := ![s, t, u]
  nodup := by decide
  mem_iff := by decide

/-- A Gauss diagram with a dashed arrow is more than its two Gauss diagrams: of three kinks of
signs `1`, `1` and `-1` in a row, dashing the first and dashing the second give different
results, although the Gauss diagram is the same and the Gauss diagrams without the dashed arrow
are the same. -/
theorem mk_threeKinks_zero_ne_one :
    mk (threeKinksDiagram 1 1 (-1)) 0 ≠ mk (threeKinksDiagram 1 1 (-1)) 1 ∧
      (mk (threeKinksDiagram 1 1 (-1)) 0).deleted = (mk (threeKinksDiagram 1 1 (-1)) 1).deleted :=
  ⟨fun h => absurd (mk_eq_iff.1 h) (by decide), ofDiagram_eq_iff_exists_equiv.2 (by decide)⟩

/-- In the trefoil diagram it does not matter which arrow is dashed. -/
theorem mk_trefoil_zero_eq (a : Fin 3) : mk (trefoilDiagram 1) 0 = mk (trefoilDiagram 1) a :=
  mk_eq_iff.2 (by revert a; decide)

/-! ### The Gauss diagram of a Gauss diagram with a dashed arrow -/

/-- A Gauss diagram with a dashed arrow has an arrow: its Gauss diagram is not the Gauss diagram
without arrows. -/
theorem solid_ne_unknot (G : DashedGaussDiagram) : G.solid ≠ ofDiagram unknotDiagram := by
  obtain ⟨D, a, rfl⟩ := exists_mk_eq G
  intro h
  have h0 : D.arrows = 0 := (ofDiagram_eq_iff.1 h).arrows_eq
  exact (Fin.cast h0 a).elim0

/-- In every Gauss diagram with at least one arrow an arrow can be dashed. -/
theorem exists_solid_eq (D : GaussDiagramB 1) (h : 0 < D.arrows) :
    ∃ G : DashedGaussDiagram, G.solid = ofDiagram D :=
  ⟨mk D ⟨0, h⟩, rfl⟩

/-- There is one way to dash an arrow of a kink. -/
theorem eq_mk_kink_of_solid_eq (s : ℤˣ) (G : DashedGaussDiagram)
    (h : G.solid = ofDiagram (kinkDiagram s)) : G = mk (kinkDiagram s) 0 := by
  obtain ⟨D, a, rfl⟩ := exists_mk_eq G
  obtain ⟨σ, h₁, h₂⟩ := ofDiagram_eq_iff_exists_equiv.1 h
  exact mk_eq_iff.2 ⟨σ, h₁, h₂, Subsingleton.elim _ _⟩

/-! ### The Gauss diagram without the dashed arrow -/

/-- The number of arrows of a word without one of its arrows. -/
theorem arrows_deleteArrow (D : GaussDiagramB 1) (a : Fin D.arrows) :
    (D.deleteArrow a).arrows + 1 = D.arrows := by
  have h := a.isLt
  change D.arrows - 1 + 1 = D.arrows
  omega

/-- A kink without its arrow is the Gauss diagram without arrows. -/
theorem deleted_kink (s : ℤˣ) : (mk (kinkDiagram s) 0).deleted = ofDiagram unknotDiagram :=
  (ofDiagram_eq_unknot_iff _).2 rfl

/-- Two kinks in a row without the first kink: the second kink, with its sign. -/
theorem deleted_twoKinks_zero (s t : ℤˣ) :
    (mk (twoKinksDiagram s t) 0).deleted = ofDiagram (kinkDiagram t) :=
  ofDiagram_eq_iff_exists_equiv.2 (by revert s t; decide)

/-- Two kinks in a row without the second kink: the first kink, with its sign. -/
theorem deleted_twoKinks_one (s t : ℤˣ) :
    (mk (twoKinksDiagram s t) 1).deleted = ofDiagram (kinkDiagram s) :=
  ofDiagram_eq_iff_exists_equiv.2 (by revert s t; decide)

/-- Two crossed arrows without the first: a kink with the sign of the second. -/
theorem deleted_crossedBigon_zero (s t : ℤˣ) :
    (mk (crossedBigonDiagram s t) 0).deleted = ofDiagram (kinkDiagram t) :=
  ofDiagram_eq_iff_exists_equiv.2 (by revert s t; decide)

/-- The trefoil diagram without one of its arrows: two crossed arrows. -/
theorem deleted_trefoil (s : ℤˣ) (a : Fin 3) :
    (mk (trefoilDiagram s) a).deleted = ofDiagram (crossedBigonDiagram s s) :=
  ofDiagram_eq_iff_exists_equiv.2 (by revert s a; decide)

/-- The Gauss diagram without the dashed arrow has one arrow less than the Gauss diagram with
the dashed arrow made ordinary; in particular the two are different. -/
theorem solid_ne_deleted (G : DashedGaussDiagram) : G.solid ≠ G.deleted := by
  obtain ⟨D, a, rfl⟩ := exists_mk_eq G
  intro h
  have h0 : D.arrows = (D.deleteArrow a).arrows := (ofDiagram_eq_iff.1 h).arrows_eq
  have h1 := arrows_deleteArrow D a
  omega

/-! ### The skein relation -/

/-- The skein relation for a kink with its arrow dashed: the kink minus the Gauss diagram
without arrows. -/
theorem resolve_kink (s : ℤˣ) :
    (mk (kinkDiagram s) 0).resolve =
      Finsupp.single (ofDiagram (kinkDiagram s)) 1 -
        Finsupp.single (ofDiagram unknotDiagram) 1 := by
  rw [resolve, deleted_kink]
  rfl

/-- The skein relation for two crossed arrows, the first one dashed. -/
theorem resolve_crossedBigon (s t : ℤˣ) :
    (mk (crossedBigonDiagram s t) 0).resolve =
      Finsupp.single (ofDiagram (crossedBigonDiagram s t)) 1 -
        Finsupp.single (ofDiagram (kinkDiagram t)) 1 := by
  rw [resolve, deleted_crossedBigon_zero]
  rfl

/-- The skein relation for the trefoil diagram with any one of its arrows dashed: the trefoil
diagram minus two crossed arrows. -/
theorem resolve_trefoil (s : ℤˣ) (a : Fin 3) :
    (mk (trefoilDiagram s) a).resolve =
      Finsupp.single (ofDiagram (trefoilDiagram s)) 1 -
        Finsupp.single (ofDiagram (crossedBigonDiagram s s)) 1 := by
  rw [resolve, deleted_trefoil]
  rfl

/-- In the combination of the skein relation the Gauss diagram with the dashed arrow made
ordinary has the coefficient `1`. -/
theorem resolve_apply_solid (G : DashedGaussDiagram) : G.resolve G.solid = 1 := by
  rw [resolve, Finsupp.sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (solid_ne_deleted G), sub_zero]

/-- In the combination of the skein relation the Gauss diagram without the dashed arrow has the
coefficient `-1`. -/
theorem resolve_apply_deleted (G : DashedGaussDiagram) : G.resolve G.deleted = -1 := by
  rw [resolve, Finsupp.sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (solid_ne_deleted G).symm, zero_sub]

/-- All other Gauss diagrams have the coefficient `0`. -/
theorem resolve_apply_of_ne (G : DashedGaussDiagram) (X : CircleGaussDiagram)
    (h₁ : X ≠ G.solid) (h₂ : X ≠ G.deleted) : G.resolve X = 0 := by
  rw [resolve, Finsupp.sub_apply, Finsupp.single_eq_of_ne h₁, Finsupp.single_eq_of_ne h₂,
    sub_zero]

/-- The combination of the skein relation is not zero. -/
theorem resolve_ne_zero (G : DashedGaussDiagram) : G.resolve ≠ 0 := fun h => by
  have h1 := resolve_apply_solid G
  rw [h] at h1
  exact zero_ne_one h1

/-- The combination of the skein relation determines the Gauss diagram in which the dashed
arrow is an ordinary arrow: it is the one with the coefficient `1`. -/
theorem solid_eq_of_resolve_eq {G G' : DashedGaussDiagram} (h : G.resolve = G'.resolve) :
    G.solid = G'.solid := by
  by_contra hne
  have h1 := resolve_apply_solid G
  rw [h] at h1
  by_cases hd : G.solid = G'.deleted
  · rw [hd, resolve_apply_deleted] at h1
    exact absurd h1 (by decide)
  · rw [resolve_apply_of_ne G' _ hne hd] at h1
    exact zero_ne_one h1

/-- The numbering does not count in the skein relation either: the only Gauss diagram with a
dashed arrow that has the combination of two kinks of sign `1` in a row with the first kink
dashed is this one; the same two kinks with the second kink dashed are no other one. -/
theorem eq_mk_twoKinks_of_resolve_eq (G : DashedGaussDiagram)
    (h : G.resolve = (mk (twoKinksDiagram 1 1) 0).resolve) : G = mk (twoKinksDiagram 1 1) 0 := by
  obtain ⟨D, a, rfl⟩ := exists_mk_eq G
  obtain ⟨σ, h₁, h₂⟩ := ofDiagram_eq_iff_exists_equiv.1 (solid_eq_of_resolve_eq h)
  have h3 : mk D a = mk (twoKinksDiagram 1 1) (σ a) := mk_eq_iff.2 ⟨σ, h₁, h₂, rfl⟩
  have h4 : ∀ b : Fin 2, mk (twoKinksDiagram 1 1) b = mk (twoKinksDiagram 1 1) 0 := fun b =>
    mk_eq_iff.2 (by revert b; decide)
  rw [h3, h4]

/-- The combination of the skein relation does not determine the Gauss diagram with a dashed
arrow: of three kinks of signs `1`, `1` and `-1` in a row, dashing the first and dashing the
second give the same combination, and they are different Gauss diagrams with a dashed arrow. -/
theorem resolve_threeKinks_zero_eq_one :
    (mk (threeKinksDiagram 1 1 (-1)) 0).resolve = (mk (threeKinksDiagram 1 1 (-1)) 1).resolve ∧
      mk (threeKinksDiagram 1 1 (-1)) 0 ≠ mk (threeKinksDiagram 1 1 (-1)) 1 := by
  refine ⟨?_, mk_threeKinks_zero_ne_one.1⟩
  rw [resolve, resolve, mk_threeKinks_zero_ne_one.2]
  rfl

/-- The value of a functional on the combination of the skein relation: its value on the Gauss
diagram with the dashed arrow made ordinary minus its value on the Gauss diagram without it. -/
theorem sum_resolve (G : DashedGaussDiagram) (g : CircleGaussDiagram → ℤ) :
    (G.resolve.sum fun X c => c * g X) = g G.solid - g G.deleted := by
  rw [resolve, sub_eq_add_neg, ← Finsupp.single_neg,
    Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]
  ring

/-- The number of arrows of the combination of the skein relation is `1`. -/
theorem sum_resolve_arrows (g : CircleGaussDiagram → ℤ)
    (hg : ∀ D : GaussDiagramB 1, g (ofDiagram D) = D.arrows) (G : DashedGaussDiagram) :
    (G.resolve.sum fun X c => c * g X) = 1 := by
  obtain ⟨D, a, rfl⟩ := exists_mk_eq G
  rw [sum_resolve, solid_mk, deleted_mk, hg, hg, ← arrows_deleteArrow D a]
  push_cast
  ring

/-- The writhe of a word is the writhe of the word without the arrow `a` plus the sign of
`a`. -/
theorem writhe_deleteArrow (D : GaussDiagramB 1) (a : Fin D.arrows) :
    D.writhe = (D.deleteArrow a).writhe + (D.sign a : ℤ) := by
  have h1 : (D.deleteArrow a).writhe =
      ∑ x : { x : Fin D.arrows // x ≠ a }, (D.sign x.1 : ℤ) :=
    Fintype.sum_equiv (skipEquiv a) _ _ fun _ => rfl
  have h2 := Fintype.sum_subtype_add_sum_subtype (fun x : Fin D.arrows => x ≠ a)
    (fun x => (D.sign x : ℤ))
  have h3 : ∑ x : { x : Fin D.arrows // ¬ x ≠ a }, (D.sign x.1 : ℤ) = D.sign a := by
    have : Unique { x : Fin D.arrows // ¬ x ≠ a } :=
      ⟨⟨⟨a, fun h => h rfl⟩⟩, fun x => Subtype.ext (not_not.1 x.2)⟩
    rw [Fintype.sum_unique]
    exact congrArg (fun x => ((D.sign x : ℤˣ) : ℤ))
      (not_not.1 (default : { x : Fin D.arrows // ¬ x ≠ a }).2)
  rw [h1, ← h3]
  exact h2.symm

/-- The writhe of the combination of the skein relation is the sign of the dashed arrow. -/
theorem sum_resolve_writhe (g : CircleGaussDiagram → ℤ)
    (hg : ∀ D : GaussDiagramB 1, g (ofDiagram D) = D.writhe) (D : GaussDiagramB 1)
    (a : Fin D.arrows) : ((mk D a).resolve.sum fun X c => c * g X) = D.sign a := by
  rw [sum_resolve, solid_mk, deleted_mk, hg, hg, writhe_deleteArrow D a]
  ring

end DashedGaussDiagram
