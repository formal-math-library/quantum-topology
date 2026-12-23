/-
Reidemeister moves and equivalences of plane diagrams as moves and equivalences of their codes:
the third move and the generated relations.
-/
import Canon.Lemmas.Diagram.ConjPlanar
import Canon.Lemmas.Diagram.FlipTriangle
import Canon.Lemmas.Diagram.OrientedMoves
import Canon.Lemmas.Diagram.PlaneMoveWrithe
import Canon.Lemmas.Diagram.PresentsCurls
import Canon.Lemmas.Diagram.PresentsMoves
import Canon.Lemmas.Diagram.TriangleSigns
import Canon.Lemmas.Goeritz.Triangle

/-!
# The third move and Reidemeister equivalence, on plane diagrams and on their codes

`Canon.Diagram.PlaneMoves` defines the third Reidemeister move as a relation between plane
diagrams (`Diagram.PlaneDiagram.SlidesTriangle`, `Diagram.PlaneDiagram.IsOmega3`), and
`Canon.Diagram.Reidemeister` defines the move of the same name between the codes `Diagram.PD`
(`Diagram.PD.FlipsTriangle`, `Diagram.PD.FlipsOrientedTriangle`, `Diagram.PD.IsOmega3`).  Let the
oriented codes `(P, o)` and `(P', o')` be the codes of the plane diagrams `D` and `D'`, in the
sense of `Diagram.PD.Presents`.  This file shows that a third move from `D` to `D'` is a third
move, of the same oriented form, from `(P, o)` to `(P', o')`.  The first and the second move are
treated in `Canon.Lemmas.Diagram.PresentsMoves`.  With all the moves at hand, the relations
generated on plane diagrams by the isotopies of the plane and the moves pass to the relations of
the same names generated on codes (`Canon.Diagram.ReidemeisterEquivalence`).

## The third move

The proof places the code of `D` on `D'`: every dart keeps its curve, the darts at the three
crossings of the triangle receive the parameters of the same crossings in `D'`, and the passages
of the three strands through the triangle are exchanged (`Diagram.PD.trianglePerm`).  Two facts
about the plane enter: the three corners of the triangle turn the same way
(`Diagram.PlaneDiagram.SlidesTriangle.turns`), so that the three arcs bound a face of the code;
and the three crossings keep their senses (`Diagram.PlaneDiagram.SlidesTriangle.planeDet_pos_iff`).

The order of the crossing parameters along the curves is followed through the move by
`Diagram.PlaneDiagram.triRel`, the passage from the crossing parameters of the first diagram to
those of the second: it keeps the parameters outside the three arcs and sends the first and the
second crossing parameter of each arc to the first and the second crossing parameter of that arc
in the second diagram (`Diagram.PlaneDiagram.winRel` on one arc).  It keeps and reflects the
order (`Diagram.PlaneDiagram.SlidesTriangle.triRel_lt`,
`Diagram.PlaneDiagram.SlidesTriangle.lt_of_triRel`) and reaches every crossing parameter of the
second diagram (`Diagram.PlaneDiagram.SlidesTriangle.exists_triRel_of_mem_crossings`).

## Main results

* `Diagram.PD.IsMarking.exists_relabelling_flipTriangle`,
  `Diagram.PlaneDiagram.SlidesTriangle.exists_triangle_of_isMarking`: a code placed on the first
  diagram of a third move, with its triangle flipped, is a code of the second diagram, with the
  curve of every dart kept.
* `Diagram.PlaneDiagram.SlidesTriangle.flipsOrientedTriangle`,
  `Diagram.PlaneDiagram.IsForwardMove.isOrientedMove_inr_inr`: the third move, form by form.
* `Diagram.PlaneDiagram.IsForwardMove.isOrientedMove_of_presents`: an oriented move of any of
  the sixteen forms between plane diagrams is the move of the same form between their codes.
* `Diagram.PlaneDiagram.IsOmega3.isOmega3_of_presents`: the codes of two plane diagrams that
  differ by a third move differ by a third move.
* `Diagram.PlaneDiagram.IsReidemeisterMove.isReidemeisterMove_of_presents`: the codes of two plane
  diagrams that differ by a Reidemeister move differ by a Reidemeister move.

## The generated relations

Equivalent plane diagrams have equivalent codes, for each of the relations: Reidemeister
equivalence, framed Reidemeister equivalence, and oriented Reidemeister equivalence for every set
of oriented forms.  The proofs pass through the chain of plane diagrams: every plane diagram has
a code (`Diagram.PD.exists_presents`), the codes of plane isotopic diagrams differ by a
relabelling (`Diagram.PD.Presents.isoCarrying_of_planeIsotopic`), and a move between plane
diagrams is the move of the same name between their codes.

In the namespace `Diagram.PlaneDiagram`:

* `eqvGen_presents`: the passage from a relation generated on plane diagrams to a symmetric and
  transitive relation on oriented codes.
* `ReidemeisterEquivalent.reidemeisterEquivalent_of_presents`,
  `FramedReidemeisterEquivalent.framedReidemeisterEquivalent_of_presents`,
  `OrientedReidemeisterEquivalentWithin.orientedReidemeisterEquivalent_of_presents`,
  `OrientedReidemeisterEquivalent.orientedReidemeisterEquivalent_of_presents`: equivalent plane
  diagrams have equivalent codes.

In the namespace `Diagram.PD`:

* `FramedReidemeisterEquivalent.symm`: framed Reidemeister equivalence of codes is symmetric.
-/

namespace Diagram

/-! ### The crossing parameters of the two diagrams of a third move -/

namespace PlaneDiagram

open Set

variable {n : ℕ}

/-- Consecutive integers are at least one turn apart. -/
theorem int_mul_two_pi_add_le {m₁ m₂ : ℤ} (h : m₁ < m₂) :
    (m₁ : ℝ) * (2 * Real.pi) + 2 * Real.pi ≤ m₂ * (2 * Real.pi) := by
  have h1 : (m₁ : ℝ) + 1 ≤ m₂ := by exact_mod_cast h
  nlinarith [Real.pi_pos]

/-- The exchange of two parameters on an arc: the points `(l, u)` and `(l, u')` of the circles are
the same point outside the open arc `(α, β)` of the `l₀`-th circle, or they are the parameters
`p` and `p'`, or `q` and `q'`, of that arc, moved by the same number of turns. -/
def winRel (l₀ : Fin n) (α β p q p' q' : ℝ) (l : Fin n) (u u' : ℝ) : Prop :=
  (¬ InArc l₀ α β l u ∧ u' = u) ∨
    (l = l₀ ∧ ∃ m : ℤ, (u = p + m * (2 * Real.pi) ∧ u' = p' + m * (2 * Real.pi)) ∨
      (u = q + m * (2 * Real.pi) ∧ u' = q' + m * (2 * Real.pi)))

/-- The exchange of two parameters on an arc can be read backwards. -/
theorem winRel.symm {l₀ l : Fin n} {α β p q p' q' u u' : ℝ}
    (h : winRel l₀ α β p q p' q' l u u') : winRel l₀ α β p' q' p q l u' u := by
  rcases h with ⟨h1, rfl⟩ | ⟨hl, m, h⟩
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr ⟨hl, m, h.imp And.symm And.symm⟩

/-- The exchange of two parameters on an arc commutes with the turns of the circle. -/
theorem winRel.add {l₀ l : Fin n} {α β p q p' q' u u' : ℝ}
    (h : winRel l₀ α β p q p' q' l u u') (m : ℤ) :
    winRel l₀ α β p q p' q' l (u + m * (2 * Real.pi)) (u' + m * (2 * Real.pi)) := by
  rcases h with ⟨h1, rfl⟩ | ⟨hl, m', h⟩
  · refine Or.inl ⟨fun ⟨hl, k, hk⟩ => h1 ⟨hl, k + m, ?_⟩, rfl⟩
    push_cast
    convert hk using 1
    ring
  · refine Or.inr ⟨hl, m' + m, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [h1]; push_cast; ring, by rw [h2]; push_cast; ring⟩
    · exact Or.inr ⟨by rw [h1]; push_cast; ring, by rw [h2]; push_cast; ring⟩

/-- The exchange of two parameters on an arc shorter than the circle keeps the order of the
parameters, if it keeps the order of the two that it moves. -/
theorem winRel_lt {l₀ l : Fin n} {α β p q p' q' s s' t t' : ℝ} (hαβ : β < α + 2 * Real.pi)
    (hp : p ∈ Ioo α β) (hq : q ∈ Ioo α β) (hp' : p' ∈ Ioo α β) (hq' : q' ∈ Ioo α β)
    (hord : p < q ∧ p' < q' ∨ q < p ∧ q' < p')
    (hs : winRel l₀ α β p q p' q' l s s') (ht : winRel l₀ α β p q p' q' l t t') (hst : s < t) :
    s' < t' := by
  have hpi := Real.pi_pos
  have key : ∀ {u u' : ℝ}, (l = l₀ ∧ ∃ m : ℤ,
      (u = p + m * (2 * Real.pi) ∧ u' = p' + m * (2 * Real.pi)) ∨
      (u = q + m * (2 * Real.pi) ∧ u' = q' + m * (2 * Real.pi))) →
      l = l₀ ∧ ∃ (m : ℤ) (e e' : ℝ), e ∈ Ioo α β ∧ e' ∈ Ioo α β ∧ u = e + m * (2 * Real.pi) ∧
        u' = e' + m * (2 * Real.pi) ∧ ((e = p ∧ e' = p') ∨ (e = q ∧ e' = q')) := by
    rintro u u' ⟨hl, m, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨hl, m, p, p', hp, hp', h1, h2, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hl, m, q, q', hq, hq', h1, h2, Or.inr ⟨rfl, rfl⟩⟩
  have hout : ∀ {u : ℝ} (m : ℤ), l = l₀ → ¬ InArc l₀ α β l u →
      ¬ (u - m * (2 * Real.pi) ∈ Ioo α β) := by
    intro u m hl hu hmem
    refine hu ⟨hl, -m, ?_⟩
    push_cast
    convert hmem using 1
    ring
  rcases hs with ⟨hs1, rfl⟩ | hs <;> rcases ht with ⟨ht1, rfl⟩ | ht
  · exact hst
  · obtain ⟨hl, m, e, e', he, he', rfl, rfl, -⟩ := key ht
    have h := hout m hl hs1
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
    rcases h with h | h
    · linarith [he'.1]
    · linarith [he.2]
  · obtain ⟨hl, m, e, e', he, he', rfl, rfl, -⟩ := key hs
    have h := hout m hl ht1
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
    rcases h with h | h
    · linarith [he.1]
    · linarith [he'.2]
  · obtain ⟨hl, m₁, e₁, e₁', he₁, he₁', rfl, rfl, hc₁⟩ := key hs
    obtain ⟨-, m₂, e₂, e₂', he₂, he₂', rfl, rfl, hc₂⟩ := key ht
    rcases lt_trichotomy m₁ m₂ with hm | rfl | hm
    · have := int_mul_two_pi_add_le hm
      linarith [he₁'.2, he₂'.1]
    · have hlt : e₁ < e₂ := by linarith
      have : e₁' < e₂' := by
        rcases hc₁ with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases hc₂ with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
          rcases hord with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
      linarith
    · have := int_mul_two_pi_add_le hm
      linarith [he₁.1, he₂.2]

/-- A parameter of one closed arc, moved by turns, is not on the open arc `(a, b)` of the `i`-th
circle if it is no point of the closed arc `[a, b]`. -/
theorem not_inArc_add_of_forall_not_sameParam {i j : Fin n} {a b e : ℝ} (m : ℤ)
    (h : ∀ v ∈ Icc a b, ¬ SameParam j i e v) : ¬ InArc i a b j (e + m * (2 * Real.pi)) := by
  rintro ⟨hji, m', hm'⟩
  refine h _ (Ioo_subset_Icc_self hm') ⟨hji, -(m + m'), ?_⟩
  push_cast
  ring

/-- The passage of the crossing parameters of the first diagram of a third move to those of the
second: outside the three open arcs nothing changes; on each arc the parameter of the first
crossing met becomes the parameter of the first crossing met in the second diagram, and likewise
for the second one.  The relation is the composite of the exchanges on the bottom, the middle and
the top arc. -/
def triRel (i j k : Fin n) (a b a' b' a'' b'' : ℝ) (x y z x' y' z' : ℝ × ℝ) (l : Fin n)
    (u u' : ℝ) : Prop :=
  ∃ u₁ u₂, winRel k a'' b'' y.2 z.2 z'.2 y'.2 l u u₁ ∧ winRel j a' b' x.2 z.1 z'.1 x'.2 l u₁ u₂ ∧
    winRel i a b x.1 y.1 y'.1 x'.1 l u₂ u'

/-- The passage of the crossing parameters commutes with the turns of the circle. -/
theorem triRel.add {i j k : Fin n} {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ} {l : Fin n}
    {u u' : ℝ} (h : triRel i j k a b a' b' a'' b'' x y z x' y' z' l u u') (m : ℤ) :
    triRel i j k a b a' b' a'' b'' x y z x' y' z' l (u + m * (2 * Real.pi))
      (u' + m * (2 * Real.pi)) := by
  obtain ⟨u₁, u₂, h1, h2, h3⟩ := h
  exact ⟨_, _, h1.add m, h2.add m, h3.add m⟩

namespace SlidesTriangle

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j k : Fin n}
  {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}

/-- The top and the middle arc of a third move have no common point of the circles. -/
theorem not_sameParam_of_mem_top_middle
    (hk : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') {u v : ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a' b') : ¬ SameParam i j u v := by
  intro hs
  have hmem : (u, v) ∈ D.arcMeet i a b j a' b' := ⟨hu, hv, D.apply_eq_of_sameParam hs⟩
  rw [hk.2.1.2.2.2.2.1, mem_singleton_iff] at hmem
  exact hk.not_sameParam_top_middle (by rw [← hmem]; exact hs)

/-- The top and the bottom arc of a third move have no common point of the circles. -/
theorem not_sameParam_of_mem_top_bottom
    (hk : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') {u v : ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a'' b'') : ¬ SameParam i k u v := by
  intro hs
  have hmem : (u, v) ∈ D.arcMeet i a b k a'' b'' := ⟨hu, hv, D.apply_eq_of_sameParam hs⟩
  rw [hk.2.1.2.2.2.2.2.1, mem_singleton_iff] at hmem
  exact hk.not_sameParam_top_bottom (by rw [← hmem]; exact hs)

/-- The middle and the bottom arc of a third move have no common point of the circles. -/
theorem not_sameParam_of_mem_middle_bottom
    (hk : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') {u v : ℝ}
    (hu : u ∈ Icc a' b') (hv : v ∈ Icc a'' b'') : ¬ SameParam j k u v := by
  intro hs
  have hmem : (u, v) ∈ D.arcMeet j a' b' k a'' b'' := ⟨hu, hv, D.apply_eq_of_sameParam hs⟩
  rw [hk.2.1.2.2.2.2.2.2.1, mem_singleton_iff] at hmem
  exact hk.not_sameParam_middle_bottom (by rw [← hmem]; exact hs)

/-- The bottom arc of a third move is shorter than the circle. -/
theorem bottom_lt_add_two_pi
    (hk : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    b'' < a'' + 2 * Real.pi :=
  lt_add_two_pi_of_arcSelfMeet_eq_empty hk.2.1.2.2.2.1

/-- The passage of the crossing parameters of a third move keeps the order of the parameters. -/
theorem triRel_lt (hk : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    {l : Fin n} {s s' t t' : ℝ} (hs : triRel i j k a b a' b' a'' b'' x y z x' y' z' l s s')
    (ht : triRel i j k a b a' b' a'' b'' x y z x' y' z' l t t') (hst : s < t) : s' < t' := by
  obtain ⟨s₁, s₂, hs1, hs2, hs3⟩ := hs
  obtain ⟨t₁, t₂, ht1, ht2, ht3⟩ := ht
  obtain ⟨⟨hx1, hy1⟩, ⟨hx2, hz1⟩, hy2, hz2⟩ := hk.mem_Ioo
  obtain ⟨⟨hx1', hy1'⟩, ⟨hx2', hz1'⟩, hy2', hz2'⟩ := hk.reverse.mem_Ioo
  have h1 := winRel_lt hk.bottom_lt_add_two_pi hy2 hz2 hz2' hy2' hk.2.2.2.2.2 hs1 ht1 hst
  have h2 := winRel_lt hk.middle_lt_add_two_pi hx2 hz1 hz1' hx2' hk.2.2.2.2.1 hs2 ht2 h1
  exact winRel_lt hk.top_lt_add_two_pi hx1 hy1 hy1' hx1' hk.2.2.2.1 hs3 ht3 h2

/-- The passage of the crossing parameters of a third move reflects the order of the
parameters. -/
theorem lt_of_triRel (hk : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    {l : Fin n} {s s' t t' : ℝ} (hs : triRel i j k a b a' b' a'' b'' x y z x' y' z' l s s')
    (ht : triRel i j k a b a' b' a'' b'' x y z x' y' z' l t t') (hst : s' < t') : s < t := by
  obtain ⟨s₁, s₂, hs1, hs2, hs3⟩ := hs
  obtain ⟨t₁, t₂, ht1, ht2, ht3⟩ := ht
  obtain ⟨⟨hx1, hy1⟩, ⟨hx2, hz1⟩, hy2, hz2⟩ := hk.mem_Ioo
  obtain ⟨⟨hx1', hy1'⟩, ⟨hx2', hz1'⟩, hy2', hz2'⟩ := hk.reverse.mem_Ioo
  have h1 := winRel_lt hk.top_lt_add_two_pi hy1' hx1' hx1 hy1
    (hk.2.2.2.1.imp And.symm And.symm) hs3.symm ht3.symm hst
  have h2 := winRel_lt hk.middle_lt_add_two_pi hz1' hx2' hx2 hz1
    (hk.2.2.2.2.1.imp And.symm And.symm) hs2.symm ht2.symm h1
  exact winRel_lt hk.bottom_lt_add_two_pi hz2' hy2' hy2 hz2
    (hk.2.2.2.2.2.imp And.symm And.symm) hs1.symm ht1.symm h2

/-- A crossing parameter outside the open disc of a third move is kept. -/
theorem triRel_of_notMem_ball (hk : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    {l : Fin n} {u : ℝ} (hu : D l u ∉ Metric.ball c r) :
    triRel i j k a b a' b' a'' b'' x y z x' y' z' l u u := by
  have h := fun e => hu ((hk.2.1.1.2 l u).2 e)
  exact ⟨u, u, Or.inl ⟨fun e => h (Or.inr (Or.inr e)), rfl⟩,
    Or.inl ⟨fun e => h (Or.inr (Or.inl e)), rfl⟩, Or.inl ⟨fun e => h (Or.inl e), rfl⟩⟩

/-- On the top arc of a third move, the parameter of the crossing with the middle arc becomes the
parameter of the crossing with the bottom arc. -/
theorem triRel_top_fst (hk : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    (m : ℤ) : triRel i j k a b a' b' a'' b'' x y z x' y' z' i (x.1 + m * (2 * Real.pi))
      (y'.1 + m * (2 * Real.pi)) := by
  have hx := hk.2.1.mem_top_middle
  exact ⟨_, _, Or.inl ⟨not_inArc_add_of_forall_not_sameParam m fun v hv =>
      hk.not_sameParam_of_mem_top_bottom hx.1 hv, rfl⟩,
    Or.inl ⟨not_inArc_add_of_forall_not_sameParam m fun v hv =>
      hk.not_sameParam_of_mem_top_middle hx.1 hv, rfl⟩,
    Or.inr ⟨rfl, m, Or.inl ⟨rfl, rfl⟩⟩⟩

/-- On the top arc of a third move, the parameter of the crossing with the bottom arc becomes the
parameter of the crossing with the middle arc. -/
theorem triRel_top_snd (hk : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    (m : ℤ) : triRel i j k a b a' b' a'' b'' x y z x' y' z' i (y.1 + m * (2 * Real.pi))
      (x'.1 + m * (2 * Real.pi)) := by
  have hy := hk.2.1.mem_top_bottom
  exact ⟨_, _, Or.inl ⟨not_inArc_add_of_forall_not_sameParam m fun v hv =>
      hk.not_sameParam_of_mem_top_bottom hy.1 hv, rfl⟩,
    Or.inl ⟨not_inArc_add_of_forall_not_sameParam m fun v hv =>
      hk.not_sameParam_of_mem_top_middle hy.1 hv, rfl⟩,
    Or.inr ⟨rfl, m, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- On the middle arc of a third move, the parameter of the crossing with the top arc becomes the
parameter of the crossing with the bottom arc. -/
theorem triRel_middle_fst (hk : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    (m : ℤ) : triRel i j k a b a' b' a'' b'' x y z x' y' z' j (x.2 + m * (2 * Real.pi))
      (z'.1 + m * (2 * Real.pi)) := by
  have hx := hk.2.1.mem_top_middle
  have hz' := hk.2.2.1.mem_middle_bottom
  exact ⟨_, _, Or.inl ⟨not_inArc_add_of_forall_not_sameParam m fun v hv =>
      hk.not_sameParam_of_mem_middle_bottom hx.2.1 hv, rfl⟩,
    Or.inr ⟨rfl, m, Or.inl ⟨rfl, rfl⟩⟩,
    Or.inl ⟨not_inArc_add_of_forall_not_sameParam m fun v hv hs =>
      hk.not_sameParam_of_mem_top_middle hv hz'.1 hs.symm, rfl⟩⟩

/-- On the middle arc of a third move, the parameter of the crossing with the bottom arc becomes
the parameter of the crossing with the top arc. -/
theorem triRel_middle_snd (hk : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    (m : ℤ) : triRel i j k a b a' b' a'' b'' x y z x' y' z' j (z.1 + m * (2 * Real.pi))
      (x'.2 + m * (2 * Real.pi)) := by
  have hz := hk.2.1.mem_middle_bottom
  have hx' := hk.2.2.1.mem_top_middle
  exact ⟨_, _, Or.inl ⟨not_inArc_add_of_forall_not_sameParam m fun v hv =>
      hk.not_sameParam_of_mem_middle_bottom hz.1 hv, rfl⟩,
    Or.inr ⟨rfl, m, Or.inr ⟨rfl, rfl⟩⟩,
    Or.inl ⟨not_inArc_add_of_forall_not_sameParam m fun v hv hs =>
      hk.not_sameParam_of_mem_top_middle hv hx'.2.1 hs.symm, rfl⟩⟩

/-- On the bottom arc of a third move, the parameter of the crossing with the top arc becomes the
parameter of the crossing with the middle arc. -/
theorem triRel_bottom_fst (hk : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    (m : ℤ) : triRel i j k a b a' b' a'' b'' x y z x' y' z' k (y.2 + m * (2 * Real.pi))
      (z'.2 + m * (2 * Real.pi)) := by
  have hz' := hk.2.2.1.mem_middle_bottom
  exact ⟨_, _, Or.inr ⟨rfl, m, Or.inl ⟨rfl, rfl⟩⟩,
    Or.inl ⟨not_inArc_add_of_forall_not_sameParam m fun v hv hs =>
      hk.not_sameParam_of_mem_middle_bottom hv hz'.2.1 hs.symm, rfl⟩,
    Or.inl ⟨not_inArc_add_of_forall_not_sameParam m fun v hv hs =>
      hk.not_sameParam_of_mem_top_bottom hv hz'.2.1 hs.symm, rfl⟩⟩

/-- On the bottom arc of a third move, the parameter of the crossing with the middle arc becomes
the parameter of the crossing with the top arc. -/
theorem triRel_bottom_snd (hk : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    (m : ℤ) : triRel i j k a b a' b' a'' b'' x y z x' y' z' k (z.2 + m * (2 * Real.pi))
      (y'.2 + m * (2 * Real.pi)) := by
  have hy' := hk.2.2.1.mem_top_bottom
  exact ⟨_, _, Or.inr ⟨rfl, m, Or.inr ⟨rfl, rfl⟩⟩,
    Or.inl ⟨not_inArc_add_of_forall_not_sameParam m fun v hv hs =>
      hk.not_sameParam_of_mem_middle_bottom hv hy'.2.1 hs.symm, rfl⟩,
    Or.inl ⟨not_inArc_add_of_forall_not_sameParam m fun v hv hs =>
      hk.not_sameParam_of_mem_top_bottom hv hy'.2.1 hs.symm, rfl⟩⟩

/-- Every crossing parameter of the second diagram of a third move comes from a crossing
parameter of the first. -/
theorem exists_triRel_of_mem_crossings
    (hk : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') {l : Fin n} {s' : ℝ}
    (hs' : D' l s' ∈ D'.crossings) :
    ∃ s, D l s ∈ D.crossings ∧ triRel i j k a b a' b' a'' b'' x y z x' y' z' l s s' := by
  by_cases hball : D' l s' ∈ Metric.ball c r
  · have hmem : D' l s' ∈ D'.crossings ∩ Metric.closedBall c r :=
      ⟨hs', Metric.ball_subset_closedBall hball⟩
    rw [hk.reverse.crossings_inter_closedBall] at hmem
    have hx := hk.2.1.mem_top_middle
    have hy := hk.2.1.mem_top_bottom
    have hz := hk.2.1.mem_middle_bottom
    have hx' := hk.2.2.1.mem_top_middle
    have hy' := hk.2.2.1.mem_top_bottom
    have hz' := hk.2.2.1.mem_middle_bottom
    have hcx : D i x.1 ∈ D.crossings := D.mem_crossings hx.2.2 hk.not_sameParam_top_middle
    have hcy : D i y.1 ∈ D.crossings := D.mem_crossings hy.2.2 hk.not_sameParam_top_bottom
    have hcz : D j z.1 ∈ D.crossings := D.mem_crossings hz.2.2 hk.not_sameParam_middle_bottom
    rcases hmem with e | e | e
    · rcases D'.sameParam_or_sameParam hx'.2.2 e hk.reverse.not_sameParam_top_middle with
        ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩
      · obtain rfl : s' = x'.1 + m * (2 * Real.pi) := by linarith
        exact ⟨y.1 + m * (2 * Real.pi), by rw [(D.periodic _).int_mul m]; exact hcy,
          hk.triRel_top_snd m⟩
      · obtain rfl : s' = x'.2 + m * (2 * Real.pi) := by linarith
        exact ⟨z.1 + m * (2 * Real.pi), by rw [(D.periodic _).int_mul m]; exact hcz,
          hk.triRel_middle_snd m⟩
    · rcases D'.sameParam_or_sameParam hy'.2.2 e hk.reverse.not_sameParam_top_bottom with
        ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩
      · obtain rfl : s' = y'.1 + m * (2 * Real.pi) := by linarith
        exact ⟨x.1 + m * (2 * Real.pi), by rw [(D.periodic _).int_mul m]; exact hcx,
          hk.triRel_top_fst m⟩
      · obtain rfl : s' = y'.2 + m * (2 * Real.pi) := by linarith
        exact ⟨z.2 + m * (2 * Real.pi), by rw [(D.periodic _).int_mul m, ← hz.2.2]; exact hcz,
          hk.triRel_bottom_snd m⟩
    · rcases D'.sameParam_or_sameParam hz'.2.2 e hk.reverse.not_sameParam_middle_bottom with
        ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩
      · obtain rfl : s' = z'.1 + m * (2 * Real.pi) := by linarith
        exact ⟨x.2 + m * (2 * Real.pi), by rw [(D.periodic _).int_mul m, ← hx.2.2]; exact hcx,
          hk.triRel_middle_fst m⟩
      · obtain rfl : s' = z'.2 + m * (2 * Real.pi) := by linarith
        exact ⟨y.2 + m * (2 * Real.pi), by rw [(D.periodic _).int_mul m, ← hy.2.2]; exact hcy,
          hk.triRel_bottom_fst m⟩
  · have h1 := hk.1 l s' (fun e => hball ((hk.2.2.1.1.2 l s').2 (Or.inl e)))
      (fun e => hball ((hk.2.2.1.1.2 l s').2 (Or.inr (Or.inl e))))
      (fun e => hball ((hk.2.2.1.1.2 l s').2 (Or.inr (Or.inr e))))
    refine ⟨s', ?_, hk.triRel_of_notMem_ball (h1.1 ▸ hball)⟩
    rw [← h1.1]
    exact (hk.changedInDisc.mem_crossings_iff hball).1 hs'

end SlidesTriangle

end PlaneDiagram

/-! ### The code of the first diagram placed on the second -/

namespace PD

open PlaneDiagram Set

variable {n : ℕ} {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} {D D' : PlaneDiagram n}
  {comp : P.Dart → Fin n} {par : P.Dart → ℝ}

section Perm

variable {a b c : P.Dart}

/-- The exchange of passages at a triangle carries the dart after the first corner to the dart
opposite to the second corner. -/
theorem trianglePerm_rot_fst (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) :
    P.trianglePerm a b c (P.rot a) = P.opp b := by
  have h := Goeritz.trianglePerm_triDart (Goeritz.triDart_injective hab hbc hac) (0, 1)
  have e : Goeritz.triSwap (0, 1) = (1, 2) := by decide
  rw [e] at h
  exact h

/-- The exchange of passages at a triangle carries the second corner to the dart opposite to the
dart after the first corner. -/
theorem trianglePerm_snd (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) :
    P.trianglePerm a b c b = P.opp (P.rot a) := by
  have h := Goeritz.trianglePerm_triDart (Goeritz.triDart_injective hab hbc hac) (1, 0)
  have e : Goeritz.triSwap (1, 0) = (0, 3) := by decide
  rw [e, Goeritz.triDart_one] at h
  rw [h]
  exact Prod.ext rfl (by show a.2 + 3 = a.2 + 1 + 2; ring)

/-- The exchange of passages at a triangle carries the dart after the second corner to the dart
opposite to the third corner. -/
theorem trianglePerm_rot_snd (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) :
    P.trianglePerm a b c (P.rot b) = P.opp c := by
  have h := Goeritz.trianglePerm_triDart (Goeritz.triDart_injective hab hbc hac) (1, 1)
  have e : Goeritz.triSwap (1, 1) = (2, 2) := by decide
  rw [e] at h
  exact h

/-- The exchange of passages at a triangle carries the third corner to the dart opposite to the
dart after the second corner. -/
theorem trianglePerm_trd (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) :
    P.trianglePerm a b c c = P.opp (P.rot b) := by
  have h := Goeritz.trianglePerm_triDart (Goeritz.triDart_injective hab hbc hac) (2, 0)
  have e : Goeritz.triSwap (2, 0) = (1, 3) := by decide
  rw [e, Goeritz.triDart_two] at h
  rw [h]
  exact Prod.ext rfl (by show b.2 + 3 = b.2 + 1 + 2; ring)

/-- The exchange of passages at a triangle carries the dart after the third corner to the dart
opposite to the first corner. -/
theorem trianglePerm_rot_trd (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) :
    P.trianglePerm a b c (P.rot c) = P.opp a := by
  have h := Goeritz.trianglePerm_triDart (Goeritz.triDart_injective hab hbc hac) (2, 1)
  have e : Goeritz.triSwap (2, 1) = (0, 2) := by decide
  rw [e] at h
  exact h

/-- The exchange of passages at a triangle carries the first corner to the dart opposite to the
dart after the third corner. -/
theorem trianglePerm_fst (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) :
    P.trianglePerm a b c a = P.opp (P.rot c) := by
  have h := Goeritz.trianglePerm_triDart (Goeritz.triDart_injective hab hbc hac) (0, 0)
  have e : Goeritz.triSwap (0, 0) = (2, 3) := by decide
  rw [e, Goeritz.triDart_zero] at h
  rw [h]
  exact Prod.ext rfl (by show c.2 + 3 = c.2 + 1 + 2; ring)

/-- The exchange of passages at a triangle fixes the darts at the other crossings. -/
theorem trianglePerm_of_fst_ne {e : P.Dart} (ha : e.1 ≠ a.1) (hb : e.1 ≠ b.1) (hc : e.1 ≠ c.1) :
    P.trianglePerm a b c e = e := by
  refine Goeritz.trianglePerm_of_notMem ?_
  rintro ⟨⟨m, q⟩, hp⟩
  have h1 : ![a.1, b.1, c.1] m = e.1 := congrArg Prod.fst hp
  fin_cases m
  · exact ha h1.symm
  · exact hb h1.symm
  · exact hc h1.symm

/-- The exchange of passages at a triangle commutes with the passage to the opposite dart. -/
theorem trianglePerm_opp (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) (e : P.Dart) :
    P.trianglePerm a b c (P.opp e) = P.opp (P.trianglePerm a b c e) := by
  have h := congrArg (fun f : Equiv.Perm P.Dart => f e) (P.oppPerm_mul_trianglePerm hab hbc hac)
  have he : ∀ d, P.oppPerm d = P.opp d := fun _ => rfl
  simp only [Equiv.Perm.mul_apply, he] at h
  exact h.symm

/-- The two darts of a strand through a crossing lie in the same layer. -/
theorem isOver_opp' (P : PD) (d : P.Dart) : P.isOver (P.opp d) = P.isOver d := by
  have h1 := P.isOver_rot d.1 (d.2 + 1)
  have h2 := P.isOver_rot d.1 d.2
  have e : P.opp d = (d.1, d.2 + 1 + 1) := Prod.ext rfl (by show d.2 + 2 = d.2 + 1 + 1; ring)
  rw [e, h1, h2, Bool.not_not]

end Perm

section Tools

/-- Two darts of a code at two crossings of one curve of the plane diagram, each pointing to the
other, are joined by an arc of the code if the curve meets no crossing in between. -/
theorem IsMarking.edge_eq_of_between (hm : P.IsMarking o D comp par) {l : Fin n} {p q : ℝ}
    {d e : P.Dart} (hd : SameParam (comp d) l (par d) p) (he : SameParam (comp e) l (par e) q)
    (hod : o.out d = decide (p < q)) (hoe : o.out e = decide (q < p)) (hpq : p ≠ q)
    (hfree : ∀ t, p < t ∧ t < q ∨ q < t ∧ t < p → D l t ∉ D.crossings) : P.edge d = e := by
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · have h1 : o.out d = true := by rw [hod]; exact decide_eq_true hlt
    have h2 : o.out e = false := by rw [hoe]; exact decide_eq_false (lt_asymm hlt)
    exact hm.edge_eq_of_forall_notMem h1 hd he h2 hlt fun t ht => hfree t (Or.inl ht)
  · have h1 : o.out e = true := by rw [hoe]; exact decide_eq_true hlt
    have h2 : o.out d = false := by rw [hod]; exact decide_eq_false (lt_asymm hlt)
    have h3 := hm.edge_eq_of_forall_notMem h1 he hd h2 hlt fun t ht => hfree t (Or.inr ht)
    rw [← h3, P.edge_edge]

/-- Two darts of a code at the two parameter points of a crossing of the plane diagram follow
each other counterclockwise in one order or the other; they are directed alike exactly when the
tangent vector of the second points to the left of the tangent vector of the first, in the first
case, and to the right, in the second. -/
theorem IsMarking.corner (hm : P.IsMarking o D comp par) {l₁ l₂ : Fin n} {u₁ u₂ : ℝ}
    (heq : D l₁ u₁ = D l₂ u₂) (hne : ¬ SameParam l₁ l₂ u₁ u₂) {d e : P.Dart}
    (hd : SameParam (comp d) l₁ (par d) u₁) (he : SameParam (comp e) l₂ (par e) u₂) :
    (e = P.rot d ∧
        (o.out d = o.out e ↔ 0 < planeDet (deriv (D l₁) u₁) (deriv (D l₂) u₂))) ∨
      (d = P.rot e ∧
        (o.out d = o.out e ↔ ¬ 0 < planeDet (deriv (D l₁) u₁) (deriv (D l₂) u₂))) := by
  have hde : D (comp d) (par d) = D (comp e) (par e) :=
    (D.apply_eq_of_sameParam hd).trans (heq.trans (D.apply_eq_of_sameParam he).symm)
  have hne' : ¬ SameParam (comp d) (comp e) (par d) (par e) := fun hs =>
    hne ((hd.symm.trans hs).trans he)
  have hdet := D.planeDet_deriv_ne_zero heq hne
  rcases hm.eq_rot_or_eq_rot hde hne' with h | h
  · have h1 := hm.out_eq_rot_iff d
    rw [← h, D.deriv_eq_of_sameParam hd, D.deriv_eq_of_sameParam he] at h1
    exact Or.inl ⟨h, h1⟩
  · have h1 := hm.out_eq_rot_iff e
    rw [← h, D.deriv_eq_of_sameParam hd, D.deriv_eq_of_sameParam he,
      planeDet_swap (deriv (D l₁) u₁)] at h1
    refine Or.inr ⟨h, ?_⟩
    constructor
    · intro h2 h3
      have := h1.1 h2.symm
      linarith
    · intro h2
      refine (h1.2 ?_).symm
      have := lt_of_le_of_ne (not_lt.1 h2) hdet
      linarith

/-- The sign of a crossing of a code, read from the plane diagram: the crossing of a dart which
sits at a crossing of the plane diagram is positive exactly when the tangent vector of the lower
branch points to the left of the tangent vector of the upper branch. -/
theorem IsMarking.sign_eq_one_iff (hm : P.IsMarking o D comp par) {l₁ l₂ : Fin n} {u₁ u₂ : ℝ}
    (heq : D l₁ u₁ = D l₂ u₂) (hne : ¬ SameParam l₁ l₂ u₁ u₂) (hov : D.IsOver l₁ u₁) {d : P.Dart}
    (hd : D (comp d) (par d) = D l₁ u₁) :
    P.sign o d.1 = 1 ↔ 0 < planeDet (deriv (D l₁) u₁) (deriv (D l₂) u₂) := by
  rw [← hm.localWrithe_eq d.1, ← hm.apply_dart_eq d, hd, D.localWrithe_of_over heq hne hov]
  by_cases h : 0 < planeDet (deriv (D l₁) u₁) (deriv (D l₂) u₂)
  · simp [h]
  · simp [h]

end Tools

section Slide

variable {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j k : Fin n} {a b a' b' a'' b'' : ℝ}
  {x y z x' y' z' : ℝ × ℝ}

/-- **The darts of a code follow the crossings of a third move.**  Let a code be placed on the
first diagram of a third move.  Then its darts can be given new parameters, on the same curves:
a dart at one of the three crossings of the triangle receives the parameter at which its strand
passes through the same crossing in the second diagram, the two darts of a strand receive the
same parameter, and the darts outside the disc of the move keep their parameters. -/
theorem IsMarking.exists_slid_par (hm : P.IsMarking o D comp par)
    (hk : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    ∃ par'' : P.Dart → ℝ, (∀ d, par'' (P.opp d) = par'' d) ∧
      (∀ d, SameParam (comp d) i (par d) x.1 → par'' d = par d + (x'.1 - x.1)) ∧
      (∀ d, SameParam (comp d) j (par d) x.2 → par'' d = par d + (x'.2 - x.2)) ∧
      (∀ d, SameParam (comp d) i (par d) y.1 → par'' d = par d + (y'.1 - y.1)) ∧
      (∀ d, SameParam (comp d) k (par d) y.2 → par'' d = par d + (y'.2 - y.2)) ∧
      (∀ d, SameParam (comp d) j (par d) z.1 → par'' d = par d + (z'.1 - z.1)) ∧
      (∀ d, SameParam (comp d) k (par d) z.2 → par'' d = par d + (z'.2 - z.2)) ∧
      ∀ d, D (comp d) (par d) ∉ Metric.closedBall c r → par'' d = par d := by
  have hx := hk.2.1.mem_top_middle
  have hy := hk.2.1.mem_top_bottom
  have hz := hk.2.1.mem_middle_bottom
  have hnx := hk.not_sameParam_top_middle
  have hny := hk.not_sameParam_top_bottom
  have hnz := hk.not_sameParam_middle_bottom
  have hovX : D.IsOver i x.1 := hk.2.1.2.2.2.2.2.2.2.1
  have hovY : D.IsOver i y.1 := hk.2.1.2.2.2.2.2.2.2.2.1
  have hovZ : D.IsOver j z.1 := hk.2.1.2.2.2.2.2.2.2.2.2
  have hunX : ¬ D.IsOver j x.2 := (D.isOver_xor hx.2.2 hnx).1 hovX
  have hunY : ¬ D.IsOver k y.2 := (D.isOver_xor hy.2.2 hny).1 hovY
  have hunZ : ¬ D.IsOver k z.2 := (D.isOver_xor hz.2.2 hnz).1 hovZ
  have hball := hk.crossings_inter_closedBall
  have hmemX : D i x.1 ∈ D.crossings ∩ Metric.closedBall c r := by rw [hball]; simp
  have hmemY : D i y.1 ∈ D.crossings ∩ Metric.closedBall c r := by rw [hball]; simp
  have hmemZ : D j z.1 ∈ D.crossings ∩ Metric.closedBall c r := by rw [hball]; simp
  obtain ⟨cX, -, hX0⟩ := hm.bijOn.surjOn hmemX.1
  obtain ⟨cY, -, hY0⟩ := hm.bijOn.surjOn hmemY.1
  obtain ⟨cZ, -, hZ0⟩ := hm.bijOn.surjOn hmemZ.1
  have hX0' : D (comp (cX, 0)) (par (cX, 0)) = D i x.1 := hX0
  have hY0' : D (comp (cY, 0)) (par (cY, 0)) = D i y.1 := hY0
  have hZ0' : D (comp (cZ, 0)) (par (cZ, 0)) = D j z.1 := hZ0
  have hXY : cX ≠ cY := fun e => hk.apply_top_ne (by rw [← hX0', ← hY0', e])
  have hXZ : cX ≠ cZ := fun e => hk.apply_middle_ne (by rw [← hX0', ← hZ0', e])
  have hYZ : cY ≠ cZ := fun e => hk.apply_bottom_ne (by rw [← hY0', ← hZ0', e])
  have fstX : ∀ d : P.Dart, D (comp d) (par d) = D i x.1 → d.1 = cX := fun d hd =>
    hm.fst_eq_of_apply_eq (e := (cX, 0)) (hd.trans hX0'.symm)
  have fstY : ∀ d : P.Dart, D (comp d) (par d) = D i y.1 → d.1 = cY := fun d hd =>
    hm.fst_eq_of_apply_eq (e := (cY, 0)) (hd.trans hY0'.symm)
  have fstZ : ∀ d : P.Dart, D (comp d) (par d) = D j z.1 → d.1 = cZ := fun d hd =>
    hm.fst_eq_of_apply_eq (e := (cZ, 0)) (hd.trans hZ0'.symm)
  have ovT : ∀ (d : P.Dart) {l : Fin n} {u : ℝ}, SameParam (comp d) l (par d) u → D.IsOver l u →
      P.isOver d = true := fun d l u hs ho =>
    (hm.isOver_iff d).2 ((D.over_iff_of_sameParam hs).2 ho)
  have ovF : ∀ (d : P.Dart) {l : Fin n} {u : ℝ}, SameParam (comp d) l (par d) u → ¬ D.IsOver l u →
      ¬ P.isOver d = true := fun d l u hs ho h =>
    ho ((D.over_iff_of_sameParam hs).1 ((hm.isOver_iff d).1 h))
  refine ⟨fun d => par d + (if d.1 = cX then (if P.isOver d = true then x'.1 - x.1
      else x'.2 - x.2)
    else if d.1 = cY then (if P.isOver d = true then y'.1 - y.1 else y'.2 - y.2)
    else if d.1 = cZ then (if P.isOver d = true then z'.1 - z.1 else z'.2 - z.2) else 0),
    fun d => ?_, fun d hs => ?_, fun d hs => ?_, fun d hs => ?_, fun d hs => ?_, fun d hs => ?_,
    fun d hs => ?_, fun d hd => ?_⟩
  · have e1 : (P.opp d).1 = d.1 := rfl
    simp only [e1, hm.par_opp, P.isOver_opp']
  · have h1 := fstX d (D.apply_eq_of_sameParam hs)
    simp only [if_pos h1, if_pos (ovT d hs hovX)]
  · have h1 := fstX d ((D.apply_eq_of_sameParam hs).trans hx.2.2.symm)
    simp only [if_pos h1, if_neg (ovF d hs hunX)]
  · have h1 := fstY d (D.apply_eq_of_sameParam hs)
    have h2 : ¬ d.1 = cX := fun e => hXY (e.symm.trans h1)
    simp only [if_neg h2, if_pos h1, if_pos (ovT d hs hovY)]
  · have h1 := fstY d ((D.apply_eq_of_sameParam hs).trans hy.2.2.symm)
    have h2 : ¬ d.1 = cX := fun e => hXY (e.symm.trans h1)
    simp only [if_neg h2, if_pos h1, if_neg (ovF d hs hunY)]
  · have h1 := fstZ d (D.apply_eq_of_sameParam hs)
    have h2 : ¬ d.1 = cX := fun e => hXZ (e.symm.trans h1)
    have h3 : ¬ d.1 = cY := fun e => hYZ (e.symm.trans h1)
    simp only [if_neg h2, if_neg h3, if_pos h1, if_pos (ovT d hs hovZ)]
  · have h1 := fstZ d ((D.apply_eq_of_sameParam hs).trans hz.2.2.symm)
    have h2 : ¬ d.1 = cX := fun e => hXZ (e.symm.trans h1)
    have h3 : ¬ d.1 = cY := fun e => hYZ (e.symm.trans h1)
    simp only [if_neg h2, if_neg h3, if_pos h1, if_neg (ovF d hs hunZ)]
  · have key : ∀ {cQ : P.Crossing} {q : EuclideanSpace ℝ (Fin 2)},
        D (comp (cQ, 0)) (par (cQ, 0)) = q → q ∈ D.crossings ∩ Metric.closedBall c r →
        ¬ d.1 = cQ := by
      intro cQ q hq hmem e
      refine hd ?_
      rw [hm.apply_eq_of_fst_eq (d := d) (e := (cQ, 0)) e, hq]
      exact hmem.2
    simp only [if_neg (key hX0' hmemX), if_neg (key hY0' hmemY), if_neg (key hZ0' hmemZ),
      add_zero]

/-- Two nonzero real numbers of the same sign have opposites of the same sign. -/
theorem neg_pos_iff_of_pos_iff {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (h : 0 < p ↔ 0 < q) :
    0 < -p ↔ 0 < -q := by
  constructor
  · intro h1
    have h2 : ¬ 0 < q := fun h3 => by linarith [h.2 h3]
    have := lt_of_le_of_ne (not_lt.1 h2) hq
    linarith
  · intro h1
    have h2 : ¬ 0 < p := fun h3 => by linarith [h.1 h3]
    have := lt_of_le_of_ne (not_lt.1 h2) hp
    linarith

/-- **A crossing of a code that follows a crossing of the plane diagram.**  Let a code be placed
on a plane diagram `D`, and let a crossing of `D`, through the parameter points `(l₁, u₁)` and
`(l₂, u₂)`, correspond to a crossing of a second diagram `D'`, through `(l₁, u₁')` and
`(l₂, u₂')`, with the same branch passing over and the two branches crossing in the same sense.
If the darts of the code at the two parameter points are moved to the new parameters, then the
crossing of the code at this point satisfies the conditions of a marking on `D'`: its two strands
sit at the two different parameter points of one crossing of `D'`, its over strand is the
overcrossing of `D'`, and its darts leave the crossing counterclockwise. -/
theorem IsMarking.crossing_of_slid (hm : P.IsMarking o D comp par) {par'' : P.Dart → ℝ}
    {l₁ l₂ : Fin n} {u₁ u₂ u₁' u₂' : ℝ} (heq : D l₁ u₁ = D l₂ u₂)
    (hne : ¬ SameParam l₁ l₂ u₁ u₂) (heq' : D' l₁ u₁' = D' l₂ u₂')
    (hne' : ¬ SameParam l₁ l₂ u₁' u₂') (hov : D.IsOver l₁ u₁ ↔ D'.IsOver l₁ u₁')
    (hsense : 0 < planeDet (deriv (D l₁) u₁) (deriv (D l₂) u₂) ↔
      0 < planeDet (deriv (D' l₁) u₁') (deriv (D' l₂) u₂'))
    (h₁ : ∀ d, SameParam (comp d) l₁ (par d) u₁ → par'' d = par d + (u₁' - u₁))
    (h₂ : ∀ d, SameParam (comp d) l₂ (par d) u₂ → par'' d = par d + (u₂' - u₂))
    {q : P.Crossing} (hq : D (comp (q, 0)) (par (q, 0)) = D l₁ u₁) :
    (D' (comp (q, 0)) (par'' (q, 0)) = D' (comp (q, 1)) (par'' (q, 1)) ∧
      ¬ SameParam (comp (q, 0)) (comp (q, 1)) (par'' (q, 0)) (par'' (q, 1))) ∧
    (P.oddOver q = true ↔ D'.IsOver (comp (q, 1)) (par'' (q, 1))) ∧
    (o.out (q, 0) = o.out (q, 1) ↔
      0 < planeDet (deriv (D' (comp (q, 0))) (par'' (q, 0)))
        (deriv (D' (comp (q, 1))) (par'' (q, 1)))) := by
  have new : ∀ (d : P.Dart) {l : Fin n} {u u' : ℝ}, SameParam (comp d) l (par d) u →
      par'' d = par d + (u' - u) → SameParam (comp d) l (par'' d) u' := by
    rintro d l u u' ⟨hl, m, hm'⟩ h
    exact ⟨hl, m, by rw [h]; linarith⟩
  have hx1 := D.isOver_xor heq hne
  have hx2 := D'.isOver_xor heq' hne'
  have hov₂ : D.IsOver l₂ u₂ ↔ D'.IsOver l₂ u₂' := by
    constructor
    · intro h
      by_contra hcon
      exact hx1.1 (hov.2 (hx2.2 hcon)) h
    · intro h
      by_contra hcon
      exact hx2.1 (hov.1 (hx1.2 hcon)) h
  have h0 := hm.apply_eq q
  have hn0 := hm.not_sameParam q
  have hodd := hm.oddOver_iff q
  have hout := hm.out_eq_iff q
  have hd := D.planeDet_deriv_ne_zero heq hne
  have hd' := D'.planeDet_deriv_ne_zero heq' hne'
  rcases D.sameParam_or_sameParam heq hq hne with hs0 | hs0
  · have hs1 : SameParam (comp (q, 1)) l₂ (par (q, 1)) u₂ := by
      rcases D.sameParam_or_sameParam heq (h0.symm.trans hq) hne with hs | hs
      · exact absurd (hs0.trans hs.symm) hn0
      · exact hs
    have n0 := new (q, 0) hs0 (h₁ _ hs0)
    have n1 := new (q, 1) hs1 (h₂ _ hs1)
    refine ⟨⟨?_, fun hs => hne' ((n0.symm.trans hs).trans n1)⟩, ?_, ?_⟩
    · rw [D'.apply_eq_of_sameParam n0, D'.apply_eq_of_sameParam n1]
      exact heq'
    · rw [hodd, D.over_iff_of_sameParam hs1, D'.over_iff_of_sameParam n1]
      exact hov₂
    · rw [hout, D.deriv_eq_of_sameParam hs0, D.deriv_eq_of_sameParam hs1,
        D'.deriv_eq_of_sameParam n0, D'.deriv_eq_of_sameParam n1]
      exact hsense
  · have hs1 : SameParam (comp (q, 1)) l₁ (par (q, 1)) u₁ := by
      rcases D.sameParam_or_sameParam heq (h0.symm.trans hq) hne with hs | hs
      · exact hs
      · exact absurd (hs0.trans hs.symm) hn0
    have n0 := new (q, 0) hs0 (h₂ _ hs0)
    have n1 := new (q, 1) hs1 (h₁ _ hs1)
    refine ⟨⟨?_, fun hs => hne' ((n1.symm.trans hs.symm).trans n0)⟩, ?_, ?_⟩
    · rw [D'.apply_eq_of_sameParam n0, D'.apply_eq_of_sameParam n1]
      exact heq'.symm
    · rw [hodd, D.over_iff_of_sameParam hs1, D'.over_iff_of_sameParam n1]
      exact hov
    · rw [hout, D.deriv_eq_of_sameParam hs0, D.deriv_eq_of_sameParam hs1,
        D'.deriv_eq_of_sameParam n0, D'.deriv_eq_of_sameParam n1,
        planeDet_swap (deriv (D l₁) u₁), planeDet_swap (deriv (D' l₁) u₁')]
      exact neg_pos_iff_of_pos_iff hd hd' hsense

/-- The darts `d` and `e` of a code placed on the first diagram of a third move sit at the two
crossings of one of the three arcs of the move. -/
def SameArc (comp : P.Dart → Fin n) (par : P.Dart → ℝ) (i j k : Fin n) (x y z : ℝ × ℝ)
    (d e : P.Dart) : Prop :=
  (SameParam (comp d) i (par d) x.1 ∧ SameParam (comp e) i (par e) y.1) ∨
    (SameParam (comp d) i (par d) y.1 ∧ SameParam (comp e) i (par e) x.1) ∨
    (SameParam (comp d) j (par d) x.2 ∧ SameParam (comp e) j (par e) z.1) ∨
    (SameParam (comp d) j (par d) z.1 ∧ SameParam (comp e) j (par e) x.2) ∨
    (SameParam (comp d) k (par d) y.2 ∧ SameParam (comp e) k (par e) z.2) ∨
    (SameParam (comp d) k (par d) z.2 ∧ SameParam (comp e) k (par e) y.2)

/-- **A third move on plane diagrams flips a triangle of the code, dart by dart.**  Let the code
`P` be placed on the first diagram `D` of a third move and the code `P'` on the second diagram
`D'`.  Let `A`, `B`, `C` be the corners of a face of `P` with three sides, at three different
crossings, such that the crossings of all other darts lie outside the disc of the move and each
side of the face runs along one of the three arcs of the move.  Then `P'` is the code `P` with
the triangle flipped, up to a relabelling which carries directions to directions and every dart
to a dart on the same curve. -/
theorem IsMarking.exists_relabelling_flipTriangle (hm : P.IsMarking o D comp par)
    (hk : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    {comp' : P'.Dart → Fin n} {par' : P'.Dart → ℝ} (hm' : P'.IsMarking o' D' comp' par')
    {A B C : P.Dart} (hAB : A.1 ≠ B.1) (hBC : B.1 ≠ C.1)
    (hAC : A.1 ≠ C.1) (e₁ : P.edge (P.rot A) = B) (e₂ : P.edge (P.rot B) = C)
    (e₃ : P.edge (P.rot C) = A)
    (hcov : ∀ e : P.Dart, e.1 ≠ A.1 → e.1 ≠ B.1 → e.1 ≠ C.1 →
      D (comp e) (par e) ∉ Metric.closedBall c r)
    (hS₁ : SameArc comp par i j k x y z (P.rot A) B)
    (hS₂ : SameArc comp par i j k x y z (P.rot B) C)
    (hS₃ : SameArc comp par i j k x y z (P.rot C) A) :
    (P.flipTriangle A B C).loops = P'.loops ∧
      ∃ (e : (P.flipTriangle A B C).Crossing ≃ P'.Crossing)
        (ρ : (P.flipTriangle A B C).Crossing → ZMod 4),
        (∀ q l, P'.edge (e q, l + ρ q) =
          (e ((P.flipTriangle A B C).edge (q, l)).1,
            ((P.flipTriangle A B C).edge (q, l)).2 + ρ ((P.flipTriangle A B C).edge (q, l)).1)) ∧
        (∀ q l, P'.isOver (e q, l + ρ q) = (P.flipTriangle A B C).isOver (q, l)) ∧
        (∀ q l, o'.out (e q, l + ρ q) = o.out (q, l)) ∧
        ∀ q l, comp' (e q, l + ρ q) = comp (q, l) := by
  have hT2 := hk.planeDet_pos_iff
  have hx := hk.2.1.mem_top_middle
  have hy := hk.2.1.mem_top_bottom
  have hz := hk.2.1.mem_middle_bottom
  have hx' := hk.2.2.1.mem_top_middle
  have hy' := hk.2.2.1.mem_top_bottom
  have hz' := hk.2.2.1.mem_middle_bottom
  have hnx := hk.not_sameParam_top_middle
  have hny := hk.not_sameParam_top_bottom
  have hnz := hk.not_sameParam_middle_bottom
  have hnx' := hk.reverse.not_sameParam_top_middle
  have hny' := hk.reverse.not_sameParam_top_bottom
  have hnz' := hk.reverse.not_sameParam_middle_bottom
  have hovX : D.IsOver i x.1 := hk.2.1.2.2.2.2.2.2.2.1
  have hovY : D.IsOver i y.1 := hk.2.1.2.2.2.2.2.2.2.2.1
  have hovZ : D.IsOver j z.1 := hk.2.1.2.2.2.2.2.2.2.2.2
  have hovX' : D'.IsOver i x'.1 := hk.2.2.1.2.2.2.2.2.2.2.1
  have hovY' : D'.IsOver i y'.1 := hk.2.2.1.2.2.2.2.2.2.2.2.1
  have hovZ' : D'.IsOver j z'.1 := hk.2.2.1.2.2.2.2.2.2.2.2.2
  have hcX : D i x.1 ∈ D.crossings := D.mem_crossings hx.2.2 hnx
  have hcY : D i y.1 ∈ D.crossings := D.mem_crossings hy.2.2 hny
  have hcZ : D j z.1 ∈ D.crossings := D.mem_crossings hz.2.2 hnz
  obtain ⟨par'', hopp, eX1, eX2, eY1, eY2, eZ1, eZ2, eO⟩ := hm.exists_slid_par hk
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm P.Dart, σ = P.trianglePerm A B C := ⟨_, rfl⟩
  have hout : ∀ d, o.out (σ d) = o.out d := by
    rw [hσ]
    exact o.out_trianglePerm e₁ e₂ e₃
  have new : ∀ (d : P.Dart) {l : Fin n} {u u' : ℝ}, SameParam (comp d) l (par d) u →
      par'' d = par d + (u' - u) → SameParam (comp d) l (par'' d) u' := by
    rintro d l u u' ⟨hl, m, hm'⟩ h
    exact ⟨hl, m, by rw [h]; linarith⟩
  -- the crossings of the code on the second diagram
  have hcases : ∀ q : P.Crossing, D (comp (q, 0)) (par (q, 0)) ∉ Metric.closedBall c r ∨
      D (comp (q, 0)) (par (q, 0)) = D i x.1 ∨ D (comp (q, 0)) (par (q, 0)) = D i y.1 ∨
      D (comp (q, 0)) (par (q, 0)) = D j z.1 := by
    intro q
    by_cases hb : D (comp (q, 0)) (par (q, 0)) ∈ Metric.closedBall c r
    · exact Or.inr (hk.2.1.eq_of_mem_crossings (hm.mem_crossings (q, 0)) hb)
    · exact Or.inl hb
  have hagree : ∀ d : P.Dart, D (comp d) (par d) ∉ Metric.closedBall c r →
      D' (comp d) (par d) = D (comp d) (par d) ∧
        (D'.IsOver (comp d) (par d) ↔ D.IsOver (comp d) (par d)) ∧
        deriv (D' (comp d)) (par d) = deriv (D (comp d)) (par d) := by
    intro d hd
    have h1 := hk.changedInDisc.1 (comp d) (par d)
      (fun hO => hd (Metric.ball_subset_closedBall ((hk.2.1.1.2 _ _).2 hO)))
    exact ⟨h1.1, h1.2, hk.changedInDisc.deriv_eq fun hC => hd ((hk.2.1.1.1 _ _).2 hC)⟩
  have hcross : ∀ q : P.Crossing,
      (D' (comp (q, 0)) (par'' (q, 0)) = D' (comp (q, 1)) (par'' (q, 1)) ∧
        ¬ SameParam (comp (q, 0)) (comp (q, 1)) (par'' (q, 0)) (par'' (q, 1))) ∧
      (P.oddOver q = true ↔ D'.IsOver (comp (q, 1)) (par'' (q, 1))) ∧
      (o.out (q, 0) = o.out (q, 1) ↔
        0 < planeDet (deriv (D' (comp (q, 0))) (par'' (q, 0)))
          (deriv (D' (comp (q, 1))) (par'' (q, 1)))) := by
    intro q
    rcases hcases q with hq | hq | hq | hq
    · have hq1 : D (comp (q, 1)) (par (q, 1)) ∉ Metric.closedBall c r := by
        rw [← hm.apply_eq q]
        exact hq
      obtain ⟨a0, o0, d0⟩ := hagree (q, 0) hq
      obtain ⟨a1, o1, d1⟩ := hagree (q, 1) hq1
      rw [eO (q, 0) hq, eO (q, 1) hq1]
      refine ⟨⟨by rw [a0, a1]; exact hm.apply_eq q, hm.not_sameParam q⟩, ?_, ?_⟩
      · rw [o1]
        exact hm.oddOver_iff q
      · rw [d0, d1]
        exact hm.out_eq_iff q
    · exact hm.crossing_of_slid hx.2.2 hnx hx'.2.2 hnx' ⟨fun _ => hovX', fun _ => hovX⟩ hT2.1
        eX1 eX2 hq
    · exact hm.crossing_of_slid hy.2.2 hny hy'.2.2 hny' ⟨fun _ => hovY', fun _ => hovY⟩ hT2.2.1
        eY1 eY2 hq
    · exact hm.crossing_of_slid hz.2.2 hnz hz'.2.2 hnz' ⟨fun _ => hovZ', fun _ => hovZ⟩ hT2.2.2
        eZ1 eZ2 hq
  have hmaps : ∀ q : P.Crossing, D' (comp (q, 0)) (par'' (q, 0)) ∈ D'.crossings := fun q =>
    D'.mem_crossings (hcross q).1.1 (hcross q).1.2
  have val : ∀ (d : P.Dart) {l : Fin n} {u u' : ℝ}, SameParam (comp d) l (par d) u →
      (∀ e, SameParam (comp e) l (par e) u → par'' e = par e + (u' - u)) →
      D' (comp (d.1, 0)) (par'' (d.1, 0)) = D' l u' := by
    rintro ⟨q, t⟩ l u u' hs he
    rcases hm.dart_cases q t with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · have hs0 : SameParam (comp (q, 0)) l (par (q, 0)) u := by
        rw [← h1, ← h2]
        exact hs
      exact D'.apply_eq_of_sameParam (new (q, 0) hs0 (he _ hs0))
    · have hs1 : SameParam (comp (q, 1)) l (par (q, 1)) u := by
        rw [← h1, ← h2]
        exact hs
      rw [(hcross q).1.1]
      exact D'.apply_eq_of_sameParam (new (q, 1) hs1 (he _ hs1))
  have hsurj : SurjOn (fun q : P.Crossing => D' (comp (q, 0)) (par'' (q, 0))) univ
      D'.crossings := by
    intro p hp
    by_cases hb : p ∈ Metric.closedBall c r
    · have hmem : p ∈ D'.crossings ∩ Metric.closedBall c r := ⟨hp, hb⟩
      rw [hk.reverse.crossings_inter_closedBall] at hmem
      rcases hmem with rfl | rfl | rfl
      · obtain ⟨d, hd, -⟩ := hm.exists_dart hcX true
        exact ⟨d.1, mem_univ _, val d hd eX1⟩
      · obtain ⟨d, hd, -⟩ := hm.exists_dart hcY true
        exact ⟨d.1, mem_univ _, val d hd eY1⟩
      · obtain ⟨d, hd, -⟩ := hm.exists_dart hcZ true
        exact ⟨d.1, mem_univ _, val d hd eZ1⟩
    · have hmem : p ∈ D.crossings \ Metric.closedBall c r := by
        rw [← hk.crossings_diff_closedBall]
        exact ⟨hp, hb⟩
      obtain ⟨q, -, hq⟩ := hm.bijOn.surjOn hmem.1
      have hq' : D (comp (q, 0)) (par (q, 0)) = p := hq
      have hq0 : D (comp (q, 0)) (par (q, 0)) ∉ Metric.closedBall c r := by
        rw [hq']
        exact hb
      refine ⟨q, mem_univ _, ?_⟩
      show D' (comp (q, 0)) (par'' (q, 0)) = p
      rw [eO (q, 0) hq0, (hagree (q, 0) hq0).1, hq']
  have hinj : InjOn (fun q : P.Crossing => D' (comp (q, 0)) (par'' (q, 0))) univ := by
    have himg : (fun q : P.Crossing => D' (comp (q, 0)) (par'' (q, 0))) '' univ =
        D'.crossings := by
      refine Subset.antisymm ?_ hsurj
      rintro _ ⟨q, -, rfl⟩
      exact hmaps q
    refine Set.injOn_of_ncard_image_eq ?_ (Set.toFinite _)
    rw [himg, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have h1 := hk.crossingNumber_eq
    rw [← hm.numCrossings_eq] at h1
    exact h1
  have hloops : P.loops = Nat.card {l : Fin n // ∀ t, D' l t ∉ D'.crossings} := by
    have key : ∀ l : Fin n, (∀ t, D l t ∉ D.crossings) ↔ ∀ t, D' l t ∉ D'.crossings := by
      intro l
      constructor
      · intro h t ht
        obtain ⟨s, hs, -⟩ := hk.exists_triRel_of_mem_crossings ht
        exact h s hs
      · intro h t ht
        obtain ⟨s, hs, -⟩ := hk.reverse.exists_triRel_of_mem_crossings ht
        exact h s hs
    rw [hm.loops_eq]
    simp only [key]
  -- the passage of the parameters, at the darts
  have rel : ∀ {l : Fin n} {u u' : ℝ} {d e : P.Dart}, SameParam (comp d) l (par d) u →
      SameParam (comp e) l (par'' e) u' →
      (∀ m : ℤ, triRel i j k a b a' b' a'' b'' x y z x' y' z' l (u + m * (2 * Real.pi))
        (u' + m * (2 * Real.pi))) →
      comp e = comp d ∧ ∃ m : ℤ, triRel i j k a b a' b' a'' b'' x y z x' y' z' (comp d) (par d)
        (par'' e + m * (2 * Real.pi)) := by
    rintro l u u' d e ⟨hl, m₁, h1⟩ ⟨hl', m₂, h2⟩ hmove
    refine ⟨hl'.trans hl.symm, m₁ - m₂, ?_⟩
    have e1 : par d = u + m₁ * (2 * Real.pi) := by linarith
    have e2 : par'' e + ((m₁ - m₂ : ℤ) : ℝ) * (2 * Real.pi) = u' + m₁ * (2 * Real.pi) := by
      push_cast
      linarith
    rw [hl, e1, e2]
    exact hmove m₁
  have part : ∀ d e : P.Dart, SameArc comp par i j k x y z d e →
      (comp e = comp d ∧ ∃ m : ℤ, triRel i j k a b a' b' a'' b'' x y z x' y' z' (comp d) (par d)
        (par'' e + m * (2 * Real.pi))) ∧
      (comp d = comp e ∧ ∃ m : ℤ, triRel i j k a b a' b' a'' b'' x y z x' y' z' (comp e) (par e)
        (par'' d + m * (2 * Real.pi))) := by
    rintro d e (⟨hd, he⟩ | ⟨hd, he⟩ | ⟨hd, he⟩ | ⟨hd, he⟩ | ⟨hd, he⟩ | ⟨hd, he⟩)
    · exact ⟨rel hd (new e he (eY1 e he)) hk.triRel_top_fst,
        rel he (new d hd (eX1 d hd)) hk.triRel_top_snd⟩
    · exact ⟨rel hd (new e he (eX1 e he)) hk.triRel_top_snd,
        rel he (new d hd (eY1 d hd)) hk.triRel_top_fst⟩
    · exact ⟨rel hd (new e he (eZ1 e he)) hk.triRel_middle_fst,
        rel he (new d hd (eX2 d hd)) hk.triRel_middle_snd⟩
    · exact ⟨rel hd (new e he (eX2 e he)) hk.triRel_middle_snd,
        rel he (new d hd (eZ1 d hd)) hk.triRel_middle_fst⟩
    · exact ⟨rel hd (new e he (eZ2 e he)) hk.triRel_bottom_fst,
        rel he (new d hd (eY2 d hd)) hk.triRel_bottom_snd⟩
    · exact ⟨rel hd (new e he (eY2 e he)) hk.triRel_bottom_snd,
        rel he (new d hd (eZ2 d hd)) hk.triRel_bottom_fst⟩
  have R0 : ∀ e : P.Dart, comp (σ e) = comp e ∧
      ∃ m : ℤ, triRel i j k a b a' b' a'' b'' x y z x' y' z' (comp e) (par e)
        (par'' (σ e) + m * (2 * Real.pi)) := by
    have b1 := part _ _ hS₁
    have b2 := part _ _ hS₂
    have b3 := part _ _ hS₃
    have oppR : ∀ d e : P.Dart, (comp e = comp d ∧
        ∃ m : ℤ, triRel i j k a b a' b' a'' b'' x y z x' y' z' (comp d) (par d)
          (par'' e + m * (2 * Real.pi))) → σ d = P.opp e →
        comp (σ d) = comp d ∧ ∃ m : ℤ, triRel i j k a b a' b' a'' b'' x y z x' y' z' (comp d)
          (par d) (par'' (σ d) + m * (2 * Real.pi)) := by
      rintro d e ⟨h1, h2⟩ h3
      rw [h3, hm.comp_opp, hopp]
      exact ⟨h1, h2⟩
    have hopp' : ∀ d : P.Dart, (comp (σ d) = comp d ∧
        ∃ m : ℤ, triRel i j k a b a' b' a'' b'' x y z x' y' z' (comp d) (par d)
          (par'' (σ d) + m * (2 * Real.pi))) →
        comp (σ (P.opp d)) = comp (P.opp d) ∧
          ∃ m : ℤ, triRel i j k a b a' b' a'' b'' x y z x' y' z' (comp (P.opp d)) (par (P.opp d))
            (par'' (σ (P.opp d)) + m * (2 * Real.pi)) := by
      rintro d ⟨h1, h2⟩
      have h3 : σ (P.opp d) = P.opp (σ d) := by
        rw [hσ]
        exact trianglePerm_opp hAB hBC hAC d
      rw [h3, hm.comp_opp, hm.comp_opp, hm.par_opp, hopp]
      exact ⟨h1, h2⟩
    have key4 : ∀ p q : ZMod 4, p = q ∨ p = q + 1 ∨ p = q + 2 ∨ p = q + 1 + 2 := by decide
    have split : ∀ e F : P.Dart, e.1 = F.1 →
        e = F ∨ e = P.rot F ∨ e = P.opp F ∨ e = P.opp (P.rot F) := by
      intro e F h
      rcases key4 e.2 F.2 with h2 | h2 | h2 | h2
      · exact Or.inl (Prod.ext h h2)
      · exact Or.inr (Or.inl (Prod.ext h h2))
      · exact Or.inr (Or.inr (Or.inl (Prod.ext h h2)))
      · exact Or.inr (Or.inr (Or.inr (Prod.ext h h2)))
    have rA := oppR _ _ b3.2 (by rw [hσ]; exact trianglePerm_fst hAB hBC hAC)
    have rA' := oppR _ _ b1.1 (by rw [hσ]; exact trianglePerm_rot_fst hAB hBC hAC)
    have rB := oppR _ _ b1.2 (by rw [hσ]; exact trianglePerm_snd hAB hBC hAC)
    have rB' := oppR _ _ b2.1 (by rw [hσ]; exact trianglePerm_rot_snd hAB hBC hAC)
    have rC := oppR _ _ b2.2 (by rw [hσ]; exact trianglePerm_trd hAB hBC hAC)
    have rC' := oppR _ _ b3.1 (by rw [hσ]; exact trianglePerm_rot_trd hAB hBC hAC)
    intro e
    by_cases hA : e.1 = A.1
    · rcases split e A hA with h | h | h | h <;> rw [h]
      · exact rA
      · exact rA'
      · exact hopp' _ rA
      · exact hopp' _ rA'
    by_cases hB : e.1 = B.1
    · rcases split e B hB with h | h | h | h <;> rw [h]
      · exact rB
      · exact rB'
      · exact hopp' _ rB
      · exact hopp' _ rB'
    by_cases hC : e.1 = C.1
    · rcases split e C hC with h | h | h | h <;> rw [h]
      · exact rC
      · exact rC'
      · exact hopp' _ rC
      · exact hopp' _ rC'
    have hσe : σ e = e := by
      rw [hσ]
      exact trianglePerm_of_fst_ne hA hB hC
    have hb := hcov e hA hB hC
    rw [hσe]
    refine ⟨rfl, 0, ?_⟩
    rw [eO e hb]
    simp only [Int.cast_zero, zero_mul, add_zero]
    exact hk.triRel_of_notMem_ball fun h => hb (Metric.ball_subset_closedBall h)
  -- the arcs of the flipped code on the second diagram
  have h6 : ∀ d : P.Dart, o.out d = true → ∃ δ > 0,
      SameParam (comp (σ (P.edge (σ.symm d)))) (comp d) (par'' (σ (P.edge (σ.symm d))))
        (par'' d + δ) ∧ ∀ θ ∈ Ioo 0 δ, D' (comp d) (par'' d + θ) ∉ D'.crossings := by
    intro d hd
    obtain ⟨d₀, rfl⟩ := σ.surjective d
    rw [Equiv.symm_apply_apply]
    have hd₀ : o.out d₀ = true := by
      rw [← hout d₀]
      exact hd
    obtain ⟨δ, hδ, ⟨hce, m₃, hm₃⟩, hfree⟩ := hm.2.2.2.2.2.1 d₀ hd₀
    obtain ⟨hc1, m₁, hr1⟩ := R0 d₀
    obtain ⟨hc2, m₂, hr2⟩ := R0 (P.edge d₀)
    have hr2' : triRel i j k a b a' b' a'' b'' x y z x' y' z' (comp d₀) (par d₀ + δ)
        (par'' (σ (P.edge d₀)) + m₂ * (2 * Real.pi) - m₃ * (2 * Real.pi)) := by
      have h := hr2.add (-m₃)
      rw [hce] at h
      have e1 : par (P.edge d₀) + ((-m₃ : ℤ) : ℝ) * (2 * Real.pi) = par d₀ + δ := by
        push_cast
        linarith
      have e2 : par'' (σ (P.edge d₀)) + m₂ * (2 * Real.pi) + ((-m₃ : ℤ) : ℝ) * (2 * Real.pi) =
          par'' (σ (P.edge d₀)) + m₂ * (2 * Real.pi) - m₃ * (2 * Real.pi) := by
        push_cast
        ring
      rw [e1, e2] at h
      exact h
    have hlt := hk.triRel_lt hr1 hr2' (by linarith)
    refine ⟨par'' (σ (P.edge d₀)) + m₂ * (2 * Real.pi) - m₃ * (2 * Real.pi) -
      (par'' (σ d₀) + m₁ * (2 * Real.pi)), by linarith, ⟨by rw [hc2, hce, hc1], m₁ - m₂ + m₃, ?_⟩,
      fun θ hθ hcr => ?_⟩
    · push_cast
      ring
    · rw [hc1] at hcr
      have hcr' : D' (comp d₀) (par'' (σ d₀) + m₁ * (2 * Real.pi) + θ) ∈ D'.crossings := by
        have e : par'' (σ d₀) + m₁ * (2 * Real.pi) + θ = par'' (σ d₀) + θ + m₁ * (2 * Real.pi) := by
          ring
        rw [e, (D'.periodic _).int_mul m₁]
        exact hcr
      obtain ⟨s, hs1, hs2⟩ := hk.exists_triRel_of_mem_crossings hcr'
      have h1 := hk.lt_of_triRel hr1 hs2 (by linarith [hθ.1])
      have h2 := hk.lt_of_triRel hs2 hr2' (by linarith [hθ.2])
      refine hfree (s - par d₀) ⟨by linarith, by linarith⟩ ?_
      have e : par d₀ + (s - par d₀) = s := by ring
      rw [e]
      exact hs1
  have hp : P.ConjPlanar σ := by
    rw [hσ]
    exact conjPlanar_trianglePerm hAB hBC hAC e₁ e₂ e₃
  have hm'' : (P.conjEdge σ).IsMarking (o.conjEdge σ hout) D' comp par'' :=
    ⟨fun d => ⟨hm.comp_opp d, hopp d⟩, fun q => (hcross q).1, fun q => (hcross q).2.1,
      fun q => (hcross q).2.2, ⟨fun q _ => hmaps q, hinj, hsurj⟩,
      fun d hd => by
        rw [P.conjEdge_edge hp]
        exact h6 d hd, hloops⟩
  have key : (P.conjEdge σ).loops = P'.loops ∧
      ∃ (e : (P.conjEdge σ).Crossing ≃ P'.Crossing) (ρ : (P.conjEdge σ).Crossing → ZMod 4),
        (∀ q l, P'.edge (e q, l + ρ q) =
          (e ((P.conjEdge σ).edge (q, l)).1,
            ((P.conjEdge σ).edge (q, l)).2 + ρ ((P.conjEdge σ).edge (q, l)).1)) ∧
        (∀ q l, P'.isOver (e q, l + ρ q) = (P.conjEdge σ).isOver (q, l)) ∧
        (∀ q l, o'.out (e q, l + ρ q) = o.out (q, l)) ∧
        ∀ q l, comp' (e q, l + ρ q) = comp (q, l) := by
    obtain ⟨hl, e, ρ, h1, h2, h3, h4⟩ := hm''.exists_relabelling_sameParam hm'
    exact ⟨hl, e, ρ, h1, h2, h3, fun q l => (h4 q l).1.symm⟩
  subst hσ
  exact key

end Slide

end PD

/-! ### The third move of the plane diagrams is the third move of the codes -/

namespace PlaneDiagram

open Set

variable {n : ℕ} {D D' : PlaneDiagram n} {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
  {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j k : Fin n} {a b a' b' a'' b'' : ℝ}
  {x y z x' y' z' : ℝ × ℝ}

/-- **A strand moved across a crossing of a plane diagram flips a triangle of its code, dart by
dart.**  Let the code `P` be placed on the plane diagram `D` and the code `P'` on the plane
diagram `D'`, which is `D` with a strand moved across a crossing.  Then `P` has a face with three
sides, of the oriented form read from `D`, and `P'` is `P` with this triangle flipped, up to a
relabelling which carries directions to directions and every dart to a dart on the same curve. -/
theorem SlidesTriangle.exists_triangle_of_isMarking
    (hk : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    {comp : P.Dart → Fin n} {par : P.Dart → ℝ} {comp' : P'.Dart → Fin n} {par' : P'.Dart → ℝ}
    (hm : P.IsMarking o D comp par) (hm' : P'.IsMarking o' D' comp' par') {tm tb mb : Bool}
    (htm : tm = true ↔ 0 < planeDet (deriv (D i) x.1) (deriv (D j) x.2))
    (htb : tb = true ↔ 0 < planeDet (deriv (D i) y.1) (deriv (D k) y.2))
    (hmb : mb = true ↔ 0 < planeDet (deriv (D j) z.1) (deriv (D k) z.2)) :
    ∃ A B C : P.Dart, A.1 ≠ B.1 ∧ B.1 ≠ C.1 ∧ A.1 ≠ C.1 ∧
      P.edge (P.rot A) = B ∧ P.edge (P.rot B) = C ∧ P.edge (P.rot C) = A ∧
      P.isOver A = true ∧ P.isOver C = false ∧
      (tm = true ↔ P.sign o (if P.isOver B then A.1 else C.1) = 1) ∧
      (tb = true ↔ P.sign o (if P.isOver B then C.1 else A.1) = 1) ∧
      (mb = true ↔ P.sign o B.1 = 1) ∧
      (P.flipTriangle A B C).loops = P'.loops ∧
      ∃ (e : (P.flipTriangle A B C).Crossing ≃ P'.Crossing)
        (ρ : (P.flipTriangle A B C).Crossing → ZMod 4),
        (∀ q l, P'.edge (e q, l + ρ q) =
          (e ((P.flipTriangle A B C).edge (q, l)).1,
            ((P.flipTriangle A B C).edge (q, l)).2 + ρ ((P.flipTriangle A B C).edge (q, l)).1)) ∧
        (∀ q l, P'.isOver (e q, l + ρ q) = (P.flipTriangle A B C).isOver (q, l)) ∧
        (∀ q l, o'.out (e q, l + ρ q) = o.out (q, l)) ∧
        ∀ q l, comp' (e q, l + ρ q) = comp (q, l) := by
  have hx := hk.2.1.mem_top_middle
  have hy := hk.2.1.mem_top_bottom
  have hz := hk.2.1.mem_middle_bottom
  have hnx := hk.not_sameParam_top_middle
  have hny := hk.not_sameParam_top_bottom
  have hnz := hk.not_sameParam_middle_bottom
  have hovX : D.IsOver i x.1 := hk.2.1.2.2.2.2.2.2.2.1
  have hovY : D.IsOver i y.1 := hk.2.1.2.2.2.2.2.2.2.2.1
  have hovZ : D.IsOver j z.1 := hk.2.1.2.2.2.2.2.2.2.2.2
  have hunX : ¬ D.IsOver j x.2 := (D.isOver_xor hx.2.2 hnx).1 hovX
  have hunY : ¬ D.IsOver k y.2 := (D.isOver_xor hy.2.2 hny).1 hovY
  have hunZ : ¬ D.IsOver k z.2 := (D.isOver_xor hz.2.2 hnz).1 hovZ
  have hcX : D i x.1 ∈ D.crossings := D.mem_crossings hx.2.2 hnx
  have hcY : D i y.1 ∈ D.crossings := D.mem_crossings hy.2.2 hny
  have hcZ : D j z.1 ∈ D.crossings := D.mem_crossings hz.2.2 hnz
  have hcX2 : D j x.2 ∈ D.crossings := hx.2.2 ▸ hcX
  have hcY2 : D k y.2 ∈ D.crossings := hy.2.2 ▸ hcY
  have hcZ2 : D k z.2 ∈ D.crossings := hz.2.2 ▸ hcZ
  obtain ⟨⟨hxa, hya⟩, ⟨hxa', hza'⟩, hya'', hza''⟩ := hk.mem_Ioo
  have hT := hk.top_ne
  have hM := hk.middle_ne
  have hB := hk.bottom_ne
  -- the six darts of the triangle: at each crossing, on each arc, towards the other crossing
  obtain ⟨tY, ptY, otY⟩ := hm.exists_dart hcX (decide (x.1 < y.1))
  obtain ⟨tX, ptX, otX⟩ := hm.exists_dart hcY (decide (y.1 < x.1))
  obtain ⟨mZ, pmZ, omZ⟩ := hm.exists_dart hcX2 (decide (x.2 < z.1))
  obtain ⟨mX, pmX, omX⟩ := hm.exists_dart hcZ (decide (z.1 < x.2))
  obtain ⟨bZ, pbZ, obZ⟩ := hm.exists_dart hcY2 (decide (y.2 < z.2))
  obtain ⟨bY, pbY, obY⟩ := hm.exists_dart hcZ2 (decide (z.2 < y.2))
  -- the three sides of the triangle are arcs of the code
  have side : ∀ {l : Fin n} {α β p q : ℝ} {d e : P.Dart}, p ∈ Ioo α β → q ∈ Ioo α β → p ≠ q →
      (∀ t, t ∈ Icc α β → t ≠ p → t ≠ q → D l t ∉ D.crossings) →
      SameParam (comp d) l (par d) p → SameParam (comp e) l (par e) q →
      o.out d = decide (p < q) → o.out e = decide (q < p) → P.edge d = e := by
    intro l α β p q d e hp hq hpq hall hd he hod hoe
    refine hm.edge_eq_of_between hd he hod hoe hpq fun t ht => ?_
    rcases ht with ht | ht
    · exact hall t ⟨by linarith [hp.1, ht.1], by linarith [hq.2, ht.2]⟩ ht.1.ne' ht.2.ne
    · exact hall t ⟨by linarith [hq.1, ht.1], by linarith [hp.2, ht.2]⟩ ht.2.ne ht.1.ne'
  have eT : P.edge tY = tX := side hxa hya hT
    (fun t ht h1 h2 => hk.notMem_crossings_top ht h1 h2) ptY ptX otY otX
  have eM : P.edge mZ = mX := side hxa' hza' hM
    (fun t ht h1 h2 => hk.notMem_crossings_middle ht h1 h2) pmZ pmX omZ omX
  have eB : P.edge bZ = bY := side hya'' hza'' hB
    (fun t ht h1 h2 => hk.notMem_crossings_bottom ht h1 h2) pbZ pbY obZ obY
  -- the three corners turn the same way
  have hconf : (mZ = P.rot tY ∧ tX = P.rot bZ ∧ bY = P.rot mX) ∨
      (tY = P.rot mZ ∧ bZ = P.rot tX ∧ mX = P.rot bY) := by
    have aux₁ : ∀ p q : Prop, (p ↔ ¬ q) → ¬ (p ↔ q) := fun p q h h' =>
      iff_not_self (h'.symm.trans h)
    have aux₂ : ∀ p q s : Prop, ((¬ p ↔ q) ↔ s) → ¬ ((p ↔ q) ↔ s) := by
      intro p q s
      by_cases hp : p <;> by_cases hq : q <;> by_cases hs : s <;> simp [hp, hq, hs]
    have aux₃ : ∀ p q s : Prop, ((¬ p ↔ q) ↔ ¬ s) → ((p ↔ q) ↔ s) := by
      intro p q s
      by_cases hp : p <;> by_cases hq : q <;> by_cases hs : s <;> simp [hp, hq, hs]
    have aux₄ : ∀ p q s : Prop, ((¬ p ↔ ¬ q) ↔ s) → ((p ↔ q) ↔ s) := fun p q s h =>
      not_iff_not.symm.trans h
    have aux₅ : ∀ p q s : Prop, ((¬ p ↔ ¬ q) ↔ ¬ s) → ¬ ((p ↔ q) ↔ s) := fun p q s h =>
      aux₁ _ _ (not_iff_not.symm.trans h)
    have cX := hm.corner hx.2.2 hnx ptY pmZ
    have cY := hm.corner hy.2.2 hny ptX pbZ
    have cZ := hm.corner hz.2.2 hnz pmX pbY
    have oT : y.1 < x.1 ↔ ¬ x.1 < y.1 :=
      ⟨fun h => not_lt.2 h.le, fun h => lt_of_le_of_ne (not_lt.1 h) hT.symm⟩
    have oM : z.1 < x.2 ↔ ¬ x.2 < z.1 :=
      ⟨fun h => not_lt.2 h.le, fun h => lt_of_le_of_ne (not_lt.1 h) hM.symm⟩
    have oB : z.2 < y.2 ↔ ¬ y.2 < z.2 :=
      ⟨fun h => not_lt.2 h.le, fun h => lt_of_le_of_ne (not_lt.1 h) hB.symm⟩
    rw [otY, omZ, decide_eq_decide] at cX
    rw [otX, obZ, decide_eq_decide, oT] at cY
    rw [omX, obY, decide_eq_decide, oM, oB] at cZ
    obtain ⟨t1, t2⟩ := hk.turns
    by_cases hK : ((x.1 < y.1 ↔ x.2 < z.1) ↔ 0 < planeDet (deriv (D i) x.1) (deriv (D j) x.2))
    · have hKY := t1.1 hK
      have hKZ := t2.1 hKY
      refine Or.inl ⟨?_, ?_, ?_⟩
      · rcases cX with ⟨r1, s1⟩ | ⟨r1, s1⟩
        · exact r1
        · exact absurd hK (aux₁ _ _ s1)
      · rcases cY with ⟨r2, s2⟩ | ⟨r2, s2⟩
        · exact absurd hKY (aux₂ _ _ _ s2)
        · exact r2
      · rcases cZ with ⟨r3, s3⟩ | ⟨r3, s3⟩
        · exact r3
        · exact absurd hKZ (aux₅ _ _ _ s3)
    · have hKY := fun h => hK (t1.2 h)
      have hKZ := fun h => hKY (t2.2 h)
      refine Or.inr ⟨?_, ?_, ?_⟩
      · rcases cX with ⟨r1, s1⟩ | ⟨r1, s1⟩
        · exact absurd s1 hK
        · exact r1
      · rcases cY with ⟨r2, s2⟩ | ⟨r2, s2⟩
        · exact r2
        · exact absurd (aux₃ _ _ _ s2) hKY
      · rcases cZ with ⟨r3, s3⟩ | ⟨r3, s3⟩
        · exact absurd (aux₄ _ _ _ s3) hKZ
        · exact r3
  -- the points of the six darts and their layers
  have qtY : D (comp tY) (par tY) = D i x.1 := D.apply_eq_of_sameParam ptY
  have qtX : D (comp tX) (par tX) = D i y.1 := D.apply_eq_of_sameParam ptX
  have qmZ : D (comp mZ) (par mZ) = D i x.1 := (D.apply_eq_of_sameParam pmZ).trans hx.2.2.symm
  have qmX : D (comp mX) (par mX) = D j z.1 := D.apply_eq_of_sameParam pmX
  have qbZ : D (comp bZ) (par bZ) = D i y.1 := (D.apply_eq_of_sameParam pbZ).trans hy.2.2.symm
  have qbY : D (comp bY) (par bY) = D j z.1 := (D.apply_eq_of_sameParam pbY).trans hz.2.2.symm
  have ovT : ∀ (d : P.Dart) {l : Fin n} {u : ℝ}, SameParam (comp d) l (par d) u → D.IsOver l u →
      P.isOver d = true := fun d l u hs ho =>
    (hm.isOver_iff d).2 ((D.over_iff_of_sameParam hs).2 ho)
  have ovF : ∀ (d : P.Dart) {l : Fin n} {u : ℝ}, SameParam (comp d) l (par d) u →
      ¬ D.IsOver l u → P.isOver d = false := by
    intro d l u hs ho
    cases hb : P.isOver d
    · rfl
    · exact absurd ((D.over_iff_of_sameParam hs).1 ((hm.isOver_iff d).1 hb)) ho
  -- three darts at the three crossings: different crossings, and no other crossing in the disc
  have fin : ∀ {A B C : P.Dart}, (D (comp A) (par A) = D i x.1 ∧ D (comp C) (par C) = D i y.1 ∨
      D (comp A) (par A) = D i y.1 ∧ D (comp C) (par C) = D i x.1) →
      D (comp B) (par B) = D j z.1 →
      (A.1 ≠ B.1 ∧ B.1 ≠ C.1 ∧ A.1 ≠ C.1) ∧ ∀ e : P.Dart, e.1 ≠ A.1 → e.1 ≠ B.1 → e.1 ≠ C.1 →
        D (comp e) (par e) ∉ Metric.closedBall c r := by
    intro A B C hAC hB
    have ne : ∀ {d e : P.Dart} {p q : EuclideanSpace ℝ (Fin 2)}, D (comp d) (par d) = p →
        D (comp e) (par e) = q → p ≠ q → d.1 ≠ e.1 := fun hd he hpq hfst =>
      hpq (by rw [← hd, ← he, hm.apply_eq_of_fst_eq hfst])
    rcases hAC with ⟨hA, hC⟩ | ⟨hA, hC⟩
    · refine ⟨⟨ne hA hB hk.apply_middle_ne, ne hB hC hk.apply_bottom_ne.symm,
        ne hA hC hk.apply_top_ne⟩, fun e h1 h2 h3 hb => ?_⟩
      rcases hk.2.1.eq_of_mem_crossings (hm.mem_crossings e) hb with q | q | q
      · exact h1 (hm.fst_eq_of_apply_eq (q.trans hA.symm))
      · exact h3 (hm.fst_eq_of_apply_eq (q.trans hC.symm))
      · exact h2 (hm.fst_eq_of_apply_eq (q.trans hB.symm))
    · refine ⟨⟨ne hA hB hk.apply_bottom_ne, ne hB hC hk.apply_middle_ne.symm,
        ne hA hC hk.apply_top_ne.symm⟩, fun e h1 h2 h3 hb => ?_⟩
      rcases hk.2.1.eq_of_mem_crossings (hm.mem_crossings e) hb with q | q | q
      · exact h3 (hm.fst_eq_of_apply_eq (q.trans hC.symm))
      · exact h1 (hm.fst_eq_of_apply_eq (q.trans hA.symm))
      · exact h2 (hm.fst_eq_of_apply_eq (q.trans hB.symm))
  rcases hconf with ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩
  · -- the triangle lies to the left of the top arc: the corners are on top, middle, bottom
    subst r1 r2 r3
    obtain ⟨⟨hAB, hBC, hAC⟩, hcov⟩ := fin (A := tY) (B := mX) (C := bZ) (Or.inl ⟨qtY, qbZ⟩) qmX
    have e₂ : P.edge (P.rot mX) = bZ := by rw [← eB, P.edge_edge]
    have e₃ : P.edge (P.rot bZ) = tY := by rw [← eT, P.edge_edge]
    have hBov : P.isOver mX = true := ovT mX pmX hovZ
    refine ⟨tY, mX, bZ, hAB, hBC, hAC, eM, e₂, e₃, ovT tY ptY hovX, ovF bZ pbZ hunY, ?_, ?_, ?_,
      hm.exists_relabelling_flipTriangle hk hm' hAB hBC hAC eM e₂ e₃ hcov
        (Or.inr (Or.inr (Or.inl ⟨pmZ, pmX⟩)))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pbY, pbZ⟩)))))
        (Or.inr (Or.inl ⟨ptX, ptY⟩))⟩
    · show tm = true ↔ P.sign o (if P.isOver mX = true then tY.1 else bZ.1) = 1
      rw [if_pos hBov, htm]
      exact (hm.sign_eq_one_iff hx.2.2 hnx hovX qtY).symm
    · show tb = true ↔ P.sign o (if P.isOver mX = true then bZ.1 else tY.1) = 1
      rw [if_pos hBov, htb]
      exact (hm.sign_eq_one_iff hy.2.2 hny hovY qbZ).symm
    · show mb = true ↔ P.sign o mX.1 = 1
      rw [hmb]
      exact (hm.sign_eq_one_iff hz.2.2 hnz hovZ qmX).symm
  · -- the triangle lies to the right of the top arc: the corners are on top, bottom, middle
    subst r1 r2 r3
    obtain ⟨⟨hAB, hBC, hAC⟩, hcov⟩ := fin (A := tX) (B := bY) (C := mZ) (Or.inr ⟨qtX, qmZ⟩) qbY
    have e₂ : P.edge (P.rot bY) = mZ := by rw [← eM, P.edge_edge]
    have hBun : ¬ P.isOver bY = true := by
      rw [ovF bY pbY hunZ]
      exact Bool.false_ne_true
    refine ⟨tX, bY, mZ, hAB, hBC, hAC, eB, e₂, eT, ovT tX ptX hovY, ovF mZ pmZ hunX, ?_, ?_, ?_,
      hm.exists_relabelling_flipTriangle hk hm' hAB hBC hAC eB e₂ eT hcov
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pbZ, pbY⟩)))))
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨pmX, pmZ⟩))))
        (Or.inl ⟨ptY, ptX⟩)⟩
    · show tm = true ↔ P.sign o (if P.isOver bY = true then tX.1 else mZ.1) = 1
      rw [if_neg hBun, htm]
      exact (hm.sign_eq_one_iff hx.2.2 hnx hovX qmZ).symm
    · show tb = true ↔ P.sign o (if P.isOver bY = true then mZ.1 else tX.1) = 1
      rw [if_neg hBun, htb]
      exact (hm.sign_eq_one_iff hy.2.2 hny hovY qtX).symm
    · show mb = true ↔ P.sign o bY.1 = 1
      rw [hmb]
      exact (hm.sign_eq_one_iff hz.2.2 hnz hovZ qbY).symm

/-- **A strand moved across a crossing of a plane diagram flips a triangle of its code.**  If the
plane diagram `D'` is the plane diagram `D` with a strand moved across a crossing, then the
oriented code of `D'` is the oriented code of `D` with a triangle flipped, in the oriented form
read from `D`: the three booleans say which of the three crossings of the triangle of `D` are
positive. -/
theorem SlidesTriangle.flipsOrientedTriangle
    (hk : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    (h : P.Presents o D) (h' : P'.Presents o' D') {tm tb mb : Bool}
    (htm : tm = true ↔ 0 < planeDet (deriv (D i) x.1) (deriv (D j) x.2))
    (htb : tb = true ↔ 0 < planeDet (deriv (D i) y.1) (deriv (D k) y.2))
    (hmb : mb = true ↔ 0 < planeDet (deriv (D j) z.1) (deriv (D k) z.2)) :
    PD.FlipsOrientedTriangle tm tb mb ⟨P, o⟩ ⟨P', o'⟩ := by
  obtain ⟨comp, par, hm⟩ := h
  obtain ⟨comp', par', hm'⟩ := h'
  obtain ⟨A, B, C, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hl, e, ρ, g1, g2, g3, -⟩ :=
    hk.exists_triangle_of_isMarking hm hm' htm htb hmb
  exact PD.flipsOrientedTriangle_iff.2
    ⟨A, B, C, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hl, e, ρ, g1, g2, g3⟩

/-- **The third move on plane diagrams is the third move on codes, form by form**: if `D'` is
obtained from `D` by a third move of an oriented form, then the oriented code of `D'` is obtained
from the oriented code of `D` by a third move of the same form. -/
theorem IsForwardMove.isOrientedMove_inr_inr {f : Bool × Bool × Bool}
    (hm : D.IsForwardMove (.inr (.inr f)) D') (h : P.Presents o D) (h' : P'.Presents o' D') :
    PD.IsOrientedMove (.inr (.inr f)) ⟨P, o⟩ ⟨P', o'⟩ := by
  obtain ⟨tm, tb, mb⟩ := f
  obtain ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', hk, htm, htb, hmb⟩ := hm
  exact hk.flipsOrientedTriangle h h' htm htb hmb

/-- **The oriented moves on plane diagrams are the oriented moves on codes**: if `D'` is obtained
from `D` by a Reidemeister move of one of the sixteen oriented forms, then the oriented code of
`D'` is obtained from the oriented code of `D` by a move of the same form. -/
theorem IsForwardMove.isOrientedMove_of_presents
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} (hm : D.IsForwardMove τ D')
    (h : P.Presents o D) (h' : P'.Presents o' D') : PD.IsOrientedMove τ ⟨P, o⟩ ⟨P', o'⟩ := by
  rcases τ with f | f | f
  · exact hm.isOrientedMove_inl h h'
  · exact hm.isOrientedMove_inr_inl h h'
  · exact hm.isOrientedMove_inr_inr h h'

/-- A strand moved across a crossing in a plane diagram is a strand moved across a crossing in
its code. -/
theorem SlidesTriangle.flipsTriangle_of_presents
    (hk : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    (h : P.Presents o D) (h' : P'.Presents o' D') : P.FlipsTriangle P' := by
  classical
  have hm : PD.IsOrientedMove (.inr (.inr
      (decide (0 < planeDet (deriv (D i) x.1) (deriv (D j) x.2)),
        decide (0 < planeDet (deriv (D i) y.1) (deriv (D k) y.2)),
        decide (0 < planeDet (deriv (D j) z.1) (deriv (D k) z.2))))) ⟨P, o⟩ ⟨P', o'⟩ :=
    hk.flipsOrientedTriangle h h' (by simp) (by simp) (by simp)
  exact PD.IsOrientedMove.flipsTriangle hm

/-- **The third move on plane diagrams is the third move on codes**: the codes of two plane
diagrams that differ by a third Reidemeister move differ by a third Reidemeister move. -/
theorem IsOmega3.isOmega3_of_presents (hm : D.IsOmega3 D') (h : P.Presents o D)
    (h' : P'.Presents o' D') : P.IsOmega3 P' := by
  obtain ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', hk⟩ := hm
  exact Or.inl (hk.flipsTriangle_of_presents h h')

/-- **Reidemeister moves on plane diagrams are Reidemeister moves on codes**: the codes of two
plane diagrams that differ by one Reidemeister move differ by one Reidemeister move, of the same
kind. -/
theorem IsReidemeisterMove.isReidemeisterMove_of_presents (hm : D.IsReidemeisterMove D')
    (h : P.Presents o D) (h' : P'.Presents o' D') : P.IsReidemeisterMove P' := by
  rcases hm with h1 | h2 | h3
  · exact Or.inl (h1.isOmega1_of_presents h h')
  · exact Or.inr (Or.inl (h2.isOmega2_of_presents h h'))
  · exact Or.inr (Or.inr (h3.isOmega3_of_presents h h'))

end PlaneDiagram

/-! ### The generated relations -/

namespace PD

/-- Framed Reidemeister equivalence of codes is symmetric: relabellings and the framed first, the
second and the third move can be undone. -/
theorem FramedReidemeisterEquivalent.symm {D D' : PD} (h : D.FramedReidemeisterEquivalent D') :
    D'.FramedReidemeisterEquivalent D := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    refine Relation.ReflTransGen.head ?_ ih
    rcases hstep with h | h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr h.symm))

end PD

namespace PlaneDiagram

variable {n : ℕ} {D D' : PlaneDiagram n} {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}

/-- **From chains of plane diagrams to codes.**  Let `r` be a relation between plane diagrams and
`R` a symmetric and transitive relation between oriented codes, such that the codes of two plane
diagrams which are plane isotopic or related by `r` are related by `R`.  Then the codes of two
plane diagrams that are equivalent under the relation generated by plane isotopy and `r` are
related by `R`: every diagram of the chain has a code. -/
theorem eqvGen_presents {r : PlaneDiagram n → PlaneDiagram n → Prop}
    {R : (Σ D : PD, D.Orientation) → (Σ D : PD, D.Orientation) → Prop}
    (hsymm : ∀ X Y, R X Y → R Y X) (htrans : ∀ X Y Z, R X Y → R Y Z → R X Z)
    (hstep : ∀ (E E' : PlaneDiagram n) (Q Q' : PD) (q : Q.Orientation) (q' : Q'.Orientation),
      E.PlaneIsotopic E' ∨ r E E' → Q.Presents q E → Q'.Presents q' E' → R ⟨Q, q⟩ ⟨Q', q'⟩)
    (h : Relation.EqvGen (fun E E' : PlaneDiagram n => E.PlaneIsotopic E' ∨ r E E') D D')
    (hP : P.Presents o D) (hP' : P'.Presents o' D') : R ⟨P, o⟩ ⟨P', o'⟩ := by
  have key : ∀ E E' : PlaneDiagram n,
      Relation.EqvGen (fun E E' : PlaneDiagram n => E.PlaneIsotopic E' ∨ r E E') E E' →
      ∀ (Q Q' : PD) (q : Q.Orientation) (q' : Q'.Orientation), Q.Presents q E →
        Q'.Presents q' E' → R ⟨Q, q⟩ ⟨Q', q'⟩ := by
    intro E E' hE
    induction hE with
    | rel x y hxy => exact fun Q Q' q q' hQ hQ' => hstep x y Q Q' q q' hxy hQ hQ'
    | refl x =>
      exact fun Q Q' q q' hQ hQ' => hstep x x Q Q' q q' (Or.inl (PlaneIsotopic.refl x)) hQ hQ'
    | symm x y _ ih => exact fun Q Q' q q' hQ hQ' => hsymm _ _ (ih Q' Q q' q hQ' hQ)
    | trans x y z _ _ ih₁ ih₂ =>
      intro Q Q' q q' hQ hQ'
      obtain ⟨M, m, hM⟩ := PD.exists_presents y
      exact htrans _ _ _ (ih₁ Q M q m hQ hM) (ih₂ M Q' m q' hM hQ')
  exact key D D' h P P' o o' hP hP'

/-- **Oriented Reidemeister equivalence of plane diagrams is oriented Reidemeister equivalence of
codes**, for every set of oriented forms: if two plane diagrams can be transformed into each
other by isotopies of the plane and oriented moves of the forms in `S`, then their oriented codes
can be transformed into each other by relabellings and oriented moves of the forms in `S`. -/
theorem OrientedReidemeisterEquivalentWithin.orientedReidemeisterEquivalent_of_presents
    {S : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)}
    (h : D.OrientedReidemeisterEquivalentWithin S D') (hP : P.Presents o D)
    (hP' : P'.Presents o' D') : PD.OrientedReidemeisterEquivalent S ⟨P, o⟩ ⟨P', o'⟩ := by
  refine eqvGen_presents (r := fun E E' => ∃ τ ∈ S, E.IsOrientedMove τ E')
    (fun _ _ h => h.symm) (fun _ _ _ h h' => h.trans h') ?_ h hP hP'
  rintro E E' Q Q' q q' (hi | ⟨τ, hτ, hmv | hmv⟩) hQ hQ'
  · exact PD.OrientedReidemeisterEquivalent.of_isoCarrying
      (hQ.isoCarrying_of_planeIsotopic hQ' hi)
  · exact PD.OrientedReidemeisterEquivalent.of_move hτ
      (Or.inl (hmv.isOrientedMove_of_presents hQ hQ'))
  · exact PD.OrientedReidemeisterEquivalent.of_move hτ
      (Or.inr (hmv.isOrientedMove_of_presents hQ' hQ))

/-- **Oriented Reidemeister equivalence of plane diagrams is oriented Reidemeister equivalence of
codes**, for the moves of all sixteen oriented forms. -/
theorem OrientedReidemeisterEquivalent.orientedReidemeisterEquivalent_of_presents
    (h : D.OrientedReidemeisterEquivalent D') (hP : P.Presents o D) (hP' : P'.Presents o' D') :
    PD.OrientedReidemeisterEquivalent Set.univ ⟨P, o⟩ ⟨P', o'⟩ := by
  refine eqvGen_presents (r := fun E E' => ∃ τ, E.IsOrientedMove τ E')
    (fun _ _ h => h.symm) (fun _ _ _ h h' => h.trans h') ?_ h hP hP'
  rintro E E' Q Q' q q' (hi | ⟨τ, hmv | hmv⟩) hQ hQ'
  · exact PD.OrientedReidemeisterEquivalent.of_isoCarrying
      (hQ.isoCarrying_of_planeIsotopic hQ' hi)
  · exact PD.OrientedReidemeisterEquivalent.of_move (Set.mem_univ τ)
      (Or.inl (hmv.isOrientedMove_of_presents hQ hQ'))
  · exact PD.OrientedReidemeisterEquivalent.of_move (Set.mem_univ τ)
      (Or.inr (hmv.isOrientedMove_of_presents hQ' hQ))

/-- **Reidemeister equivalence of plane diagrams is Reidemeister equivalence of codes**: if two
plane diagrams can be transformed into each other by isotopies of the plane and Reidemeister
moves, then their codes can be transformed into each other by relabellings and Reidemeister moves
of the codes. -/
theorem ReidemeisterEquivalent.reidemeisterEquivalent_of_presents
    (h : D.ReidemeisterEquivalent D') (hP : P.Presents o D) (hP' : P'.Presents o' D') :
    P.ReidemeisterEquivalent P' := by
  refine eqvGen_presents (r := fun E E' => E.IsReidemeisterMove E')
    (R := fun X Y => X.1.ReidemeisterEquivalent Y.1)
    (fun _ _ h => h.symm) (fun _ _ _ h h' => h.trans h') ?_ h hP hP'
  rintro E E' Q Q' q q' (hi | hmv) hQ hQ'
  · exact Relation.ReflTransGen.single (Or.inl (hQ.isoCarrying_of_planeIsotopic hQ' hi).iso)
  · exact Relation.ReflTransGen.single (Or.inr (hmv.isReidemeisterMove_of_presents hQ hQ'))

/-- **Framed Reidemeister equivalence of plane diagrams is framed Reidemeister equivalence of
codes**: if two plane diagrams can be transformed into each other by isotopies of the plane,
framed first moves and second and third moves, then their codes can be transformed into each
other by relabellings and the framed first, the second and the third move of the codes. -/
theorem FramedReidemeisterEquivalent.framedReidemeisterEquivalent_of_presents
    (h : D.FramedReidemeisterEquivalent D') (hP : P.Presents o D) (hP' : P'.Presents o' D') :
    P.FramedReidemeisterEquivalent P' := by
  refine eqvGen_presents (r := fun E E' => E.IsFOmega1 E' ∨ E.IsOmega2 E' ∨ E.IsOmega3 E')
    (R := fun X Y => X.1.FramedReidemeisterEquivalent Y.1)
    (fun _ _ h => h.symm) (fun _ _ _ h h' => Relation.ReflTransGen.trans h h') ?_ h hP hP'
  rintro E E' Q Q' q q' (hi | h1 | h2 | h3) hQ hQ'
  · exact Relation.ReflTransGen.single (Or.inl (hQ.isoCarrying_of_planeIsotopic hQ' hi).iso)
  · exact Relation.ReflTransGen.single (Or.inr (Or.inl (h1.isFOmega1_of_presents hQ hQ')))
  · exact Relation.ReflTransGen.single
      (Or.inr (Or.inr (Or.inl (h2.isOmega2_of_presents hQ hQ'))))
  · exact Relation.ReflTransGen.single
      (Or.inr (Or.inr (Or.inr (h3.isOmega3_of_presents hQ hQ'))))

end PlaneDiagram

end Diagram
