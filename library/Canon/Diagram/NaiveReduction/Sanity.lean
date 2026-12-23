/-
Tests for the naive rules which remove crossings from a diagram on a surface.
-/
import Canon.Diagram.NaiveReduction
import Canon.Diagram.MarkedMoves.Sanity
import Canon.Lemmas.ComplementaryLemmas.Diagram.FlippedClasp
import Canon.Lemmas.ComplementaryLemmas.Diagram.LinkIsotopy
import Canon.Lemmas.Diagram.MarkedLobes

/-!
# Tests: naive removal of crossings

## The rewriting system

* The two pictures are those of the first and of the second move of
  `Canon.Diagram.MarkedMoves`, read from the diagram with more vertices to the diagram with
  fewer (`isNaiveReduction_iff_exists_addsKink_or_addsBigon`).
* Removing a kink of the prescribed sign, and removing a bigon, are reductions
  (`isNaiveReduction_of_addsKink`, `isNaiveReduction_of_addsBigon`), and the relation does not
  see isotopies of the surface before or after (`IsNaiveReduction.of_linkIsotopicVia`).
* The relation is one between link diagrams: it does not see which of two opposite corners is
  marked at a vertex, since both make the same branch the upper one (`isNaiveReduction_congr`).
* A reduction is a first or a second move between two isotopies
  (`IsNaiveReduction.moveEquivalentVia`), read in the direction in which the number of vertices
  goes down: by one or by two (`IsNaiveReduction.ncard_vertices`).  So the relation is never
  symmetric (`IsNaiveReduction.not_isNaiveReduction`), a diagram without vertices is irreducible
  (`not_isNaiveReduction_of_ncard_eq_zero`), and the system is terminal: there is no infinite
  chain of reductions (`not_forall_isNaiveReduction_succ`, `wellFounded_isNaiveReduction`).
* The prescribed sign matters: a knot diagram with one vertex is reducible only if its Tait
  number is the prescribed sign (`IsNaiveReduction.tait_of_ncard_eq_one`).

## Examples

* The round circle with a kink of the sign `σ` reduces to the round circle for the sign `σ`
  and is irreducible for the other sign; the round circle is irreducible
  (`exists_isNaiveReduction_kink`).  It also reduces to a round circle far away, the diagrams
  counting up to isotopy (`exists_isNaiveReduction_kink_far`).
* Two circles, one pushed over the other, reduce to two disjoint circles, and not conversely
  (`exists_isNaiveReduction_finger`); two clasped circles, each passing over the other once,
  are irreducible (`not_isNaiveReduction_clasp`, `exists_not_isNaiveReduction_clasp`).
* A clasp beside a circle with a kink reduces to the clasp beside the round circle, whichever of two
  opposite corners is marked at a vertex of the first clasp (`isNaiveReduction_flippedClasp`).
* A rule removes what it names: the narrow curve with two kinks, whose middle lobe is a bigon,
  does not reduce to itself (`not_isNaiveReduction_lobes_self`).
* The system is not confluent: a knot diagram with two vertices reduces to two irreducible
  diagrams, with one vertex and with none, which are not isotopic
  (`exists_isNaiveReduction_not_confluent`).
-/

namespace Diagram

namespace MarkedDiagram

open scoped Manifold ContDiff

open ComplementaryLemmas (LinkIsotopicVia)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}

/-! ### The rewriting system -/

/-- The rules are the first and the second move of `Canon.Diagram.MarkedMoves` read in one
direction: `D` reduces to `D'` exactly if, up to isotopy before and after, `D'` with a kink added
(`AddsKink`) is `D` and the new vertex has the sign `σ`, or `D'` with one strand pushed over
another (`AddsBigon`) is `D`. -/
theorem isNaiveReduction_iff_exists_addsKink_or_addsBigon {σ : ℤˣ} {D D' : MarkedDiagram J F n} :
    D.IsNaiveReduction σ D' ↔ ∃ (X Y : MarkedDiagram J F n) (e₁ e₂ : Fin n ≃ Fin n),
      LinkIsotopicVia D e₁ X ∧ LinkIsotopicVia Y e₂ D' ∧
        ((∃ c i a b s t, Y.AddsKink X c i a b s t ∧ X.selfSign i (X i s) = σ) ∨
          ∃ c i j a b a' b' p q, Y.AddsBigon X c i j a b a' b' p q) :=
  Iff.rfl

/-- The rule `r₁`: on a Hausdorff smooth surface, a diagram with a kink whose vertex has the sign
`σ` reduces to the diagram without the kink. -/
theorem isNaiveReduction_of_addsKink [IsManifold J ∞ F] [T2Space F] {σ : ℤˣ}
    {X Y : MarkedDiagram J F n}
    {c : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i : Fin n} {a b s t : ℝ}
    (h : Y.AddsKink X c i a b s t) (hσ : X.selfSign i (X i s) = σ) : X.IsNaiveReduction σ Y :=
  ⟨X, Y, Equiv.refl _, Equiv.refl _, LinkIsotopicVia.refl X, LinkIsotopicVia.refl Y,
    Or.inl ⟨c, i, a, b, s, t, h, hσ⟩⟩

/-- The rule `r₂`: on a Hausdorff smooth surface, a diagram in which one strand is pushed over
another reduces to the diagram with the two strands apart, whatever the sign prescribed for
`r₁`. -/
theorem isNaiveReduction_of_addsBigon [IsManifold J ∞ F] [T2Space F] (σ : ℤˣ)
    {X Y : MarkedDiagram J F n}
    {c : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i j : Fin n} {a b a' b' : ℝ}
    {p q : ℝ × ℝ} (h : Y.AddsBigon X c i j a b a' b' p q) : X.IsNaiveReduction σ Y :=
  ⟨X, Y, Equiv.refl _, Equiv.refl _, LinkIsotopicVia.refl X, LinkIsotopicVia.refl Y,
    Or.inr ⟨c, i, j, a, b, a', b', p, q, h⟩⟩

/-- Diagrams count up to isotopy: a reduction between link diagrams isotopic to `D` and to `D'` is a
reduction from `D` to `D'`. -/
theorem IsNaiveReduction.of_linkIsotopicVia {σ : ℤˣ} {D X Y D' : MarkedDiagram J F n}
    {e e' : Fin n ≃ Fin n} (h₁ : LinkIsotopicVia D e X) (h : X.IsNaiveReduction σ Y)
    (h₂ : LinkIsotopicVia Y e' D') : D.IsNaiveReduction σ D' := by
  obtain ⟨X', Y', e₁, e₂, hX, hY, hm⟩ := h
  exact ⟨X', Y', _, _, h₁.trans hX, hY.trans h₂, hm⟩

/-- The relation is one between link diagrams.  If `X` and `X'` have the same curves and at every
vertex the same marked corner or opposite marked corners, so that the same branch is the upper one,
and likewise `Y` and `Y'`, then `X` reduces to `Y` exactly if `X'` reduces to `Y'`. -/
theorem isNaiveReduction_congr {σ : ℤˣ} {X X' Y Y' : MarkedDiagram J F n} (hX : X.FlipEquivalent X')
    (hY : Y.FlipEquivalent Y') : X.IsNaiveReduction σ Y ↔ X'.IsNaiveReduction σ Y' := by
  have hX' := LinkIsotopicVia.of_flipEquivalent hX
  have hY' := LinkIsotopicVia.of_flipEquivalent hY
  exact ⟨fun h => .of_linkIsotopicVia hX'.symm h hY', fun h => .of_linkIsotopicVia hX' h hY'.symm⟩

/-- A reduction is a sequence of isotopies and one first or second move: the rules are
Reidemeister moves read in one direction. -/
theorem IsNaiveReduction.moveEquivalentVia {σ : ℤˣ} {D D' : MarkedDiagram J F n}
    (h : D.IsNaiveReduction σ D') : ∃ e : Fin n ≃ Fin n, D.MoveEquivalentVia e D' := by
  obtain ⟨X, Y, e₁, e₂, hX, hY, ⟨c, i, a, b, s, t, hk, -⟩ | ⟨c, i, j, a, b, a', b', p, q, hb⟩⟩ := h
  · exact ⟨_, (hX.moveEquivalentVia.move1
      (Or.inr ⟨c, i, a, b, s, t, hk⟩)).trans hY.moveEquivalentVia⟩
  · exact ⟨_, (hX.moveEquivalentVia.move2
      (Or.inr ⟨c, i, j, a, b, a', b', p, q, hb⟩)).trans hY.moveEquivalentVia⟩

/-- Each rule lowers the number of vertices: on a Hausdorff surface, a diagram has one vertex
more than a diagram to which it reduces by `r₁`, and two more for `r₂`. -/
theorem IsNaiveReduction.ncard_vertices [T2Space F] {σ : ℤˣ} {D D' : MarkedDiagram J F n}
    (h : D.IsNaiveReduction σ D') :
    {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t}.ncard =
        {x | ∃ i j s t, D' i s = x ∧ D' j t = x ∧ ¬ SameParam i j s t}.ncard + 1 ∨
      {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t}.ncard =
        {x | ∃ i j s t, D' i s = x ∧ D' j t = x ∧ ¬ SameParam i j s t}.ncard + 2 := by
  obtain ⟨X, Y, e₁, e₂, hX, hY, ⟨c, i, a, b, s, t, hk, -⟩ | ⟨c, i, j, a, b, a', b', p, q, hb⟩⟩ := h
  · replace hk : Y.AddsKink X c i a b s t := hk
    rw [hX.ncard_vertices_eq, ← hY.ncard_vertices_eq]
    exact Or.inl hk.ncard_vertices
  · replace hb : Y.AddsBigon X c i j a b a' b' p q := hb
    rw [hX.ncard_vertices_eq, ← hY.ncard_vertices_eq]
    exact Or.inr hb.ncard_vertices

/-- The relation is never symmetric, whatever the prescribed signs: on a Hausdorff surface a
diagram does not reduce to a diagram which reduces to it.  In particular no diagram reduces to
itself. -/
theorem IsNaiveReduction.not_isNaiveReduction [T2Space F] {σ τ : ℤˣ} {D D' : MarkedDiagram J F n}
    (h : D.IsNaiveReduction σ D') : ¬ D'.IsNaiveReduction τ D := by
  intro h'
  rcases h.ncard_vertices with h1 | h1 <;> rcases h'.ncard_vertices with h2 | h2 <;> omega

/-- A diagram without vertices on a Hausdorff surface is irreducible. -/
theorem not_isNaiveReduction_of_ncard_eq_zero [T2Space F] (σ : ℤˣ) {D D' : MarkedDiagram J F n}
    (h0 : {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t}.ncard = 0) :
    ¬ D.IsNaiveReduction σ D' := by
  intro h
  rcases h.ncard_vertices with h1 | h1 <;> omega

/-- The system is terminal: on a Hausdorff surface there is no infinite chain of diagrams each
of which reduces to the next. -/
theorem not_forall_isNaiveReduction_succ [T2Space F] (σ : ℤˣ) (D : ℕ → MarkedDiagram J F n) :
    ¬ ∀ k, (D k).IsNaiveReduction σ (D (k + 1)) := by
  intro h
  have key : ∀ k, {x | ∃ i j s t, D k i s = x ∧ D k j t = x ∧ ¬ SameParam i j s t}.ncard + k ≤
      {x | ∃ i j s t, D 0 i s = x ∧ D 0 j t = x ∧ ¬ SameParam i j s t}.ncard := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => rcases (h k).ncard_vertices with h1 | h1 <;> omega
  have := key ({x | ∃ i j s t, D 0 i s = x ∧ D 0 j t = x ∧ ¬ SameParam i j s t}.ncard + 1)
  omega

/-- The system is terminal, in the form of a well-founded relation: on a Hausdorff surface the
relation "`D'` is a reduction of `D`" is well-founded. -/
theorem wellFounded_isNaiveReduction [T2Space F] (σ : ℤˣ) :
    WellFounded fun D' D : MarkedDiagram J F n => D.IsNaiveReduction σ D' := by
  refine Subrelation.wf (r := InvImage (· < ·) fun D : MarkedDiagram J F n =>
    {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t}.ncard) ?_
    (InvImage.wf _ Nat.lt_wfRel.wf)
  intro D' D h
  have h1 := h.ncard_vertices
  dsimp only [InvImage]
  omega

/-- The prescribed sign: on a Hausdorff surface a knot diagram with exactly one vertex is
reducible only if its Tait number, the sign of its vertex, is the sign prescribed for `r₁`. -/
theorem IsNaiveReduction.tait_of_ncard_eq_one [T2Space F] {σ : ℤˣ} {D D' : MarkedDiagram J F 1}
    (h : D.IsNaiveReduction σ D')
    (h1 : {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t}.ncard = 1) :
    D.tait 0 = σ := by
  obtain ⟨X, Y, e₁, e₂, hX, -, ⟨c, i, a, b, s, t, hk, hσ⟩ | ⟨c, i, j, a, b, a', b', p, q, hb⟩⟩ := h
  · replace hk : Y.AddsKink X c i a b s t := hk
    rw [← hX.selfSign_eq_tait_of_ncard_eq_one hk h1]
    exact hσ
  · replace hb : Y.AddsBigon X c i j a b a' b' p q := hb
    have h2 := hX.ncard_vertices_eq
    have h3 := hb.ncard_vertices
    omega

/-! ### Examples -/

/-- Example and non-example of `r₁`.  For each sign `σ` there are knot diagrams `D` and `D'` in
the plane such that: `D'` is the round circle; `D` has one vertex and Tait number `σ` and lies in
the half-plane of the points with first coordinate at most `1` (it is the round circle with a
kink of sign `σ`); `D` reduces to `D'` for the prescribed sign `σ`; `D` is irreducible for the
other prescribed sign; and `D'` is irreducible for both. -/
theorem exists_isNaiveReduction_kink (σ : ℤˣ) :
    ∃ D D' : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1,
      D.IsNaiveReduction σ D' ∧ (∀ Z, ¬ D.IsNaiveReduction (-σ) Z) ∧
      (∀ τ Z, ¬ D'.IsNaiveReduction τ Z) ∧ (∀ t, D' 0 t = !₂[Real.cos t, Real.sin t]) ∧
      (∀ t, (D 0 t) 0 ≤ 1) ∧ D.tait 0 = σ ∧
      {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t}.ncard = 1 := by
  have key : ∀ m : Bool, ∀ σ : ℤˣ, (σ : ℤ) = (if true = m then 1 else -1) →
      ∃ D D' : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1,
        D.IsNaiveReduction σ D' ∧ (∀ Z, ¬ D.IsNaiveReduction (-σ) Z) ∧
        (∀ τ Z, ¬ D'.IsNaiveReduction τ Z) ∧ (∀ t, D' 0 t = !₂[Real.cos t, Real.sin t]) ∧
        (∀ t, (D 0 t) 0 ≤ 1) ∧ D.tait 0 = σ ∧
        {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t}.ncard = 1 := by
    intro m σ hσ
    have hadd := addsKink_markedRound_markedKink true m
    obtain ⟨-, -, hst, hne, -⟩ := hadd.arc_vertex
    have h1 : {x | ∃ i j s t, markedKink true m i s = x ∧ markedKink true m j t = x ∧
        ¬ SameParam i j s t}.ncard = 1 := by
      rw [hadd.ncard_vertices, ncard_vertices_markedRound]
    have ht : (markedKink true m).tait 0 = σ := by rw [tait_markedKink, hσ]
    refine ⟨markedKink true m, markedRound, isNaiveReduction_of_addsKink hadd
        (by rw [← tait_eq_selfSign_of_ncard_vertices_eq_one h1 hst hne, ht]), fun Z h => ?_,
      fun τ Z => not_isNaiveReduction_of_ncard_eq_zero τ ncard_vertices_markedRound,
      markedRound_apply, markedKink_apply_zero_le true m, ht, h1⟩
    have h2 := h.tait_of_ncard_eq_one h1
    rw [ht, Units.val_neg] at h2
    rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num at h2
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact key true 1 rfl
  · exact key false (-1) rfl

/-- Diagrams count up to isotopy.  For each sign `σ` there are knot diagrams `D` and `D'` in the
plane, `D` with one vertex and Tait number `σ` inside the half-plane of the points with first
coordinate at most `1` and `D'` the round circle with centre `(3, 0)`, such that `D` reduces to
`D'`: the two diagrams have no point in common, so the rule is applied after an isotopy. -/
theorem exists_isNaiveReduction_kink_far (σ : ℤˣ) :
    ∃ D D' : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1,
      D.IsNaiveReduction σ D' ∧ (∀ t, D' 0 t = !₂[3 + Real.cos t, Real.sin t]) ∧
      (∀ t, (D 0 t) 0 ≤ 1) ∧ D.tait 0 = σ ∧
      {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t}.ncard = 1 := by
  obtain ⟨D, D₀, h, -, -, hround, hle, ht, h1⟩ := exists_isNaiveReduction_kink σ
  obtain ⟨D', hD', -, hiso⟩ := isotopicVia_translate D₀ !₂[3, 0]
  refine ⟨D, D', .of_linkIsotopicVia (LinkIsotopicVia.refl _) h (.of_isotopicVia hiso), fun t => ?_,
    hle, ht, h1⟩
  rw [hD', hround]
  ext k
  fin_cases k
  · simp [add_comm]
  · simp

/-- Example of `r₂`, with strands of two components.  There are diagrams `D` and `D'` of two
components in the plane such that `D'` consists of the disjoint round circles with centres
`(0, 0)` and `(8 / 3, 0)` and has no vertex, `D` has two vertices, and `D` reduces to `D'`, for
either prescribed sign; `D'` does not reduce to `D`. -/
theorem exists_isNaiveReduction_finger (σ : ℤˣ) :
    ∃ D D' : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 2,
      D.IsNaiveReduction σ D' ∧ ¬ D'.IsNaiveReduction σ D ∧
      (∀ t, D' 0 t = !₂[Real.cos t, Real.sin t]) ∧
      (∀ t, D' 1 t = !₂[8 / 3 + Real.cos t, Real.sin t]) ∧
      {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t}.ncard = 2 ∧
      {x | ∃ i j s t, D' i s = x ∧ D' j t = x ∧ ¬ SameParam i j s t}.ncard = 0 := by
  have hk := addsBigon_ofPlane (PlaneDiagram.addsBigon_bigonDiagram true true)
  have hr := isNaiveReduction_of_addsBigon σ hk
  have h0 : {x | ∃ i j s t, ofPlane (Witness.bigonDiagram false true true) i s = x ∧
      ofPlane (Witness.bigonDiagram false true true) j t = x ∧ ¬ SameParam i j s t}.ncard =
      0 := by
    rw [vertices_ofPlane, Witness.crossings_bigonDiagram_false, Set.ncard_empty]
  refine ⟨ofPlane (Witness.bigonDiagram true true true),
    ofPlane (Witness.bigonDiagram false true true), hr, hr.not_isNaiveReduction,
    Witness.bigonDiagram_zero_apply false true true, fun t => ?_, ?_, h0⟩
  · change Witness.bigonDiagram false true true 1 t = _
    rw [Witness.bigonDiagram_one_apply, Witness.fingerX_false]
  · rw [hk.ncard_vertices, h0]

/-- Non-example of `r₂`: the clasp.  The marked diagram of `Witness.bigonDiagram true true false`
is irreducible for both prescribed signs.  This is the plane diagram of the round circle and of
a second circle with a finger pushed through the first: at the upper common point the finger
passes over the round circle, at the lower one under it.  No strand passes over the other at
both vertices of the bigon, and there is no kink. -/
theorem not_isNaiveReduction_clasp (σ : ℤˣ)
    (Z : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 2) :
    ¬ (ofPlane (Witness.bigonDiagram true true false)).IsNaiveReduction σ Z := by
  intro h
  -- the number of vertices at which the second circle passes over the first is odd
  obtain ⟨e, he⟩ := h.moveEquivalentVia
  have hpar := he.ncard_overPoints_mod_two (i := 1) (j := 0) (by decide)
  have hcount : {x | ∃ i j s t, ofPlane (Witness.bigonDiagram true true false) i s = x ∧
      ofPlane (Witness.bigonDiagram true true false) j t = x ∧ ¬ SameParam i j s t}.ncard =
      2 := by
    rw [vertices_ofPlane, Witness.crossings_bigonDiagram_true]
    exact Set.ncard_pair (Witness.bigon_points_ne)
  obtain ⟨X, Y, e₁, e₂, hX, hY, ⟨c, i, a, b, s, t, hk, -⟩ |
    ⟨c, i, j, a, b, a', b', p, q, hb⟩⟩ := h
  · -- no kink: the circles of the clasp have no double point
    replace hk : Y.AddsKink X c i a b s t := hk
    obtain ⟨hst, hne, -, -⟩ := hk.vertex
    obtain ⟨s', t', hs', hne'⟩ := (hX.symm.exists_double_iff i).1 ⟨s, t, hst, hne⟩
    obtain ⟨h1, h2⟩ := (Witness.bigonDiagram_eq_self_iff true true false _ s' t').1 hs'
    exact hne' ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h2 h1⟩
  · -- no bigon: after its removal no vertex would be left
    replace hb : Y.AddsBigon X c i j a b a' b' p q := hb
    have h1 := hX.ncard_vertices_eq
    have h2 := hb.ncard_vertices
    have h3 := hY.ncard_vertices_eq
    have hZ : Z.overPoints (e 1) (e 0) = ∅ := by
      have hfin := finite_vertices Z
      have hempty := (Set.ncard_eq_zero hfin).1 (by omega)
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro x ⟨u, w, hu, hw, ho⟩
      have hmem : x ∈ {x | ∃ i j s t, Z i s = x ∧ Z j t = x ∧ ¬ SameParam i j s t} :=
        ⟨e 1, e 0, u, w, hu, hw, fun hs => absurd (e.injective hs.1) (by decide)⟩
      rw [hempty] at hmem
      exact hmem
    rw [hZ, Set.ncard_empty, ncard_overPoints_clasp] at hpar
    norm_num at hpar

/-- Non-example of `r₂`: a clasp.  There is a plane diagram `P` of two circles which meet in two
points, the second circle passing over the first at one of them (its parameter `2π / 3` is an
overcrossing) and under it at the other (the parameter `-π / 3` of the first circle is an
overcrossing), whose marked diagram is irreducible for both prescribed signs: no strand passes
over the other at both vertices of the bigon, and there is no kink. -/
theorem exists_not_isNaiveReduction_clasp :
    ∃ P : PlaneDiagram 2, (∀ σ Z, ¬ (ofPlane P).IsNaiveReduction σ Z) ∧
      P.IsOver 1 (2 * Real.pi / 3) ∧ P.IsOver 0 (-(Real.pi / 3)) ∧
      P 1 (2 * Real.pi / 3) = P 0 (Real.pi / 3) ∧
      P 1 (4 * Real.pi / 3) = P 0 (-(Real.pi / 3)) ∧ P.crossings.ncard = 2 := by
  have hpi := Real.pi_pos
  refine ⟨Witness.bigonDiagram true true false, not_isNaiveReduction_clasp,
    (Witness.bigonDiagram_isOver_one_upper true false).2 rfl,
    (Witness.bigonDiagram_isOver_zero_lower true false).2 rfl, ?_, ?_, ?_⟩
  · exact ((Witness.bigonDiagram_zero_eq_one_iff_of_mem true true false
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩).symm
  · exact ((Witness.bigonDiagram_zero_eq_one_iff_of_mem true true false
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩).symm
  · rw [Witness.crossings_bigonDiagram_true]
    exact Set.ncard_pair (Witness.bigon_points_ne)

/-- Opposite corners give the same crossing.  The diagram `claspKink true` in the plane consists of
a clasp and a separate circle with a kink of sign `-1`, and `claspKink false` of the same clasp and
the round circle.  The diagram `flippedClasp` arises from `claspKink true` by marking the opposite
corner at one vertex of the clasp, so that it has the same curves and the same upper branches.  For
the prescribed sign `-1` it reduces to `claspKink false`, as `claspKink true` does. -/
theorem isNaiveReduction_flippedClasp :
    (claspKink true).FlipEquivalent ComplementaryLemmas.flippedClasp ∧
      (claspKink true).IsNaiveReduction (-1) (claspKink false) ∧
      ComplementaryLemmas.flippedClasp.IsNaiveReduction (-1) (claspKink false) := by
  have hf := ComplementaryLemmas.flipEquivalent_flippedClasp
  have h : (claspKink true).IsNaiveReduction (-1) (claspKink false) :=
    isNaiveReduction_of_addsKink addsKink_claspKink ComplementaryLemmas.selfSign_claspKink
  exact ⟨hf, h, (isNaiveReduction_congr hf (ComplementaryLemmas.FlipEquivalent.refl _)).1 h⟩

/-- A rule removes what it names.  The narrow curve with a kink at the top and a kink at the
bottom (the marked diagram of `Witness.lobeDiagram true true r₁ r₂`; it has two vertices, and
for `r₁ = r₂` its middle lobe is a bigon of which one side passes over the other at both) does
not reduce to itself, for either prescribed sign. -/
theorem not_isNaiveReduction_lobes_self (r₁ r₂ : Bool) (σ : ℤˣ) :
    ¬ (ofPlane (Witness.lobeDiagram true true r₁ r₂)).IsNaiveReduction σ
      (ofPlane (Witness.lobeDiagram true true r₁ r₂)) :=
  fun h => h.not_isNaiveReduction h

/-- The system is not confluent.  For each prescribed sign `σ` there are knot diagrams `D`,
`D₁`, `D₂` in the plane such that `D` reduces to `D₁` (by `r₁`) and to `D₂` (by `r₂`), both
`D₁` and `D₂` are irreducible, and the link diagrams `D₁` and `D₂` are not isotopic: `D` has two
vertices, `D₁` one and `D₂` none. -/
theorem exists_isNaiveReduction_not_confluent (σ : ℤˣ) :
    ∃ D D₁ D₂ : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1,
      D.IsNaiveReduction σ D₁ ∧ D.IsNaiveReduction σ D₂ ∧
      (∀ Z, ¬ D₁.IsNaiveReduction σ Z ∧ ¬ D₂.IsNaiveReduction σ Z) ∧
      ∀ e, ¬ LinkIsotopicVia D₁ e D₂ := by
  have key : ∀ r : Bool, ∀ σ : ℤˣ, (σ : ℤ) = (bif r then 1 else -1) →
      ∃ D D₁ D₂ : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1,
        D.IsNaiveReduction σ D₁ ∧ D.IsNaiveReduction σ D₂ ∧
        (∀ Z, ¬ D₁.IsNaiveReduction σ Z ∧ ¬ D₂.IsNaiveReduction σ Z) ∧
        ∀ e, ¬ LinkIsotopicVia D₁ e D₂ := by
    intro r σ hσ
    obtain ⟨-, n1, n0⟩ := ncard_vertices_lobes r r
    obtain ⟨c, -, hk⟩ := addsKink_ofPlane_lobeDiagram true r r
    obtain ⟨c', a, b, a', b', p, q, -, hb⟩ := addsBigon_ofPlane_flatDiagram r
    refine ⟨ofPlane (Witness.lobeDiagram true true r r),
      ofPlane (Witness.lobeDiagram false true r r), ofPlane Witness.flatDiagram,
      isNaiveReduction_of_addsKink hk (by rw [selfSign_ofPlane_lobeDiagram, hσ]),
      isNaiveReduction_of_addsBigon σ hb,
      fun Z => ⟨fun h => ?_, not_isNaiveReduction_of_ncard_eq_zero σ n0⟩, fun e h => ?_⟩
    · have h1 := h.tait_of_ncard_eq_one n1
      rw [tait_ofPlane_lobeDiagram, hσ] at h1
      cases r <;> norm_num at h1
    · have h1 := h.ncard_vertices_eq
      omega
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact key true 1 rfl
  · exact key false (-1) rfl

end MarkedDiagram

end Diagram
