import Canon.Bridge.Proofs.Knot.Movie.Family
import Canon.Bridge.Proofs.Knot.Movie.PlaneMove
import Canon.Bridge.Proofs.Knot.Movie.Renumber
import Canon.Bridge.Proofs.Knot.Movie.RestOutside
import Canon.Other.Proofs.LinkHomology.Khovanov.Movie

/-!
# Reidemeister steps as drawn moves

The cobordism of a Reidemeister step between two frames, cut to the slab, is swept out by a drawn
Reidemeister move or its inverse between drawings on the links of the two frames.  Off the disc
of the move the relations of the step keep every point; the crossings of a triangle go to those
of the same two strands.

## Main results

* `Knot.IsTrace.draws`, `Knot.IsTrace.exists_sweptOut`, `Knot.IsReidemeisterStep.exists_sweptOut`.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function Real
open Diagram.PlaneDiagram (SlidesTriangle)

namespace Knot

open Canon (CurveFamily openRoundDisc)
open Canon.LinkHomology (MovieStep ReidemeisterMove)

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : Knot.MovieStep X Y}
  {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
  {e : Fin F.n ≃ Fin G.n}

namespace IsTrace

variable (h : IsTrace F G E Φ e)
include h

/-- The plane diagram of a link of the family is that of the moving link at its time. -/
theorem draws {τ : ℝ} {D : Diagram.PlaneDiagram F.n} (hD : D.IsProjectionOf (Φ τ)) :
    h.curveFamily.Draws τ D :=
  ⟨fun i t => by simp [curveFamily, hD.1 i, Diagram.vertProj],
    fun i j s t => hD.2 i j _ _⟩

/-- At the time `0` the moving link is the link of the first frame. -/
theorem curve_toPeriodOne_left (i : Fin F.n) (t : ℝ) :
    F.link.toPeriodOne.curve i t =
      (h.curveFamily.link (left_mem_Icc.2 zero_le_one)).curve i t := by
  ext k
  fin_cases k <;> simp [Canon.CurveFamily.link, curveFamily, h.2.1]

/-- At the time `1` the moving link is the link of the last frame, renumbered. -/
theorem curve_toPeriodOne_right (i : Fin F.n) (t : ℝ) :
    G.link.toPeriodOne.curve (e i) t =
      (h.curveFamily.link (right_mem_Icc.2 zero_le_one)).curve i t := by
  ext k
  fin_cases k <;> simp [Canon.CurveFamily.link, curveFamily, h.2.2.1]

/-- A family that is at rest outside a disc and keeps the rest over it sweeps out an isotopy
over every larger open disc. -/
theorem isLocalIsotopyPiece_toSlab {c : EuclideanSpace ℝ (Fin 2)} {r r' : ℝ} (hr : 0 ≤ r)
    (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i θ,
      (F.link i θ ∉ vertCylinder (Metric.closedBall c r) → Φ t i θ = F.link i θ) ∧
        (F.link i θ ∈ vertCylinder (Metric.closedBall c r) →
          Φ t i θ ∈ vertCylinder (Metric.closedBall c r)))
    (hsub : Canon.roundDisc (Diagram.coordPairL c) r ⊆ openRoundDisc (Diagram.coordPairL c) r')
    (hout : ∀ i, ∃ t, F.link.toPeriodOne.shadow i t ∉
      closure (openRoundDisc (Diagram.coordPairL c) r')) :
    E.toSlab.IsLocalIsotopyPiece 0 1 F.link.toPeriodOne G.link.toPeriodOne
      (openRoundDisc (Diagram.coordPairL c) r') := by
  refine ⟨hout, h.sweep, fun τ hτ => Set.ext fun x => and_congr_left fun hx => ?_⟩
  have hx' : x ∉ vertCylinder (Metric.closedBall c r) := fun hm =>
    hx (hsub ((CurveFamily.mem_roundDisc_iff hr (y := Diagram.vertProj x)).2 hm))
  show x ∈ ((Φ (projIcc 0 1 zero_le_one τ)).toPeriodOne).image ↔ _
  rw [projIcc_of_mem zero_le_one hτ, (Φ τ).image_toPeriodOne, F.link.image_toPeriodOne]
  simp only [Link.carrier, mem_iUnion, mem_range]
  refine exists_congr fun i => exists_congr fun θ => ⟨fun hθ => ?_, fun hθ => ?_⟩ <;>
    subst hθ
  · refine ((hfix τ hτ i θ).1 fun hm => hx' ((hfix τ hτ i θ).2 hm)).symm
  · exact (hfix τ hτ i θ).1 hx'

omit h in
/-- Points on the arcs of a triangle of two plane diagrams that meet off their own parameters are
one corner and the corner of the same two arcs. -/
theorem exists_corner_of_arcs {n : ℕ} {D D' : Diagram.PlaneDiagram n}
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j k : Fin n} {a b a' b' a'' b'' : ℝ}
    {x y z x' y' z' : ℝ × ℝ}
    (hk : D.SlidesTriangle D' c r i j k a b a' b' a'' b'' x y z x' y' z') {m m' : Fin 3}
    {p q : EuclideanSpace ℝ (Fin 2)} {u₀ v₀ u₁ v₁ : ℝ}
    (hu₀ : u₀ ∈ Icc (![a, a', a''] m) (![b, b', b''] m))
    (hv₀ : v₀ ∈ Icc (![a, a', a''] m') (![b, b', b''] m'))
    (hu₁ : u₁ ∈ Icc (![a, a', a''] m) (![b, b', b''] m))
    (hv₁ : v₁ ∈ Icc (![a, a', a''] m') (![b, b', b''] m'))
    (h₀ : D (![i, j, k] m) u₀ = p ∧ D (![i, j, k] m') v₀ = p ∧
      ¬ Diagram.SameParam (![i, j, k] m) (![i, j, k] m') u₀ v₀)
    (h₁ : D' (![i, j, k] m) u₁ = q ∧ D' (![i, j, k] m') v₁ = q ∧
      ¬ Diagram.SameParam (![i, j, k] m) (![i, j, k] m') u₁ v₁) :
    ∃ l, ![D i x.1, D i y.1, D j z.1] l = p ∧ ![D' i x'.1, D' i y'.1, D' j z'.1] l = q := by
  have hself : ∀ (E : Diagram.PlaneDiagram n) {u v w : ℝ × ℝ},
      E.IsTriangle c r i j k a b a' b' a'' b'' u v w → ∀ {m} {s t : ℝ},
        s ∈ Icc (![a, a', a''] m) (![b, b', b''] m) →
        t ∈ Icc (![a, a', a''] m) (![b, b', b''] m) →
        E (![i, j, k] m) s = E (![i, j, k] m) t → s = t := by
    intro E u v w ht m s t hs ht' he
    by_contra hne
    fin_cases m
    exacts [SlidesTriangle.apply_ne_of_arcSelfMeet_eq_empty ht.2.1 hs ht' hne he,
      SlidesTriangle.apply_ne_of_arcSelfMeet_eq_empty ht.2.2.1 hs ht' hne he,
      SlidesTriangle.apply_ne_of_arcSelfMeet_eq_empty ht.2.2.2.1 hs ht' hne he]
  have hcorner : ∀ (E : Diagram.PlaneDiagram n) {u v w : ℝ × ℝ},
      E.IsTriangle c r i j k a b a' b' a'' b'' u v w → ∀ {m m' : Fin 3} {s t : ℝ}
        {o : EuclideanSpace ℝ (Fin 2)},
        s ∈ Icc (![a, a', a''] m) (![b, b', b''] m) →
        t ∈ Icc (![a, a', a''] m') (![b, b', b''] m') →
        E (![i, j, k] m) s = o → E (![i, j, k] m') t = o →
        ¬ Diagram.SameParam (![i, j, k] m) (![i, j, k] m') s t →
        ![E i u.1, E i v.1, E j w.1] (![![0, 0, 1], ![0, 0, 2], ![1, 2, 2]] m m') = o ∧ m ≠ m' := by
    intro E u v w ht m m' s t o hs ht' hso hto hne
    have hmm : m ≠ m' := by
      rintro rfl
      exact hne ⟨rfl, 0, by simp [hself E ht hs ht' (hso.trans hto.symm)]⟩
    refine ⟨?_, hmm⟩
    have hone : ∀ {l l' : Fin n} {a₀ b₀ a₁ b₁ : ℝ} {e : ℝ × ℝ} {s t : ℝ},
        E.arcMeet l a₀ b₀ l' a₁ b₁ = {e} → s ∈ Icc a₀ b₀ → t ∈ Icc a₁ b₁ → E l s = E l' t →
          s = e.1 ∧ t = e.2 := by
      intro l l' a₀ b₀ a₁ b₁ e s t h0 hs ht he
      have hm : (s, t) ∈ E.arcMeet l a₀ b₀ l' a₁ b₁ := ⟨hs, ht, he⟩
      rw [h0] at hm
      exact ⟨congrArg Prod.fst hm, congrArg Prod.snd hm⟩
    fin_cases m <;> fin_cases m' <;> try exact absurd rfl hmm
    · obtain ⟨rfl, -⟩ := hone ht.2.2.2.2.1 hs ht' (hso.trans hto.symm)
      exact hso
    · obtain ⟨rfl, -⟩ := hone ht.2.2.2.2.2.1 hs ht' (hso.trans hto.symm)
      exact hso
    · obtain ⟨rfl, -⟩ := hone ht.2.2.2.2.1 ht' hs (hto.trans hso.symm)
      exact hto
    · obtain ⟨rfl, -⟩ := hone ht.2.2.2.2.2.2.1 hs ht' (hso.trans hto.symm)
      exact hso
    · obtain ⟨rfl, -⟩ := hone ht.2.2.2.2.2.1 ht' hs (hto.trans hso.symm)
      exact hto
    · obtain ⟨rfl, -⟩ := hone ht.2.2.2.2.2.2.1 ht' hs (hto.trans hso.symm)
      exact hto
  exact ⟨_, (hcorner D hk.2.1 hu₀ hv₀ h₀.1 h₀.2.1 h₀.2.2).1,
    (hcorner D' hk.2.2.1 hu₁ hv₁ h₁.1 h₁.2.1 h₁.2.2).1⟩

omit h in
/-- The three corners of a triangle are three points. -/
theorem eq_of_corner_eq {n : ℕ} {D D' : Diagram.PlaneDiagram n}
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j k : Fin n} {a b a' b' a'' b'' : ℝ}
    {x y z x' y' z' : ℝ × ℝ}
    (hk : D.SlidesTriangle D' c r i j k a b a' b' a'' b'' x y z x' y' z') {l l' : Fin 3}
    (he : ![D i x.1, D i y.1, D j z.1] l = ![D i x.1, D i y.1, D j z.1] l') : l = l' := by
  have ht := hk.2.1
  have hx := ht.mem_top_middle
  have hy := ht.mem_top_bottom
  have hz := ht.mem_middle_bottom
  have n₀ : D i x.1 ≠ D i y.1 :=
    SlidesTriangle.apply_ne_of_arcSelfMeet_eq_empty ht.2.1 hx.1 hy.1 hk.top_ne
  have n₁ : D i x.1 ≠ D j z.1 := hx.2.2 ▸
    SlidesTriangle.apply_ne_of_arcSelfMeet_eq_empty ht.2.2.1 hx.2.1 hz.1 hk.middle_ne
  have n₂ : D i y.1 ≠ D j z.1 := hy.2.2 ▸ hz.2.2 ▸
    SlidesTriangle.apply_ne_of_arcSelfMeet_eq_empty ht.2.2.2.1 hy.2.1 hz.2.1 hk.bottom_ne
  fin_cases l <;> fin_cases l' <;> simp [n₀, n₀.symm, n₁, n₁.symm, n₂, n₂.symm] at he ⊢

end IsTrace

/-- The cobordism of a smooth family of links that makes one Reidemeister move in a closed disc is
swept out, over an open disc around it, by one drawn Reidemeister move, or the inverse of one,
between drawings on the links of its frames.  A triangle that slides has its corners before and
after at the places in `T`, and the relation of darts follows these.  The links have the same points
off the disc, and a dart off the disc is related exactly to the one dart at the same point with the
same direction and side. -/
theorem IsTrace.exists_sweptOut (htr : IsTrace F G E Φ e) {D₁ : Diagram.PlaneDiagram F.n}
    (hD₁ : D₁.IsProjectionOf (Φ 1)) {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i θ,
      (F.link i θ ∉ vertCylinder (Metric.closedBall c r) → Φ t i θ = F.link i θ) ∧
        (F.link i θ ∈ vertCylinder (Metric.closedBall c r) →
          Φ t i θ ∈ vertCylinder (Metric.closedBall c r)))
    (hmove : (∃ i a b u v,
        F.diagram.AddsKink D₁ c r i a b u v ∨ D₁.AddsKink F.diagram c r i a b u v) ∨
      (∃ i j a b a' b' p q, F.diagram.AddsBigon D₁ c r i j a b a' b' p q ∨
        D₁.AddsBigon F.diagram c r i j a b a' b' p q) ∨
      ∃ i j k a b a' b' a'' b'' x y z x' y' z',
        F.diagram.SlidesTriangle D₁ c r i j k a b a' b' a'' b'' x y z x' y' z')
    (hs : TracksFamily F G Φ e s) :
    ∃ (r' : ℝ) (D D' : Canon.LinkDiagram) (m : ReidemeisterMove D D') (T : Set ((ℝ × ℝ) × (ℝ × ℝ))),
      Canon.roundDisc (Diagram.coordPairL c) r ⊆ openRoundDisc (Diagram.coordPairL c) r' ∧
      (T = ∅ ∨ ∃ i j k a b a' b' a'' b'' x y z x' y' z',
        F.diagram.SlidesTriangle D₁ c r i j k a b a' b' a'' b'' x y z x' y' z' ∧
          T = {(Diagram.coordPairL (F.diagram i x.1), Diagram.coordPairL (D₁ i x'.1)),
            (Diagram.coordPairL (F.diagram i y.1), Diagram.coordPairL (D₁ i y'.1)),
            (Diagram.coordPairL (F.diagram j z.1), Diagram.coordPairL (D₁ j z'.1))}) ∧
      T ⊆ {q | ∀ d d', s.dart d d' → Diagram.coordPairL (F.dartPoint d) = q.1 →
        Diagram.coordPairL (G.dartPoint d') = q.2} ∧
      E.toSlab.IsLocalIsotopyPiece 0 1 F.link.toPeriodOne G.link.toPeriodOne
        (openRoundDisc (Diagram.coordPairL c) r') ∧
      ((∃ (V : D.Drawing F.link.toPeriodOne) (V' : D'.Drawing G.link.toPeriodOne),
          m.IsDrawnOver V V' (openRoundDisc (Diagram.coordPairL c) r') ∧ m.PairsPlaces V V' T) ∨
        ∃ (V : D'.Drawing F.link.toPeriodOne) (V' : D.Drawing G.link.toPeriodOne),
          m.IsDrawnOver V' V (openRoundDisc (Diagram.coordPairL c) r') ∧ m.PairsPlaces V' V ∅) ∧
      (∀ d d', s.dart d d' →
        Diagram.coordPairL (F.dartPoint d) ∉ openRoundDisc (Diagram.coordPairL c) r' ∨
          Diagram.coordPairL (G.dartPoint d') ∉ openRoundDisc (Diagram.coordPairL c) r' →
            G.dartPoint d' = F.dartPoint d) ∧
      (∀ d d', s.dart d d' → Y.2.out d' = X.2.out d ∧ Y.1.isOver d' = X.1.isOver d) ∧
      (∀ i t, F.link.toPeriodOne.shadow i t ∉ openRoundDisc (Diagram.coordPairL c) r' ∨
        G.link.toPeriodOne.shadow (e i) t ∉ openRoundDisc (Diagram.coordPairL c) r' →
        G.link.toPeriodOne.curve (e i) t = F.link.toPeriodOne.curve i t) ∧
      ∀ d, Diagram.coordPairL (F.dartPoint d) ∉ openRoundDisc (Diagram.coordPairL c) r' →
        (∃! d', s.dart d d') ∧ ∀ d', s.dart d d' ↔ G.dartPoint d' = F.dartPoint d ∧
          Y.2.out d' = X.2.out d ∧ Y.1.isOver d' = X.1.isOver d := by
  obtain ⟨hdart, -⟩ := hs
  have h0 := left_mem_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)
  have h1 := right_mem_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)
  have hd0 : htr.curveFamily.Draws 0 F.diagram := htr.draws (htr.2.1 ▸ F.isProjectionOf)
  have hd1 : htr.curveFamily.Draws 1 D₁ := htr.draws hD₁
  have hg0 : (htr.curveFamily.link h0).IsGeneric := by
    rw [htr.link_curveFamily, htr.2.1]
    exact F.isProjectionOf.isGeneric_toPeriodOne
  have hg1 : (htr.curveFamily.link h1).IsGeneric := by
    rw [htr.link_curveFamily]
    exact hD₁.isGeneric_toPeriodOne
  have hrest : ∀ i θ, F.link i θ ∉ vertCylinder (Metric.closedBall c r) →
      Φ 1 i θ = F.link i θ := fun i θ => (hfix 1 h1 i θ).1
  have hr01 : ∀ j t, F.diagram j (2 * π * t) ∉ Metric.closedBall c r →
      htr.curveFamily.height j (1, t) = htr.curveFamily.height j (0, t) := fun j t ht => by
    show Φ 1 j (2 * π * t) 2 = Φ 0 j (2 * π * t) 2
    rw [F.isProjectionOf.1] at ht
    rw [htr.2.1, hrest _ _ ht]
  have hr10 : ∀ j t, D₁ j (2 * π * t) ∉ Metric.closedBall c r →
      htr.curveFamily.height j (0, t) = htr.curveFamily.height j (1, t) := fun j t ht => by
    show Φ 0 j (2 * π * t) 2 = Φ 1 j (2 * π * t) 2
    rw [hD₁.1] at ht
    rw [htr.2.1, hrest _ _ fun hm => ht ((hfix 1 h1 _ _).2 hm)]
  obtain ⟨T, hT, hTs, hmoves⟩ : ∃ T : Set ((ℝ × ℝ) × (ℝ × ℝ)),
      (T = ∅ ∨ ∃ i j k a b a' b' a'' b'' x y z x' y' z',
        F.diagram.SlidesTriangle D₁ c r i j k a b a' b' a'' b'' x y z x' y' z' ∧
          T = {(Diagram.coordPairL (F.diagram i x.1), Diagram.coordPairL (D₁ i x'.1)),
            (Diagram.coordPairL (F.diagram i y.1), Diagram.coordPairL (D₁ i y'.1)),
            (Diagram.coordPairL (F.diagram j z.1), Diagram.coordPairL (D₁ j z'.1))}) ∧
      T ⊆ {q | ∀ d d', s.dart d d' → Diagram.coordPairL (F.dartPoint d) = q.1 →
        Diagram.coordPairL (G.dartPoint d') = q.2} ∧
      ((htr.curveFamily.HasMoveOver h0 h1 (Diagram.coordPairL c) r T ∧ 0 ≤ r) ∨
        (htr.curveFamily.HasMoveOver h1 h0 (Diagram.coordPairL c) r ∅ ∧ 0 ≤ r)) := by
    rcases hmove with ⟨i, a, b, u, v, hk | hk⟩ | ⟨i, j, a, b, a', b', p, q, hk | hk⟩ |
      ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', hk⟩
    · exact ⟨∅, .inl rfl, empty_subset _, .inl
        ⟨CurveFamily.hasMoveOver_of_addsKink hg0 hg1 hd0 hd1 hr01 hk ∅, hk.radius_pos.le⟩⟩
    · exact ⟨∅, .inl rfl, empty_subset _, .inr
        ⟨CurveFamily.hasMoveOver_of_addsKink hg1 hg0 hd1 hd0 hr10 hk ∅, hk.radius_pos.le⟩⟩
    · exact ⟨∅, .inl rfl, empty_subset _, .inl
        ⟨CurveFamily.hasMoveOver_of_addsBigon hg0 hg1 hd0 hd1 hr01 hk ∅, hk.radius_pos.le⟩⟩
    · exact ⟨∅, .inl rfl, empty_subset _, .inr
        ⟨CurveFamily.hasMoveOver_of_addsBigon hg1 hg0 hd1 hd0 hr10 hk ∅, hk.radius_pos.le⟩⟩
    · refine ⟨_, .inr ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', hk, rfl⟩,
        fun q₀ hq₀ => ?_, .inl ⟨CurveFamily.hasMoveOver_of_slidesTriangle hg0 hg1 hd0 hd1 hr01 hk,
          hk.radius_pos.le⟩⟩
      intro d d' hdd hd
      obtain ⟨l, rfl⟩ : ∃ l, q₀ =
          (Diagram.coordPairL (![F.diagram i x.1, F.diagram i y.1, F.diagram j z.1] l),
            Diagram.coordPairL (![D₁ i x'.1, D₁ i y'.1, D₁ j z'.1] l)) := by
        rcases hq₀ with rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
      have hd' := Diagram.coordPairL_injective hd
      have harcs : ∀ (o : Fin F.n) u, F.diagram o u ∈ Metric.closedBall c r ↔
          ∃ m, Diagram.PlaneDiagram.OnArc (![i, j, k] m) (![a, a', a''] m) (![b, b', b''] m) o u :=
        fun o u => (hk.changedInDisc.2.1.1 o u).trans (by simp [Fin.exists_fin_succ])
      obtain ⟨hi, hj, hk₃⟩ := hk.not_onArc
      obtain ⟨m, m', u₀, hu₀, v₀, hv₀, u₁, hu₁, v₁, hv₁, e₀, e₁⟩ :=
        htr.exists_arcs_of_carriesDart hfix Metric.isClosed_closedBall harcs
          (fun m m' hne o u hm hm' => by
            obtain ⟨v, hv, hs⟩ := hm.exists_sameParam
            obtain ⟨ho, n, hn⟩ := hm'
            obtain ⟨hoi, n', hn'⟩ := hs
            have hon : Diagram.PlaneDiagram.OnArc (![i, j, k] m') (![a, a', a''] m')
                (![b, b', b''] m') (![i, j, k] m) v := ⟨hoi.symm.trans ho, n + n', by
              push_cast
              rwa [show v + (n + n') * (2 * π) = u + n * (2 * π) by linarith]⟩
            fin_cases m <;> fin_cases m' <;> try exact hne rfl
            exacts [(hi v hv).1 hon, (hi v hv).2 hon, (hj v hv).1 hon, (hj v hv).2 hon,
              (hk₃ v hv).1 hon, (hk₃ v hv).2 hon])
          hD₁ ((hdart d d').1 hdd) (by
            rw [hd']
            fin_cases l
            exacts [(harcs i x.1).2 ⟨0, rfl, 0, by simpa using hk.2.1.mem_top_middle.1⟩,
              (harcs i y.1).2 ⟨0, rfl, 0, by simpa using hk.2.1.mem_top_bottom.1⟩,
              (harcs j z.1).2 ⟨1, rfl, 0, by simpa using hk.2.1.mem_middle_bottom.1⟩])
      obtain ⟨l', hl₀, hl₁⟩ := IsTrace.exists_corner_of_arcs hk hu₀ hv₀ hu₁ hv₁ e₀ e₁
      rw [IsTrace.eq_of_corner_eq hk (hl₀.trans hd')] at hl₁
      rw [← hl₁]
  have hL := htr.curve_toPeriodOne_left
  have hR := htr.curve_toPeriodOne_right
  have hshadow : ∀ i t, F.link.toPeriodOne.shadow i t =
      (htr.curveFamily.link h0).shadow i t := fun i t => by simp only [Canon.Link.shadow, hL i t]
  obtain ⟨r', D, D', m, hsub, hout, hdrawn, hr⟩ : ∃ (r' : ℝ) (D D' : Canon.LinkDiagram)
      (m : ReidemeisterMove D D'),
      Canon.roundDisc (Diagram.coordPairL c) r ⊆ openRoundDisc (Diagram.coordPairL c) r' ∧
      (∀ i, ∃ t, F.link.toPeriodOne.shadow i t ∉
        closure (openRoundDisc (Diagram.coordPairL c) r')) ∧
      ((∃ (V : D.Drawing F.link.toPeriodOne) (V' : D'.Drawing G.link.toPeriodOne),
          m.IsDrawnOver V V' (openRoundDisc (Diagram.coordPairL c) r') ∧
          m.PairsPlaces V V' T) ∨
        ∃ (V : D'.Drawing F.link.toPeriodOne) (V' : D.Drawing G.link.toPeriodOne),
          m.IsDrawnOver V' V (openRoundDisc (Diagram.coordPairL c) r') ∧
          m.PairsPlaces V' V ∅) ∧ 0 ≤ r := by
    rcases hmoves with ⟨⟨r', D, D', V, V', m, hsub, hout, hm, hp⟩, hr⟩ |
      ⟨⟨r', D, D', V, V', m, hsub, hout, hm, hp⟩, hr⟩
    · exact ⟨r', D, D', m, hsub, fun i => (hout i).imp fun t ht => hshadow i t ▸ ht.1,
        .inl ⟨V.renumberLink (Equiv.refl (Fin F.n)) hL, V'.renumberLink e hR,
          (hm.renumberLink_left (M := F.link.toPeriodOne) (Equiv.refl (Fin F.n))
              hL).renumberLink_right
            (M := G.link.toPeriodOne) e hR,
          hp.congr (fun _ => Canon.LinkDiagram.Drawing.crossingPoint_renumberLink ..)
            fun _ => Canon.LinkDiagram.Drawing.crossingPoint_renumberLink ..⟩, hr⟩
    · exact ⟨r', D, D', m, hsub, fun i => (hout i).imp fun t ht => hshadow i t ▸ ht.2,
        .inr ⟨V'.renumberLink (Equiv.refl (Fin F.n)) hL, V.renumberLink e hR,
          (hm.renumberLink_left (M := G.link.toPeriodOne) e hR).renumberLink_right
            (M := F.link.toPeriodOne) (Equiv.refl (Fin F.n)) hL,
          hp.congr (fun _ => Canon.LinkDiagram.Drawing.crossingPoint_renumberLink ..)
            fun _ => Canon.LinkDiagram.Drawing.crossingPoint_renumberLink ..⟩, hr⟩
  have hpiece := htr.isLocalIsotopyPiece_toSlab hr hfix hsub hout
  have hoff : ∀ {x : EuclideanSpace ℝ (Fin 2)},
      Diagram.coordPairL x ∉ openRoundDisc (Diagram.coordPairL c) r' →
        x ∉ Metric.closedBall c r := fun hx hm =>
    hx (hsub ((CurveFamily.mem_roundDisc_iff hr).2 hm))
  refine ⟨r', D, D', m, T, hsub, hT, hTs, hpiece, hdrawn,
    fun d d' hdd ho => htr.dartPoint_eq_of_carriesDart hfix Metric.isClosed_closedBall
      ((hdart d d').1 hdd) (ho.imp hoff hoff),
    fun d d' hdd => ⟨((hdart d d').1 hdd).2.2.1, htr.isOver_eq_of_carriesDart ((hdart d d').1 hdd)⟩,
    fun (i : Fin F.n) t ht => ?_, fun d hd => ?_⟩
  · show G.link (e i) (2 * π * t) = F.link i (2 * π * t)
    refine (htr.2.2.1 i _).symm.trans (hrest _ _ fun hm => ht.elim (fun ht => hoff ?_ hm) fun ht =>
      hoff ?_ (htr.2.2.1 i (2 * π * t) ▸ (hfix 1 h1 _ _).2 hm))
    · rwa [← F.isProjectionOf.1, ← F.shadow_eq]
    · rwa [← G.isProjectionOf.1, ← G.shadow_eq]
  · have hiff : ∀ d', s.dart d d' ↔ _ := fun d' => (hdart d d').trans
      (htr.carriesDart_iff_of_notMem hfix (hoff hd) Metric.isClosed_closedBall d')
    refine ⟨?_, hiff⟩
    simpa only [hiff] using htr.existsUnique_dart_of_notMem hfix (hoff hd)

/-- The cobordism of a Reidemeister step is swept out over an open disc by one drawn Reidemeister
move, or the inverse of one, between drawings on the links of its frames.  For a bijection of the
components the links have the same points off the disc, a dart off the disc is related exactly to
the one dart at the same point with the same direction and side, and the relations between free
loops and darts are those of the bijection. -/
theorem IsReidemeisterStep.exists_sweptOut (hs : IsReidemeisterStep F G E s) :
    ∃ (c : ℝ × ℝ) (r : ℝ) (D D' : Canon.LinkDiagram) (m : ReidemeisterMove D D')
      (e : Fin F.n ≃ Fin G.n),
      E.toSlab.IsLocalIsotopyPiece 0 1 F.link.toPeriodOne G.link.toPeriodOne (openRoundDisc c r) ∧
      ((∃ (V : D.Drawing F.link.toPeriodOne) (V' : D'.Drawing G.link.toPeriodOne),
          m.IsDrawnOver V V' (openRoundDisc c r) ∧
          m.PairsPlaces V V' {q | ∀ d d', s.dart d d' → Diagram.coordPairL (F.dartPoint d) = q.1 →
            Diagram.coordPairL (G.dartPoint d') = q.2}) ∨
        ∃ (V : D'.Drawing F.link.toPeriodOne) (V' : D.Drawing G.link.toPeriodOne),
          m.IsDrawnOver V' V (openRoundDisc c r) ∧ m.PairsPlaces V' V ∅) ∧
      (∀ d d', s.dart d d' → Diagram.coordPairL (F.dartPoint d) ∉ openRoundDisc c r ∨
        Diagram.coordPairL (G.dartPoint d') ∉ openRoundDisc c r →
          G.dartPoint d' = F.dartPoint d) ∧
      (∀ d d', s.dart d d' → Y.2.out d' = X.2.out d ∧ Y.1.isOver d' = X.1.isOver d) ∧
      (∀ i t, F.link.toPeriodOne.shadow i t ∉ openRoundDisc c r ∨
        G.link.toPeriodOne.shadow (e i) t ∉ openRoundDisc c r →
        G.link.toPeriodOne.curve (e i) t = F.link.toPeriodOne.curve i t) ∧
      (∀ d, Diagram.coordPairL (F.dartPoint d) ∉ openRoundDisc c r →
        (∃! d', s.dart d d') ∧ ∀ d', s.dart d d' ↔ G.dartPoint d' = F.dartPoint d ∧
          Y.2.out d' = X.2.out d ∧ Y.1.isOver d' = X.1.isOver d) ∧
      (∀ j j', s.loop j j' ↔ (G.loop j' : Fin G.n) = e (F.loop j)) ∧
      (∀ j d', s.loopDart j d' ↔ G.comp d' = e (F.loop j)) ∧
      ∀ d j', s.dartLoop d j' ↔ (G.loop j' : Fin G.n) = e (F.comp d) := by
  obtain ⟨Φ, e, D₁, c, r, -, htr, hD₁, -, -, -, hfix, hmove, hs⟩ := hs
  obtain ⟨r', D, D', m, T, -, -, hT, hpiece, hdrawn, hkeep, hsame, hcurve, hdart⟩ :=
    htr.exists_sweptOut hD₁ hfix hmove hs
  exact ⟨_, r', D, D', m, e, hpiece, hdrawn.imp
    (fun ⟨V, V', h, hp⟩ => ⟨V, V', h, hp.mono hT⟩) id, hkeep, hsame, hcurve, hdart, hs.2⟩

end Knot
