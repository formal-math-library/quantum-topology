/-
Reidemeister moves on plane diagrams do not change the link.
-/
import Canon.Diagram.PlaneMoves
import Canon.Lemmas.Diagram.MoveCrossings
import Canon.Lemmas.Diagram.MoveHeights
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Diagram.PlaneMoveRelations
import Canon.Lemmas.Diagram.PlaneNatural

/-!
# Reidemeister moves do not change the link

The easy direction of Reidemeister's theorem for plane diagrams: if a plane diagram `D'` is
obtained from a plane diagram `D` by a Reidemeister move, then the links in `ℝ³` with the diagram
`D` are the links with the diagram `D'`.  An isotopy of the plane keeps the links of a diagram up
to the numbering of their components.  Together this gives: two links with Reidemeister equivalent
diagrams are isotopic after a relabelling of the components, and two knots with Reidemeister
equivalent diagrams are isotopic.

Each move changes the diagram on one, two or three layered arcs inside a round disc, so the
statements are cases of `Diagram.PlaneDiagram.IsLayeredMove.isDiagramOf_iff`.

## Main results

* `Diagram.PlaneDiagram.AddsKink.isLayeredMove`, `AddsBigon.isLayeredMove`,
  `SlidesTriangle.isLayeredMove`: the three local changes, on one, two and three layered arcs.
* `Diagram.PlaneDiagram.AddsKink.isDiagramOf_iff`, `AddsBigon.isDiagramOf_iff`,
  `SlidesTriangle.isDiagramOf_iff`: the three local changes keep the links of a diagram.
* `Diagram.PlaneDiagram.IsReidemeisterMove.exists_family`: a Reidemeister move is made by a family
  of links along straight lines.
* `Diagram.PlaneDiagram.IsReidemeisterMove.isDiagramOf_iff`: it keeps the links of a diagram.
* `Diagram.PlaneDiagram.ReidemeisterEquivalent.exists_isDiagramOf_iff`: so does a sequence of moves
  and plane isotopies, up to the numbering of the components.
* `Diagram.PlaneDiagram.ReidemeisterEquivalent.equivalent`,
  `OrientedReidemeisterEquivalent.equivalent`, `OrientedReidemeisterEquivalentWithin.equivalent`:
  links with Reidemeister equivalent diagrams are equivalent as oriented links.
* `Diagram.PlaneDiagram.ReidemeisterEquivalent.isotopic`,
  `OrientedReidemeisterEquivalent.isotopic`, `OrientedReidemeisterEquivalentWithin.isotopic`:
  knots with Reidemeister equivalent diagrams are isotopic.
-/

open scoped Manifold ContDiff

open Set

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- Two parameters of an arc without double points that have the same image are equal. -/
theorem eq_of_arcSelfMeet_eq_empty {D : PlaneDiagram n} {i : Fin n} {a b u v : ℝ}
    (h : D.arcSelfMeet i a b = ∅) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : D i u = D i v) :
    u = v := by
  rcases lt_trichotomy u v with h1 | h1 | h1
  · have hmem : (u, v) ∈ D.arcSelfMeet i a b := ⟨hu, hv, h1, huv⟩
    rw [h] at hmem
    exact absurd hmem (notMem_empty _)
  · exact h1
  · have hmem : (v, u) ∈ D.arcSelfMeet i a b := ⟨hv, hu, h1, huv.symm⟩
    rw [h] at hmem
    exact absurd hmem (notMem_empty _)

/-- A point of the circles with the same image as a parameter of an arc without double points,
and lying on this arc, is the point of that parameter. -/
theorem OnArc.sameParam_of_apply_eq {D : PlaneDiagram n} {i l : Fin n} {a b u t : ℝ}
    (h : D.arcSelfMeet i a b = ∅) (hu : u ∈ Icc a b) (ht : OnArc i a b l t)
    (hut : D i u = D l t) : SameParam i l u t := by
  obtain ⟨v, hv, hsame⟩ := ht.exists_sameParam
  have huv : u = v := eq_of_arcSelfMeet_eq_empty h hu hv (hut.trans (D.apply_eq_of_sameParam hsame))
  rw [huv]
  exact hsame.symm

/-! ### The first move -/

/-- **Adding a kink changes one layered arc.**  The arc runs downwards exactly if the branch passed
first is the overcrossing of the kink. -/
theorem AddsKink.isLayeredMove {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {i : Fin n} {a b s t : ℝ} (h : AddsKink D D' c r i a b s t) :
    D.IsLayeredMove D' c r (fun _ : Fin 1 => i) (fun _ => a) (fun _ => b)
      (fun _ => D'.IsOver i s) := by
  have hab := h.left_lt_right
  have hlt := h.lt_add_two_pi
  obtain ⟨⟨hoff, hD, hD'⟩, hs, hs'⟩ := h
  have hC : ∀ l u, (∃ _ : Fin 1, i = l ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Icc a b) ↔
      OnArc i a b l u := fun l u =>
    ⟨fun ⟨_, h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨0, h1.symm, h2⟩⟩
  refine ⟨fun _ => hab.le, fun _ => hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro κ μ hne
    exact absurd (Subsingleton.elim κ μ) hne
  · intro l u hu
    exact hoff l u fun hin => hu ((hC l u).2 hin.onArc)
  · intro l u
    rw [hC]
    exact hD.1 l u
  · intro l u
    rw [hC]
    exact hD'.1 l u
  · intro κ μ hκμ
    exact absurd hκμ (by rw [Subsingleton.elim κ μ]; exact lt_irrefl _)
  · intro κ μ hκμ
    exact absurd hκμ (by rw [Subsingleton.elim κ μ]; exact lt_irrefl _)
  · intro κ u hu v hv huv heq
    exact absurd (eq_of_arcSelfMeet_eq_empty hs hu hv heq) huv.ne
  · intro κ u hu v hv huv heq
    have hmem : (u, v) ∈ D'.arcSelfMeet i a b := ⟨hu, hv, huv, heq⟩
    rw [hs'] at hmem
    have hus : u = s := congrArg Prod.fst (mem_singleton_iff.1 hmem)
    rw [hus]

/-- **Adding a kink does not change the link.**  If the diagram `D'` is the diagram `D` with a
kink added, then the links with the diagram `D` are the links with the diagram `D'`. -/
theorem AddsKink.isDiagramOf_iff {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {i : Fin n} {a b s t : ℝ} (h : AddsKink D D' c r i a b s t)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    D.IsDiagramOf L ↔ D'.IsDiagramOf L :=
  h.isLayeredMove.isDiagramOf_iff L

/-- **The first Reidemeister move does not change the link.** -/
theorem IsOmega1.isDiagramOf_iff {D D' : PlaneDiagram n} (h : D.IsOmega1 D')
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    D.IsDiagramOf L ↔ D'.IsDiagramOf L := by
  rcases h with ⟨c, r, i, a, b, s, t, h⟩ | ⟨c, r, i, a, b, s, t, h⟩
  · exact h.isDiagramOf_iff L
  · exact (h.isDiagramOf_iff L).symm

/-! ### The second move -/

/-- **Pushing one strand over another changes two layered arcs.** -/
theorem AddsBigon.isLayeredMove {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ} (h : AddsBigon D D' c r i j a b a' b' p q) :
    D.IsLayeredMove D' c r ![i, j] ![a, a'] ![b, b'] (fun _ => True) := by
  obtain ⟨⟨hoff, hD, hD'⟩, hs1, hs2, hm, hs1', hs2', hm', hpq, ho1, ho2⟩ := h
  have hp : p ∈ D'.arcMeet i a b j a' b' := by
    rw [hm']
    exact mem_insert _ _
  have hC : ∀ l u, (∃ κ : Fin 2, ![i, j] κ = l ∧
      ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Icc (![a, a'] κ) (![b, b'] κ)) ↔
        (OnArc i a b l u ∨ OnArc j a' b' l u) := by
    intro l u
    rw [Fin.exists_fin_two]
    exact or_congr ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
      ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two]
    exact ⟨hp.1.1.trans hp.1.2, hp.2.1.1.trans hp.2.1.2⟩
  · rw [Fin.forall_fin_two]
    exact ⟨lt_add_two_pi_of_arcSelfMeet_eq_empty hs1, lt_add_two_pi_of_arcSelfMeet_eq_empty hs2⟩
  · intro κ μ hne hc u hu k hk
    fin_cases κ <;> fin_cases μ
    · exact hne rfl
    · have hc' : i = j := hc
      have hmem : (u, u + k * (2 * Real.pi)) ∈ D.arcMeet i a b j a' b' :=
        ⟨hu, hk, by rw [← hc']; exact ((D.periodic i).int_mul k u).symm⟩
      rw [hm] at hmem
      exact hmem
    · have hc' : j = i := hc
      have hmem : (u + k * (2 * Real.pi), u) ∈ D.arcMeet i a b j a' b' :=
        ⟨hk, hu, by rw [hc']; exact (D.periodic i).int_mul k u⟩
      rw [hm] at hmem
      exact hmem
    · exact hne rfl
  · intro l u hu
    exact hoff l u fun hin => hu ((hC l u).2 (hin.imp InArc.onArc InArc.onArc))
  · intro l u
    rw [hC]
    exact hD.1 l u
  · intro l u
    rw [hC]
    exact hD'.1 l u
  · intro κ μ hκμ u hu v hv huv
    fin_cases κ <;> fin_cases μ
    · exact absurd hκμ (lt_irrefl _)
    · have hmem : (u, v) ∈ D.arcMeet i a b j a' b' := ⟨hu, hv, huv⟩
      rw [hm] at hmem
      exact absurd hmem (notMem_empty _)
    · exact absurd hκμ (by decide)
    · exact absurd hκμ (lt_irrefl _)
  · intro κ μ hκμ u hu v hv huv
    fin_cases κ <;> fin_cases μ
    · exact absurd hκμ (lt_irrefl _)
    · have hmem : (u, v) ∈ D'.arcMeet i a b j a' b' := ⟨hu, hv, huv⟩
      rw [hm'] at hmem
      rcases hmem with h1 | h1
      · have hup : u = p.1 := congrArg Prod.fst h1
        show D'.IsOver i u
        rw [hup]
        exact ho1
      · have huq : u = q.1 := congrArg Prod.fst (mem_singleton_iff.1 h1)
        show D'.IsOver i u
        rw [huq]
        exact ho2
    · exact absurd hκμ (by decide)
    · exact absurd hκμ (lt_irrefl _)
  · intro κ u hu v hv huv heq
    fin_cases κ
    · exact absurd (eq_of_arcSelfMeet_eq_empty hs1 hu hv heq) huv.ne
    · exact absurd (eq_of_arcSelfMeet_eq_empty hs2 hu hv heq) huv.ne
  · intro κ u hu v hv huv heq
    fin_cases κ
    · exact absurd (eq_of_arcSelfMeet_eq_empty hs1' hu hv heq) huv.ne
    · exact absurd (eq_of_arcSelfMeet_eq_empty hs2' hu hv heq) huv.ne

/-- **Pushing one strand over another does not change the link.**  If the diagram `D'` is the
diagram `D` with one strand pushed over another, then the links with the diagram `D` are the
links with the diagram `D'`. -/
theorem AddsBigon.isDiagramOf_iff {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ} (h : AddsBigon D D' c r i j a b a' b' p q)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    D.IsDiagramOf L ↔ D'.IsDiagramOf L :=
  h.isLayeredMove.isDiagramOf_iff L

/-- **The second Reidemeister move does not change the link.** -/
theorem IsOmega2.isDiagramOf_iff {D D' : PlaneDiagram n} (h : D.IsOmega2 D')
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    D.IsDiagramOf L ↔ D'.IsDiagramOf L := by
  rcases h with ⟨c, r, i, j, a, b, a', b', p, q, h⟩ | ⟨c, r, i, j, a, b, a', b', p, q, h⟩
  · exact h.isDiagramOf_iff L
  · exact (h.isDiagramOf_iff L).symm

/-! ### The third move -/

/-- In a triangle whose top arc meets the other two arcs at different parameters, no two of the
three arcs have a common point of the circles. -/
theorem IsTriangle.disjoint_arcs {D : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {i j k : Fin n} {a b a' b' a'' b'' : ℝ} {x y z : ℝ × ℝ}
    (h : D.IsTriangle c r i j k a b a' b' a'' b'' x y z) (hxy : x.1 ≠ y.1) :
    (i = j → ∀ u ∈ Icc a b, ∀ m : ℤ, u + m * (2 * Real.pi) ∉ Icc a' b') ∧
      (i = k → ∀ u ∈ Icc a b, ∀ m : ℤ, u + m * (2 * Real.pi) ∉ Icc a'' b'') ∧
      (j = k → ∀ u ∈ Icc a' b', ∀ m : ℤ, u + m * (2 * Real.pi) ∉ Icc a'' b'') := by
  obtain ⟨hmeet, hs1, hs2, hs3, hmx, hmy, hmz, hox, hoy, hoz⟩ := h
  -- the other branch through a point of the disc lies on one of the three arcs
  have hother : ∀ l t l' t', D l t = D l' t' →
      (OnArc i a b l t ∨ OnArc j a' b' l t ∨ OnArc k a'' b'' l t) →
      (OnArc i a b l' t' ∨ OnArc j a' b' l' t' ∨ OnArc k a'' b'' l' t') := by
    intro l t l' t' heq hC
    have h1 : D l t ∈ Metric.closedBall c r := (hmeet.1 l t).2 hC
    rw [heq] at h1
    exact (hmeet.1 l' t').1 h1
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl u hu m hv
    have hper : D i u = D i (u + m * (2 * Real.pi)) := ((D.periodic i).int_mul m u).symm
    have hx : (u, u + m * (2 * Real.pi)) ∈ D.arcMeet i a b i a' b' := ⟨hu, hv, hper⟩
    rw [hmx] at hx
    have hx1 : x.1 = u := by rw [← mem_singleton_iff.1 hx]
    rw [hx1] at hox
    obtain ⟨l, t, hut, hne⟩ := D.isOver_crossing hox
    rcases hother i u l t hut (Or.inl (onArc_of_mem hu)) with hC | hC | hC
    · exact hne (hC.sameParam_of_apply_eq hs1 hu hut)
    · have h2 := hC.sameParam_of_apply_eq hs2 hv (hper.symm.trans hut)
      exact hne ((sameParam_add_int_mul m 0).1 (by simpa using h2))
    · obtain ⟨v, hv', hsame⟩ := hC.exists_sameParam
      have hy : (u, v) ∈ D.arcMeet i a b k a'' b'' :=
        ⟨hu, hv', hut.trans (D.apply_eq_of_sameParam hsame)⟩
      rw [hmy] at hy
      exact hxy (by rw [hx1, ← mem_singleton_iff.1 hy])
  · rintro rfl u hu m hv
    have hper : D i u = D i (u + m * (2 * Real.pi)) := ((D.periodic i).int_mul m u).symm
    have hy : (u, u + m * (2 * Real.pi)) ∈ D.arcMeet i a b i a'' b'' := ⟨hu, hv, hper⟩
    rw [hmy] at hy
    have hy1 : y.1 = u := by rw [← mem_singleton_iff.1 hy]
    rw [hy1] at hoy
    obtain ⟨l, t, hut, hne⟩ := D.isOver_crossing hoy
    rcases hother i u l t hut (Or.inl (onArc_of_mem hu)) with hC | hC | hC
    · exact hne (hC.sameParam_of_apply_eq hs1 hu hut)
    · obtain ⟨v, hv', hsame⟩ := hC.exists_sameParam
      have hx : (u, v) ∈ D.arcMeet i a b j a' b' :=
        ⟨hu, hv', hut.trans (D.apply_eq_of_sameParam hsame)⟩
      rw [hmx] at hx
      exact hxy (by rw [hy1, ← mem_singleton_iff.1 hx])
    · have h2 := hC.sameParam_of_apply_eq hs3 hv (hper.symm.trans hut)
      exact hne ((sameParam_add_int_mul m 0).1 (by simpa using h2))
  · rintro rfl u hu m hv
    have hper : D j u = D j (u + m * (2 * Real.pi)) := ((D.periodic j).int_mul m u).symm
    have hz : (u, u + m * (2 * Real.pi)) ∈ D.arcMeet j a' b' j a'' b'' := ⟨hu, hv, hper⟩
    rw [hmz] at hz
    have hz1 : z.1 = u := by rw [← mem_singleton_iff.1 hz]
    rw [hz1] at hoz
    obtain ⟨l, t, hut, hne⟩ := D.isOver_crossing hoz
    rcases hother j u l t hut (Or.inr (Or.inl (onArc_of_mem hu))) with hC | hC | hC
    · obtain ⟨v, hv', hsame⟩ := hC.exists_sameParam
      have hvu : D i v = D j u := ((D.apply_eq_of_sameParam hsame).symm.trans hut.symm)
      have hx : (v, u) ∈ D.arcMeet i a b j a' b' := ⟨hv', hu, hvu⟩
      have hy : (v, u + m * (2 * Real.pi)) ∈ D.arcMeet i a b j a'' b'' :=
        ⟨hv', hv, hvu.trans hper⟩
      rw [hmx] at hx
      rw [hmy] at hy
      exact hxy (by rw [← mem_singleton_iff.1 hx, ← mem_singleton_iff.1 hy])
    · exact hne (hC.sameParam_of_apply_eq hs2 hu hut)
    · have h2 := hC.sameParam_of_apply_eq hs3 hv (hper.symm.trans hut)
      exact hne ((sameParam_add_int_mul m 0).1 (by simpa using h2))

/-- **Moving a strand across a crossing changes three layered arcs.** -/
theorem SlidesTriangle.isLayeredMove {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} {i j k : Fin n} {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    D.IsLayeredMove D' c r ![i, j, k] ![a, a', a''] ![b, b', b''] (fun _ => True) := by
  obtain ⟨hoff, hT, hT', hf1, -, -⟩ := h
  have hxy : x.1 ≠ y.1 := by
    rcases hf1 with h1 | h1
    · exact h1.1.ne
    · exact h1.1.ne'
  obtain ⟨hd1, hd2, hd3⟩ := hT.disjoint_arcs hxy
  obtain ⟨hmeet, hs1, hs2, hs3, hmx, hmy, hmz, hox, hoy, hoz⟩ := hT
  obtain ⟨hmeet', hs1', hs2', hs3', hmx', hmy', hmz', hox', hoy', hoz'⟩ := hT'
  have hx : x ∈ D.arcMeet i a b j a' b' := by
    rw [hmx]
    exact mem_singleton _
  have hz : z ∈ D.arcMeet j a' b' k a'' b'' := by
    rw [hmz]
    exact mem_singleton _
  have hC : ∀ l u, (∃ κ : Fin 3, ![i, j, k] κ = l ∧
      ∃ m : ℤ, u + m * (2 * Real.pi) ∈ Icc (![a, a', a''] κ) (![b, b', b''] κ)) ↔
        (OnArc i a b l u ∨ OnArc j a' b' l u ∨ OnArc k a'' b'' l u) := by
    intro l u
    rw [Fin.exists_fin_succ, Fin.exists_fin_two]
    exact or_congr ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
      (or_congr ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
        ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩)
  have hback : ∀ (u : ℝ) (m : ℤ), u + m * (2 * Real.pi) + (-m : ℤ) * (2 * Real.pi) = u := by
    intro u m
    push_cast
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro κ
    fin_cases κ
    · exact hx.1.1.trans hx.1.2
    · exact hx.2.1.1.trans hx.2.1.2
    · exact hz.2.1.1.trans hz.2.1.2
  · intro κ
    fin_cases κ
    · exact lt_add_two_pi_of_arcSelfMeet_eq_empty hs1
    · exact lt_add_two_pi_of_arcSelfMeet_eq_empty hs2
    · exact lt_add_two_pi_of_arcSelfMeet_eq_empty hs3
  · intro κ μ hne hc u hu m hm
    fin_cases κ <;> fin_cases μ
    · exact hne rfl
    · exact hd1 hc u hu m hm
    · exact hd2 hc u hu m hm
    · exact hd1 hc.symm _ hm (-m) (by rw [hback]; exact hu)
    · exact hne rfl
    · exact hd3 hc u hu m hm
    · exact hd2 hc.symm _ hm (-m) (by rw [hback]; exact hu)
    · exact hd3 hc.symm _ hm (-m) (by rw [hback]; exact hu)
    · exact hne rfl
  · intro l u hu
    exact hoff l u (fun hin => hu ((hC l u).2 (Or.inl hin.onArc)))
      (fun hin => hu ((hC l u).2 (Or.inr (Or.inl hin.onArc))))
      (fun hin => hu ((hC l u).2 (Or.inr (Or.inr hin.onArc))))
  · intro l u
    rw [hC]
    exact hmeet.1 l u
  · intro l u
    rw [hC]
    exact hmeet'.1 l u
  · intro κ μ hκμ u hu v hv huv
    fin_cases κ <;> fin_cases μ
    · exact absurd hκμ (lt_irrefl _)
    · have hmem : (u, v) ∈ D.arcMeet i a b j a' b' := ⟨hu, hv, huv⟩
      rw [hmx] at hmem
      have hux : u = x.1 := congrArg Prod.fst (mem_singleton_iff.1 hmem)
      show D.IsOver i u
      rw [hux]
      exact hox
    · have hmem : (u, v) ∈ D.arcMeet i a b k a'' b'' := ⟨hu, hv, huv⟩
      rw [hmy] at hmem
      have huy : u = y.1 := congrArg Prod.fst (mem_singleton_iff.1 hmem)
      show D.IsOver i u
      rw [huy]
      exact hoy
    · exact absurd hκμ (by decide)
    · exact absurd hκμ (lt_irrefl _)
    · have hmem : (u, v) ∈ D.arcMeet j a' b' k a'' b'' := ⟨hu, hv, huv⟩
      rw [hmz] at hmem
      have huz : u = z.1 := congrArg Prod.fst (mem_singleton_iff.1 hmem)
      show D.IsOver j u
      rw [huz]
      exact hoz
    · exact absurd hκμ (by decide)
    · exact absurd hκμ (by decide)
    · exact absurd hκμ (lt_irrefl _)
  · intro κ μ hκμ u hu v hv huv
    fin_cases κ <;> fin_cases μ
    · exact absurd hκμ (lt_irrefl _)
    · have hmem : (u, v) ∈ D'.arcMeet i a b j a' b' := ⟨hu, hv, huv⟩
      rw [hmx'] at hmem
      have hux : u = x'.1 := congrArg Prod.fst (mem_singleton_iff.1 hmem)
      show D'.IsOver i u
      rw [hux]
      exact hox'
    · have hmem : (u, v) ∈ D'.arcMeet i a b k a'' b'' := ⟨hu, hv, huv⟩
      rw [hmy'] at hmem
      have huy : u = y'.1 := congrArg Prod.fst (mem_singleton_iff.1 hmem)
      show D'.IsOver i u
      rw [huy]
      exact hoy'
    · exact absurd hκμ (by decide)
    · exact absurd hκμ (lt_irrefl _)
    · have hmem : (u, v) ∈ D'.arcMeet j a' b' k a'' b'' := ⟨hu, hv, huv⟩
      rw [hmz'] at hmem
      have huz : u = z'.1 := congrArg Prod.fst (mem_singleton_iff.1 hmem)
      show D'.IsOver j u
      rw [huz]
      exact hoz'
    · exact absurd hκμ (by decide)
    · exact absurd hκμ (by decide)
    · exact absurd hκμ (lt_irrefl _)
  · intro κ u hu v hv huv heq
    fin_cases κ
    · exact absurd (eq_of_arcSelfMeet_eq_empty hs1 hu hv heq) huv.ne
    · exact absurd (eq_of_arcSelfMeet_eq_empty hs2 hu hv heq) huv.ne
    · exact absurd (eq_of_arcSelfMeet_eq_empty hs3 hu hv heq) huv.ne
  · intro κ u hu v hv huv heq
    fin_cases κ
    · exact absurd (eq_of_arcSelfMeet_eq_empty hs1' hu hv heq) huv.ne
    · exact absurd (eq_of_arcSelfMeet_eq_empty hs2' hu hv heq) huv.ne
    · exact absurd (eq_of_arcSelfMeet_eq_empty hs3' hu hv heq) huv.ne

/-- **Moving a strand across a crossing does not change the link.**  If the diagram `D'` is the
diagram `D` with a strand moved across a crossing, then the links with the diagram `D` are the
links with the diagram `D'`. -/
theorem SlidesTriangle.isDiagramOf_iff {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} {i j k : Fin n} {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    D.IsDiagramOf L ↔ D'.IsDiagramOf L :=
  h.isLayeredMove.isDiagramOf_iff L

/-- **The third Reidemeister move does not change the link.** -/
theorem IsOmega3.isDiagramOf_iff {D D' : PlaneDiagram n} (h : D.IsOmega3 D')
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    D.IsDiagramOf L ↔ D'.IsDiagramOf L := by
  obtain ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩ := h
  exact h.isDiagramOf_iff L

/-! ### Sequences of moves -/

/-- **A Reidemeister move is made by a family of links along straight lines.**  If two plane
diagrams differ by a Reidemeister move, they are the vertical projections of two links in a smooth
family of links in which every point runs along a segment. -/
theorem IsReidemeisterMove.exists_family {D D' : PlaneDiagram n} (h : D.IsReidemeisterMove D') :
    ∃ G : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) ∧ D.IsProjectionOf (G 0) ∧
        D'.IsProjectionOf (G 1) ∧
        ∀ u i t, vertProj (G u i t) ∈ segment ℝ (D i t) (D' i t) := by
  rcases h with (⟨c, r, i, a, b, s, t, h⟩ | ⟨c, r, i, a, b, s, t, h⟩) |
    (⟨c, r, i, j, a, b, a', b', p, q, h⟩ | ⟨c, r, i, j, a, b, a', b', p, q, h⟩) |
    ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩
  · exact h.isLayeredMove.exists_family
  · exact h.isLayeredMove.symm.exists_family
  · exact h.isLayeredMove.exists_family
  · exact h.isLayeredMove.symm.exists_family
  · exact h.isLayeredMove.exists_family

/-- **A Reidemeister move does not change the link.**  If two plane diagrams differ by a
Reidemeister move, then the links with the first diagram are the links with the second. -/
theorem IsReidemeisterMove.isDiagramOf_iff {D D' : PlaneDiagram n} (h : D.IsReidemeisterMove D')
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    D.IsDiagramOf L ↔ D'.IsDiagramOf L := by
  rcases h with h | h | h
  · exact h.isDiagramOf_iff L
  · exact h.isDiagramOf_iff L
  · exact h.isDiagramOf_iff L

/-! ### Sequences of moves and plane isotopies

An isotopy of the plane may carry the components of a diagram onto those of the other diagram in
any order, so the links of plane isotopic diagrams agree up to the numbering of their components;
for knots they agree. -/

/-- **Plane isotopic diagrams have the same links**, up to the numbering of the components: there
is a permutation `σ` such that the links with the diagram `D` are the links whose relabelling by
`σ` has the diagram `D'`. -/
theorem PlaneIsotopic.exists_isDiagramOf_iff {D D' : PlaneDiagram n} (h : D.PlaneIsotopic D') :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        D.IsDiagramOf L ↔ D'.IsDiagramOf (L.reindex σ) := by
  obtain ⟨σ, h⟩ := h
  refine ⟨σ, fun L => ⟨fun hL => h.isDiagramOf (hL.reindex σ), fun hL => ?_⟩⟩
  have h1 := (h.symm.isDiagramOf hL).reindex σ⁻¹
  rwa [reindex_reindex, Knot.Link.reindex_reindex, mul_inv_cancel, reindex_one,
    Knot.Link.reindex_one] at h1

/-- **Plane isotopy does not change the knot of a diagram.**  If the plane diagram `D` with one
component is plane isotopic to `D'` and `D` is a diagram of the knot `K` in `ℝ³`, then `D'` is a
diagram of `K`. -/
theorem PlaneIsotopic.isDiagramOf {D D' : PlaneDiagram 1} (h : D.PlaneIsotopic D')
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : D.IsDiagramOf K) : D'.IsDiagramOf K :=
  h.numberedIsotopic.isDiagramOf hK

/-- A relation generated by the isotopies of the plane and by steps that do not change the links
of a diagram keeps the links of a diagram up to the numbering of the components. -/
theorem exists_isDiagramOf_iff_of_eqvGen {r : PlaneDiagram n → PlaneDiagram n → Prop}
    (hr : ∀ E E' : PlaneDiagram n, r E E' →
      ∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        E.IsDiagramOf L ↔ E'.IsDiagramOf L)
    {D D' : PlaneDiagram n}
    (h : Relation.EqvGen (fun E E' : PlaneDiagram n => E.PlaneIsotopic E' ∨ r E E') D D') :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        D.IsDiagramOf L ↔ D'.IsDiagramOf (L.reindex σ) := by
  induction h with
  | rel E E' hstep =>
    rcases hstep with h1 | h1
    · exact h1.exists_isDiagramOf_iff
    · exact ⟨1, fun L => hr E E' h1 L⟩
  | refl E => exact ⟨1, fun L => Iff.rfl⟩
  | symm E E' _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨σ⁻¹, fun L => ?_⟩
    have h1 := hσ (L.reindex σ⁻¹)
    rw [Knot.Link.reindex_reindex, inv_mul_cancel, Knot.Link.reindex_one] at h1
    exact h1.symm
  | trans E E' E'' _ _ ih ih' =>
    obtain ⟨σ, hσ⟩ := ih
    obtain ⟨τ, hτ⟩ := ih'
    exact ⟨σ * τ, fun L => (hσ L).trans (hτ _)⟩

/-- **Reidemeister equivalent diagrams have the same links**, up to the numbering of the
components.  If the plane diagrams `D` and `D'` can be transformed into each other by isotopies of
the plane and Reidemeister moves, then there is a permutation `σ` such that the links with the
diagram `D` are the links whose relabelling by `σ` has the diagram `D'`. -/
theorem ReidemeisterEquivalent.exists_isDiagramOf_iff {D D' : PlaneDiagram n}
    (h : D.ReidemeisterEquivalent D') :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        D.IsDiagramOf L ↔ D'.IsDiagramOf (L.reindex σ) :=
  exists_isDiagramOf_iff_of_eqvGen (fun _ _ hm L => hm.isDiagramOf_iff L) h

/-- **The easy direction of Reidemeister's theorem.**  Two links in `ℝ³` with plane diagrams that
can be transformed into each other by isotopies of the plane and Reidemeister moves are equivalent
as oriented links: they are isotopic after a relabelling of the components. -/
theorem ReidemeisterEquivalent.equivalent {D D' : PlaneDiagram n} (h : D.ReidemeisterEquivalent D')
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : D.IsDiagramOf L) (hL' : D'.IsDiagramOf L') : L.Equivalent L' := by
  obtain ⟨σ, hσ⟩ := h.exists_isDiagramOf_iff
  exact ⟨σ, ((hσ L).1 hL).isotopic hL'⟩

/-- **Reidemeister equivalent knot diagrams have the same knots.**  If the plane diagrams `D` and
`D'` with one component can be transformed into each other by isotopies of the plane and
Reidemeister moves, then the knots with the diagram `D` are the knots with the diagram `D'`. -/
theorem ReidemeisterEquivalent.isDiagramOf_iff {D D' : PlaneDiagram 1}
    (h : D.ReidemeisterEquivalent D')
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    D.IsDiagramOf K ↔ D'.IsDiagramOf K := by
  obtain ⟨σ, hσ⟩ := h.exists_isDiagramOf_iff
  have h1 := hσ K
  rwa [Subsingleton.elim σ 1, Knot.Link.reindex_one] at h1

/-- If the knot diagram `D` can be transformed into `D'` by isotopies of the plane and
Reidemeister moves, then every knot with the diagram `D` has the diagram `D'`. -/
theorem ReidemeisterEquivalent.isDiagramOf {D D' : PlaneDiagram 1}
    (h : D.ReidemeisterEquivalent D')
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : D.IsDiagramOf K) : D'.IsDiagramOf K :=
  (h.isDiagramOf_iff K).1 hK

/-- **The easy direction of Reidemeister's theorem for knots.**  Two knots in `ℝ³` with plane
diagrams that can be transformed into each other by isotopies of the plane and Reidemeister moves
are isotopic. -/
theorem ReidemeisterEquivalent.isotopic {D D' : PlaneDiagram 1} (h : D.ReidemeisterEquivalent D')
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : D.IsDiagramOf K) (hK' : D'.IsDiagramOf K') : K.IsotopicB K' :=
  (h.isDiagramOf hK).isotopic hK'

/-- Two links in `ℝ³` with plane diagrams that can be transformed into each other by isotopies of
the plane and Reidemeister moves of given oriented forms are equivalent as oriented links. -/
theorem OrientedReidemeisterEquivalentWithin.equivalent
    {S : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)} {D D' : PlaneDiagram n}
    (h : D.OrientedReidemeisterEquivalentWithin S D')
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : D.IsDiagramOf L) (hL' : D'.IsDiagramOf L') : L.Equivalent L' :=
  h.toReidemeisterEquivalent.equivalent hL hL'

/-- Two knots in `ℝ³` with plane diagrams that can be transformed into each other by isotopies of
the plane and Reidemeister moves of given oriented forms are isotopic. -/
theorem OrientedReidemeisterEquivalentWithin.isotopic
    {S : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)} {D D' : PlaneDiagram 1}
    (h : D.OrientedReidemeisterEquivalentWithin S D')
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : D.IsDiagramOf K) (hK' : D'.IsDiagramOf K') : K.IsotopicB K' :=
  h.toReidemeisterEquivalent.isotopic hK hK'

/-- Two links in `ℝ³` with plane diagrams that can be transformed into each other by isotopies of
the plane and Reidemeister moves of all oriented forms are equivalent as oriented links. -/
theorem OrientedReidemeisterEquivalent.equivalent {D D' : PlaneDiagram n}
    (h : D.OrientedReidemeisterEquivalent D')
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : D.IsDiagramOf L) (hL' : D'.IsDiagramOf L') : L.Equivalent L' :=
  h.toReidemeisterEquivalent.equivalent hL hL'

/-- Two knots in `ℝ³` with plane diagrams that can be transformed into each other by isotopies of
the plane and Reidemeister moves of all oriented forms are isotopic. -/
theorem OrientedReidemeisterEquivalent.isotopic {D D' : PlaneDiagram 1}
    (h : D.OrientedReidemeisterEquivalent D')
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : D.IsDiagramOf K) (hK' : D'.IsDiagramOf K') : K.IsotopicB K' :=
  h.toReidemeisterEquivalent.isotopic hK hK'

end PlaneDiagram

end Diagram
