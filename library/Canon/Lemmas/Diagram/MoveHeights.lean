/-
Plane diagrams that differ on layered arcs inside a round disc have the same link.
-/
import Canon.Lemmas.Analysis.CircleArcs
import Canon.Lemmas.Diagram.LocalIsotopy
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneIsotopyLink
import Canon.Lemmas.Diagram.PlaneLift

/-!
# Diagrams that differ on layered arcs in a disc

Let two plane diagrams agree outside a closed round disc, which meets both of them in the same
finitely many arcs.  Suppose that in both diagrams the arcs are layered: whenever two different
arcs cross, the arc with the smaller index passes over, and along each arc that crosses itself the
branch passed first is the overcrossing at every self-crossing, or the undercrossing at every
self-crossing.  Then the two diagrams are vertical projections of isotopic links.

The links are built with a common height function which is monotone along each arc and puts the
arcs on different levels; the isotopy is the straight-line isotopy over the disc of
`Diagram.exists_family_of_eq_off_convex_of_height`.  The Reidemeister moves on plane diagrams are
the cases of one, two and three arcs.

## Main definitions

* `Diagram.PlaneDiagram.IsLayeredMove D D' c r comp lo hi down`: the diagrams `D` and `D'` differ
  on the layered arcs `[lo κ, hi κ]` of the circles `comp κ` in the disc.

## Main results

* `Diagram.PlaneDiagram.IsLayeredMove.exists_family`: the two diagrams are projections of links
  that are joined by a family of links along straight lines.
* `Diagram.PlaneDiagram.IsLayeredMove.isDiagramOf_iff`: the two diagrams are diagrams of the same
  links.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- The choice of overcrossings is invariant under shifts of the parameter by integer multiples of
the period. -/
theorem isOver_add_int_mul (D : PlaneDiagram n) (i : Fin n) (s : ℝ) (k : ℤ) :
    D.IsOver i (s + k * (2 * Real.pi)) ↔ D.IsOver i s := by
  have hper : Function.Periodic (D.IsOver i) (2 * Real.pi) := fun t =>
    propext (D.isOver_periodic i t)
  exact Iff.of_eq (hper.int_mul k s)

/-- Shifting both parameters by integer multiples of the period does not change whether two
parameter points are the same. -/
theorem sameParam_add_int_mul {i j : Fin n} {s t : ℝ} (k l : ℤ) :
    SameParam i j (s + k * (2 * Real.pi)) (t + l * (2 * Real.pi)) ↔ SameParam i j s t := by
  constructor
  · rintro ⟨rfl, m, hm⟩
    exact ⟨rfl, m - k + l, by push_cast; linarith⟩
  · rintro ⟨rfl, m, hm⟩
    exact ⟨rfl, m + k - l, by push_cast; linarith⟩

/-- The plane diagrams `D` and `D'` differ on layered arcs in the closed disc with centre `c` and
radius `r`.  Finitely many arcs of the circles are given: the arc `κ` is the arc `[lo κ, hi κ]`, of
length less than `2π`, of the circle `comp κ`, and different arcs of one circle are disjoint.  The
disc meets both diagrams exactly in these arcs, the diagrams agree outside the arcs, and both are
layered in the same way: where two different arcs cross, the arc with the smaller index is the
overcrossing; and where the arc `κ` crosses itself, the branch passed first is the overcrossing
exactly if `down κ` holds. -/
structure IsLayeredMove (D D' : PlaneDiagram n) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) {q : ℕ}
    (comp : Fin q → Fin n) (lo hi : Fin q → ℝ) (down : Fin q → Prop) : Prop where
  /-- The arcs are not empty. -/
  lo_le_hi : ∀ κ, lo κ ≤ hi κ
  /-- Each arc is shorter than the circle. -/
  hi_lt : ∀ κ, hi κ < lo κ + 2 * Real.pi
  /-- Different arcs of one circle are disjoint. -/
  notMem : ∀ κ μ, κ ≠ μ → comp κ = comp μ → ∀ u ∈ Set.Icc (lo κ) (hi κ), ∀ k : ℤ,
    u + k * (2 * Real.pi) ∉ Set.Icc (lo μ) (hi μ)
  /-- Outside the arcs the two diagrams have the same curves and the same overcrossings. -/
  eq_off : ∀ j u,
    (¬ ∃ κ, comp κ = j ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (lo κ) (hi κ)) →
      D' j u = D j u ∧ (D'.IsOver j u ↔ D.IsOver j u)
  /-- The disc meets the first diagram exactly in the arcs. -/
  mem_iff : ∀ j u, D j u ∈ Metric.closedBall c r ↔
    ∃ κ, comp κ = j ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (lo κ) (hi κ)
  /-- The disc meets the second diagram exactly in the arcs. -/
  mem_iff' : ∀ j u, D' j u ∈ Metric.closedBall c r ↔
    ∃ κ, comp κ = j ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (lo κ) (hi κ)
  /-- In the first diagram an arc passes over the arcs with a larger index. -/
  isOver : ∀ κ μ, κ < μ → ∀ u ∈ Set.Icc (lo κ) (hi κ), ∀ v ∈ Set.Icc (lo μ) (hi μ),
    D (comp κ) u = D (comp μ) v → D.IsOver (comp κ) u
  /-- In the second diagram an arc passes over the arcs with a larger index. -/
  isOver' : ∀ κ μ, κ < μ → ∀ u ∈ Set.Icc (lo κ) (hi κ), ∀ v ∈ Set.Icc (lo μ) (hi μ),
    D' (comp κ) u = D' (comp μ) v → D'.IsOver (comp κ) u
  /-- Where an arc of the first diagram crosses itself, the branch passed first is the overcrossing
  exactly if the arc runs downwards. -/
  isOver_iff : ∀ κ, ∀ u ∈ Set.Icc (lo κ) (hi κ), ∀ v ∈ Set.Icc (lo κ) (hi κ), u < v →
    D (comp κ) u = D (comp κ) v → (D.IsOver (comp κ) u ↔ down κ)
  /-- Where an arc of the second diagram crosses itself, the branch passed first is the
  overcrossing exactly if the arc runs downwards. -/
  isOver_iff' : ∀ κ, ∀ u ∈ Set.Icc (lo κ) (hi κ), ∀ v ∈ Set.Icc (lo κ) (hi κ), u < v →
    D' (comp κ) u = D' (comp κ) v → (D'.IsOver (comp κ) u ↔ down κ)

/-- The relation is symmetric in the two diagrams. -/
theorem IsLayeredMove.symm {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {q : ℕ} {comp : Fin q → Fin n} {lo hi : Fin q → ℝ} {down : Fin q → Prop}
    (h : D.IsLayeredMove D' c r comp lo hi down) : D'.IsLayeredMove D c r comp lo hi down :=
  ⟨h.lo_le_hi, h.hi_lt, h.notMem,
    fun j u hu => ⟨(h.eq_off j u hu).1.symm, (h.eq_off j u hu).2.symm⟩, h.mem_iff', h.mem_iff,
    h.isOver', h.isOver, h.isOver_iff', h.isOver_iff⟩

/-- **Diagrams that differ on layered arcs in a disc are projections of links joined by straight
lines.**  They are the vertical projections of two links in a smooth family of links in which
every point runs along a segment. -/
theorem IsLayeredMove.exists_family {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {q : ℕ} {comp : Fin q → Fin n} {lo hi : Fin q → ℝ} {down : Fin q → Prop}
    (h : D.IsLayeredMove D' c r comp lo hi down) :
    ∃ G : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) ∧ D.IsProjectionOf (G 0) ∧
        D'.IsProjectionOf (G 1) ∧
        ∀ u i t, vertProj (G u i t) ∈ segment ℝ (D i t) (D' i t) := by
  classical
  obtain ⟨hlo, hhi, hdisj, hoff, hD, hD', hcross, hcross', hself, hself'⟩ := h
  -- the points of the circles on the arcs
  set C : Fin n → ℝ → Prop := fun j u =>
    ∃ κ, comp κ = j ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (lo κ) (hi κ) with hC
  have hCmem : ∀ κ, ∀ u ∈ Set.Icc (lo κ) (hi κ), C (comp κ) u := fun κ u hu =>
    ⟨κ, rfl, 0, by simpa using hu⟩
  -- heights for the crossings of `D` outside the arcs
  obtain ⟨z₀, hz₀s, hz₀p, hz₀⟩ := D.exists_height
  set Q : Fin n → Set ℝ := fun j =>
    {u | (∃ i t, D j u = D i t ∧ ¬ SameParam j i u t) ∧ ¬ C j u} with hQ
  have hQfin : ∀ j, (Q j ∩ Set.Ico 0 (2 * Real.pi)).Finite := by
    intro j
    refine (D.finite_crossingParams.preimage (f := fun s : ℝ => (j, s))
      (fun s _ s' _ hss => (Prod.mk.inj hss).2)).subset ?_
    rintro u ⟨⟨hu, -⟩, hmem⟩
    exact ⟨hmem, hu⟩
  have hQper : ∀ j, ∀ u ∈ Q j, ∀ k : ℤ, u + k * (2 * Real.pi) ∈ Q j := by
    rintro j u ⟨⟨i, t, hut, hne⟩, hnC⟩ k
    refine ⟨⟨i, t, ?_, ?_⟩, ?_⟩
    · rw [(D.periodic j).int_mul k u]
      exact hut
    · intro hsame
      apply hne
      have := (sameParam_add_int_mul k 0).1 (by simpa using hsame)
      exact this
    · rintro ⟨κ, hκ, l, hl⟩
      exact hnC ⟨κ, hκ, k + l, by push_cast; rw [show u + (↑k + ↑l) * (2 * Real.pi) =
        u + k * (2 * Real.pi) + l * (2 * Real.pi) by ring]; exact hl⟩
  -- heights that are monotone on the arcs and put the arcs on different levels
  obtain ⟨z, hzs, hzp, hzQ, hzd, hzl, hzm⟩ := CircleArc.exists_layered_height z₀ hz₀s hz₀p comp
    lo hi (fun κ => -(κ : ℝ)) down hlo hhi hdisj Q hQfin hQper
    (fun κ u hu hmem => hu.2 (hCmem κ u hmem))
  have hlevel : ∀ κ μ : Fin q, κ < μ → ∀ u ∈ Set.Icc (lo κ) (hi κ), ∀ v ∈ Set.Icc (lo μ) (hi μ),
      z (comp μ) v < z (comp κ) u := by
    intro κ μ hκμ u hu v hv
    have h1 := abs_le.1 (hzl κ u hu)
    have h2 := abs_le.1 (hzl μ v hv)
    have h3 : (κ : ℝ) + 1 ≤ (μ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.1 hκμ)
    linarith [h1.1, h2.2]
  -- the heights are larger on the overcrossing at every crossing of both diagrams
  have legal : ∀ E : PlaneDiagram n,
      (∀ j u, ¬ C j u → E j u = D j u ∧ (E.IsOver j u ↔ D.IsOver j u)) →
      (∀ j u, E j u ∈ Metric.closedBall c r ↔ C j u) →
      (∀ κ μ, κ < μ → ∀ u ∈ Set.Icc (lo κ) (hi κ), ∀ v ∈ Set.Icc (lo μ) (hi μ),
        E (comp κ) u = E (comp μ) v → E.IsOver (comp κ) u) →
      (∀ κ, ∀ u ∈ Set.Icc (lo κ) (hi κ), ∀ v ∈ Set.Icc (lo κ) (hi κ), u < v →
        E (comp κ) u = E (comp κ) v → (E.IsOver (comp κ) u ↔ down κ)) →
      ∀ i j s t, E i s = E j t → ¬ SameParam i j s t → (E.IsOver i s ↔ z j t < z i s) := by
    intro E hEoff hE hEcross hEself
    -- crossings of two points of the arcs
    have harcs : ∀ κ μ, ∀ u ∈ Set.Icc (lo κ) (hi κ), ∀ v ∈ Set.Icc (lo μ) (hi μ),
        E (comp κ) u = E (comp μ) v → ¬ SameParam (comp κ) (comp μ) u v →
        (E.IsOver (comp κ) u ↔ z (comp μ) v < z (comp κ) u) := by
      intro κ μ u hu v hv huv hne
      have hne' : ¬ SameParam (comp μ) (comp κ) v u := fun h => hne h.symm
      rcases lt_trichotomy κ μ with hlt | rfl | hgt
      · exact iff_of_true (hEcross κ μ hlt u hu v hv huv) (hlevel κ μ hlt u hu v hv)
      · rcases lt_trichotomy u v with h1 | rfl | h1
        · rw [hEself κ u hu v hv h1 huv]
          constructor
          · intro hd
            exact (hzm κ u hu v hv h1).1 hd
          · intro hlt
            by_contra hd
            exact absurd ((hzm κ u hu v hv h1).2 hd) (not_lt.2 hlt.le)
        · exact absurd (SameParam.refl _ _) hne
        · rw [E.isOver_xor huv hne, hEself κ v hv u hu h1 huv.symm]
          constructor
          · intro hd
            exact (hzm κ v hv u hu h1).2 hd
          · intro hlt hd
            exact absurd ((hzm κ v hv u hu h1).1 hd) (not_lt.2 hlt.le)
      · have ho : E.IsOver (comp μ) v := hEcross μ κ hgt v hv u hu huv.symm
        exact iff_of_false (fun h => (E.isOver_xor huv hne).1 h ho)
          (not_lt.2 (hlevel μ κ hgt v hv u hu).le)
    intro i j s t hst hne
    by_cases hCs : C i s
    · have hCt : C j t := by
        rw [← hE, ← hst, hE]
        exact hCs
      obtain ⟨κ, rfl, k, hk⟩ := hCs
      obtain ⟨μ, rfl, l, hl⟩ := hCt
      have key := harcs κ μ _ hk _ hl
        (by rw [(E.periodic _).int_mul k s, (E.periodic _).int_mul l t]; exact hst)
        (fun h => hne ((sameParam_add_int_mul k l).1 h))
      rwa [E.isOver_add_int_mul, (hzp _).int_mul k s, (hzp _).int_mul l t] at key
    · have hCt : ¬ C j t := by
        rw [← hE, ← hst, hE]
        exact hCs
      have hne' : ¬ SameParam j i t s := fun h => hne h.symm
      have hst' : D i s = D j t := by
        rw [← (hEoff i s hCs).1, ← (hEoff j t hCt).1]
        exact hst
      rw [(hEoff i s hCs).2, hzQ i s ⟨⟨j, t, hst', hne⟩, hCs⟩,
        hzQ j t ⟨⟨i, s, hst'.symm, hne'⟩, hCt⟩]
      by_cases ho : D.IsOver i s
      · have ho' : ¬ D.IsOver j t := (D.isOver_xor hst' hne).1 ho
        rw [(hz₀ i s ⟨j, t, hst', hne⟩).1 ho, (hz₀ j t ⟨i, s, hst'.symm, hne'⟩).2 ho']
        simp [ho]
      · have ho' : D.IsOver j t := by
          by_contra hc
          exact ho ((D.isOver_xor hst' hne).2 hc)
        rw [(hz₀ i s ⟨j, t, hst', hne⟩).2 ho, (hz₀ j t ⟨i, s, hst'.symm, hne'⟩).1 ho']
        simp [ho]
  -- the two links with the common height function
  obtain ⟨L, hL, hLz⟩ := D.exists_isProjectionOf_of_height z hzs hzp
    (legal D (fun j u _ => ⟨rfl, Iff.rfl⟩) hD hcross hself)
  obtain ⟨L', hL', hLz'⟩ := D'.exists_isProjectionOf_of_height z hzs hzp
    (legal D' hoff hD' hcross' hself')
  suffices hG : ∃ G : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) ∧ G 0 = L ∧ G 1 = L' ∧
        ∀ u i t, G u i t ∈ segment ℝ (L i t) (L' i t) by
    obtain ⟨G, hG, rfl, rfl, hmove⟩ := hG
    refine ⟨G, hG, hL, hL', fun u i t => ?_⟩
    obtain ⟨a, b, ha, hb, hab, h⟩ := hmove u i t
    obtain rfl : a = 1 - b := by linarith
    exact ⟨1 - b, b, ha, hb, hab, by rw [← h, vertProj_combo, hL.1, hL'.1]⟩
  refine exists_family_of_eq_off_convex_of_height L L' (Metric.closedBall c r)
    (convex_closedBall c r) (fun j => {u | C j u}) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j
    have : {u | C j u} = D j ⁻¹' Metric.closedBall c r := by
      ext u
      exact (hD j u).symm
    rw [this]
    exact Metric.isClosed_closedBall.preimage (D.contDiff j).continuous
  · intro j u hu
    refine eq_of_vertProj_eq_of_height_eq ?_ ?_
    · rw [← hL.1, ← hL'.1]
      exact (hoff j u hu).1
    · rw [hLz, hLz']
  · intro _ j _ u _ hu _
    rw [← hL.1, hD]
    exact hu
  · intro j u hu
    rw [← hL.1, ← hL'.1, hD, hD']
    exact ⟨hu, hu⟩
  · intro j u
    rw [hLz, hLz']
  · rintro i j s t ⟨κ, rfl, k, hk⟩ ⟨μ, rfl, l, hl⟩ hst
    rw [hLz, hLz, ← (hzp _).int_mul k s, ← (hzp _).int_mul l t] at hst
    have hκμ : κ = μ := by
      rcases lt_trichotomy κ μ with hlt | h | hgt
      · exact absurd hst (hlevel κ μ hlt _ hk _ hl).ne'
      · exact h
      · exact absurd hst (hlevel μ κ hgt _ hl _ hk).ne
    subst hκμ
    refine ⟨rfl, l - k, ?_⟩
    have heq : s + k * (2 * Real.pi) = t + l * (2 * Real.pi) := by
      rcases lt_trichotomy (s + k * (2 * Real.pi)) (t + l * (2 * Real.pi)) with h1 | h | h1
      · by_cases hd : down κ
        · exact absurd hst ((hzm κ _ hk _ hl h1).1 hd).ne'
        · exact absurd hst ((hzm κ _ hk _ hl h1).2 hd).ne
      · exact h
      · by_cases hd : down κ
        · exact absurd hst ((hzm κ _ hl _ hk h1).1 hd).ne
        · exact absurd hst ((hzm κ _ hl _ hk h1).2 hd).ne'
    push_cast
    linarith
  · rintro j u ⟨κ, rfl, hk⟩
    have : (fun x => L (comp κ) x 2) = z (comp κ) := funext fun x => hLz (comp κ) x
    rw [this]
    exact hzd κ u hk

/-- **Diagrams that differ on layered arcs in a disc are diagrams of the same links.** -/
theorem IsLayeredMove.isDiagramOf_iff {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} {q : ℕ} {comp : Fin q → Fin n} {lo hi : Fin q → ℝ} {down : Fin q → Prop}
    (h : D.IsLayeredMove D' c r comp lo hi down)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    D.IsDiagramOf L ↔ D'.IsDiagramOf L := by
  obtain ⟨G, hG, h1, h2, -⟩ := h.exists_family
  have h12 : (G 0).IsotopicB (G 1) :=
    ⟨G, fun i => Knot.Link.contMDiff_prod_iff_contDiff.2 (hG i), rfl, rfl⟩
  rw [h1.isDiagramOf_iff_isotopic, h2.isDiagramOf_iff_isotopic]
  exact ⟨fun h => h.trans h12, fun h => h.trans h12.symm⟩

end PlaneDiagram

end Diagram
