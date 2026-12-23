/-
Adding far-away triangles to a polygonal link adds loops to its diagram.
-/
import Canon.Diagram.Polygonal
import Canon.Lemmas.Diagram.Polygon
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Adding unknotted, unlinked components to a polygonal link

If a code is the diagram of a polygonal link, the code with one more loop is the diagram of the
link with one more polygon: a flat triangle whose shadow lies to the right of the shadows of all
the other polygons.  The triangle is put in front of the family, so that the old polygon `j`
becomes the polygon `j + 1` and no index has to be recast.

* `Diagram.shiftedTriangle R`: the triangle with vertices `(R, 0, 0)`, `(R + 1, 0, 0)`, `(R, 1, 0)`.
* `Diagram.consTriangle R v`: the family `v` with this triangle in front.
* `Diagram.PD.IsDiagramOfPolygons.consTriangle`: its diagram has one more loop.
* `Diagram.PD.IsDiagramOfPolygons.exists_add_loops`: any number of loops may be added to the
  diagram of a polygonal link.
-/

open Set

namespace Diagram

variable {k : ℕ} {m : Fin k → ℕ}

/-- The flat triangle with vertices `(R, 0, 0)`, `(R + 1, 0, 0)`, `(R, 1, 0)`. -/
def shiftedTriangle (R : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[R, 0, 0], !₂[R + 1, 0, 0], !₂[R, 1, 0]]

/-- No two distinct points of `shiftedTriangle R` have the same shadow. -/
theorem shiftedTriangle_shadow (R : ℝ) (i i' : Fin 3) (s s' : ℝ) (hs : s ∈ Ico (0 : ℝ) 1)
    (hs' : s' ∈ Ico (0 : ℝ) 1)
    (h0 : Knot.polygonPath (shiftedTriangle R) (i, s) 0 =
      Knot.polygonPath (shiftedTriangle R) (i', s') 0)
    (h1 : Knot.polygonPath (shiftedTriangle R) (i, s) 1 =
      Knot.polygonPath (shiftedTriangle R) (i', s') 1) :
    i = i' ∧ s = s' := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hs0', hs1'⟩ := hs'
  simp only [Knot.polygonPath, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at h0 h1
  fin_cases i <;> fin_cases i' <;> simp [shiftedTriangle] at h0 h1 <;>
    first
    | exact ⟨rfl, by linarith⟩
    | (exfalso; linarith)

/-- The first coordinates of the points of `shiftedTriangle R` are at least `R`. -/
theorem le_shiftedTriangle_apply_zero (R : ℝ) (i : Fin 3) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    R ≤ Knot.polygonPath (shiftedTriangle R) (i, s) 0 := by
  obtain ⟨hs0, hs1⟩ := hs
  simp only [Knot.polygonPath, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  fin_cases i <;> simp [shiftedTriangle] <;> linarith

/-- The first coordinates of the points of a polygon are smaller than every strict upper bound of
the first coordinates of its vertices. -/
theorem polygonPoint_apply_zero_lt {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
    {R : ℝ} (hR : ∀ j i, v j i 0 < R) (p : (Σ j : Fin k, Fin (m j + 1)) × ℝ)
    (hp : p.2 ∈ Ico (0 : ℝ) 1) : polygonPoint v p 0 < R := by
  obtain ⟨⟨j, i⟩, s⟩ := p
  obtain ⟨hs0, hs1⟩ : 0 ≤ s ∧ s < 1 := hp
  rw [polygonPoint_apply]
  nlinarith [hR j i, hR j (i + 1), mul_pos (sub_pos.2 hs1) (sub_pos.2 (hR j i)),
    mul_nonneg hs0 (sub_pos.2 (hR j (i + 1))).le]

/-- The first coordinates of the vertices of finitely many polygons are bounded. -/
theorem exists_forall_apply_zero_lt (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)) :
    ∃ R : ℝ, ∀ j i, v j i 0 < R := by
  refine ⟨∑ p : Σ j : Fin k, Fin (m j + 1), |v p.1 p.2 0| + 1, fun j i => ?_⟩
  have h1 : |v j i 0| ≤ ∑ p : Σ j : Fin k, Fin (m j + 1), |v p.1 p.2 0| :=
    Finset.single_le_sum (f := fun p : Σ j : Fin k, Fin (m j + 1) => |v p.1 p.2 0|)
      (fun p _ => abs_nonneg _) (Finset.mem_univ ⟨j, i⟩)
  linarith [le_abs_self (v j i 0)]

/-- The family of vertex lists `v` with the triangle `shiftedTriangle R` put in front: the list
`0` is the triangle, the list `j + 1` is the old list `j`. -/
def consTriangle (R : ℝ) (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)) :
    (j : Fin (k + 1)) → Fin ((Fin.cases 2 m j : ℕ) + 1) → EuclideanSpace ℝ (Fin 3) :=
  Fin.cases (shiftedTriangle R) v

/-- The edge `e` of the old family as an edge of the family with a triangle in front. -/
def succEdge (e : Σ j : Fin k, Fin (m j + 1)) :
    Σ j : Fin (k + 1), Fin ((Fin.cases 2 m j : ℕ) + 1) :=
  ⟨Fin.succ e.1, e.2⟩

/-- Distinct edges of the old family stay distinct. -/
theorem succEdge_injective : Function.Injective (succEdge (m := m)) := by
  rintro ⟨j, i⟩ ⟨j', i'⟩ h
  obtain rfl : j = j' := Fin.succ_injective _ (congrArg Sigma.fst h)
  have hi : i = i' := eq_of_heq (Sigma.mk.inj h).2
  rw [hi]

/-- Every edge of the family with a triangle in front is an edge of the triangle or an edge of
the old family. -/
theorem forall_edge_consTriangle
    {P : (Σ j : Fin (k + 1), Fin ((Fin.cases 2 m j : ℕ) + 1)) → Prop}
    (h0 : ∀ i : Fin 3, P ⟨0, i⟩) (hs : ∀ e : Σ j : Fin k, Fin (m j + 1), P (succEdge e)) :
    ∀ e, P e := by
  rintro ⟨j, i⟩
  induction j using Fin.cases with
  | zero => exact h0 i
  | succ j => exact hs ⟨j, i⟩

namespace PD

variable {D : PD} {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}

/-- If a code is the diagram of a polygonal link, the code with one more loop is the diagram of
the link with one more polygon, a flat triangle to the right of all the others. -/
theorem IsDiagramOfPolygons.consTriangle (h : D.IsDiagramOfPolygons v) {R : ℝ}
    (hR : ∀ j i, v j i 0 < R) :
    ({ D with loops := D.loops + 1 } : PD).IsDiagramOfPolygons (consTriangle R v) := by
  obtain ⟨hinj, a, b, ε, hab, hc, hall, hd, hl⟩ := h
  -- two points with the same shadow are equal or lie on the old polygons
  have key : ∀ (e f : Σ j : Fin (k + 1), Fin ((Fin.cases 2 m j : ℕ) + 1)) (s t : ℝ),
      s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 →
      polygonShadow (polygonPoint (Diagram.consTriangle R v) (e, s)) =
        polygonShadow (polygonPoint (Diagram.consTriangle R v) (f, t)) →
      (e = f ∧ s = t) ∨ ∃ e₀ f₀, e = succEdge e₀ ∧ f = succEdge f₀ := by
    intro e f s t hs ht
    revert e f
    refine forall_edge_consTriangle (fun i => ?_) (fun e => ?_) <;>
      refine forall_edge_consTriangle (fun i' => ?_) (fun f => ?_) <;> intro hst
    · obtain ⟨rfl, rfl⟩ := shiftedTriangle_shadow R i i' s t hs ht (congrArg Prod.fst hst)
        (congrArg Prod.snd hst)
      exact Or.inl ⟨rfl, rfl⟩
    · exact absurd (congrArg Prod.fst hst) (ne_of_gt <|
        (polygonPoint_apply_zero_lt hR (f, t) ht).trans_le (le_shiftedTriangle_apply_zero R i hs))
    · exact absurd (congrArg Prod.fst hst) (ne_of_lt <|
        (polygonPoint_apply_zero_lt hR (e, s) hs).trans_le (le_shiftedTriangle_apply_zero R i' ht))
    · exact Or.inr ⟨e, f, rfl, rfl⟩
  -- the passage on which a dart lies
  have hdp : ∀ d, dartPassage (fun c => (succEdge (a c).1, (a c).2))
      (fun c => (succEdge (b c).1, (b c).2)) d =
      (succEdge (dartPassage a b d).1, (dartPassage a b d).2) := by
    intro d
    unfold dartPassage
    split_ifs <;> rfl
  -- the places of the passages on a polygon
  have hS : ∀ j : Fin k,
      polygonPlace '' {p : (Σ j : Fin (k + 1), Fin ((Fin.cases 2 m j : ℕ) + 1)) × ℝ |
        (∃ c, p = (succEdge (a c).1, (a c).2) ∨ p = (succEdge (b c).1, (b c).2)) ∧
          p.1.1 = Fin.succ j} =
      polygonPlace '' {p | (∃ c, p = a c ∨ p = b c) ∧ p.1.1 = j} := by
    intro j
    ext x
    constructor
    · rintro ⟨p, ⟨⟨c, rfl | rfl⟩, hj⟩, rfl⟩
      · exact ⟨a c, ⟨⟨c, Or.inl rfl⟩, Fin.succ_injective _ hj⟩, rfl⟩
      · exact ⟨b c, ⟨⟨c, Or.inr rfl⟩, Fin.succ_injective _ hj⟩, rfl⟩
    · rintro ⟨p, ⟨⟨c, rfl | rfl⟩, hj⟩, rfl⟩
      · exact ⟨_, ⟨⟨c, Or.inl rfl⟩, congrArg Fin.succ hj⟩, rfl⟩
      · exact ⟨_, ⟨⟨c, Or.inr rfl⟩, congrArg Fin.succ hj⟩, rfl⟩
  refine ⟨?_, fun c => (succEdge (a c).1, (a c).2), fun c => (succEdge (b c).1, (b c).2), ε,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨e, s⟩ ⟨-, hs⟩ ⟨f, t⟩ ⟨-, ht⟩ hst
    rcases key e f s t hs ht (congrArg polygonShadow hst) with ⟨rfl, rfl⟩ | ⟨e₀, f₀, rfl, rfl⟩
    · rfl
    · have := hinj (x₁ := (e₀, s)) ⟨mem_univ _, hs⟩ (x₂ := (f₀, t)) ⟨mem_univ _, ht⟩ hst
      rw [Prod.mk.injEq] at this
      rw [this.1, this.2]
  · have hΨ : Function.Injective fun p : (Σ j : Fin k, Fin (m j + 1)) × ℝ => (succEdge p.1, p.2) :=
      fun p q hpq => Prod.ext (succEdge_injective (congrArg Prod.fst hpq :))
        (congrArg Prod.snd hpq :)
    intro x y hxy
    apply hab
    apply hΨ
    rcases x with c | c <;> rcases y with c' | c' <;> exact hxy
  · exact hc
  · rintro ⟨e, s⟩ ⟨-, hs⟩ ⟨f, t⟩ ⟨-, ht⟩ hne hst
    rcases key e f s t hs ht hst with ⟨rfl, rfl⟩ | ⟨e₀, f₀, rfl, rfl⟩
    · exact absurd rfl hne
    · obtain ⟨c, hc' | hc'⟩ := hall (e₀, s) ⟨mem_univ _, hs⟩ (f₀, t) ⟨mem_univ _, ht⟩
        (fun h => hne (by rw [Prod.mk.injEq] at h; rw [h.1, h.2])) hst
      · exact ⟨c, Or.inl ⟨congrArg (fun p => (succEdge p.1, p.2)) hc'.1,
          congrArg (fun p => (succEdge p.1, p.2)) hc'.2⟩⟩
      · exact ⟨c, Or.inr ⟨congrArg (fun p => (succEdge p.1, p.2)) hc'.1,
          congrArg (fun p => (succEdge p.1, p.2)) hc'.2⟩⟩
  · intro d
    obtain ⟨h1, h2, h3⟩ := hd d
    refine ⟨?_, h2, ?_⟩
    · rw [hdp, hdp]
      exact congrArg Fin.succ h1
    · rw [hdp, hdp]
      rw [← hS] at h3
      exact h3
  · change D.loops + 1 = _
    rw [Fin.card_filter_univ_succ, if_pos fun c => ⟨Fin.succ_ne_zero _, Fin.succ_ne_zero _⟩, hl]
    congr 1
    refine congrArg Finset.card (Finset.filter_congr fun j _ => forall_congr' fun c =>
      and_congr (not_congr ?_) (not_congr ?_))
    exacts [Fin.succ_inj.symm, Fin.succ_inj.symm]

/-- Any number of loops may be added to the diagram of a polygonal link: the new code is the
diagram of the link together with as many flat triangles, far away from the link and from each
other. -/
theorem IsDiagramOfPolygons.exists_add_loops (h : D.IsDiagramOfPolygons v) (l : ℕ) :
    ∃ (k' : ℕ) (m' : Fin k' → ℕ)
      (v' : (j : Fin k') → Fin (m' j + 1) → EuclideanSpace ℝ (Fin 3)),
      ({ D with loops := D.loops + l } : PD).IsDiagramOfPolygons v' := by
  induction l with
  | zero => exact ⟨k, m, v, h⟩
  | succ l ih =>
    obtain ⟨k', m', v', h'⟩ := ih
    obtain ⟨R, hR⟩ := exists_forall_apply_zero_lt v'
    exact ⟨k' + 1, Fin.cases 2 m', Diagram.consTriangle R v', h'.consTriangle hR⟩

end PD

end Diagram
