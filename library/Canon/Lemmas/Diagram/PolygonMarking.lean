/-
The diagram of a polygonal link is a diagram of the roundings of the link.
-/
import Canon.Diagram.Polygonal
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.Polygon
import Canon.Lemmas.Diagram.PolygonLoop
import Canon.Lemmas.Diagram.PolygonStrands
import Canon.Lemmas.Diagram.PolygonUnique
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.MollifyAffine

/-!
# The diagram of a polygonal link and the roundings of the link

Let `a`, `b`, `ε` be the passages and directions that exhibit a code `D` as the diagram of the
polygons `v` (`Diagram.PD.IsDiagramOfPolygons`), and let `L` be a rounding of the polygons
(`Diagram.IsRounding`) that leaves the passages on its straight parts.  Then the shadow of `L` is
a plane diagram, and `D`, directed along the vertex lists, is its code: `D` is a diagram of the
smooth link `L` in the sense of `Diagram.PD.IsDiagramOf`.

* `Diagram.IsRounding.exists_passage_of_vertProj_eq`: the double points of the shadow of a
  rounding are the passages of the polygons.
* `Diagram.IsRounding.linearIndependent_vertProj_deriv`,
  `Diagram.IsRounding.sameParam_of_vertProj_eq`: the shadow of a rounding is in general position.
* `Diagram.IsRounding.isMarking`: the darts of `D`, placed at their passages, mark every plane
  diagram that is the projection of `L`.
* `Diagram.IsRounding.exists_presents`, `Diagram.IsRounding.exists_isDiagramOf`: the code `D` is
  read off the projection of `L`, and is a diagram of `L`.
* `Diagram.PD.IsDiagramOfPolygons.exists_isDiagramOf_of_isRounding`: the same for a code given
  with `Diagram.PD.IsDiagramOfPolygons` as a whole.

The other statements take the clauses of `Diagram.PD.IsDiagramOfPolygons` as separate hypotheses,
in the form in which they are obtained from it.
-/

open Set

open scoped Manifold ContDiff

namespace Diagram

variable {k : ℕ} {m : Fin k → ℕ}

/-- The determinant of the shadows of two multiples of edge vectors is the product of the factors
and of the turn of the two edges. -/
theorem planeDet_vertProj_smul_edge (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))
    (e f : Σ j : Fin k, Fin (m j + 1)) (x y : ℝ) :
    planeDet (vertProj (x • (v e.1 (e.2 + 1) - v e.1 e.2)))
      (vertProj (y • (v f.1 (f.2 + 1) - v f.1 f.2))) = x * y * polygonTurn v e f := by
  simp only [planeDet, vertProj, polygonTurn, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- The place of a position on an edge has this position as its fractional part. -/
theorem fract_polygonPlace {p : (Σ j : Fin k, Fin (m j + 1)) × ℝ} (hp : p.2 ∈ Ico (0 : ℝ) 1) :
    Int.fract (polygonPlace p) = p.2 := by
  unfold polygonPlace
  rw [Int.fract_natCast_add, Int.fract_eq_self.2 ⟨hp.1, hp.2⟩]

/-- At the place of a position on an edge the polygon runs through this edge. -/
theorem polygonEdgeAt_polygonPlace {p : (Σ j : Fin k, Fin (m j + 1)) × ℝ}
    (hp : p.2 ∈ Ico (0 : ℝ) 1) : polygonEdgeAt (m p.1.1) (polygonPlace p) = p.1.2 :=
  polygonEdgeAt_natCast_add p.1.2 hp

/-- Finitely many passages in the interior of their edges keep a distance from the vertices. -/
theorem exists_pos_forall_mem_Ioo {n : ℕ} {a b : Fin n → (Σ j : Fin k, Fin (m j + 1)) × ℝ}
    (ha : ∀ c, (a c).2 ∈ Ioo (0 : ℝ) 1) (hb : ∀ c, (b c).2 ∈ Ioo (0 : ℝ) 1) :
    ∃ r₀, 0 < r₀ ∧ ∀ r ≤ r₀, ∀ c,
      (a c).2 ∈ Ioo (2 * r) (1 - 2 * r) ∧ (b c).2 ∈ Ioo (2 * r) (1 - 2 * r) := by
  obtain ⟨x, hx, hxle⟩ := Knot.exists_pos_forall_le_of_finite
    (fun c : Fin n => min (min (a c).2 (1 - (a c).2)) (min (b c).2 (1 - (b c).2)))
    (fun c => lt_min (lt_min (ha c).1 (by linarith [(ha c).2]))
      (lt_min (hb c).1 (by linarith [(hb c).2])))
  refine ⟨x / 3, by positivity, fun r hr c => ?_⟩
  have h := hxle c
  have h1 := (le_min_iff.1 (le_min_iff.1 h).1)
  have h2 := (le_min_iff.1 (le_min_iff.1 h).2)
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

section Rounding

variable {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k} {r : ℝ}

/-- A rounding of a polygonal link is, at the place of a position on a straight part, at the
point of this position. -/
theorem IsRounding.apply_polygonPlace (hL : IsRounding v L r)
    {p : (Σ j : Fin k, Fin (m j + 1)) × ℝ} (hp : p.2 ∈ Icc r (1 - r)) :
    L p.1.1 (polygonAngle (m p.1.1) (polygonPlace p)) = polygonPoint v p := by
  have hp' : p.2 ∈ Ico (0 : ℝ) 1 := ⟨hL.pos.le.trans hp.1, by linarith [hp.2, hL.pos]⟩
  rw [hL.apply_eq_polygonPoint p.1.1 (by rw [fract_polygonPlace hp']; exact hp),
    polygonPosition_polygonPlace hp']

/-- The velocity of a rounding of a polygonal link at the place of a position on a straight
part. -/
theorem IsRounding.hasDerivAt_polygonPlace (hL : IsRounding v L r)
    {p : (Σ j : Fin k, Fin (m j + 1)) × ℝ} (hp : p.2 ∈ Ioo r (1 - r)) :
    HasDerivAt (L p.1.1)
      ((((m p.1.1 : ℝ) + 1) / (2 * Real.pi)) • (v p.1.1 (p.1.2 + 1) - v p.1.1 p.1.2))
      (polygonAngle (m p.1.1) (polygonPlace p)) := by
  have hp' : p.2 ∈ Ico (0 : ℝ) 1 := ⟨hL.pos.le.trans hp.1.le, by linarith [hp.2, hL.pos]⟩
  have h := hL.hasDerivAt p.1.1 (t := polygonPlace p) (by rw [fract_polygonPlace hp']; exact hp)
  rwa [polygonEdgeAt_polygonPlace hp'] at h

/-- Two times at which the shadow of a rounding passes through the same point of the plane, at
different positions, lie on the straight parts. -/
theorem IsRounding.fract_mem_of_vertProj_eq (hL : IsRounding v L r) {i j : Fin k} {s t : ℝ}
    (h : vertProj (L i (polygonAngle (m i) s)) = vertProj (L j (polygonAngle (m j) t)))
    (hne : polygonPosition m i s ≠ polygonPosition m j t) :
    Int.fract s ∈ Ioo (2 * r) (1 - 2 * r) ∧ Int.fract t ∈ Ioo (2 * r) (1 - 2 * r) :=
  ⟨hL.fract_mem i j s t h fun hs => hne (sameParam_polygonAngle_iff.1 hs),
    hL.fract_mem j i t s h.symm fun hs => hne (sameParam_polygonAngle_iff.1 hs).symm⟩

/-- Two different positions at which the shadow of a rounding passes through the same point of
the plane are two different points of the polygons with the same shadow. -/
theorem IsRounding.polygonShadow_eq_of_vertProj_eq (hL : IsRounding v L r) {i j : Fin k}
    {s t : ℝ}
    (h : vertProj (L i (polygonAngle (m i) s)) = vertProj (L j (polygonAngle (m j) t)))
    (hne : polygonPosition m i s ≠ polygonPosition m j t) :
    L i (polygonAngle (m i) s) = polygonPoint v (polygonPosition m i s) ∧
      L j (polygonAngle (m j) t) = polygonPoint v (polygonPosition m j t) ∧
      polygonShadow (polygonPoint v (polygonPosition m i s)) =
        polygonShadow (polygonPoint v (polygonPosition m j t)) := by
  obtain ⟨hs, ht⟩ := hL.fract_mem_of_vertProj_eq h hne
  have hr := hL.pos
  have e1 := hL.apply_eq_polygonPoint i (t := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have e2 := hL.apply_eq_polygonPoint j (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨e1, e2, ?_⟩
  rw [e1, e2] at h
  exact (polygonShadow_eq_iff_vertProj_eq _ _).2 h

variable {n : ℕ} {a b : Fin n → (Σ j : Fin k, Fin (m j + 1)) × ℝ}

/-- The double points of the shadow of a rounding of a polygonal link are the passages of the
polygons: two different positions at which the shadow passes through the same point of the plane
are the two passages of a crossing. -/
theorem IsRounding.exists_passage_of_vertProj_eq (hL : IsRounding v L r)
    (hsh : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ q ∈ univ ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
        ∃ c, (p = a c ∧ q = b c) ∨ (p = b c ∧ q = a c))
    {i j : Fin k} {s t : ℝ}
    (h : vertProj (L i (polygonAngle (m i) s)) = vertProj (L j (polygonAngle (m j) t)))
    (hne : polygonPosition m i s ≠ polygonPosition m j t) :
    ∃ c, (polygonPosition m i s = a c ∧ polygonPosition m j t = b c) ∨
      (polygonPosition m i s = b c ∧ polygonPosition m j t = a c) :=
  hsh _ (polygonPosition_mem i s) _ (polygonPosition_mem j t) hne
    (hL.polygonShadow_eq_of_vertProj_eq h hne).2.2

end Rounding

section Marking

variable {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k} {r : ℝ}
  {D : PD} {a b : Fin D.numCrossings → (Σ j : Fin k, Fin (m j + 1)) × ℝ}
  {ε : Fin D.numCrossings → ℤˣ}

/-- The shadow of a rounding of a polygonal link with a diagram crosses itself transversally:
at two different points of the circles with the same shadow the shadows of the velocities are
linearly independent. -/
theorem IsRounding.linearIndependent_vertProj_deriv (hL : IsRounding v L r)
    (hturn : ∀ c, polygonTurn v (a c).1 (b c).1 ≠ 0)
    (hsh : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ q ∈ univ ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
        ∃ c, (p = a c ∧ q = b c) ∨ (p = b c ∧ q = a c))
    {i j : Fin k} {θ φ : ℝ} (h : vertProj (L i θ) = vertProj (L j φ))
    (hne : ¬ SameParam i j θ φ) :
    LinearIndependent ℝ ![vertProj (deriv (L i) θ), vertProj (deriv (L j) φ)] := by
  obtain ⟨s, rfl⟩ : ∃ s, polygonAngle (m i) s = θ := ⟨_, polygonAngle_mul_div (m i) θ⟩
  obtain ⟨t, rfl⟩ : ∃ t, polygonAngle (m j) t = φ := ⟨_, polygonAngle_mul_div (m j) φ⟩
  have hne' : polygonPosition m i s ≠ polygonPosition m j t := fun e =>
    hne (sameParam_polygonAngle_iff.2 e)
  obtain ⟨hs, ht⟩ := hL.fract_mem_of_vertProj_eq h hne'
  have hr := hL.pos
  have d1 := (hL.hasDerivAt i (t := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).deriv
  have d2 := (hL.hasDerivAt j (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).deriv
  apply linearIndependent_of_planeDet_ne_zero
  rw [d1, d2]
  have hx : (0 : ℝ) < ((m i : ℝ) + 1) / (2 * Real.pi) := by positivity
  have hy : (0 : ℝ) < ((m j : ℝ) + 1) / (2 * Real.pi) := by positivity
  have key : planeDet
      (vertProj ((((m i : ℝ) + 1) / (2 * Real.pi)) •
        (v i (polygonEdgeAt (m i) s + 1) - v i (polygonEdgeAt (m i) s))))
      (vertProj ((((m j : ℝ) + 1) / (2 * Real.pi)) •
        (v j (polygonEdgeAt (m j) t + 1) - v j (polygonEdgeAt (m j) t)))) =
      ((m i : ℝ) + 1) / (2 * Real.pi) * (((m j : ℝ) + 1) / (2 * Real.pi)) *
        polygonTurn v (polygonPosition m i s).1 (polygonPosition m j t).1 :=
    planeDet_vertProj_smul_edge v ⟨i, polygonEdgeAt (m i) s⟩ ⟨j, polygonEdgeAt (m j) t⟩ _ _
  obtain ⟨c, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := hL.exists_passage_of_vertProj_eq hsh h hne'
  · rw [key, e1, e2]
    exact mul_ne_zero (mul_pos hx hy).ne' (hturn c)
  · rw [key, e1, e2, polygonTurn_swap]
    exact mul_ne_zero (mul_pos hx hy).ne' (neg_ne_zero.2 (hturn c))

/-- The shadow of a rounding of a polygonal link with a diagram has no triple point. -/
theorem IsRounding.sameParam_of_vertProj_eq (hL : IsRounding v L r)
    (hinj : Function.Injective (Sum.elim a b))
    (hsh : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ q ∈ univ ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
        ∃ c, (p = a c ∧ q = b c) ∨ (p = b c ∧ q = a c))
    {i j l : Fin k} {θ φ ψ : ℝ} (h : vertProj (L i θ) = vertProj (L j φ))
    (h' : vertProj (L j φ) = vertProj (L l ψ)) :
    SameParam i j θ φ ∨ SameParam j l φ ψ ∨ SameParam i l θ ψ := by
  obtain ⟨s, rfl⟩ : ∃ s, polygonAngle (m i) s = θ := ⟨_, polygonAngle_mul_div (m i) θ⟩
  obtain ⟨t, rfl⟩ : ∃ t, polygonAngle (m j) t = φ := ⟨_, polygonAngle_mul_div (m j) φ⟩
  obtain ⟨u, rfl⟩ : ∃ u, polygonAngle (m l) u = ψ := ⟨_, polygonAngle_mul_div (m l) ψ⟩
  by_contra hcon
  rw [not_or, not_or] at hcon
  obtain ⟨n1, n2, n3⟩ := hcon
  have p1 : polygonPosition m i s ≠ polygonPosition m j t := fun e =>
    n1 (sameParam_polygonAngle_iff.2 e)
  have p2 : polygonPosition m j t ≠ polygonPosition m l u := fun e =>
    n2 (sameParam_polygonAngle_iff.2 e)
  have p3 : polygonPosition m i s ≠ polygonPosition m l u := fun e =>
    n3 (sameParam_polygonAngle_iff.2 e)
  exact p2 (eq_of_polygonShadow_eq_of_ne hinj hsh (polygonPosition_mem i s)
    (polygonPosition_mem j t) (polygonPosition_mem l u) p1 p3
    (hL.polygonShadow_eq_of_vertProj_eq h p1).2.2
    (hL.polygonShadow_eq_of_vertProj_eq (h.trans h') p3).2.2)

/-- A time at which a plane diagram with the shadow of a rounding as its curves passes through
a crossing is the time of a passage of the polygons. -/
theorem IsRounding.exists_passage_of_mem_crossings (hL : IsRounding v L r)
    (hsh : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ q ∈ univ ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
        ∃ c, (p = a c ∧ q = b c) ∨ (p = b c ∧ q = a c))
    {P : PlaneDiagram k} (hP : ∀ i t, P i t = vertProj (L i t)) {i : Fin k} {s : ℝ}
    (h : P i (polygonAngle (m i) s) ∈ P.crossings) :
    ∃ c, polygonPosition m i s = a c ∨ polygonPosition m i s = b c := by
  obtain ⟨i', j', θ, φ, h1, h2, hne⟩ := h
  obtain ⟨j, ψ, hj, hnj⟩ : ∃ j ψ, P i (polygonAngle (m i) s) = P j ψ ∧
      ¬ SameParam i j (polygonAngle (m i) s) ψ := by
    by_cases hs : SameParam i i' (polygonAngle (m i) s) θ
    · exact ⟨j', φ, h2.symm, fun hs' => hne (hs.symm.trans hs')⟩
    · exact ⟨i', θ, h1.symm, hs⟩
  obtain ⟨t, rfl⟩ : ∃ t, polygonAngle (m j) t = ψ := ⟨_, polygonAngle_mul_div (m j) ψ⟩
  rw [hP, hP] at hj
  obtain ⟨c, ⟨e, -⟩ | ⟨e, -⟩⟩ := hL.exists_passage_of_vertProj_eq hsh hj
    fun e => hnj (sameParam_polygonAngle_iff.2 e)
  · exact ⟨c, Or.inl e⟩
  · exact ⟨c, Or.inr e⟩

/-- The directions of the darts of the diagram of a polygonal link form an orientation of the
code: a dart is directed out of its crossing when it leaves in the direction of the vertex list
of its polygon. -/
theorem exists_orientation_out_iff (hturn : ∀ c, polygonTurn v (a c).1 (b c).1 ≠ 0)
    (hedge : ∀ d, dartDirection v a b ε (D.edge d) = -dartDirection v a b ε d) :
    ∃ o : D.Orientation, ∀ d, o.out d = true ↔ dartDirection v a b ε d = 1 := by
  refine ⟨{ out := fun d => decide (dartDirection v a b ε d = 1)
            out_edge := ?_
            out_opp := ?_
            loopDir := fun _ => true }, fun d => decide_eq_true_iff⟩
  · intro d
    rw [hedge d]
    rcases dartDirection_eq_one_or (ε := ε) hturn d with h | h <;> simp [h]
  · intro d
    have hopp : dartDirection v a b ε (D.opp d) = -dartDirection v a b ε d :=
      dartDirection_add_two v a b ε d.1 d.2
    rw [hopp]
    rcases dartDirection_eq_one_or (ε := ε) hturn d with h | h <;> simp [h]

/-- The darts of the diagram of a polygonal link, placed at their passages, mark every plane
diagram that is the vertical projection of a rounding of the link which leaves the passages on
its straight parts: the dart `d` sits on the component of its polygon, at the parameter of the
place of its passage, and is directed out of its crossing when it leaves in the direction of the
vertex list. -/
theorem IsRounding.isMarking (hL : IsRounding v L r)
    (hinj : Function.Injective (Sum.elim a b))
    (hc : ∀ c, (a c).2 ∈ Ioo (0 : ℝ) 1 ∧ (b c).2 ∈ Ioo (0 : ℝ) 1 ∧
      polygonShadow (polygonPoint v (a c)) = polygonShadow (polygonPoint v (b c)) ∧
      polygonTurn v (a c).1 (b c).1 ≠ 0 ∧
      (D.oddOver c = true ↔ polygonPoint v (a c) 2 < polygonPoint v (b c) 2))
    (hsh : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ q ∈ univ ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
        ∃ c, (p = a c ∧ q = b c) ∨ (p = b c ∧ q = a c))
    (hedge : ∀ d, (dartPassage a b (D.edge d)).1.1 = (dartPassage a b d).1.1 ∧
      dartDirection v a b ε (D.edge d) = -dartDirection v a b ε d ∧
      IsNextOnCircle
        (polygonPlace '' {p | (∃ c, p = a c ∨ p = b c) ∧ p.1.1 = (dartPassage a b d).1.1})
        (m (dartPassage a b d).1.1 + 1) (dartDirection v a b ε d)
        (polygonPlace (dartPassage a b d)) (polygonPlace (dartPassage a b (D.edge d))))
    (hloops : D.loops =
      (Finset.univ.filter fun j : Fin k => ∀ c, (a c).1.1 ≠ j ∧ (b c).1.1 ≠ j).card)
    (hr : ∀ c, (a c).2 ∈ Ioo (2 * r) (1 - 2 * r) ∧ (b c).2 ∈ Ioo (2 * r) (1 - 2 * r))
    {P : PlaneDiagram k} (hP : P.IsProjectionOf L) {o : D.Orientation}
    (ho : ∀ d, o.out d = true ↔ dartDirection v a b ε d = 1) :
    D.IsMarking o P (fun d => (dartPassage a b d).1.1)
      (fun d => polygonAngle (m (dartPassage a b d).1.1) (polygonPlace (dartPassage a b d))) := by
  have hr0 := hL.pos
  have hmem_a : ∀ c, (a c).2 ∈ Ico (0 : ℝ) 1 := fun c => ⟨(hc c).1.1.le, (hc c).1.2⟩
  have hmem_b : ∀ c, (b c).2 ∈ Ico (0 : ℝ) 1 := fun c => ⟨(hc c).2.1.1.le, (hc c).2.1.2⟩
  -- the link at the passages
  have hqa : ∀ c, L (a c).1.1 (polygonAngle (m (a c).1.1) (polygonPlace (a c))) =
      polygonPoint v (a c) := fun c =>
    hL.apply_polygonPlace ⟨by linarith [(hr c).1.1], by linarith [(hr c).1.2]⟩
  have hqb : ∀ c, L (b c).1.1 (polygonAngle (m (b c).1.1) (polygonPlace (b c))) =
      polygonPoint v (b c) := fun c =>
    hL.apply_polygonPlace ⟨by linarith [(hr c).2.1], by linarith [(hr c).2.2]⟩
  -- the two passages of a crossing are a double point of the diagram
  have heq : ∀ c, P (a c).1.1 (polygonAngle (m (a c).1.1) (polygonPlace (a c))) =
      P (b c).1.1 (polygonAngle (m (b c).1.1) (polygonPlace (b c))) := by
    intro c
    rw [hP.1, hP.1, hqa, hqb]
    exact (polygonShadow_eq_iff_vertProj_eq _ _).1 (hc c).2.2.1
  have hab : ∀ c, a c ≠ b c := fun c e =>
    Sum.inl_ne_inr (hinj (a₁ := Sum.inl c) (a₂ := Sum.inr c) e)
  have hns : ∀ c, ¬ SameParam (a c).1.1 (b c).1.1
      (polygonAngle (m (a c).1.1) (polygonPlace (a c)))
      (polygonAngle (m (b c).1.1) (polygonPlace (b c))) := by
    intro c hs
    have e := sameParam_polygonAngle_iff.1 hs
    rw [polygonPosition_polygonPlace (hmem_a c), polygonPosition_polygonPlace (hmem_b c)] at e
    exact hab c e
  have hcross : ∀ c, P (a c).1.1 (polygonAngle (m (a c).1.1) (polygonPlace (a c))) ∈
      P.crossings := fun c => P.mem_crossings (heq c) (hns c)
  -- a time at which the diagram passes through a crossing is the time of a passage
  have hpass : ∀ i s, P i (polygonAngle (m i) s) ∈ P.crossings →
      ∃ c, polygonPosition m i s = a c ∨ polygonPosition m i s = b c := fun i s h =>
    hL.exists_passage_of_mem_crossings hsh hP.1 h
  have hderiv : ∀ i θ, deriv (P i) θ = vertProj (deriv (L i) θ) := by
    intro i θ
    have e : P i = fun t => vertProj (L i t) := funext (hP.1 i)
    rw [e]
    exact deriv_vertProj_comp ((L.contDiff i).differentiable (by simp) θ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the two darts of a strand sit at the same passage
    intro d
    have hopp : dartPassage a b (D.opp d) = dartPassage a b d := dartPassage_add_two a b d.1 d.2
    simp only [hopp, and_self]
  · -- the darts `0` and `1` sit at the two passages of the crossing
    intro c
    simp only [dartPassage_zero, dartPassage_one]
    exact ⟨heq c, hns c⟩
  · -- the overcrossing is the higher passage
    intro c
    simp only [dartPassage_one]
    rw [hP.2 _ _ _ _ (heq c).symm (fun hs => hns c hs.symm), hqa, hqb]
    exact (hc c).2.2.2.2
  · -- the directions of the darts `0` and `1` and the turn of the two edges
    intro c
    simp only [dartPassage_zero, dartPassage_one]
    have hx : (0 : ℝ) < ((m (a c).1.1 : ℝ) + 1) / (2 * Real.pi) := by positivity
    have hy : (0 : ℝ) < ((m (b c).1.1 : ℝ) + 1) / (2 * Real.pi) := by positivity
    rw [hderiv, hderiv,
      (hL.hasDerivAt_polygonPlace ⟨by linarith [(hr c).1.1], by linarith [(hr c).1.2]⟩).deriv,
      (hL.hasDerivAt_polygonPlace ⟨by linarith [(hr c).2.1], by linarith [(hr c).2.2]⟩).deriv,
      planeDet_vertProj_smul_edge v (a c).1 (b c).1, mul_pos_iff_of_pos_left (mul_pos hx hy),
      Bool.eq_iff_iff, ho, ho, dartDirection_zero, dartDirection_one]
    rcases lt_or_gt_of_ne (hc c).2.2.2.1 with hneg | hpos
    · have hs : SignType.sign (polygonTurn v (a c).1 (b c).1) = -1 := sign_neg hneg
      rw [hs]
      rcases Int.units_eq_one_or (ε c) with h | h <;> simp [h, not_lt.2 hneg.le]
    · have hs : SignType.sign (polygonTurn v (a c).1 (b c).1) = 1 := sign_pos hpos
      rw [hs]
      simp [hpos]
  · -- the crossings of the code are the crossings of the diagram
    simp only [dartPassage_zero]
    refine ⟨fun c _ => hcross c, ?_, ?_⟩
    · intro c _ c' _ hcc
      simp only at hcc
      rw [hP.1, hP.1, hqa, hqa, ← polygonShadow_eq_iff_vertProj_eq] at hcc
      by_contra hne
      have hne' : a c ≠ a c' := fun e =>
        hne (Sum.inl_injective (hinj (a₁ := Sum.inl c) (a₂ := Sum.inl c') e))
      obtain ⟨c'', ⟨-, e2⟩ | ⟨e1, -⟩⟩ :=
        hsh (a c) ⟨mem_univ _, hmem_a c⟩ (a c') ⟨mem_univ _, hmem_a c'⟩ hne' hcc
      · exact Sum.inl_ne_inr (hinj (a₁ := Sum.inl c') (a₂ := Sum.inr c'') e2)
      · exact Sum.inl_ne_inr (hinj (a₁ := Sum.inl c) (a₂ := Sum.inr c'') e1)
    · rintro p ⟨i, j, θ, φ, h1, h2, hne⟩
      obtain ⟨s, rfl⟩ : ∃ s, polygonAngle (m i) s = θ := ⟨_, polygonAngle_mul_div (m i) θ⟩
      obtain ⟨t, rfl⟩ : ∃ t, polygonAngle (m j) t = φ := ⟨_, polygonAngle_mul_div (m j) φ⟩
      have h12 : vertProj (L i (polygonAngle (m i) s)) =
          vertProj (L j (polygonAngle (m j) t)) := by
        rw [← hP.1, ← hP.1, h1, h2]
      have hne' : polygonPosition m i s ≠ polygonPosition m j t := fun e =>
        hne (sameParam_polygonAngle_iff.2 e)
      obtain ⟨e1, e2, -⟩ := hL.polygonShadow_eq_of_vertProj_eq h12 hne'
      obtain ⟨c, ⟨f1, -⟩ | ⟨-, f2⟩⟩ := hL.exists_passage_of_vertProj_eq hsh h12 hne'
      · refine ⟨c, mem_univ _, ?_⟩
        show P (a c).1.1 (polygonAngle (m (a c).1.1) (polygonPlace (a c))) = p
        rw [hP.1, hqa, ← f1, ← e1, ← hP.1, h1]
      · refine ⟨c, mem_univ _, ?_⟩
        show P (a c).1.1 (polygonAngle (m (a c).1.1) (polygonPlace (a c))) = p
        rw [hP.1, hqa, ← f2, ← e2, ← hP.1, h2]
  · -- the arcs of the code are the arcs of the diagram between consecutive crossings
    intro d hd
    have hdir : dartDirection v a b ε d = 1 := (ho d).1 hd
    obtain ⟨hcomp, -, z, hz, hnext⟩ := hedge d
    rw [hdir] at hz hnext
    have hT : (0 : ℝ) < (m (dartPassage a b d).1.1 : ℝ) + 1 := by positivity
    have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
    have hgap : 0 < polygonPlace (dartPassage a b (D.edge d)) +
        z * ((m (dartPassage a b d).1.1 : ℝ) + 1) - polygonPlace (dartPassage a b d) := by
      simpa using hz
    refine ⟨2 * Real.pi / ((m (dartPassage a b d).1.1 : ℝ) + 1) *
      (polygonPlace (dartPassage a b (D.edge d)) +
        z * ((m (dartPassage a b d).1.1 : ℝ) + 1) - polygonPlace (dartPassage a b d)),
      by positivity, ?_, ?_⟩
    · simp only [hcomp]
      refine ⟨rfl, -z, ?_⟩
      unfold polygonAngle
      push_cast
      field_simp
      ring
    · intro θ hθ hmem
      obtain ⟨τ, hτ⟩ : ∃ τ, τ = polygonPlace (dartPassage a b d) +
          θ * ((m (dartPassage a b d).1.1 : ℝ) + 1) / (2 * Real.pi) := ⟨_, rfl⟩
      have hang : polygonAngle (m (dartPassage a b d).1.1) (polygonPlace (dartPassage a b d)) +
          θ = polygonAngle (m (dartPassage a b d).1.1) τ := by
        rw [hτ]
        unfold polygonAngle
        field_simp
      simp only [hang] at hmem
      obtain ⟨c, hc'⟩ := hpass _ τ hmem
      obtain ⟨w, hw⟩ := exists_polygonPlace_polygonPosition (m := m) (dartPassage a b d).1.1 τ
      have hθ1 : 0 < θ * ((m (dartPassage a b d).1.1 : ℝ) + 1) / (2 * Real.pi) := by
        have := hθ.1
        positivity
      have hθ2 : θ * ((m (dartPassage a b d).1.1 : ℝ) + 1) / (2 * Real.pi) <
          polygonPlace (dartPassage a b (D.edge d)) +
            z * ((m (dartPassage a b d).1.1 : ℝ) + 1) - polygonPlace (dartPassage a b d) := by
        have := hθ.2
        rw [div_lt_iff₀ (by positivity)]
        rw [div_mul_eq_mul_div, lt_div_iff₀ hT] at this
        linarith
      refine hnext (polygonPlace (polygonPosition m (dartPassage a b d).1.1 τ))
        ⟨polygonPosition m (dartPassage a b d).1.1 τ, ⟨⟨c, hc'⟩, rfl⟩, rfl⟩ (-w) ⟨?_, ?_⟩
      · rw [hw, hτ]
        push_cast
        linarith
      · rw [hw, hτ]
        push_cast
        linarith
  · -- the loops of the code are the components of the diagram without crossings
    classical
    rw [hloops, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h t ht
      obtain ⟨s, rfl⟩ : ∃ s, polygonAngle (m i) s = t := ⟨_, polygonAngle_mul_div (m i) t⟩
      obtain ⟨c, e | e⟩ := hpass i s ht
      · exact (h c).1 (congrArg (fun p => p.1.1) e).symm
      · exact (h c).2 (congrArg (fun p => p.1.1) e).symm
    · intro h c
      constructor
      · rintro rfl
        exact h _ (hcross c)
      · rintro rfl
        exact h _ (by rw [← heq c]; exact hcross c)

/-- The diagram of a polygonal link is read off the vertical projection of every rounding of the
link that leaves the passages on its straight parts: the projection is a plane diagram, and the
code, directed along the vertex lists of the polygons, is its code. -/
theorem IsRounding.exists_presents (hL : IsRounding v L r)
    (hinj : Function.Injective (Sum.elim a b))
    (hc : ∀ c, (a c).2 ∈ Ioo (0 : ℝ) 1 ∧ (b c).2 ∈ Ioo (0 : ℝ) 1 ∧
      polygonShadow (polygonPoint v (a c)) = polygonShadow (polygonPoint v (b c)) ∧
      polygonTurn v (a c).1 (b c).1 ≠ 0 ∧
      (D.oddOver c = true ↔ polygonPoint v (a c) 2 < polygonPoint v (b c) 2))
    (hsh : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ q ∈ univ ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
        ∃ c, (p = a c ∧ q = b c) ∨ (p = b c ∧ q = a c))
    (hedge : ∀ d, (dartPassage a b (D.edge d)).1.1 = (dartPassage a b d).1.1 ∧
      dartDirection v a b ε (D.edge d) = -dartDirection v a b ε d ∧
      IsNextOnCircle
        (polygonPlace '' {p | (∃ c, p = a c ∨ p = b c) ∧ p.1.1 = (dartPassage a b d).1.1})
        (m (dartPassage a b d).1.1 + 1) (dartDirection v a b ε d)
        (polygonPlace (dartPassage a b d)) (polygonPlace (dartPassage a b (D.edge d))))
    (hloops : D.loops =
      (Finset.univ.filter fun j : Fin k => ∀ c, (a c).1.1 ≠ j ∧ (b c).1.1 ≠ j).card)
    (hr : ∀ c, (a c).2 ∈ Ioo (2 * r) (1 - 2 * r) ∧ (b c).2 ∈ Ioo (2 * r) (1 - 2 * r)) :
    ∃ (o : D.Orientation) (P : PlaneDiagram k),
      (∀ d, o.out d = true ↔ dartDirection v a b ε d = 1) ∧ P.IsProjectionOf L ∧
        D.Presents o P := by
  obtain ⟨o, ho⟩ := exists_orientation_out_iff (fun c => (hc c).2.2.2.1) fun d => (hedge d).2.1
  have htrans : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → ¬ SameParam i j s t →
      LinearIndependent ℝ ![vertProj (deriv (L i) s), vertProj (deriv (L j) t)] :=
    fun i j s t h hne =>
      hL.linearIndependent_vertProj_deriv (fun c => (hc c).2.2.2.1) hsh h hne
  have htriple : ∀ i j l s t u, vertProj (L i s) = vertProj (L j t) →
      vertProj (L j t) = vertProj (L l u) →
      SameParam i j s t ∨ SameParam j l t u ∨ SameParam i l s u :=
    fun i j l s t u h h' => hL.sameParam_of_vertProj_eq hinj hsh h h'
  have hP := PlaneDiagram.isProjectionOf_ofLink L hL.vertProj_deriv_ne htrans htriple
  exact ⟨o, _, ho, hP, _, _, hL.isMarking hinj hc hsh hedge hloops hr hP ho⟩

/-- The diagram of a polygonal link is a diagram of every rounding of the link that leaves the
passages on its straight parts. -/
theorem IsRounding.exists_isDiagramOf (hL : IsRounding v L r)
    (hinj : Function.Injective (Sum.elim a b))
    (hc : ∀ c, (a c).2 ∈ Ioo (0 : ℝ) 1 ∧ (b c).2 ∈ Ioo (0 : ℝ) 1 ∧
      polygonShadow (polygonPoint v (a c)) = polygonShadow (polygonPoint v (b c)) ∧
      polygonTurn v (a c).1 (b c).1 ≠ 0 ∧
      (D.oddOver c = true ↔ polygonPoint v (a c) 2 < polygonPoint v (b c) 2))
    (hsh : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ q ∈ univ ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
        ∃ c, (p = a c ∧ q = b c) ∨ (p = b c ∧ q = a c))
    (hedge : ∀ d, (dartPassage a b (D.edge d)).1.1 = (dartPassage a b d).1.1 ∧
      dartDirection v a b ε (D.edge d) = -dartDirection v a b ε d ∧
      IsNextOnCircle
        (polygonPlace '' {p | (∃ c, p = a c ∨ p = b c) ∧ p.1.1 = (dartPassage a b d).1.1})
        (m (dartPassage a b d).1.1 + 1) (dartDirection v a b ε d)
        (polygonPlace (dartPassage a b d)) (polygonPlace (dartPassage a b (D.edge d))))
    (hloops : D.loops =
      (Finset.univ.filter fun j : Fin k => ∀ c, (a c).1.1 ≠ j ∧ (b c).1.1 ≠ j).card)
    (hr : ∀ c, (a c).2 ∈ Ioo (2 * r) (1 - 2 * r) ∧ (b c).2 ∈ Ioo (2 * r) (1 - 2 * r)) :
    ∃ o : D.Orientation, D.IsDiagramOf o L := by
  obtain ⟨o, P, -, hP, hpres⟩ := hL.exists_presents hinj hc hsh hedge hloops hr
  exact ⟨o, P, hpres, L, Knot.Link.IsotopicB.refl L, hP⟩

/-- The diagram of a polygonal link is a diagram of every rounding of the link on whose straight
parts all the points of the link lie that share their shadow with another point. -/
theorem PD.IsDiagramOfPolygons.exists_isDiagramOf_of_isRounding (h : D.IsDiagramOfPolygons v)
    (hL : IsRounding v L r)
    (hr : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ q ∈ univ ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
        p.2 ∈ Ioo (2 * r) (1 - 2 * r)) :
    ∃ o : D.Orientation, D.IsDiagramOf o L := by
  obtain ⟨-, a, b, ε, hinj, hc, hsh, hedge, hloops⟩ := h
  have hab : ∀ c, a c ≠ b c := fun c e =>
    Sum.inl_ne_inr (hinj (a₁ := Sum.inl c) (a₂ := Sum.inr c) e)
  have hma : ∀ c, a c ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1 := fun c =>
    ⟨mem_univ _, (hc c).1.1.le, (hc c).1.2⟩
  have hmb : ∀ c, b c ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1 := fun c =>
    ⟨mem_univ _, (hc c).2.1.1.le, (hc c).2.1.2⟩
  exact hL.exists_isDiagramOf hinj hc hsh hedge hloops fun c =>
    ⟨hr _ (hma c) _ (hmb c) (hab c) (hc c).2.2.1,
      hr _ (hmb c) _ (hma c) (hab c).symm (hc c).2.2.1.symm⟩

end Marking

end Diagram
