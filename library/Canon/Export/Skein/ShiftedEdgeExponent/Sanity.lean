import Canon.Export.Skein.ShiftedEdgeExponent
import Canon.Lemmas.Surface.CornerCycle
import Canon.Surface.IdealTriangulation.Balanced
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tests of the pushed edge exponent

* When no marked point is a puncture, the exponent at a side of a triangle is the sum of the
  numbers of strands turning at its two corners, and so every exponent is balanced.
* In one triangle a side meets itself and the side ending where it starts.
* In the square with diagonal `4` the five values are computed, and they are balanced.
* The exponent of an edge is positive at that edge and nowhere negative.
* The square and the triangle are triangulations of the surfaces glued from their faces.
-/

noncomputable section

namespace Export.ShiftedEdgeExponentSanity

/-- An edge is met by its moved copy. -/
theorem one_le_apply_self {S F E : Type*} [TopologicalSpace S]
    (T : Surface.IdealTriangulation S F E) (e : E) : 1 ≤ shiftedEdgeExponent T e e := by
  simp [shiftedEdgeExponent]

/-- No exponent is negative. -/
theorem apply_nonneg {S F E : Type*} [TopologicalSpace S]
    (T : Surface.IdealTriangulation S F E) (e j : E) : 0 ≤ shiftedEdgeExponent T e j := by
  unfold shiftedEdgeExponent
  positivity

section Fan

open Surface

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- The number of strands of the moved edge `e` at the corner `c`: the corners before `c` in its
fan at which a side on `e` starts. -/
def turns (Δ : IdealTriangulation S F E) (e : E) (c : F × Fin 3) : ℕ :=
  Set.ncard {b | Relation.ReflTransGen (fun a b => CornerGlued Δ.side b a) b c ∧
    Δ.side b.1 b.2 = e}

open Classical in
/-- When no vertex is a puncture, the exponent at the side `k` of the face `f` is the number of
strands turning at the corner where the side starts plus that at the corner where it ends. -/
theorem apply_side (Δ : IdealTriangulation S F E) (hT : ∀ v : Δ.Vertex, Δ.IsBoundaryVertex v)
    (e : E) (f : F) (k : Fin 3) :
    shiftedEdgeExponent Δ e (Δ.side f k) = turns Δ e (f, k) + turns Δ e (f, k + 1) := by
  have : Finite F := Δ.finite_faces
  let R := Relation.ReflTransGen (fun a b : F × Fin 3 => CornerGlued Δ.side b a)
  have h12 : ∀ l : Fin 3, l + 1 + 2 = l := by decide
  have h21 : ∀ l : Fin 3, l + 2 + 1 = l := by decide
  have hinj : Function.Injective fun b : F × Fin 3 => (b, ((f, k + 1) : F × Fin 3)) := fun a b h =>
    congrArg Prod.fst h
  by_cases hq : ∃ q : F × Fin 3, Δ.side q.1 q.2 = Δ.side f k ∧ q ≠ (f, k)
  · obtain ⟨⟨g, m⟩, hgm, hne⟩ := hq
    have honly : ∀ q : F × Fin 3, Δ.side q.1 q.2 = Δ.side f k → q = (f, k) ∨ q = (g, m) := by
      intro q h
      rcases Δ.side_le_two q (f, k) (g, m) h hgm.symm with h' | h' | h'
      exacts [Or.inl h', absurd h'.symm hne, Or.inr h']
    have hpred : CornerGlued Δ.side (f, k) (g, m + 1) :=
      ⟨by simpa only [h12] using hne.symm, by simpa only [h12] using hgm.symm⟩
    have hno : ¬ R (f, k) (g, m + 1) := fun h =>
      Δ.not_transGen_cornerGlued_self (hT _) (Relation.TransGen.tail' h hpred)
    have hset : {b : F × Fin 3 | R b (f, k) ∧ Δ.side b.1 b.2 = e} =
        {b | b = (f, k) ∧ Δ.side b.1 b.2 = e} ∪ {b | R b (g, m + 1) ∧ Δ.side b.1 b.2 = e} := by
      ext b
      constructor
      · rintro ⟨h, he⟩
        rcases Relation.ReflTransGen.cases_tail h with h' | ⟨c, hc, hcs⟩
        · exact Or.inl ⟨h'.symm, he⟩
        · exact Or.inr ⟨Δ.cornerGlued_left_unique hcs hpred ▸ hc, he⟩
      · rintro (⟨rfl, he⟩ | ⟨h, he⟩)
        exacts [⟨Relation.ReflTransGen.refl, he⟩, ⟨h.tail hpred, he⟩]
    have hdis : Disjoint {b : F × Fin 3 | b = (f, k) ∧ Δ.side b.1 b.2 = e}
        {b | R b (g, m + 1) ∧ Δ.side b.1 b.2 = e} :=
      Set.disjoint_left.2 fun b h h' => hno (h.1 ▸ h'.1)
    have hone : ({b : F × Fin 3 | b = (f, k) ∧ Δ.side b.1 b.2 = e}).ncard =
        if e = Δ.side f k then 1 else 0 := by
      split_ifs with h
      · rw [Set.ncard_eq_one]
        exact ⟨(f, k), by ext b; constructor
                          · exact fun hb => hb.1
                          · rintro rfl; exact ⟨rfl, h.symm⟩⟩
      · rw [Set.ncard_eq_zero]
        exact Set.eq_empty_iff_forall_notMem.2 fun b ⟨hb, hb'⟩ => h (by rw [← hb', hb])
    have hturn : turns Δ e (f, k) =
        (if e = Δ.side f k then 1 else 0) + turns Δ e (g, m + 1) := by
      rw [turns, hset, Set.ncard_union_eq hdis, hone]
      rfl
    have hpairs : {p : (F × Fin 3) × (F × Fin 3) |
        R p.1 p.2 ∧ Δ.side p.1.1 p.1.2 = e ∧ Δ.side p.2.1 (p.2.2 + 2) = Δ.side f k} =
        (fun b => (b, ((f, k + 1) : F × Fin 3))) '' {b | R b (f, k + 1) ∧ Δ.side b.1 b.2 = e} ∪
          (fun b => (b, ((g, m + 1) : F × Fin 3))) '' {b | R b (g, m + 1) ∧ Δ.side b.1 b.2 = e} := by
      ext ⟨b, c⟩
      constructor
      · rintro ⟨h, he, hc⟩
        rcases honly (c.1, c.2 + 2) hc with hc' | hc' <;>
          obtain ⟨h1, h2⟩ := Prod.mk.inj hc'
        · have hcc : c = (f, k + 1) := Prod.ext h1 (by rw [← h2, h21])
          exact Or.inl ⟨b, ⟨hcc ▸ h, he⟩, by rw [hcc]⟩
        · have hcc : c = (g, m + 1) := Prod.ext h1 (by rw [← h2, h21])
          exact Or.inr ⟨b, ⟨hcc ▸ h, he⟩, by rw [hcc]⟩
      · rintro (⟨b', ⟨h, he⟩, hb⟩ | ⟨b', ⟨h, he⟩, hb⟩) <;>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
        · exact ⟨h, he, by rw [h12]⟩
        · exact ⟨h, he, by rw [h12]; exact hgm⟩
    rw [hturn]
    show (if e = Δ.side f k then (1 : ℤ) else 0) + ({p : (F × Fin 3) × (F × Fin 3) |
        R p.1 p.2 ∧ Δ.side p.1.1 p.1.2 = e ∧ Δ.side p.2.1 (p.2.2 + 2) = Δ.side f k}.ncard : ℤ) = _
    rw [hpairs, Set.ncard_union_eq, Set.ncard_image_of_injective _ hinj,
      Set.ncard_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
    · unfold turns
      split_ifs <;> push_cast <;> ring
    · rw [Set.disjoint_left]
      rintro _ ⟨b, -, rfl⟩ ⟨b', -, h⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Prod.mk.inj h).2
      exact hne (Prod.ext h1 (add_right_cancel h2))
  · push Not at hq
    have hset : {b : F × Fin 3 | R b (f, k) ∧ Δ.side b.1 b.2 = e} =
        {b | b = (f, k) ∧ Δ.side b.1 b.2 = e} := by
      ext b
      constructor
      · rintro ⟨h, he⟩
        rcases Relation.ReflTransGen.cases_tail h with h' | ⟨c, -, hcs⟩
        · exact ⟨h'.symm, he⟩
        · exact absurd (hq (c.1, c.2 + 2) hcs.2.symm).symm hcs.1
      · rintro ⟨rfl, he⟩
        exact ⟨Relation.ReflTransGen.refl, he⟩
    have hpairs : {p : (F × Fin 3) × (F × Fin 3) |
        R p.1 p.2 ∧ Δ.side p.1.1 p.1.2 = e ∧ Δ.side p.2.1 (p.2.2 + 2) = Δ.side f k} =
        (fun b => (b, ((f, k + 1) : F × Fin 3))) '' {b | R b (f, k + 1) ∧ Δ.side b.1 b.2 = e} := by
      ext ⟨b, c⟩
      constructor
      · rintro ⟨h, he, hc⟩
        obtain ⟨h1, h2⟩ := Prod.mk.inj (hq (c.1, c.2 + 2) hc)
        have hcc : c = (f, k + 1) := Prod.ext h1 (by rw [← h2, h21])
        exact ⟨b, ⟨hcc ▸ h, he⟩, by rw [hcc]⟩
      · rintro ⟨b', ⟨h, he⟩, hb⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
        exact ⟨h, he, by rw [h12]⟩
    show (if e = Δ.side f k then (1 : ℤ) else 0) + ({p : (F × Fin 3) × (F × Fin 3) |
        R p.1 p.2 ∧ Δ.side p.1.1 p.1.2 = e ∧ Δ.side p.2.1 (p.2.2 + 2) = Δ.side f k}.ncard : ℤ) = _
    rw [hpairs, Set.ncard_image_of_injective _ hinj]
    change _ = (({b : F × Fin 3 | R b (f, k) ∧ Δ.side b.1 b.2 = e}.ncard : ℕ) : ℤ) +
      (turns Δ e (f, k + 1) : ℤ)
    rw [hset]
    have hone : ({b : F × Fin 3 | b = (f, k) ∧ Δ.side b.1 b.2 = e}).ncard =
        if e = Δ.side f k then 1 else 0 := by
      split_ifs with h
      · rw [Set.ncard_eq_one]
        exact ⟨(f, k), by ext b; constructor
                          · exact fun hb => hb.1
                          · rintro rfl; exact ⟨rfl, h.symm⟩⟩
      · rw [Set.ncard_eq_zero]
        exact Set.eq_empty_iff_forall_notMem.2 fun b ⟨hb, hb'⟩ => h (by rw [← hb', hb])
    rw [hone]
    unfold turns
    push_cast
    rfl

/-- When no vertex is a puncture, every exponent is balanced. -/
theorem balanced (Δ : IdealTriangulation S F E) (hT : ∀ v : Δ.Vertex, Δ.IsBoundaryVertex v)
    (e : E) : shiftedEdgeExponent Δ e ∈ balancedExponents Δ.side := by
  intro f
  rw [apply_side Δ hT, apply_side Δ hT, apply_side Δ hT, show (0 : Fin 3) + 1 = 1 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
  exact ⟨turns Δ e (f, 0) + turns Δ e (f, 1) + turns Δ e (f, 2), by ring⟩

end Fan

/-- The sides of one triangle. -/
def triangle : Unit → Fin 3 → Fin 3 := fun _ k => k

/-- Two triangles glued along the edge `4`: a square with a diagonal. -/
def square : Bool → Fin 3 → Fin 5
  | false => ![0, 1, 4]
  | true => ![2, 3, 4]

private theorem triangle_reach (a b : Unit × Fin 3) :
    Relation.ReflTransGen (fun a b => Surface.CornerGlued triangle b a) a b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ Relation.ReflTransGen.refl⟩
  induction h with
  | refl => rfl
  | @tail b c _ hbc _ =>
    exfalso
    obtain ⟨h1, h2⟩ := hbc
    exact h1 (Prod.ext rfl h2)

private theorem square_reach (a b : Bool × Fin 3) :
    Relation.ReflTransGen (fun a b => Surface.CornerGlued square b a) a b ↔
      a = b ∨ (a = (true, 0) ∧ b = (false, 2)) ∨ (a = (false, 0) ∧ b = (true, 2)) := by
  have step : ∀ p q : Bool × Fin 3,
      ((q.1, q.2) ≠ (p.1, p.2 + 2) ∧ square q.1 q.2 = square p.1 (p.2 + 2)) ↔
        (p = (true, 0) ∧ q = (false, 2)) ∨ (p = (false, 0) ∧ q = (true, 2)) := by
    decide
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ih =>
      rcases (step b c).1 hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ih with h | ⟨-, h⟩ | ⟨-, h⟩
      all_goals first
        | exact absurd h (by decide)
        | (subst h; simp)
  · rintro (rfl | h | h)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ((step a b).2 (Or.inl h))
    · exact Relation.ReflTransGen.single ((step a b).2 (Or.inr h))

/-- In one triangle the side `e` meets itself and the side that ends where it starts. -/
theorem triangle_value {S : Type*} [TopologicalSpace S]
    (T : Surface.IdealTriangulation S Unit (Fin 3)) (hT : T.side = triangle) (e : Fin 3) :
    shiftedEdgeExponent T e = fun j => if j = e ∨ j = e + 2 then 1 else 0 := by
  have h : ∀ e j, shiftedEdgeExponent T e j = (if e = j then 1 else 0) +
      ((Finset.univ.filter fun p : (Unit × Fin 3) × (Unit × Fin 3) =>
        p.1 = p.2 ∧ p.1.2 = e ∧ p.2.2 + 2 = j).card : ℤ) := by
    intro e j
    simp only [shiftedEdgeExponent, hT, triangle_reach]
    rw [Set.ncard_eq_toFinset_card']
    simp only [triangle]
    congr 3
    all_goals exact Finset.ext fun p => Set.mem_toFinset.trans (by simp)
  funext j
  rw [h]
  revert e j
  decide

/-- The values in the square: a boundary side next to the diagonal meets one more edge. -/
theorem square_value {S : Type*} [TopologicalSpace S]
    (T : Surface.IdealTriangulation S Bool (Fin 5)) (hT : T.side = square) :
    shiftedEdgeExponent T 0 = ![1, 0, 0, 1, 1] ∧
      shiftedEdgeExponent T 1 = ![1, 1, 0, 0, 0] ∧
      shiftedEdgeExponent T 2 = ![0, 1, 1, 0, 1] ∧
      shiftedEdgeExponent T 3 = ![0, 0, 1, 1, 0] ∧
      shiftedEdgeExponent T 4 = ![0, 1, 0, 1, 1] := by
  have h : ∀ e, shiftedEdgeExponent T e = fun j => (if e = j then 1 else 0) +
      ((Finset.univ.filter fun p : (Bool × Fin 3) × (Bool × Fin 3) =>
        (p.1 = p.2 ∨ (p.1 = (true, 0) ∧ p.2 = (false, 2)) ∨
          (p.1 = (false, 0) ∧ p.2 = (true, 2))) ∧
        square p.1.1 p.1.2 = e ∧ square p.2.1 (p.2.2 + 2) = j).card : ℤ) := by
    intro e
    funext j
    simp only [shiftedEdgeExponent, hT, square_reach]
    rw [Set.ncard_eq_toFinset_card']
    simp only [Set.toFinset_ofPred]
    congr
  simp only [h, funext_iff]
  decide

/-- The exponents of the square are balanced. -/
theorem square_balanced {S : Type*} [TopologicalSpace S]
    (T : Surface.IdealTriangulation S Bool (Fin 5)) (hT : T.side = square) (e : Fin 5) :
    shiftedEdgeExponent T e ∈ Surface.balancedExponents T.side := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := square_value T hT
  rw [hT]
  fin_cases e <;> intro f <;> cases f <;>
    simp [h0, h1, h2, h3, h4, square]

/-- In one triangle a side is met exactly once by its moved copy. -/
theorem triangle_self {S : Type*} [TopologicalSpace S]
    (T : Surface.IdealTriangulation S Unit (Fin 3)) (hT : T.side = fun _ k => k) :
    shiftedEdgeExponent T 0 0 = 1 := by
  rw [triangle_value T hT]
  simp

/-- In the square the end of the edge `2` at the diagonal turns anticlockwise past the edge
`1`. -/
theorem square_turn {S : Type*} [TopologicalSpace S]
    (T : Surface.IdealTriangulation S Bool (Fin 5))
    (hT : T.side = fun b => bif b then ![2, 3, 4] else ![0, 1, 4]) :
    1 ≤ shiftedEdgeExponent T 2 1 := by
  have h : T.side = square := hT.trans (funext fun b => by cases b <;> rfl)
  rw [(square_value T h).2.2.1]
  simp

/-- The square is a triangulation of the surface glued from its two triangles. -/
def squareTriangulation :
    Surface.IdealTriangulation (Surface.IdealRealization square) Bool (Fin 5) where
  side := square
  finite_faces := inferInstance
  side_surjective := by decide
  side_le_two := by decide
  toHomeomorph := Homeomorph.refl _

/-- On this surface the moved diagonal meets the diagonal and two opposite sides. -/
theorem squareTriangulation_diagonal :
    shiftedEdgeExponent squareTriangulation 4 = ![0, 1, 0, 1, 1] :=
  (square_value squareTriangulation rfl).2.2.2.2

/-- One triangle is a triangulation of the ideal triangle, and its side `0` meets itself and the
side `2`. -/
theorem exists_triangle :
    ∃ T : Surface.IdealTriangulation (Surface.IdealRealization triangle) Unit (Fin 3),
      shiftedEdgeExponent T 0 = fun j => if j = 0 ∨ j = 2 then 1 else 0 :=
  ⟨⟨triangle, inferInstance, fun e => ⟨(), e, rfl⟩, by decide, Homeomorph.refl _⟩,
    triangle_value _ rfl 0⟩

end Export.ShiftedEdgeExponentSanity

end
