/-
The diagram of a polygonal link is unique up to relabelling.
-/
import Canon.Diagram.Polygonal
import Canon.Lemmas.Diagram.NextOnCircle
import Canon.Lemmas.Diagram.Polygon
import Canon.Lemmas.Diagram.PolygonComponents
import Canon.Lemmas.Diagram.PolygonStrands

/-!
# Uniqueness of the diagram of a polygonal link

Two codes that are both the diagram of the same polygonal link (`Diagram.PD.IsDiagramOfPolygons`)
differ by a relabelling of the crossings and a rotation of the darts at each crossing
(`Diagram.PD.Iso`).

* `Diagram.dartDirection_mul_turn_pos`: the four darts of a crossing are met counterclockwise.
* `Diagram.eq_of_dartPassage_eq_of_dartDirection_eq`: a dart is determined by its passage and its
  direction.
* `Diagram.isOver_iff_height_lt`: the darts on the overcrossing strand are those on the higher
  passage.
* `Diagram.exists_eq_passage_iff`: the passages are the points of the link that share their shadow
  with another point.
* `Diagram.PD.IsDiagramOfPolygons.iso`: two diagrams of the same polygonal link are isomorphic.

For the main result, each dart of the first code is matched with the dart of the second code on
the same passage and with the same direction; this matching commutes with the arcs, with the
counterclockwise rotation about the crossings, and respects overcrossings.
-/

open Set

namespace Diagram

variable {k : ℕ} {m : Fin k → ℕ}

section Darts

variable {n : ℕ} {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
  {a b : Fin n → (Σ j : Fin k, Fin (m j + 1)) × ℝ} {ε : Fin n → ℤˣ}

/-- The next dart counterclockwise lies on the other passage of the crossing. -/
theorem dartPassage_add_one (a b : Fin n → (Σ j : Fin k, Fin (m j + 1)) × ℝ) (c : Fin n)
    (i : ZMod 4) : dartPassage a b (c, i + 1) = if i = 0 ∨ i = 2 then b c else a c := by
  have hi : ∀ i : ZMod 4, (i + 1 = 0 ∨ i + 1 = 2) ↔ ¬ (i = 0 ∨ i = 2) := by decide
  unfold dartPassage
  dsimp only
  by_cases h : i = 0 ∨ i = 2
  · rw [if_neg ((hi i).not.2 (not_not.2 h)), if_pos h]
  · rw [if_pos ((hi i).2 h), if_neg h]

/-- The two passages of a crossing are different parameters. -/
theorem dartPassage_add_one_ne (hinj : Function.Injective (Sum.elim a b)) (c : Fin n)
    (i : ZMod 4) : dartPassage a b (c, i + 1) ≠ dartPassage a b (c, i) := by
  have hab : a c ≠ b c := fun h => Sum.inl_ne_inr (hinj (a₁ := Sum.inl c) (a₂ := Sum.inr c) h)
  rw [dartPassage_add_one]
  unfold dartPassage
  dsimp only
  split_ifs
  · exact hab.symm
  · exact hab

/-- The two passages of a crossing have the same shadow. -/
theorem polygonShadow_dartPassage_add_one
    (hs : ∀ c, polygonShadow (polygonPoint v (a c)) = polygonShadow (polygonPoint v (b c)))
    (c : Fin n) (i : ZMod 4) :
    polygonShadow (polygonPoint v (dartPassage a b (c, i + 1))) =
      polygonShadow (polygonPoint v (dartPassage a b (c, i))) := by
  rw [dartPassage_add_one]
  unfold dartPassage
  dsimp only
  split_ifs
  · exact (hs c).symm
  · exact hs c

/-- The passage of a dart is a parameter of the link. -/
theorem dartPassage_mem (ha : ∀ c, (a c).2 ∈ Ioo (0 : ℝ) 1) (hb : ∀ c, (b c).2 ∈ Ioo (0 : ℝ) 1)
    (d : Fin n × ZMod 4) : dartPassage a b d ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ
      Ico (0 : ℝ) 1 := by
  rcases dartPassage_eq_or a b d with h | h <;> rw [h]
  · exact ⟨trivial, (ha d.1).1.le, (ha d.1).2⟩
  · exact ⟨trivial, (hb d.1).1.le, (hb d.1).2⟩

/-- The darts are met counterclockwise: the direction vector of each dart, followed by that of
the next dart, is a positive pair in the plane. -/
theorem dartDirection_mul_turn_pos (hturn : ∀ c, polygonTurn v (a c).1 (b c).1 ≠ 0) (c : Fin n)
    (i : ZMod 4) :
    0 < ((dartDirection v a b ε (c, i) : ℤ) : ℝ) * (dartDirection v a b ε (c, i + 1) : ℤ) *
      polygonTurn v (dartPassage a b (c, i)).1 (dartPassage a b (c, i + 1)).1 := by
  have hε : (((ε c : ℤˣ) : ℤ) : ℝ) * ((ε c : ℤˣ) : ℤ) = 1 := by
    rcases Int.units_eq_one_or (ε c) with h | h <;> simp [h]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    revert i
    decide
  have h01 : (0 : ZMod 4) + 1 = 1 := rfl
  have h12 : (1 : ZMod 4) + 1 = 2 := rfl
  have h23 : (2 : ZMod 4) + 1 = 3 := rfl
  have h30 : (3 : ZMod 4) + 1 = 0 := rfl
  have hsw := polygonTurn_swap v (a c).1 (b c).1
  rcases lt_or_gt_of_ne (hturn c) with h | h
  · have d0 : dartDirection v a b ε (c, 0) = ε c := dartDirection_of_neg v a b ε c 0 h
    have d1 : dartDirection v a b ε (c, 1) = -ε c := dartDirection_of_neg v a b ε c 1 h
    have d2 : dartDirection v a b ε (c, 2) = -ε c := dartDirection_of_neg v a b ε c 2 h
    have d3 : dartDirection v a b ε (c, 3) = ε c := dartDirection_of_neg v a b ε c 3 h
    rcases hi with rfl | rfl | rfl | rfl
    · rw [h01, d0, d1, dartPassage_zero, dartPassage_one]
      push_cast
      nlinarith
    · rw [h12, d1, d2, dartPassage_one, dartPassage_two, hsw]
      push_cast
      nlinarith
    · rw [h23, d2, d3, dartPassage_two, dartPassage_three]
      push_cast
      nlinarith
    · rw [h30, d3, d0, dartPassage_three, dartPassage_zero, hsw]
      nlinarith
  · have d0 : dartDirection v a b ε (c, 0) = ε c := dartDirection_of_pos v a b ε c 0 h
    have d1 : dartDirection v a b ε (c, 1) = ε c := dartDirection_of_pos v a b ε c 1 h
    have d2 : dartDirection v a b ε (c, 2) = -ε c := dartDirection_of_pos v a b ε c 2 h
    have d3 : dartDirection v a b ε (c, 3) = -ε c := dartDirection_of_pos v a b ε c 3 h
    rcases hi with rfl | rfl | rfl | rfl
    · rw [h01, d0, d1, dartPassage_zero, dartPassage_one]
      nlinarith
    · rw [h12, d1, d2, dartPassage_one, dartPassage_two, hsw]
      push_cast
      nlinarith
    · rw [h23, d2, d3, dartPassage_two, dartPassage_three]
      push_cast
      nlinarith
    · rw [h30, d3, d0, dartPassage_three, dartPassage_zero, hsw]
      push_cast
      nlinarith

/-- A dart is determined by its passage and the direction in which it leaves its crossing. -/
theorem eq_of_dartPassage_eq_of_dartDirection_eq (hinj : Function.Injective (Sum.elim a b))
    (hturn : ∀ c, polygonTurn v (a c).1 (b c).1 ≠ 0) {d d' : Fin n × ZMod 4}
    (hp : dartPassage a b d = dartPassage a b d')
    (hdir : dartDirection v a b ε d = dartDirection v a b ε d') : d = d' := by
  rcases eq_or_eq_add_two_of_dartPassage_eq hinj hp with h | h
  · exact h
  · exfalso
    rw [h, dartDirection_add_two] at hdir
    rcases dartDirection_eq_one_or (ε := ε) hturn d' with h1 | h1 <;> rw [h1] at hdir <;>
      norm_num at hdir

end Darts

section Data

variable {D : PD} {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
  {a b : Fin D.numCrossings → (Σ j : Fin k, Fin (m j + 1)) × ℝ}

/-- Two points of a polygonal link with the same shadow and the same height are equal. -/
theorem eq_of_polygonShadow_eq_of_height_eq
    (hv : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1))
    {p q : (Σ j : Fin k, Fin (m j + 1)) × ℝ} (hp : p ∈ univ ×ˢ Ico (0 : ℝ) 1)
    (hq : q ∈ univ ×ˢ Ico (0 : ℝ) 1)
    (hs : polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q))
    (hz : polygonPoint v p 2 = polygonPoint v q 2) : p = q := by
  apply hv hp hq
  ext i
  fin_cases i
  · exact congrArg Prod.fst hs
  · exact congrArg Prod.snd hs
  · exact hz

/-- A dart of the diagram of a polygonal link lies on the overcrossing strand exactly when its
passage is higher than the other passage of its crossing. -/
theorem isOver_iff_height_lt (hv : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1))
    (hinj : Function.Injective (Sum.elim a b))
    (hc : ∀ c, (a c).2 ∈ Ioo (0 : ℝ) 1 ∧ (b c).2 ∈ Ioo (0 : ℝ) 1 ∧
      polygonShadow (polygonPoint v (a c)) = polygonShadow (polygonPoint v (b c)) ∧
      polygonTurn v (a c).1 (b c).1 ≠ 0 ∧
      (D.oddOver c = true ↔ polygonPoint v (a c) 2 < polygonPoint v (b c) 2))
    (c : D.Crossing) (i : ZMod 4) :
    D.isOver (c, i) = true ↔
      polygonPoint v (dartPassage a b (c, i + 1)) 2 < polygonPoint v (dartPassage a b (c, i)) 2 := by
  obtain ⟨ha, hb, hs, -, ho⟩ := hc c
  have hne : polygonPoint v (a c) 2 ≠ polygonPoint v (b c) 2 := fun hz =>
    Sum.inl_ne_inr (hinj (a₁ := Sum.inl c) (a₂ := Sum.inr c)
      (eq_of_polygonShadow_eq_of_height_eq hv ⟨trivial, ha.1.le, ha.2⟩ ⟨trivial, hb.1.le, hb.2⟩
        hs hz))
  rw [D.isOver_eq, dartPassage_add_one]
  unfold dartPassage
  dsimp only
  by_cases hi : i = 0 ∨ i = 2
  · have hi' : ¬ (i = 1 ∨ i = 3) := by
      revert i
      decide
    rw [if_pos hi, if_pos hi, decide_eq_false hi']
    cases hodd : D.oddOver c
    · have := ho.not.1 (by rw [hodd]; simp)
      simp only [beq_self_eq_true, true_iff]
      exact lt_of_le_of_ne (not_lt.1 this) hne.symm
    · have := ho.1 hodd
      simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, false_iff, not_lt]
      exact this.le
  · have hi' : i = 1 ∨ i = 3 := by
      revert i
      decide
    rw [if_neg hi, if_neg hi, decide_eq_true hi']
    simp only [Bool.true_beq]
    exact ho

variable (hinj : Function.Injective (Sum.elim a b))
  (hsh : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ q ∈ univ ×ˢ Ico (0 : ℝ) 1, p ≠ q →
    polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
      ∃ c, (p = a c ∧ q = b c) ∨ (p = b c ∧ q = a c))

include hinj hsh in
/-- No three points of a polygonal link with a diagram have the same shadow. -/
theorem eq_of_polygonShadow_eq_of_ne {p q q' : (Σ j : Fin k, Fin (m j + 1)) × ℝ}
    (hp : p ∈ univ ×ˢ Ico (0 : ℝ) 1) (hq : q ∈ univ ×ˢ Ico (0 : ℝ) 1)
    (hq' : q' ∈ univ ×ˢ Ico (0 : ℝ) 1) (hne : p ≠ q) (hne' : p ≠ q')
    (hs : polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q))
    (hs' : polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q')) : q = q' := by
  obtain ⟨c, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hsh p hp q hq hne hs <;>
    obtain ⟨c', ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩ := hsh p hp q' hq' hne' hs'
  · obtain rfl : c = c' :=
      Sum.inl_injective (hinj (a₁ := Sum.inl c) (a₂ := Sum.inl c') (h1.symm.trans h1'))
    rw [h2, h2']
  · exact absurd (hinj (a₁ := Sum.inl c) (a₂ := Sum.inr c') (h1.symm.trans h1')) Sum.inl_ne_inr
  · exact absurd (hinj (a₁ := Sum.inr c) (a₂ := Sum.inl c') (h1.symm.trans h1')) Sum.inr_ne_inl
  · obtain rfl : c = c' :=
      Sum.inr_injective (hinj (a₁ := Sum.inr c) (a₂ := Sum.inr c') (h1.symm.trans h1'))
    rw [h2, h2']

include hinj hsh in
/-- The passages of the diagram of a polygonal link are the points of the link that share their
shadow with another point. -/
theorem exists_eq_passage_iff
    (hc : ∀ c, (a c).2 ∈ Ioo (0 : ℝ) 1 ∧ (b c).2 ∈ Ioo (0 : ℝ) 1 ∧
      polygonShadow (polygonPoint v (a c)) = polygonShadow (polygonPoint v (b c)) ∧
      polygonTurn v (a c).1 (b c).1 ≠ 0 ∧
      (D.oddOver c = true ↔ polygonPoint v (a c) 2 < polygonPoint v (b c) 2))
    (p : (Σ j : Fin k, Fin (m j + 1)) × ℝ) :
    (∃ c, p = a c ∨ p = b c) ↔ p ∈ univ ×ˢ Ico (0 : ℝ) 1 ∧ ∃ q ∈ univ ×ˢ Ico (0 : ℝ) 1, p ≠ q ∧
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) := by
  constructor
  · rintro ⟨c, rfl | rfl⟩
    · obtain ⟨ha, hb, hs, -, -⟩ := hc c
      exact ⟨⟨trivial, ha.1.le, ha.2⟩, b c, ⟨trivial, hb.1.le, hb.2⟩,
        fun h => Sum.inl_ne_inr (hinj (a₁ := Sum.inl c) (a₂ := Sum.inr c) h), hs⟩
    · obtain ⟨ha, hb, hs, -, -⟩ := hc c
      exact ⟨⟨trivial, hb.1.le, hb.2⟩, a c, ⟨trivial, ha.1.le, ha.2⟩,
        fun h => Sum.inr_ne_inl (hinj (a₁ := Sum.inr c) (a₂ := Sum.inl c) h), hs.symm⟩
  · rintro ⟨hp, q, hq, hne, hs⟩
    obtain ⟨c, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := hsh p hp q hq hne hs
    · exact ⟨c, Or.inl h1⟩
    · exact ⟨c, Or.inr h1⟩

end Data

section Two

variable {D D' : PD} {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
  {a b : Fin D.numCrossings → (Σ j : Fin k, Fin (m j + 1)) × ℝ} {ε : Fin D.numCrossings → ℤˣ}
  {a' b' : Fin D'.numCrossings → (Σ j : Fin k, Fin (m j + 1)) × ℝ}
  {ε' : Fin D'.numCrossings → ℤˣ}
  (hinj : Function.Injective (Sum.elim a b))
  (hc : ∀ c, (a c).2 ∈ Ioo (0 : ℝ) 1 ∧ (b c).2 ∈ Ioo (0 : ℝ) 1 ∧
    polygonShadow (polygonPoint v (a c)) = polygonShadow (polygonPoint v (b c)) ∧
    polygonTurn v (a c).1 (b c).1 ≠ 0 ∧
    (D.oddOver c = true ↔ polygonPoint v (a c) 2 < polygonPoint v (b c) 2))
  (hsh : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ q ∈ univ ×ˢ Ico (0 : ℝ) 1, p ≠ q →
    polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
      ∃ c, (p = a c ∧ q = b c) ∨ (p = b c ∧ q = a c))
  (hd : ∀ d, (dartPassage a b (D.edge d)).1.1 = (dartPassage a b d).1.1 ∧
    dartDirection v a b ε (D.edge d) = -dartDirection v a b ε d ∧
    IsNextOnCircle
      (polygonPlace '' {p | (∃ c, p = a c ∨ p = b c) ∧ p.1.1 = (dartPassage a b d).1.1})
      (m (dartPassage a b d).1.1 + 1) (dartDirection v a b ε d)
      (polygonPlace (dartPassage a b d)) (polygonPlace (dartPassage a b (D.edge d))))
  (hinj' : Function.Injective (Sum.elim a' b'))
  (hc' : ∀ c, (a' c).2 ∈ Ioo (0 : ℝ) 1 ∧ (b' c).2 ∈ Ioo (0 : ℝ) 1 ∧
    polygonShadow (polygonPoint v (a' c)) = polygonShadow (polygonPoint v (b' c)) ∧
    polygonTurn v (a' c).1 (b' c).1 ≠ 0 ∧
    (D'.oddOver c = true ↔ polygonPoint v (a' c) 2 < polygonPoint v (b' c) 2))
  (hsh' : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ q ∈ univ ×ˢ Ico (0 : ℝ) 1, p ≠ q →
    polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
      ∃ c, (p = a' c ∧ q = b' c) ∨ (p = b' c ∧ q = a' c))
  (hd' : ∀ d, (dartPassage a' b' (D'.edge d)).1.1 = (dartPassage a' b' d).1.1 ∧
    dartDirection v a' b' ε' (D'.edge d) = -dartDirection v a' b' ε' d ∧
    IsNextOnCircle
      (polygonPlace '' {p | (∃ c, p = a' c ∨ p = b' c) ∧ p.1.1 = (dartPassage a' b' d).1.1})
      (m (dartPassage a' b' d).1.1 + 1) (dartDirection v a' b' ε' d)
      (polygonPlace (dartPassage a' b' d)) (polygonPlace (dartPassage a' b' (D'.edge d))))

include hinj hc hc' hsh' in
/-- Given two diagrams of the same polygonal link, every dart of the first has a dart of the
second on the same passage that leaves it in the same direction. -/
theorem exists_dartPassage_eq_dartDirection_eq (d : D.Dart) :
    ∃ d' : D'.Dart, dartPassage a' b' d' = dartPassage a b d ∧
      dartDirection v a' b' ε' d' = dartDirection v a b ε d := by
  obtain ⟨c, i⟩ := d
  have hp := dartPassage_mem (fun c => (hc c).1) (fun c => (hc c).2.1) (c, i)
  have hq := dartPassage_mem (fun c => (hc c).1) (fun c => (hc c).2.1) (c, i + 1)
  have hne := (dartPassage_add_one_ne hinj c i).symm
  have hs := (polygonShadow_dartPassage_add_one (v := v) (fun c => (hc c).2.2.1) c i).symm
  obtain ⟨c', h⟩ := hsh' _ hp _ hq hne hs
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : D'.Dart, dartPassage a' b' d₀ = dartPassage a b (c, i) := by
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨(c', 0), by rw [dartPassage_zero, h1]⟩
    · exact ⟨(c', 1), by rw [dartPassage_one, h1]⟩
  rcases dartDirection_eq_one_or (ε := ε) (fun c => (hc c).2.2.2.1) (c, i) with h1 | h1 <;>
    rcases dartDirection_eq_one_or (ε := ε') (fun c => (hc' c).2.2.2.1) d₀ with h2 | h2
  · exact ⟨d₀, hd₀, by rw [h1, h2]⟩
  · exact ⟨(d₀.1, d₀.2 + 2), (dartPassage_add_two a' b' d₀.1 d₀.2).trans hd₀, by
      rw [dartDirection_add_two, h1, h2, neg_neg]⟩
  · exact ⟨(d₀.1, d₀.2 + 2), (dartPassage_add_two a' b' d₀.1 d₀.2).trans hd₀, by
      rw [dartDirection_add_two, h1, h2]⟩
  · exact ⟨d₀, hd₀, by rw [h1, h2]⟩

include hinj hc hsh hinj' hc' in
/-- Given two diagrams of the same polygonal link, two darts on the same passage that leave it in
the same direction are followed counterclockwise by two darts with the same property. -/
theorem dartPassage_add_one_eq_of {c : D.Crossing} {i : ZMod 4} {c' : D'.Crossing} {i' : ZMod 4}
    (h1 : dartPassage a' b' (c', i') = dartPassage a b (c, i))
    (h2 : dartDirection v a' b' ε' (c', i') = dartDirection v a b ε (c, i)) :
    dartPassage a' b' (c', i' + 1) = dartPassage a b (c, i + 1) ∧
      dartDirection v a' b' ε' (c', i' + 1) = dartDirection v a b ε (c, i + 1) := by
  have hp := dartPassage_mem (fun c => (hc c).1) (fun c => (hc c).2.1) (c, i)
  have hq := dartPassage_mem (fun c => (hc c).1) (fun c => (hc c).2.1) (c, i + 1)
  have hq' := dartPassage_mem (fun c => (hc' c).1) (fun c => (hc' c).2.1) (c', i' + 1)
  have hne := (dartPassage_add_one_ne hinj c i).symm
  have hne' := (dartPassage_add_one_ne hinj' c' i').symm
  have hs := (polygonShadow_dartPassage_add_one (v := v) (fun c => (hc c).2.2.1) c i).symm
  have hs' := (polygonShadow_dartPassage_add_one (v := v) (fun c => (hc' c).2.2.1) c' i').symm
  rw [h1] at hne' hs'
  have hpass : dartPassage a' b' (c', i' + 1) = dartPassage a b (c, i + 1) :=
    (eq_of_polygonShadow_eq_of_ne hinj hsh hp hq hq' hne hne' hs hs').symm
  refine ⟨hpass, ?_⟩
  have hpos := dartDirection_mul_turn_pos (ε := ε) (fun c => (hc c).2.2.2.1) c i
  have hpos' := dartDirection_mul_turn_pos (ε := ε') (fun c => (hc' c).2.2.2.1) c' i'
  rw [h1, h2, hpass] at hpos'
  rcases dartDirection_eq_one_or (ε := ε) (fun c => (hc c).2.2.2.1) (c, i + 1) with h3 | h3 <;>
    rcases dartDirection_eq_one_or (ε := ε') (fun c => (hc' c).2.2.2.1) (c', i' + 1) with
      h4 | h4
  · rw [h3, h4]
  · exfalso
    rw [h3] at hpos
    rw [h4] at hpos'
    push_cast at hpos hpos'
    nlinarith
  · exfalso
    rw [h3] at hpos
    rw [h4] at hpos'
    push_cast at hpos hpos'
    nlinarith
  · rw [h3, h4]

include hinj hc hsh hd hinj' hc' hsh' hd' in
/-- Given two diagrams of the same polygonal link, the arcs that leave two darts on the same
passage in the same direction end at two darts with the same property. -/
theorem dartPassage_edge_eq_of {d : D.Dart} {d' : D'.Dart}
    (h1 : dartPassage a' b' d' = dartPassage a b d)
    (h2 : dartDirection v a' b' ε' d' = dartDirection v a b ε d) :
    dartPassage a' b' (D'.edge d') = dartPassage a b (D.edge d) ∧
      dartDirection v a' b' ε' (D'.edge d') = dartDirection v a b ε (D.edge d) := by
  obtain ⟨hpoly, hdir, hnext⟩ := hd d
  obtain ⟨hpoly', hdir', hnext'⟩ := hd' d'
  rw [h1] at hpoly' hnext'
  rw [h2] at hdir' hnext'
  have hset : {p : (Σ j : Fin k, Fin (m j + 1)) × ℝ | (∃ c, p = a' c ∨ p = b' c) ∧
      p.1.1 = (dartPassage a b d).1.1} =
      {p | (∃ c, p = a c ∨ p = b c) ∧ p.1.1 = (dartPassage a b d).1.1} := by
    ext p
    exact and_congr_left' ((exists_eq_passage_iff hinj' hsh' hc' p).trans
      (exists_eq_passage_iff hinj hsh hc p).symm)
  rw [hset] at hnext'
  have hy : polygonPlace (dartPassage a b (D.edge d)) ∈ polygonPlace ''
      {p | (∃ c, p = a c ∨ p = b c) ∧ p.1.1 = (dartPassage a b d).1.1} :=
    ⟨_, ⟨⟨_, dartPassage_eq_or a b _⟩, hpoly⟩, rfl⟩
  have hy' : polygonPlace (dartPassage a' b' (D'.edge d')) ∈ polygonPlace ''
      {p | (∃ c, p = a c ∨ p = b c) ∧ p.1.1 = (dartPassage a b d).1.1} :=
    ⟨_, ⟨(exists_eq_passage_iff hinj hsh hc _).2
      ((exists_eq_passage_iff hinj' hsh' hc' _).1 ⟨_, dartPassage_eq_or a' b' _⟩), hpoly'⟩, rfl⟩
  obtain ⟨N, hN⟩ := NextOnCircle.unique
    (dartDirection_eq_one_or (ε := ε) (fun c => (hc c).2.2.2.1) d) hy hy' hnext hnext'
  have hpass : dartPassage a' b' (D'.edge d') = dartPassage a b (D.edge d) := by
    apply eq_of_polygonPlace_eq_add
      (dartPassage_mem (fun c => (hc' c).1) (fun c => (hc' c).2.1) _).2
      (dartPassage_mem (fun c => (hc c).1) (fun c => (hc c).2.1) _).2 (hpoly'.trans hpoly.symm)
      (n := N)
    rw [hpoly']
    exact hN
  exact ⟨hpass, by rw [hdir', hdir]⟩

end Two

namespace PD

variable {D D' : PD} {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}

/-- **The diagram of a polygonal link is unique up to relabelling**: two codes that are both the
diagram of the same polygons differ by a bijection of the crossings and a rotation of the four
darts at each crossing. -/
theorem IsDiagramOfPolygons.iso (h : D.IsDiagramOfPolygons v) (h' : D'.IsDiagramOfPolygons v) :
    D.Iso D' := by
  classical
  have hn : D.numCrossings = D'.numCrossings := by
    rw [h.numCrossings_eq_ncard, h'.numCrossings_eq_ncard]
  obtain ⟨hv, a, b, ε, hinj, hc, hsh, hd, hl⟩ := h
  obtain ⟨-, a', b', ε', hinj', hc', hsh', hd', hl'⟩ := h'
  choose ψ hψ1 hψ2 using fun d : D.Dart =>
    exists_dartPassage_eq_dartDirection_eq (ε := ε) (ε' := ε') hinj hc hc' hsh' d
  have huniq : ∀ (d : D.Dart) (d' : D'.Dart), dartPassage a' b' d' = dartPassage a b d →
      dartDirection v a' b' ε' d' = dartDirection v a b ε d → d' = ψ d := fun d d' h1 h2 =>
    eq_of_dartPassage_eq_of_dartDirection_eq hinj' (fun c => (hc' c).2.2.2.1)
      (h1.trans (hψ1 d).symm) (h2.trans (hψ2 d).symm)
  have hψinj : Function.Injective ψ := fun d₁ d₂ h =>
    eq_of_dartPassage_eq_of_dartDirection_eq hinj (fun c => (hc c).2.2.2.1)
      (by rw [← hψ1 d₁, ← hψ1 d₂, h]) (by rw [← hψ2 d₁, ← hψ2 d₂, h])
  have hedge : ∀ d, D'.edge (ψ d) = ψ (D.edge d) := fun d =>
    huniq _ _ (dartPassage_edge_eq_of hinj hc hsh hd hinj' hc' hsh' hd' (hψ1 d) (hψ2 d)).1
      (dartPassage_edge_eq_of hinj hc hsh hd hinj' hc' hsh' hd' (hψ1 d) (hψ2 d)).2
  have hrot : ∀ c i, ((ψ (c, i)).1, (ψ (c, i)).2 + 1) = ψ (c, i + 1) := fun c i =>
    huniq _ _ (dartPassage_add_one_eq_of hinj hc hsh hinj' hc' (hψ1 (c, i)) (hψ2 (c, i))).1
      (dartPassage_add_one_eq_of hinj hc hsh hinj' hc' (hψ1 (c, i)) (hψ2 (c, i))).2
  have hψ : ∀ c (i : ZMod 4), ψ (c, i) = ((ψ (c, 0)).1, i + (ψ (c, 0)).2) := by
    intro c i
    have key : ∀ N : ℕ, ψ (c, (N : ZMod 4)) = ((ψ (c, 0)).1, (N : ZMod 4) + (ψ (c, 0)).2) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Nat.cast_succ, ← hrot, ih]
        exact Prod.ext rfl (by ring)
    have := key i.val
    rwa [ZMod.natCast_zmod_val] at this
  have heinj : Function.Injective fun c : Fin D.numCrossings => (ψ (c, 0)).1 := by
    intro c₁ c₂ h
    have h1 := hψ c₁ ((ψ (c₂, 0)).2 - (ψ (c₁, 0)).2)
    have h2 : ψ (c₁, (ψ (c₂, 0)).2 - (ψ (c₁, 0)).2) = ψ (c₂, 0) := by
      rw [h1]
      exact Prod.ext h (by ring)
    exact congrArg Prod.fst (hψinj h2)
  have hebij : Function.Bijective fun c : Fin D.numCrossings => (ψ (c, 0)).1 :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨heinj, by simp [hn]⟩
  refine ⟨?_, Equiv.ofBijective _ hebij, fun c => (ψ (c, 0)).2, ?_, ?_⟩
  · rw [hl, hl']
    congr 1
    apply Finset.filter_congr
    intro j _
    have key : ∀ {n : ℕ} (x y : Fin n → (Σ j : Fin k, Fin (m j + 1)) × ℝ),
        (∀ c, (x c).1.1 ≠ j ∧ (y c).1.1 ≠ j) ↔ ∀ p, (∃ c, p = x c ∨ p = y c) → p.1.1 ≠ j := by
      intro n x y
      constructor
      · rintro h p ⟨c, rfl | rfl⟩
        · exact (h c).1
        · exact (h c).2
      · intro h c
        exact ⟨h _ ⟨c, Or.inl rfl⟩, h _ ⟨c, Or.inr rfl⟩⟩
    rw [key a b, key a' b']
    exact forall_congr' fun p => imp_congr_left
      ((exists_eq_passage_iff hinj hsh hc p).trans (exists_eq_passage_iff hinj' hsh' hc' p).symm)
  · intro c i
    show D'.edge ((ψ (c, 0)).1, i + (ψ (c, 0)).2) = ((ψ ((D.edge (c, i)).1, 0)).1,
      (D.edge (c, i)).2 + (ψ ((D.edge (c, i)).1, 0)).2)
    rw [← hψ, ← hψ, hedge]
  · intro c i
    show D'.isOver ((ψ (c, 0)).1, i + (ψ (c, 0)).2) = D.isOver (c, i)
    rw [← hψ, Bool.eq_iff_iff]
    have hr := hrot c i
    have h1 := hψ1 (c, i)
    have h1' := hψ1 (c, i + 1)
    rw [← hr] at h1'
    rw [show ψ (c, i) = ((ψ (c, i)).1, (ψ (c, i)).2) from rfl,
      isOver_iff_height_lt hv hinj' hc', isOver_iff_height_lt hv hinj hc, h1', h1]

end PD

end Diagram
