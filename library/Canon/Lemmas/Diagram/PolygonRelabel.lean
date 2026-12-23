/-
Relabelling the diagram of a polygonal link.
-/
import Canon.Diagram.Polygonal
import Canon.Lemmas.Diagram.Polygon
import Canon.Lemmas.Diagram.PolygonStrands

/-!
# The diagram of a polygonal link, up to relabelling

A code that differs from the diagram of a polygonal link by a relabelling (`Diagram.PD.Iso`: a
bijection of the crossings and a rotation of the names of the four darts at each crossing) is a
diagram of the same polygons.

* `Diagram.dartDirection_add_one`: the direction of the next dart counterclockwise.
* `Diagram.PD.IsDiagramOfPolygons.of_iso`: relabelling invariance.
-/

open Set

namespace Diagram

variable {k : ℕ} {m : Fin k → ℕ}

section Darts

variable {n : ℕ} (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))
  (a b : Fin n → (Σ j : Fin k, Fin (m j + 1)) × ℝ) (ε : Fin n → ℤˣ)

private theorem zmod4_cases (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i
  decide

private theorem sign_mul_sign_neg {x : ℝ} (hx : x ≠ 0) :
    ((SignType.sign x : SignType) : ℤ) * ((SignType.sign (-x) : SignType) : ℤ) = -1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [sign_neg h, sign_pos (neg_pos.2 h)]
    simp
  · rw [sign_pos h, sign_neg (neg_neg_of_pos h)]
    simp

variable {v a b} in
/-- The next dart counterclockwise at a crossing leaves it in the direction of the given dart,
multiplied by the sign of the turn from the passage of the given dart to that of the next. -/
theorem dartDirection_add_one (c : Fin n) (hturn : polygonTurn v (a c).1 (b c).1 ≠ 0)
    (i : ZMod 4) :
    dartDirection v a b ε (c, i + 1) = dartDirection v a b ε (c, i) *
      SignType.sign (polygonTurn v (dartPassage a b (c, i)).1 (dartPassage a b (c, i + 1)).1) := by
  have h := sign_mul_sign_neg hturn
  rcases zmod4_cases i with rfl | rfl | rfl | rfl
  · rw [zero_add, dartDirection_one, dartDirection_zero, dartPassage_zero, dartPassage_one]
  · rw [show (1 : ZMod 4) + 1 = 2 from rfl, dartDirection_two, dartDirection_one, dartPassage_one,
      dartPassage_two, polygonTurn_swap v (a c).1 (b c).1, mul_assoc, h, mul_neg_one]
  · rw [show (2 : ZMod 4) + 1 = 3 from rfl, dartDirection_three, dartDirection_two,
      dartPassage_two, dartPassage_three, neg_mul]
  · rw [show (3 : ZMod 4) + 1 = 0 from rfl, dartDirection_zero, dartDirection_three,
      dartPassage_three, dartPassage_zero, polygonTurn_swap v (a c).1 (b c).1, neg_mul, mul_assoc,
      h, mul_neg_one, neg_neg]

end Darts

section Crossing

variable {D : PD} {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
  {a b : Fin D.numCrossings → (Σ j : Fin k, Fin (m j + 1)) × ℝ}

/-- At a crossing of the diagram of a polygonal link, the passages of a dart and of the next dart
counterclockwise lie inside two edges, have the same shadow, the shadows of their edges cross,
and the next dart is labelled over exactly when its passage is the higher of the two. -/
theorem crossing_of_dart (c : Fin D.numCrossings)
    (hne : polygonPoint v (a c) 2 ≠ polygonPoint v (b c) 2)
    (hc : (a c).2 ∈ Ioo (0 : ℝ) 1 ∧ (b c).2 ∈ Ioo (0 : ℝ) 1 ∧
      polygonShadow (polygonPoint v (a c)) = polygonShadow (polygonPoint v (b c)) ∧
      polygonTurn v (a c).1 (b c).1 ≠ 0 ∧
      (D.oddOver c = true ↔ polygonPoint v (a c) 2 < polygonPoint v (b c) 2)) (i : ZMod 4) :
    (dartPassage a b (c, i)).2 ∈ Ioo (0 : ℝ) 1 ∧ (dartPassage a b (c, i + 1)).2 ∈ Ioo (0 : ℝ) 1 ∧
      polygonShadow (polygonPoint v (dartPassage a b (c, i))) =
        polygonShadow (polygonPoint v (dartPassage a b (c, i + 1))) ∧
      polygonTurn v (dartPassage a b (c, i)).1 (dartPassage a b (c, i + 1)).1 ≠ 0 ∧
      (D.isOver (c, i + 1) = true ↔
        polygonPoint v (dartPassage a b (c, i)) 2 <
          polygonPoint v (dartPassage a b (c, i + 1)) 2) := by
  obtain ⟨ha, hb, hs, ht, ho⟩ := hc
  have ht' : polygonTurn v (b c).1 (a c).1 ≠ 0 := by
    rw [polygonTurn_swap v (a c).1 (b c).1]
    exact neg_ne_zero.2 ht
  have ho' : ∀ j : ZMod 4, ¬(j = 1 ∨ j = 3) →
      (D.isOver (c, j) = true ↔ polygonPoint v (b c) 2 < polygonPoint v (a c) 2) := by
    intro j hj
    rw [D.isOver_eq c j, decide_eq_false hj]
    constructor
    · intro h1
      have h2 : ¬ polygonPoint v (a c) 2 < polygonPoint v (b c) 2 := fun h3 => by
        rw [ho.2 h3] at h1
        exact absurd h1 (by decide)
      exact lt_of_le_of_ne (not_lt.1 h2) hne.symm
    · intro h1
      have h2 : ¬ D.oddOver c = true := fun h3 => lt_asymm (ho.1 h3) h1
      revert h2
      cases D.oddOver c <;> simp
  have ho'' : ∀ j : ZMod 4, (j = 1 ∨ j = 3) →
      (D.isOver (c, j) = true ↔ polygonPoint v (a c) 2 < polygonPoint v (b c) 2) := by
    intro j hj
    rw [D.isOver_eq c j, decide_eq_true hj, ← ho]
    cases D.oddOver c <;> simp
  rcases zmod4_cases i with rfl | rfl | rfl | rfl
  · rw [zero_add, dartPassage_zero, dartPassage_one]
    exact ⟨ha, hb, hs, ht, ho'' 1 (by decide)⟩
  · rw [show (1 : ZMod 4) + 1 = 2 from rfl, dartPassage_one, dartPassage_two]
    exact ⟨hb, ha, hs.symm, ht', ho' 2 (by decide)⟩
  · rw [show (2 : ZMod 4) + 1 = 3 from rfl, dartPassage_two, dartPassage_three]
    exact ⟨ha, hb, hs, ht, ho'' 3 (by decide)⟩
  · rw [show (3 : ZMod 4) + 1 = 0 from rfl, dartPassage_three, dartPassage_zero]
    exact ⟨hb, ha, hs.symm, ht', ho' 0 (by decide)⟩

end Crossing

namespace PD

variable {D D' : PD} {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}

/-- **Relabelling invariance**: a code that differs by a relabelling from the diagram of a
polygonal link is a diagram of the same polygons. -/
theorem IsDiagramOfPolygons.of_iso (hiso : D.Iso D') (h : D.IsDiagramOfPolygons v) :
    D'.IsDiagramOfPolygons v := by
  obtain ⟨hl, e, r, hedge, hover⟩ := hiso
  obtain ⟨hinj, a, b, ε, hab, hc, hall, hd, hloops⟩ := h
  have hturn : ∀ c, polygonTurn v (a c).1 (b c).1 ≠ 0 := fun c => (hc c).2.2.2.1
  have hne : ∀ c, polygonPoint v (a c) 2 ≠ polygonPoint v (b c) 2 := by
    intro c e2
    obtain ⟨ha, hb, hs, -, -⟩ := hc c
    have hpq : polygonPoint v (a c) = polygonPoint v (b c) := by
      ext i
      fin_cases i
      · exact congrArg Prod.fst hs
      · exact congrArg Prod.snd hs
      · exact e2
    have := hinj ⟨mem_univ _, Ioo_subset_Ico_self ha⟩ ⟨mem_univ _, Ioo_subset_Ico_self hb⟩ hpq
    have h' : Sum.elim a b (Sum.inl c) = Sum.elim a b (Sum.inr c) := this
    exact Sum.inl_ne_inr (hab h')
  -- the dart of `D` that a dart of `D'` names
  let φ : D'.Dart → D.Dart := fun d' => (e.symm d'.1, d'.2 - r (e.symm d'.1))
  have hφ : ∀ c' i', φ (c', i') = (e.symm c', i' - r (e.symm c')) := fun _ _ => rfl
  have hφedge : ∀ d', φ (D'.edge d') = D.edge (φ d') := by
    rintro ⟨c', i'⟩
    have h1 := hedge (e.symm c') (i' - r (e.symm c'))
    rw [Equiv.apply_symm_apply, sub_add_cancel] at h1
    show (e.symm (D'.edge (c', i')).1, (D'.edge (c', i')).2 - r (e.symm (D'.edge (c', i')).1)) = _
    rw [h1]
    simp [φ]
  have hφover : ∀ c' i', D'.isOver (c', i') = D.isOver (φ (c', i')) := by
    intro c' i'
    have h1 := hover (e.symm c') (i' - r (e.symm c'))
    rw [Equiv.apply_symm_apply, sub_add_cancel] at h1
    exact h1
  have hdir : ∀ d, dartDirection v a b ε d = 1 ∨ dartDirection v a b ε d = -1 :=
    dartDirection_eq_one_or hturn
  let a' : Fin D'.numCrossings → (Σ j : Fin k, Fin (m j + 1)) × ℝ :=
    fun c' => dartPassage a b (φ (c', 0))
  let b' : Fin D'.numCrossings → (Σ j : Fin k, Fin (m j + 1)) × ℝ :=
    fun c' => dartPassage a b (φ (c', 1))
  let ε' : Fin D'.numCrossings → ℤˣ :=
    fun c' => if dartDirection v a b ε (φ (c', 0)) = 1 then 1 else -1
  have hε' : ∀ c', ((ε' c' : ℤˣ) : ℤ) = dartDirection v a b ε (φ (c', 0)) := by
    intro c'
    show ((if dartDirection v a b ε (φ (c', 0)) = 1 then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) = _
    rcases hdir (φ (c', 0)) with h | h
    · rw [if_pos h, h]
      rfl
    · rw [if_neg (by rw [h]; decide), h]
      rfl
  have hφ2 : ∀ c' i', φ (c', i' + 2) = ((φ (c', i')).1, (φ (c', i')).2 + 2) := by
    intro c' i'
    rw [hφ, hφ]
    exact congrArg (Prod.mk _) (by ring)
  have hφ1 : ∀ c' i', φ (c', i' + 1) = ((φ (c', i')).1, (φ (c', i')).2 + 1) := by
    intro c' i'
    rw [hφ, hφ]
    exact congrArg (Prod.mk _) (by ring)
  have hpass : ∀ d', dartPassage a' b' d' = dartPassage a b (φ d') := by
    rintro ⟨c', i'⟩
    rcases zmod4_cases i' with rfl | rfl | rfl | rfl
    · rw [dartPassage_zero]
    · rw [dartPassage_one]
    · rw [dartPassage_two, show (2 : ZMod 4) = 0 + 2 from rfl, hφ2, dartPassage_add_two]
    · rw [dartPassage_three, show (3 : ZMod 4) = 1 + 2 from rfl, hφ2, dartPassage_add_two]
  have hturn' : ∀ c', dartDirection v a b ε (φ (c', 1)) = dartDirection v a b ε (φ (c', 0)) *
      SignType.sign (polygonTurn v (a' c').1 (b' c').1) := by
    intro c'
    have h1 := dartDirection_add_one ε (φ (c', 0)).1 (hturn _) (φ (c', 0)).2
    rw [← hφ1 c' 0, zero_add] at h1
    exact h1
  have hdir' : ∀ d', dartDirection v a' b' ε' d' = dartDirection v a b ε (φ d') := by
    rintro ⟨c', i'⟩
    rcases zmod4_cases i' with rfl | rfl | rfl | rfl
    · rw [dartDirection_zero, hε']
    · rw [dartDirection_one, hε', hturn']
    · rw [dartDirection_two, hε', show (2 : ZMod 4) = 0 + 2 from rfl, hφ2, dartDirection_add_two]
    · rw [dartDirection_three, hε', ← hturn', show (3 : ZMod 4) = 1 + 2 from rfl, hφ2,
        dartDirection_add_two]
  -- the two passages of a crossing of `D'` are those of the crossing of `D` that it names
  have hpair : ∀ c', (a' c' = a (e.symm c') ∧ b' c' = b (e.symm c')) ∨
      (a' c' = b (e.symm c') ∧ b' c' = a (e.symm c')) := by
    intro c'
    show (dartPassage a b (e.symm c', 0 - r (e.symm c')) = _ ∧
      dartPassage a b (e.symm c', 1 - r (e.symm c')) = _) ∨
      (dartPassage a b (e.symm c', 0 - r (e.symm c')) = _ ∧
      dartPassage a b (e.symm c', 1 - r (e.symm c')) = _)
    rcases zmod4_cases (r (e.symm c')) with h | h | h | h <;> rw [h]
    · exact Or.inl ⟨dartPassage_zero a b _, dartPassage_one a b _⟩
    · exact Or.inr ⟨dartPassage_three a b _, dartPassage_zero a b _⟩
    · exact Or.inl ⟨dartPassage_two a b _, dartPassage_three a b _⟩
    · exact Or.inr ⟨dartPassage_one a b _, dartPassage_two a b _⟩
  have hset : ∀ p : (Σ j : Fin k, Fin (m j + 1)) × ℝ,
      (∃ c', p = a' c' ∨ p = b' c') ↔ ∃ c, p = a c ∨ p = b c := by
    intro p
    constructor
    · rintro ⟨c', hp⟩
      refine ⟨e.symm c', ?_⟩
      rcases hpair c' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hp
      · exact hp
      · exact hp.symm
    · rintro ⟨c, hp⟩
      refine ⟨e c, ?_⟩
      rcases hpair (e c) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, e.symm_apply_apply]
      · exact hp
      · exact hp.symm
  refine ⟨hinj, a', b', ε', ?_, ?_, ?_, ?_, ?_⟩
  · -- the passages of `D'` are pairwise different
    have key : ∀ (x y : D'.Dart), (x.2 = 0 ∨ x.2 = 1) → (y.2 = 0 ∨ y.2 = 1) →
        dartPassage a b (φ x) = dartPassage a b (φ y) → x = y := by
      rintro ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ h1 h2 heq
      have hz : ∀ i j : ZMod 4, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) → ∀ ρ : ZMod 4,
          (i - ρ = j - ρ → i = j) ∧ i - ρ ≠ j - ρ + 2 := by decide
      rcases eq_or_eq_add_two_of_dartPassage_eq hab heq with h3 | h3
      · have hc12 : c₁ = c₂ := e.symm.injective (congrArg Prod.fst h3)
        subst hc12
        have := congrArg Prod.snd h3
        exact congrArg (Prod.mk c₁) ((hz i₁ i₂ h1 h2 _).1 this)
      · have hc12 : c₁ = c₂ := e.symm.injective (congrArg Prod.fst h3)
        subst hc12
        have := congrArg Prod.snd h3
        exact absurd this (hz i₁ i₂ h1 h2 _).2
    rintro (c₁ | c₁) (c₂ | c₂) heq
    · exact congrArg Sum.inl (congrArg Prod.fst
        (key (c₁, 0) (c₂, 0) (Or.inl rfl) (Or.inl rfl) heq))
    · exact absurd (congrArg Prod.snd (key (c₁, 0) (c₂, 1) (Or.inl rfl) (Or.inr rfl) heq))
        (by decide : (0 : ZMod 4) ≠ 1)
    · exact absurd (congrArg Prod.snd (key (c₁, 1) (c₂, 0) (Or.inr rfl) (Or.inl rfl) heq))
        (by decide : (1 : ZMod 4) ≠ 0)
    · exact congrArg Sum.inr (congrArg Prod.fst
        (key (c₁, 1) (c₂, 1) (Or.inr rfl) (Or.inr rfl) heq))
  · -- the crossings
    intro c'
    have h1 := crossing_of_dart (e.symm c') (hne _) (hc _) (0 - r (e.symm c'))
    have h2 : D'.oddOver c' = D.isOver (e.symm c', 0 - r (e.symm c') + 1) := by
      rw [show D'.oddOver c' = D'.isOver (c', 1) from rfl, hφover, hφ]
      exact congrArg (fun i => D.isOver (e.symm c', i)) (by ring)
    rw [h2]
    have h3 : (e.symm c', 0 - r (e.symm c') + 1) = φ (c', 1) := by
      rw [hφ]
      exact congrArg (Prod.mk _) (by ring)
    rw [h3] at h1 ⊢
    exact h1
  · -- all double points
    intro p hp q hq hpq hs
    obtain ⟨c, hcase⟩ := hall p hp q hq hpq hs
    refine ⟨e c, ?_⟩
    rcases hpair (e c) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, e.symm_apply_apply]
    · exact hcase
    · exact hcase.symm
  · -- the arcs
    intro d'
    rw [hpass, hpass, hdir', hdir', hφedge]
    have hS : {p : (Σ j : Fin k, Fin (m j + 1)) × ℝ | (∃ c', p = a' c' ∨ p = b' c') ∧
        p.1.1 = (dartPassage a b (φ d')).1.1} =
        {p | (∃ c, p = a c ∨ p = b c) ∧ p.1.1 = (dartPassage a b (φ d')).1.1} := by
      ext p
      exact and_congr_left fun _ => hset p
    rw [hS]
    exact hd (φ d')
  · -- the components without crossings
    rw [← hl, hloops]
    congr 1
    refine Finset.filter_congr fun j _ => ?_
    constructor
    · intro hj c'
      rcases hpair c' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact hj _
      · exact (hj _).symm
    · intro hj c
      have := hj (e c)
      rcases hpair (e c) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, e.symm_apply_apply] at this
      · exact this
      · exact this.symm

end PD

end Diagram
