/-
The spheres transverse to surfaces and to lines.
-/
import Canon.DefectTQFT.Bord.DefectData

/-!
# Transverse spheres of surfaces and lines

In defect data of dimension three the sphere around a surface is a pair of points and the sphere
around a line is a circle that meets the surfaces at the line one after another.  Both are built
here for any family of labels.

## Main definitions

* `DefectTQFT.StratifiedComplex.mapLabel`: a change of labels.
* `DefectTQFT.twoPointSphere a b`: two points, `a` negative and `b` positive.
* `DefectTQFT.circleSphere wall region`: a circle with the given walls in order.
-/

open Finset

noncomputable section

namespace DefectTQFT

universe u v

/-- A complex with its labels changed by maps that keep the indices. -/
def StratifiedComplex.mapLabel {n c : ℕ} {L : Fin (n + 1) → Type u} {L' : Fin (n + 1) → Type v}
    (f : ∀ i, L i → L' i) (K : StratifiedComplex L c) : StratifiedComplex L' c where
  label s := (K.label s).map fun x => ⟨x.1, f x.1 x.2⟩
  label_empty := by simp [K.label_empty]
  finite_faces := by simpa using K.finite_faces
  isSome_of_subset s t hs hts ht := by simpa using K.isSome_of_subset (by simpa using hs) hts ht
  card_le s x hx := by
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact K.card_le hy
  orient := K.orient
  orient_eq_one s h := K.orient_eq_one s fun x hx => h ⟨x.1, f x.1 x.2⟩ (by simp [hx])

variable {L : Fin 4 → Type u}

/-- The sphere around a surface between the regions `a` and `b`: the vertex `0`, negative and
labelled `a`, and the vertex `1`, positive and labelled `b`. -/
def twoPointSphere (a b : L 3) : StratifiedComplex L 3 where
  label s := if s = {0} then some ⟨3, a⟩ else if s = {1} then some ⟨3, b⟩ else none
  label_empty := by simp [eq_comm (a := (∅ : Finset ℕ))]
  finite_faces := ({{0}, {1}} : Finset (Finset ℕ)).finite_toSet.subset fun s hs => by
    simp only [Set.mem_ofPred_eq] at hs
    split_ifs at hs <;> simp_all
  isSome_of_subset s t hs hts ht := by
    split_ifs at hs with h h'
    · simp [(subset_singleton_iff.1 (h ▸ hts)).resolve_left ht.ne_empty]
    · simp [(subset_singleton_iff.1 (h' ▸ hts)).resolve_left ht.ne_empty]
    · simp at hs
  card_le s x hx := by
    split_ifs at hx with h h'
    · obtain rfl := Option.some_inj.1 hx
      simp [h]
    · obtain rfl := Option.some_inj.1 hx
      simp [h']
  orient s := if s = {0} then -1 else 1
  orient_eq_one s h := if_neg fun hs => h ⟨3, a⟩ (if_pos hs) (by simp [hs])

variable {n : ℕ} (wall : Fin n → L 2 × ℤˣ) (region : ℕ → L 3)

/-- The number of vertices of the circle around a line with `n` walls: three for every wall, and
three if there is none. -/
def circleSize (n : ℕ) : ℕ :=
  3 * max n 1

/-- The label of a vertex of a circle: every third one is the point of a wall. -/
def circleVertexLabel (v : ℕ) : Σ i, L i :=
  if h : v / 3 < n ∧ v % 3 = 0 then ⟨2, (wall ⟨v / 3, h.1⟩).1⟩ else ⟨3, region (v / 3)⟩

/-- The sign of a vertex of a circle: that of its wall. -/
def circleVertexSign (v : ℕ) : ℤˣ :=
  if h : v / 3 < n ∧ v % 3 = 0 then (wall ⟨v / 3, h.1⟩).2 else 1

/-- The labels of a circle. -/
def circleLabel (s : Finset ℕ) : Option (Σ i, L i) :=
  if s = {0, circleSize n - 1} then some ⟨3, region ((circleSize n - 1) / 3)⟩
  else if s.card = 1 ∧ s ⊆ range (circleSize n) then some (circleVertexLabel wall region (s.sup id))
  else if s.card = 2 ∧ s ⊆ range (circleSize n) ∧ s = {s.sup id - 1, s.sup id} then
    some ⟨3, region ((s.sup id - 1) / 3)⟩
  else none

/-- The sphere around a line: a circle, oriented in the direction in which its vertices increase,
that meets the wall `i` at the vertex `3 * i` with the given sign and runs through `region i`
between that vertex and the next wall. -/
def circleSphere : StratifiedComplex L 2 where
  label := circleLabel wall region
  label_empty := by simp [circleLabel, eq_comm (a := (∅ : Finset ℕ))]
  finite_faces := (range (circleSize n)).powerset.finite_toSet.subset fun s hs => by
    simp only [Set.mem_ofPred_eq, circleLabel] at hs
    refine mem_coe.2 (mem_powerset.2 ?_)
    split_ifs at hs with h h1 h2
    · subst h
      intro a ha
      simp only [mem_insert, mem_singleton, mem_range, circleSize] at ha ⊢
      omega
    · exact h1.2
    · exact h2.2.1
    · simp at hs
  isSome_of_subset s t hs hts ht := by
    have hs' : s.card ≤ 2 ∧ s ⊆ range (circleSize n) := by
      simp only [circleLabel] at hs
      split_ifs at hs with h h1 h2
      · subst h
        refine ⟨card_le_two, fun a ha => ?_⟩
        simp only [mem_insert, mem_singleton, mem_range, circleSize] at ha ⊢
        omega
      · exact ⟨h1.1.le.trans one_le_two, h1.2⟩
      · exact ⟨h2.1.le, h2.2.1⟩
      · simp at hs
    by_cases hts' : t = s
    · rwa [hts']
    · have h1 : t.card = 1 := le_antisymm (by
        have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hts, hts'⟩); omega) ht.card_pos
      simp only [circleLabel]
      split_ifs with h2 h3 h4
      · rfl
      · rfl
      · rfl
      · exact absurd ⟨h1, hts.trans hs'.2⟩ h3
  card_le s y hy := by
    simp only [circleLabel] at hy
    split_ifs at hy with h h1 h2
    · obtain rfl := Option.some_inj.1 hy
      subst h
      exact (Nat.add_le_add_right card_le_two _).trans (by simp)
    · obtain rfl := Option.some_inj.1 hy
      rw [h1.1]
      simp only [circleVertexLabel]
      split_ifs <;> simp
    · obtain rfl := Option.some_inj.1 hy
      simp [h2.1]
  orient := StratifiedComplex.topOrient (circleLabel wall region) 2 fun s =>
    if s = {0, circleSize n - 1} then -1
    else if s.card = 1 then circleVertexSign wall (s.sup id) else 1
  orient_eq_one := StratifiedComplex.topOrient_eq_one _ _ _

end DefectTQFT

end
