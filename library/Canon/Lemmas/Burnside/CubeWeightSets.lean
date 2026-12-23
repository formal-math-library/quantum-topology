/-
Sets of vertices of the cube of bounded or given weight, and their cofibre triples.
-/
import Canon.Lemmas.Burnside.ChainLength
import Canon.Lemmas.HomotopyCoherent.RestrictMap

/-!
# Vertices of the cube by weight

The morphisms of the cube category `2^n` do not raise the number of coordinates `1` of a vertex,
its *weight*.  So the vertices of weight less than `m` form a set that no morphism leaves, and
the vertices of weight `m` form an antichain, the complement of this set in the set of the
vertices of weight less than `m + 1`.  This file records the cofibre triples of sets of vertices
that the weight filtration of the realisation of a diagram on the cube uses.

## Main definitions

* `Burnside.Cube.below n m`, `Burnside.Cube.level n m`: the vertices of weight less than `m`,
  and of weight `m`.

## Main results

* `Burnside.Cube.isCofibreTriple_below`: the vertices of weight less than `m`, less than
  `m + 1`, and equal to `m` form a cofibre triple.
* `Burnside.Cube.isCofibreTriple_below_insert`, `Burnside.Cube.isCofibreTriple_pair`: the
  cofibre triples that compare the weight filtration with a pair of vertices.
-/

open CategoryTheory HomotopyCoherentDiagram

namespace Burnside

namespace Cube

variable {n : ℕ}

/-- A morphism of the cube category does not raise the weight. -/
theorem weight_le_of_hom {v w : Cube n} (f : v ⟶ w) : w.weight ≤ v.weight := by
  by_cases h : v = w
  · rw [h]
  · exact (weight_lt_of_hom f fun h' => absurd h' h).le

/-- A morphism of the cube category to a vertex of at least the same weight is an identity. -/
theorem eq_of_hom_of_weight_le {v w : Cube n} (f : v ⟶ w) (h : v.weight ≤ w.weight) : v = w := by
  by_contra hne
  have := weight_lt_of_hom f fun h' => absurd h' hne
  omega

/-- The vertices of the cube with fewer than `m` coordinates `1`. -/
def below (n m : ℕ) : Set (Cube n) := {v | v.weight < m}

/-- The vertices of the cube with exactly `m` coordinates `1`. -/
def level (n m : ℕ) : Set (Cube n) := {v | v.weight = m}

/-- A vertex lies in `below n m` exactly when fewer than `m` of its coordinates are `1`. -/
@[simp]
theorem mem_below {m : ℕ} {v : Cube n} : v ∈ below n m ↔ v.weight < m :=
  Iff.rfl

/-- A vertex lies in `level n m` exactly when exactly `m` of its coordinates are `1`. -/
@[simp]
theorem mem_level {m : ℕ} {v : Cube n} : v ∈ level n m ↔ v.weight = m :=
  Iff.rfl

/-- No two different vertices of the same weight are joined by a morphism. -/
theorem eq_of_mem_level {m : ℕ} {x y : Cube n} (hx : x ∈ level n m) (hy : y ∈ level n m)
    (f : Nonempty (x ⟶ y)) : x = y := by
  obtain ⟨f⟩ := f
  exact eq_of_hom_of_weight_le f (by rw [mem_level.1 hx, mem_level.1 hy])

/-- The vertices of a given weight form an antichain. -/
theorem isAntichain_level (n m : ℕ) :
    ∀ x ∈ level n m, ∀ y ∈ level n m, Nonempty (x ⟶ y) → x = y :=
  fun _ hx _ hy f => eq_of_mem_level hx hy f

/-- **The cofibre triple of the weight filtration**: the vertices of weight less than `m`, of
weight less than `m + 1`, and of weight `m`. -/
theorem isCofibreTriple_below (n m : ℕ) :
    IsCofibreTriple (below n m) (below n (m + 1)) (level n m) where
  isConvex := fun x y _ hxy _ hx _ => by
    obtain ⟨f⟩ := hxy
    have := weight_le_of_hom f
    have := mem_below.1 hx
    exact mem_below.2 (by omega)
  isForwardClosedIn := ⟨fun v hv => mem_below.2 (by have := mem_below.1 hv; omega),
    fun x y hxy hx _ => by
      obtain ⟨f⟩ := hxy
      have := weight_le_of_hom f
      have := mem_below.1 hx
      exact mem_below.2 (by omega)⟩
  eq_diff := by
    ext v
    simp only [mem_level, Set.mem_sdiff, mem_below]
    omega

/-- The cofibre triple of the vertices of weight less than `m`, the same with one more vertex
`w` of weight `m`, and the vertex `w` alone. -/
theorem isCofibreTriple_below_insert {m : ℕ} {w : Cube n} (hw : w.weight = m) :
    IsCofibreTriple (below n m) (insert w (below n m)) {w} where
  isConvex := fun x y z hxy hyz hx hz => by
    obtain ⟨f⟩ := hxy
    have hf := weight_le_of_hom f
    by_cases hy : y.weight < m
    · exact Or.inr hy
    · rcases hx with rfl | hx
      · exact Or.inl (eq_of_hom_of_weight_le f (by omega)).symm
      · have := mem_below.1 hx
        omega
  isForwardClosedIn := ⟨Set.subset_insert _ _, fun x y hxy hx _ => by
    obtain ⟨f⟩ := hxy
    have := weight_le_of_hom f
    have := mem_below.1 hx
    exact mem_below.2 (by omega)⟩
  eq_diff := by
    ext v
    simp only [Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_insert_iff, mem_below]
    constructor
    · rintro rfl
      exact ⟨Or.inl rfl, by omega⟩
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h h'

/-- The cofibre triple of a vertex `v` of weight `m`, a vertex `w` of weight `m + 1`, and the
two together. -/
theorem isCofibreTriple_pair {m : ℕ} {v w : Cube n} (hv : v.weight = m) (hw : w.weight = m + 1) :
    IsCofibreTriple {v} {v, w} {w} where
  isConvex := fun x y z hxy hyz hx hz => by
    obtain ⟨f⟩ := hxy
    obtain ⟨g⟩ := hyz
    have hf := weight_le_of_hom f
    have hg := weight_le_of_hom g
    rcases hx with rfl | rfl <;> rcases hz with rfl | rfl
    · exact Or.inl (eq_of_hom_of_weight_le f (by omega)).symm
    · omega
    · by_cases hy : y.weight ≤ m
      · exact Or.inl (eq_of_hom_of_weight_le g (by omega))
      · exact Or.inr (eq_of_hom_of_weight_le f (by omega)).symm
    · exact Or.inr (eq_of_hom_of_weight_le f (by omega)).symm
  isForwardClosedIn := ⟨Set.singleton_subset_iff.2 (Or.inl rfl), fun x y hxy hx hy => by
    obtain ⟨f⟩ := hxy
    have hf := weight_le_of_hom f
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rcases hy with rfl | rfl
    · rfl
    · omega⟩
  eq_diff := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_insert_iff]
    constructor
    · rintro rfl
      exact ⟨Or.inr rfl, fun h => by rw [h] at hw; omega⟩
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h

/-- The vertices of weight less than `m + 1` are restrictable to a vertex of weight `m`. -/
theorem isRestrictable_below_singleton {m : ℕ} {v : Cube n} (hv : v.weight = m) :
    IsRestrictable (below n (m + 1)) {v} := fun x y hxy hx hy => by
  obtain ⟨f⟩ := hxy
  rw [Set.mem_singleton_iff] at hy
  subst hy
  have := mem_below.1 hx
  exact ⟨eq_of_hom_of_weight_le f (by omega), mem_below.2 (by omega)⟩

/-- The vertices of weight less than `m + 1` and a vertex `w` of weight `m + 1` are restrictable
to the vertices of weight less than `m + 2`. -/
theorem isRestrictable_insert_below {m : ℕ} {w : Cube n} (hw : w.weight = m + 1) :
    IsRestrictable (insert w (below n (m + 1))) (below n (m + 1 + 1)) := fun x y hxy hx hy => by
  obtain ⟨f⟩ := hxy
  have hf := weight_le_of_hom f
  rcases hx with rfl | hx
  · refine ⟨mem_below.2 (by omega), ?_⟩
    by_cases h : y.weight < m + 1
    · exact Or.inr h
    · exact Or.inl (eq_of_hom_of_weight_le f (by omega)).symm
  · have := mem_below.1 hx
    exact ⟨mem_below.2 (by omega), Or.inr (mem_below.2 (by omega))⟩

/-- The vertices of weight less than `m + 1` and a vertex `w` of weight `m + 1` are restrictable
to `w` and a vertex of weight `m`. -/
theorem isRestrictable_insert_pair {m : ℕ} {v w : Cube n} (hv : v.weight = m)
    (hw : w.weight = m + 1) : IsRestrictable (insert w (below n (m + 1))) {v, w} :=
  fun x y hxy hx hy => by
    obtain ⟨f⟩ := hxy
    have hf := weight_le_of_hom f
    have hy' : y ∈ insert w (below n (m + 1)) := by
      rcases hy with rfl | rfl
      · exact Or.inr (mem_below.2 (by omega))
      · exact Or.inl rfl
    refine ⟨?_, hy'⟩
    rcases hx with rfl | hx
    · exact Or.inr rfl
    · have := mem_below.1 hx
      rcases hy with rfl | rfl
      · exact Or.inl (eq_of_hom_of_weight_le f (by omega))
      · omega

end Cube

end Burnside
