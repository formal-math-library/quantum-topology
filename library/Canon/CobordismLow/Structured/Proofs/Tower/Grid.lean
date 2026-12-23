import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentFields

/-!
# Trimmed families of bordisms

A continuous scale `r` with values in `(0, 1]` shrinks every interval of a grid about its centre
by the factor `r`; both ends stay monotone in the interval.  A family with fields is trimmed by
cutting it to the shrunk grid.  Trimming commutes with reindexing and with pullbacks, two trims
are one, and the scale one changes nothing.

## Main definitions

* `CobordismLow.Tower.Scale`, `trimGrid`, `trim`: scales, trimmed grids and trimmed families.

## Main results

* `CobordismLow.Tower.trim_trim`, `trim_one`, `trim_reindex`.
-/

open CategoryTheory Set Canon Canon.Bordism

namespace CobordismLow.Tower

variable {n m m' l : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory} {D : FieldType n}

/-- A scale: a continuous function of the parameter with values in `(0, 1]`. -/
abbrev Scale (l : ℕ) : Type :=
  {r : C(TopologicalSimplex l, ℝ) // ∀ s, r s ∈ Ioc (0 : ℝ) 1}

/-- The scale one. -/
def Scale.one (l : ℕ) : Scale l :=
  ⟨ContinuousMap.const _ 1, fun _ => ⟨one_pos, le_rfl⟩⟩

/-- A constant scale. -/
def Scale.const (l : ℕ) (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1) : Scale l :=
  ⟨ContinuousMap.const _ c, fun _ => hc⟩

/-- The product of two scales. -/
def Scale.mul (r r' : Scale l) : Scale l :=
  ⟨r.1 * r'.1, fun s => ⟨mul_pos (r.2 s).1 (r'.2 s).1,
    mul_le_one₀ (r.2 s).2 (r'.2 s).1.le (r'.2 s).2⟩⟩

/-- A scale pulled back along a continuous map of parameters. -/
def Scale.comp {l' : ℕ} (r : Scale l) (c : C(TopologicalSimplex l', TopologicalSimplex l)) :
    Scale l' :=
  ⟨r.1.comp c, fun s => r.2 (c s)⟩

/-- The intervals shrunk about their centres by a scale. -/
noncomputable def trimIntervals {k : ℕ} (r : Scale l) (I : IntervalFamily k l) :
    IntervalFamily k l where
  lo j s := (1 + r.1 s) / 2 * I.lo j s + (1 - r.1 s) / 2 * I.hi j s
  hi j s := (1 - r.1 s) / 2 * I.lo j s + (1 + r.1 s) / 2 * I.hi j s
  continuous_lo j := by
    have := I.continuous_lo j; have := I.continuous_hi j; fun_prop
  continuous_hi j := by
    have := I.continuous_lo j; have := I.continuous_hi j; fun_prop
  lo_lt_hi j s := by nlinarith [(r.2 s).1, I.lo_lt_hi j s]
  monotone_lo s i j h := add_le_add
    (mul_le_mul_of_nonneg_left (I.monotone_lo s h) (by linarith [(r.2 s).1]))
    (mul_le_mul_of_nonneg_left (I.monotone_hi s h) (by linarith [(r.2 s).2]))
  monotone_hi s i j h := add_le_add
    (mul_le_mul_of_nonneg_left (I.monotone_lo s h) (by linarith [(r.2 s).2]))
    (mul_le_mul_of_nonneg_left (I.monotone_hi s h) (by linarith [(r.2 s).1]))

/-- A grid with all intervals shrunk about their centres by a scale. -/
noncomputable def trimGrid (r : Scale l) (I : IntervalGrid k l) : IntervalGrid k l :=
  fun i => trimIntervals r (I i)

/-- A trimmed interval lies inside the interval. -/
theorem trimGrid_refines (r : Scale l) (I : IntervalGrid k l) :
    (trimGrid r I).Refines I (ContinuousMap.id _) := fun i j s =>
  ⟨j, by
    change (I i).lo j s ≤ (1 + r.1 s) / 2 * (I i).lo j s + (1 - r.1 s) / 2 * (I i).hi j s
    nlinarith [(r.2 s).2, ((I i).lo_lt_hi j s).le], by
    change (1 - r.1 s) / 2 * (I i).lo j s + (1 + r.1 s) / 2 * (I i).hi j s ≤ (I i).hi j s
    nlinarith [(r.2 s).2, ((I i).lo_lt_hi j s).le]⟩

/-- The width of a trimmed interval is the scaled width. -/
theorem trimGrid_hi_sub_lo (r : Scale l) (I : IntervalGrid k l) (i : Fin n) (j : Fin (k i + 1))
    (s : TopologicalSimplex l) :
    (trimGrid r I i).hi j s - (trimGrid r I i).lo j s = r.1 s * ((I i).hi j s - (I i).lo j s) := by
  simp only [trimGrid, trimIntervals]
  ring

/-- Trimming twice is trimming by the product. -/
theorem trimGrid_trimGrid (r r' : Scale l) (I : IntervalGrid k l) :
    trimGrid r' (trimGrid r I) = trimGrid (r.mul r') I := funext fun i => by
  ext j s <;> simp only [trimGrid, trimIntervals, Scale.mul, ContinuousMap.mul_apply] <;> ring

/-- The scale one leaves a grid as it is. -/
theorem trimGrid_one (I : IntervalGrid k l) : trimGrid (Scale.one l) I = I := funext fun i => by
  ext j s <;> simp [trimGrid, trimIntervals, Scale.one]

/-- Trimming commutes with reindexing. -/
theorem trimGrid_reindex (r : Scale b.len) (I : IntervalGrid k b.len)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    trimGrid (r.comp (TopologicalSimplex.map f)) (I.reindex g f) = (trimGrid r I).reindex g f :=
  rfl

/-- A family with fields cut to its trimmed grid. -/
noncomputable def trim (r : Scale a.len) (σ : StructuredFamily (fieldStructure D) m k a) :
    StructuredFamily (fieldStructure D) m k a :=
  σ.restrict (ContinuousMap.id _) (trimGrid r σ.family.intervals)
    (trimGrid_refines r σ.family.intervals)

/-- A point is in a part of a trimmed family when it is in the part and in the trimmed box. -/
theorem mem_trim_part_iff {r : Scale a.len} {σ : StructuredFamily (fieldStructure D) m k a}
    {β : Fin m} {p : Point n a.len} :
    p ∈ (trim r σ).family.part β ↔
      timeParam p ∈ (trimGrid r σ.family.intervals).box ∧ p ∈ σ.family.part β :=
  Iff.rfl

/-- Trimming twice is trimming by the product of the scales. -/
theorem trim_trim (r r' : Scale a.len) (σ : StructuredFamily (fieldStructure D) m k a) :
    trim r' (trim r σ) = trim (r.mul r') σ := by
  refine StructuredFamily.eq_of_value_eq ?_ fun p _ _ => rfl
  refine BordismFamily.ext (trimGrid_trimGrid r r' σ.family.intervals) (funext fun β => ?_)
  ext p
  change timeParam p ∈ (trimGrid r' (trimGrid r σ.family.intervals)).box ∧
      (timeParam p ∈ (trimGrid r σ.family.intervals).box ∧ p ∈ σ.family.part β) ↔ _
  refine ⟨fun h => ⟨trimGrid_trimGrid r r' σ.family.intervals ▸ h.1, h.2.2⟩, fun h => ?_⟩
  have h₁ : timeParam p ∈ (trimGrid r' (trimGrid r σ.family.intervals)).box := by
    rw [trimGrid_trimGrid]; exact h.1
  exact ⟨h₁, (trimGrid_refines r' _).mapsTo_box h₁, h.2⟩

/-- The scale one changes no family. -/
theorem trim_one (σ : StructuredFamily (fieldStructure D) m k a) :
    trim (Scale.one a.len) σ = σ := by
  refine StructuredFamily.eq_of_value_eq ?_ fun p _ _ => rfl
  refine BordismFamily.ext (trimGrid_one σ.family.intervals) (funext fun β => ?_)
  ext p
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [trimGrid_one]
  exact (σ.family.isBordismFamily β).mem_box p h

/-- Trimming commutes with reindexing of families. -/
theorem trim_reindex (r : Scale b.len) (σ : StructuredFamily (fieldStructure D) m k b)
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    (trim r σ).reindex φ g f = trim (r.comp (TopologicalSimplex.map f)) (σ.reindex φ g f) := by
  refine StructuredFamily.eq_of_value_eq ?_ fun p _ _ => rfl
  refine BordismFamily.ext (trimGrid_reindex r σ.family.intervals g f).symm (funext fun β' => ?_)
  ext p
  constructor
  · rintro ⟨hbox, β, hβ, -, hp⟩
    refine ⟨hbox, IntervalGrid.Refines.mapsTo_box ?_ hbox, β, hβ, hp⟩
    exact trimGrid_refines (r.comp (TopologicalSimplex.map f)) (σ.family.intervals.reindex g f)
  · rintro ⟨hbox, -, β, hβ, hp⟩
    exact ⟨hbox, β, hβ,
      (trimGrid r σ.family.intervals).mapsTo_box_reindex g f (x := timeParam p) hbox, hp⟩

end CobordismLow.Tower
