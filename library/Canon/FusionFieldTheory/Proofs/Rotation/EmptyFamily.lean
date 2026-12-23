import Canon.CobordismLow.Structured.Proofs.Opens.Fields
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.CommonGrid

/-!
# Empty families of bordisms with fields

Over every grid there is one family of bordisms with fields without points; reindexing it gives
the one over the reindexed grid.

## Main definitions

* `FusionFieldTheory.Rotation.emptyFamily`: the family without points over a grid.

## Main results

* `FusionFieldTheory.Rotation.eq_emptyFamily`: a family without points is that one.
* `FusionFieldTheory.Rotation.reindex_emptyFamily`: reindexing.
* `FusionFieldTheory.Rotation.reindex_combine`: blends of grids commute with reindexing.
-/

open CategoryTheory Set Canon.Bordism

noncomputable section

namespace FusionFieldTheory.Rotation

variable {n m m' l : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}

/-- The empty set is a family of bordisms over every grid. -/
theorem isBordismFamily_empty (I : IntervalGrid k l) : IsBordismFamily I ∅ where
  mem_box _ hp := hp.elim
  exists_chart := ⟨0, fun _ hp ↦ hp.elim, IsFibrewiseSubmanifold.of_local fun _ hq ↦ hq.elim⟩
  isClosed p hp _ := by simp at hp
  proper _ _ _ := by simp
  bounded := by simp
  submersive _ hp := hp.elim

variable (D : FieldType n)

/-- The family of bordisms without points over a grid. -/
def emptyBordism (I : IntervalGrid k l) : BordismFamily n m k l where
  intervals := I
  part _ := ∅
  isBordismFamily _ := isBordismFamily_empty I
  disjoint _ _ _ := by simp [Function.onFun]

/-- It has no point. -/
theorem notMem_total_emptyBordism (I : IntervalGrid k l) (p : Point n l) :
    p ∉ (emptyBordism I : BordismFamily n m k l).total := by
  simp [BordismFamily.total, emptyBordism]

/-- The family with a field and without points over a grid. -/
def emptyFamily (I : IntervalGrid k a.len) : StructuredFamily (fieldStructure D) m k a :=
  ⟨emptyBordism I, ({
    value := fun p ↦ (notMem_total_emptyBordism I p.1 p.2).elim
    continuous_value :=
      continuous_iff_continuousAt.2 fun p ↦ (notMem_total_emptyBordism I p.1 p.2).elim
    isAdmissible := fun p ↦ (notMem_total_emptyBordism I p.1 p.2).elim } :
    TangentField D (emptyBordism I : BordismFamily n m k a.len).total)⟩

variable {D}

/-- The empty family has no point. -/
theorem total_emptyFamily (I : IntervalGrid k a.len) :
    (emptyFamily D (m := m) I).family.total = ∅ :=
  eq_empty_of_forall_notMem (notMem_total_emptyBordism I)

/-- A family without points is the empty family over its grid. -/
theorem eq_emptyFamily {σ : StructuredFamily (fieldStructure D) m k a} {I : IntervalGrid k a.len}
    (hI : σ.family.intervals = I) (h : σ.family.total = ∅) : σ = emptyFamily D I := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext hI (funext fun β ↦ ?_))
    fun p hp _ ↦ ((h ▸ hp : p ∈ (∅ : Set (Point n a.len)))).elim
  exact (subset_eq_empty (subset_iUnion σ.family.part β) h :)

/-- A reindexed empty family is empty. -/
theorem reindex_emptyFamily (I : IntervalGrid k b.len) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    (emptyFamily D (m := m) I).reindex φ g f = emptyFamily D (I.reindex g f) := by
  refine eq_emptyFamily rfl (eq_empty_of_forall_notMem fun p hp ↦ ?_)
  obtain ⟨β', hβ'⟩ := mem_iUnion.1 hp
  obtain ⟨-, β, -, hβ⟩ := (hβ' : p ∈ reindexPart _ _ φ g f β')
  exact hβ

/-- A family without points stays so after reindexing. -/
theorem total_reindex_eq_empty {σ : StructuredFamily (fieldStructure D) m k b}
    (h : σ.family.total = ∅) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    (σ.reindex φ g f).family.total = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp ↦ ?_
  obtain ⟨β', hβ'⟩ := mem_iUnion.1 hp
  obtain ⟨-, β, -, hβ⟩ := (hβ' : p ∈ reindexPart _ _ φ g f β')
  exact (h ▸ mem_iUnion.2 ⟨β, hβ⟩ :
    (p.1, Canon.TopologicalSimplex.map f p.2) ∈ (∅ : Set (Point n b.len)))

/-- Blends of grids commute with reindexing. -/
theorem reindex_combine (I J : IntervalGrid k b.len)
    (u : C(Canon.TopologicalSimplex b.len, unitInterval))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    (I.combine J u).reindex g f =
      (I.reindex g f).combine (J.reindex g f) (u.comp (Canon.TopologicalSimplex.map f)) := by
  funext i
  ext t s <;>
    simp [IntervalGrid.combine, IntervalFamily.combine, IntervalGrid.reindex,
      IntervalFamily.reindex]

/-- A grid blended with itself is itself. -/
theorem combine_self (I : IntervalGrid k l) (u : C(Canon.TopologicalSimplex l, unitInterval)) :
    I.combine I u = I := by
  funext i
  ext t s <;> simp [IntervalGrid.combine, IntervalFamily.combine] <;> ring

/-- With weight zero a blend of grids is the first. -/
theorem combine_of_zero (I J : IntervalGrid k l) {u : C(Canon.TopologicalSimplex l, unitInterval)}
    (hu : ∀ s, (u s : ℝ) = 0) : I.combine J u = I := by
  funext i
  ext t s <;> simp [IntervalGrid.combine, IntervalFamily.combine, hu]

/-- With weight one a blend of grids is the second. -/
theorem combine_of_one (I J : IntervalGrid k l) {u : C(Canon.TopologicalSimplex l, unitInterval)}
    (hu : ∀ s, (u s : ℝ) = 1) : I.combine J u = J := by
  funext i
  ext t s <;> simp [IntervalGrid.combine, IntervalFamily.combine, hu]

end FusionFieldTheory.Rotation
