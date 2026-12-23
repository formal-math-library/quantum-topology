/-
The low degrees of complexes and of double complexes.
-/
import Canon.Lemmas.ComparisonTheorems.DeligneWeights.Edges

/-!
# The low degrees of complexes

The parts of the elements of a complex, or of a double complex, in the degrees `≤ m`.  With them a
quasi-isomorphism from an edge of a double complex gives one of the canonical truncations.

## Main definitions

* `ComparisonTheorems.DeligneWeights.sequenceLow m`, `ComparisonTheorems.DeligneWeights.totalLow m`

## Main results

* `ComparisonTheorems.DeligneWeights.isQuasiIsoOn_truncated_columns`
* `ComparisonTheorems.DeligneWeights.isQuasiIsoOn_truncated_rows`
-/

open FurtherNotions.WeightFiltration FurtherNotions.WeightFiltration.DoubleComplex

namespace ComparisonTheorems.DeligneWeights

universe u v v'

variable {k : Type u} [CommRing k]

section

variable {X : ℕ → Type v} [∀ q, AddCommGroup (X q)] [∀ q, Module k (X q)]
  {d : ∀ q, X q →ₗ[k] X (q + 1)}

/-- The part of a family in the degrees `≤ m`. -/
def sequenceLow (m : ℤ) : (∀ q, X q) →ₗ[k] ∀ q, X q where
  toFun x q := if (q : ℤ) ≤ m then x q else 0
  map_add' x y := by
    funext q
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    funext q
    simp

/-- The members of the part of a family in the degrees `≤ m`. -/
theorem sequenceLow_apply (m : ℤ) (x : ∀ q, X q) (q : ℕ) :
    sequenceLow (k := k) m x q = if (q : ℤ) ≤ m then x q else 0 := rfl

/-- A family is its part in the degrees `≤ m` if and only if its members of higher degree vanish. -/
theorem sequenceLow_eq_iff {m : ℤ} {x : ∀ q, X q} :
    sequenceLow (k := k) m x = x ↔ ∀ q : ℕ, m < q → x q = 0 := by
  refine funext_iff.trans (forall_congr' fun q => ?_)
  rw [sequenceLow_apply]
  split_ifs with h
  · exact iff_of_true rfl fun h' => absurd h' (not_lt.2 h)
  · exact ⟨fun h' _ => h'.symm, fun h' => (h' (not_le.1 h)).symm⟩

/-- The part in the degrees `≤ j` has no members in the degrees above `i` when `j ≤ i`. -/
theorem sequenceLow_sequenceLow {i j : ℤ} (h : j ≤ i) (x : ∀ q, X q) :
    sequenceLow (k := k) i (sequenceLow (k := k) j x) = sequenceLow (k := k) j x :=
  sequenceLow_eq_iff.2 fun _ hq => if_neg (not_le.2 (h.trans_lt hq))

/-- Linear maps in each degree commute with the passage to the part in low degrees. -/
theorem piMap_sequenceLow {Y : ℕ → Type v'} [∀ q, AddCommGroup (Y q)] [∀ q, Module k (Y q)]
    (f : ∀ q, X q →ₗ[k] Y q) (i : ℤ) (x : ∀ q, X q) :
    LinearMap.piMap f (sequenceLow (k := k) i x) =
      sequenceLow (k := k) i (LinearMap.piMap f x) := by
  funext q
  change f q (if (q : ℤ) ≤ i then x q else 0) = if (q : ℤ) ≤ i then f q (x q) else 0
  split_ifs
  · rfl
  · exact map_zero _

/-- The differential of the part in the degrees `≤ i` is the part of the differential in the degrees
`≤ i + 1`. -/
theorem sequenceD_sequenceLow (i : ℤ) (x : ∀ q, X q) :
    sequenceD d (sequenceLow (k := k) i x) = sequenceLow (k := k) (i + 1) (sequenceD d x) := by
  funext q
  rcases q with _ | q
  · simp [sequenceLow_apply]
  · simp only [sequenceLow_apply, sequenceD_succ]
    split_ifs <;> first | rfl | exact map_zero _ | (exfalso; push_cast at *; omega)

end

section

variable {B : DoubleComplex.{u, v} k}

variable (B) in
/-- The part of a family in the total degrees `≤ m`. -/
def totalLow (m : ℤ) : B.Total →ₗ[k] B.Total where
  toFun x p q := if (p + q : ℤ) ≤ m then x p q else 0
  map_add' x y := by
    funext p q
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    funext p q
    simp

/-- The members of the part of a family in the total degrees `≤ m`. -/
theorem totalLow_apply (m : ℤ) (x : B.Total) (p q : ℕ) :
    totalLow B m x p q = if (p + q : ℤ) ≤ m then x p q else 0 := rfl

/-- A family is its part in the total degrees `≤ m` if and only if its members of higher total
degree vanish. -/
theorem totalLow_eq_iff {m : ℤ} {x : B.Total} :
    totalLow B m x = x ↔ ∀ p q : ℕ, m < p + q → x p q = 0 := by
  refine funext_iff.trans (forall_congr' fun p => funext_iff.trans (forall_congr' fun q => ?_))
  rw [totalLow_apply]
  split_ifs with h
  · exact iff_of_true rfl fun h' => absurd h' (not_lt.2 h)
  · exact ⟨fun h' _ => h'.symm, fun h' => (h' (not_le.1 h)).symm⟩

/-- The part in the total degrees `≤ j` has no members in the total degrees above `i` when `j ≤ i`.
-/
theorem totalLow_totalLow {i j : ℤ} (h : j ≤ i) (x : B.Total) :
    totalLow B i (totalLow B j x) = totalLow B j x :=
  totalLow_eq_iff.2 fun _ _ hq => if_neg (not_le.2 (h.trans_lt hq))

/-- The total differential of the part in the degrees `≤ i` is the part of the total differential in
the degrees `≤ i + 1`. -/
theorem totalD_totalLow (i : ℤ) (x : B.Total) :
    B.totalD (totalLow B i x) = totalLow B (i + 1) (B.totalD x) := by
  funext p q
  rcases p with _ | p <;> rcases q with _ | q
  · simp [totalLow_apply]
  · simp only [totalLow_apply, totalD_zero_succ]
    split_ifs <;> first | rfl | exact map_zero _ | (exfalso; push_cast at *; omega)
  · simp only [totalLow_apply, totalD_succ_zero]
    split_ifs <;> first | rfl | exact map_zero _ | (exfalso; push_cast at *; omega)
  · simp only [totalLow_apply, totalD_succ_succ]
    split_ifs <;> first | (exfalso; push_cast at *; omega) | simp

section

variable {G : ℕ → Type v'} [∀ q, AddCommGroup (G q)] [∀ q, Module k (G q)]
  {e : ∀ q, G q →ₗ[k] G (q + 1)}

/-- **Quasi-isomorphisms from the first row respect the truncations** to the degrees `≤ m`. -/
theorem isQuasiIsoOn_truncated_columns {ε : ∀ p, G p →ₗ[k] B.X p 0}
    (h : IsQuasiIsoOn (k := k) (sequenceD e) B.totalD (firstRow B ∘ₗ LinearMap.piMap ε) ⊤ ⊤)
    (m : ℤ) : IsQuasiIsoOn (k := k) (sequenceD e) B.totalD (firstRow B ∘ₗ LinearMap.piMap ε)
      (truncated (sequenceD e) sequenceLow m) (truncated B.totalD (totalLow B) m) := by
  refine h.truncated (fun i j => sequenceLow_sequenceLow) (fun i j => totalLow_totalLow)
    sequenceD_sequenceLow totalD_totalLow (fun i x => funext₂ fun p q => ?_) m
  rw [LinearMap.comp_apply, LinearMap.comp_apply, totalLow_apply, piMap_sequenceLow]
  rcases q with _ | q
  · rw [firstRow_zero, firstRow_zero, sequenceLow_apply, Nat.cast_zero, add_zero]
  · rw [firstRow_succ, firstRow_succ, ite_self]

/-- **Quasi-isomorphisms from the first column respect the truncations** to the degrees `≤ m`. -/
theorem isQuasiIsoOn_truncated_rows {η : ∀ q, G q →ₗ[k] B.X 0 q}
    (h : IsQuasiIsoOn (k := k) (sequenceD e) B.totalD
      (LinearMap.single k (fun p => ∀ q, B.X p q) 0 ∘ₗ LinearMap.piMap η) ⊤ ⊤) (m : ℤ) :
    IsQuasiIsoOn (k := k) (sequenceD e) B.totalD
      (LinearMap.single k (fun p => ∀ q, B.X p q) 0 ∘ₗ LinearMap.piMap η)
      (truncated (sequenceD e) sequenceLow m) (truncated B.totalD (totalLow B) m) := by
  refine h.truncated (fun i j => sequenceLow_sequenceLow) (fun i j => totalLow_totalLow)
    sequenceD_sequenceLow totalD_totalLow (fun i x => funext₂ fun p q => ?_) m
  rw [LinearMap.comp_apply, LinearMap.comp_apply, totalLow_apply, piMap_sequenceLow]
  rcases p with _ | p
  · simp [sequenceLow_apply]
  · simp

end

end

end ComparisonTheorems.DeligneWeights
