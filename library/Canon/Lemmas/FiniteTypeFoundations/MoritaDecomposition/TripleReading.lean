import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Ring

/-!
# Reading the degree three term of a free group

A triple of functions `α β γ` on the generators of a free group gives a homomorphism to the
upper unitriangular matrices of size four, with `α`, `β`, `γ` above the diagonal.  Its corner
entry is additive on the term `2` of the lower central series, vanishes on the term `3`, and is
the coefficient of degree three of the Magnus expansion paired with `α ⊗ β ⊗ γ`.

## Main definitions

* `FiniteTypeFoundations.Unitriangular`: the matrices.
* `FiniteTypeFoundations.tripleReading`: the homomorphism.

## Main results

* `FiniteTypeFoundations.tripleReading_f_mul`, `FiniteTypeFoundations.tripleReading_f_eq_zero`
* `FiniteTypeFoundations.tripleReading_f_commutator`: the value at `⁅z, y⁆`, `z` a commutator.
-/

open scoped commutatorElement

namespace FiniteTypeFoundations

/-- An upper unitriangular matrix of size four over `R`, given by its six entries. -/
@[ext]
structure Unitriangular (R : Type*) where
  /-- The entry in place `(1, 2)`. -/
  a : R
  /-- The entry in place `(2, 3)`. -/
  b : R
  /-- The entry in place `(3, 4)`. -/
  c : R
  /-- The entry in place `(1, 3)`. -/
  d : R
  /-- The entry in place `(2, 4)`. -/
  e : R
  /-- The entry in place `(1, 4)`. -/
  f : R

namespace Unitriangular

variable {R : Type*} [CommRing R]

instance : Mul (Unitriangular R) :=
  ⟨fun u v => ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d + u.a * v.b, u.e + v.e + u.b * v.c,
    u.f + v.f + u.a * v.e + u.d * v.c⟩⟩

instance : One (Unitriangular R) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

instance : Inv (Unitriangular R) :=
  ⟨fun u => ⟨-u.a, -u.b, -u.c, u.a * u.b - u.d, u.b * u.c - u.e,
    -u.f + u.a * u.e + u.d * u.c - u.a * u.b * u.c⟩⟩

/-- The product of two matrices. -/
theorem mul_eq (u v : Unitriangular R) : u * v =
    ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d + u.a * v.b, u.e + v.e + u.b * v.c,
      u.f + v.f + u.a * v.e + u.d * v.c⟩ := rfl

/-- The identity matrix. -/
theorem one_eq : (1 : Unitriangular R) = ⟨0, 0, 0, 0, 0, 0⟩ := rfl

/-- The inverse of a matrix. -/
theorem inv_eq (u : Unitriangular R) : u⁻¹ = ⟨-u.a, -u.b, -u.c, u.a * u.b - u.d,
    u.b * u.c - u.e, -u.f + u.a * u.e + u.d * u.c - u.a * u.b * u.c⟩ := rfl

instance : Group (Unitriangular R) where
  mul_assoc u v w := by simp only [mul_eq]; ext <;> ring
  one_mul u := by simp only [mul_eq, one_eq]; ext <;> ring
  mul_one u := by simp only [mul_eq, one_eq]; ext <;> ring
  inv_mul_cancel u := by simp only [mul_eq, inv_eq, one_eq]; ext <;> ring

/-- The commutator of two matrices. -/
theorem commutator_eq (u v : Unitriangular R) : ⁅u, v⁆ =
    ⟨0, 0, 0, u.a * v.b - v.a * u.b, u.b * v.c - v.b * u.c,
      u.a * v.e - v.a * u.e + u.d * v.c - v.d * u.c -
        (u.a * v.b - v.a * u.b) * (u.c + v.c)⟩ := by
  simp only [commutatorElement_def, mul_eq, inv_eq]
  ext <;> ring

/-- The matrices supported beyond the first diagonal. -/
def levelOne : Subgroup (Unitriangular R) where
  carrier := {u | u.a = 0 ∧ u.b = 0 ∧ u.c = 0}
  one_mem' := ⟨rfl, rfl, rfl⟩
  mul_mem' hu hv := by simp_all [mul_eq]
  inv_mem' hu := by simp_all [inv_eq]

/-- The matrices supported at the corner. -/
def levelTwo : Subgroup (Unitriangular R) where
  carrier := {u | u.a = 0 ∧ u.b = 0 ∧ u.c = 0 ∧ u.d = 0 ∧ u.e = 0}
  one_mem' := ⟨rfl, rfl, rfl, rfl, rfl⟩
  mul_mem' hu hv := by simp_all [mul_eq]
  inv_mem' hu := by simp_all [inv_eq]

/-- Commutators lie beyond the first diagonal. -/
theorem lowerCentralSeries_one_le :
    (⊤ : Subgroup (Unitriangular R)).lowerCentralSeries 1 ≤ levelOne :=
  Subgroup.commutator_le.2 fun u _ v _ => by simp [levelOne, commutator_eq]

/-- Double commutators lie in the corner. -/
theorem lowerCentralSeries_two_le :
    (⊤ : Subgroup (Unitriangular R)).lowerCentralSeries 2 ≤ levelTwo :=
  Subgroup.commutator_le.2 fun u hu v _ => by
    obtain ⟨ha, hb, hc⟩ := lowerCentralSeries_one_le hu
    simp [levelTwo, commutator_eq, ha, hb, hc]

/-- Triple commutators vanish. -/
theorem lowerCentralSeries_three_eq :
    (⊤ : Subgroup (Unitriangular R)).lowerCentralSeries 3 = ⊥ :=
  le_bot_iff.1 <| Subgroup.commutator_le.2 fun u hu v _ => by
    obtain ⟨ha, hb, hc, hd, he⟩ := lowerCentralSeries_two_le hu
    simp [commutator_eq, ha, hb, hc, hd, he, one_eq]

end Unitriangular

variable {ι R : Type*} [CommRing R]

/-- The homomorphism of the free group that reads `α`, `β` and `γ` above the diagonal. -/
def tripleReading (α β γ : ι → R) : FreeGroup ι →* Unitriangular R :=
  FreeGroup.lift fun x => ⟨α x, β x, γ x, 0, 0, 0⟩

/-- The exponent sum of a word weighted by a function of the generators. -/
def weightSum (α : ι → R) : FreeGroup ι →* Multiplicative R :=
  FreeGroup.lift fun x => Multiplicative.ofAdd (α x)

/-- The weighted exponent sum of a generator. -/
@[simp]
theorem toAdd_weightSum_of (α : ι → R) (x : ι) :
    Multiplicative.toAdd (weightSum α (FreeGroup.of x)) = α x := by
  simp [weightSum]

/-- The entries on the first diagonal are weighted exponent sums. -/
theorem tripleReading_abc (α β γ : ι → R) (w : FreeGroup ι) :
    (tripleReading α β γ w).a = Multiplicative.toAdd (weightSum α w) ∧
      (tripleReading α β γ w).b = Multiplicative.toAdd (weightSum β w) ∧
      (tripleReading α β γ w).c = Multiplicative.toAdd (weightSum γ w) := by
  induction w using FreeGroup.induction_on with
  | C1 => simp [Unitriangular.one_eq]
  | of x => simp [tripleReading]
  | inv_of x h => simp [map_inv, Unitriangular.inv_eq, h.1, h.2.1, h.2.2]
  | mul u v hu hv =>
    simp [map_mul, Unitriangular.mul_eq, hu.1, hu.2.1, hu.2.2, hv.1, hv.2.1, hv.2.2]

/-- The reading of a term of the lower central series lies in the same term. -/
theorem tripleReading_mem (α β γ : ι → R) {k : ℕ} {w : FreeGroup ι}
    (hw : w ∈ (⊤ : Subgroup (FreeGroup ι)).lowerCentralSeries k) :
    tripleReading α β γ w ∈ (⊤ : Subgroup (Unitriangular R)).lowerCentralSeries k :=
  Subgroup.lowerCentralSeries_mono k le_top
    ((Subgroup.map_lowerCentralSeries _ (tripleReading α β γ) k).le ⟨w, hw, rfl⟩)

/-- The corner entry is additive when the left factor is a double commutator. -/
theorem tripleReading_f_mul (α β γ : ι → R) {v : FreeGroup ι}
    (hv : v ∈ (⊤ : Subgroup (FreeGroup ι)).lowerCentralSeries 2) (w : FreeGroup ι) :
    (tripleReading α β γ (v * w)).f =
      (tripleReading α β γ v).f + (tripleReading α β γ w).f := by
  obtain ⟨ha, -, -, hd, -⟩ := Unitriangular.lowerCentralSeries_two_le (tripleReading_mem α β γ hv)
  simp [map_mul, Unitriangular.mul_eq, ha, hd]

/-- The corner entry vanishes on triple commutators. -/
theorem tripleReading_f_eq_zero (α β γ : ι → R) {v : FreeGroup ι}
    (hv : v ∈ (⊤ : Subgroup (FreeGroup ι)).lowerCentralSeries 3) :
    (tripleReading α β γ v).f = 0 := by
  have h := tripleReading_mem α β γ hv
  rw [Unitriangular.lowerCentralSeries_three_eq, Subgroup.mem_bot] at h
  rw [h]; rfl

/-- The corner entry of `⁅z, y⁆` for a commutator `z`. -/
theorem tripleReading_f_commutator (α β γ : ι → R) {z : FreeGroup ι}
    (hz : z ∈ (⊤ : Subgroup (FreeGroup ι)).lowerCentralSeries 1) (y : FreeGroup ι) :
    (tripleReading α β γ ⁅z, y⁆).f =
      (tripleReading α β γ z).d * Multiplicative.toAdd (weightSum γ y) -
        Multiplicative.toAdd (weightSum α y) * (tripleReading α β γ z).e := by
  obtain ⟨ha, hb, hc⟩ := Unitriangular.lowerCentralSeries_one_le (tripleReading_mem α β γ hz)
  obtain ⟨ya, -, yc⟩ := tripleReading_abc α β γ y
  simp only [map_commutatorElement, Unitriangular.commutator_eq, ha, hb, hc, ← ya, ← yc]
  ring

/-- The second diagonal of a product of commutators. -/
theorem tripleReading_de_prod (α β γ : ι → R) {n : ℕ} (y z : Fin n → FreeGroup ι) :
    (tripleReading α β γ (List.ofFn fun i => ⁅y i, z i⁆).prod).d =
        ∑ i, (Multiplicative.toAdd (weightSum α (y i)) * Multiplicative.toAdd (weightSum β (z i)) -
          Multiplicative.toAdd (weightSum α (z i)) * Multiplicative.toAdd (weightSum β (y i))) ∧
      (tripleReading α β γ (List.ofFn fun i => ⁅y i, z i⁆).prod).e =
        ∑ i, (Multiplicative.toAdd (weightSum β (y i)) * Multiplicative.toAdd (weightSum γ (z i)) -
          Multiplicative.toAdd (weightSum β (z i)) * Multiplicative.toAdd (weightSum γ (y i))) := by
  induction n with
  | zero => simp [Unitriangular.one_eq]
  | succ n ih =>
    obtain ⟨hd, he⟩ := ih (fun i => y i.succ) (fun i => z i.succ)
    simp [List.ofFn_succ, Fin.sum_univ_succ, map_mul, map_commutatorElement,
      Unitriangular.mul_eq, Unitriangular.commutator_eq, hd, he,
      (tripleReading_abc α β γ _).1, (tripleReading_abc α β γ _).2.1,
      (tripleReading_abc α β γ _).2.2]
    constructor <;> ring

end FiniteTypeFoundations
