/-
The shift of the coordinates of infinite complex projective space.
-/
import Canon.Lemmas.ComplementaryLemmas.CharacteristicClass.TautologicalLine
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Basic

/-!
# The shift of `CP^∞` is homotopic to the identity

The segment from the identity of `ℂ^∞` to the shift of the coordinates by one place consists of
injective linear maps, which act on the lines.

## Main results

* `ComplementaryLemmas.ComplexInfinity.homotopic_projectiveShift`: on `CP^∞` the shift is homotopic to the
  identity.
-/

open Topology
open scoped LinearAlgebra.Projectivization unitInterval

noncomputable section

namespace ComplementaryLemmas.ComplexInfinity

/-- The shift of the coordinates of `ℂ^∞` by one place. -/
def shift : ComplexInfinity →ₗ[ℂ] ComplexInfinity :=
  Finsupp.lmapDomain ℂ ℂ (· + 1)

/-- The first coordinate after the shift is zero. -/
theorem coordinate_zero_shift (v : ComplexInfinity) : coordinate 0 (shift v) = 0 :=
  Finsupp.mapDomain_of_notMem_range (f := (· + 1)) (v : ℕ →₀ ℂ) 0 fun ⟨j, hj⟩ =>
    Nat.succ_ne_zero j hj

/-- The later coordinates after the shift. -/
theorem coordinate_succ_shift (v : ComplexInfinity) (i : ℕ) :
    coordinate (i + 1) (shift v) = coordinate i v :=
  Finsupp.mapDomain_apply (f := (· + 1)) (add_left_injective _) (v : ℕ →₀ ℂ) i

/-- The points of the segment from the identity to the shift. -/
def towardsShift (t : ℝ) : ComplexInfinity →ₗ[ℂ] ComplexInfinity :=
  ((1 - t : ℝ) : ℂ) • LinearMap.id + (t : ℂ) • shift

/-- The maps on the segment from the identity to the shift are injective. -/
theorem injective_towardsShift (t : ℝ) : Function.Injective (towardsShift t) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ext_coordinate fun i => ?_
  have h (j : ℕ) :
      ((1 - t : ℝ) : ℂ) * coordinate j v + (t : ℂ) * coordinate j (shift v) = 0 := by
    simpa [towardsShift] using congrArg (coordinate j) hv
  have key (i : ℕ) (hi : coordinate i (shift v) = 0) : coordinate i v = 0 := by
    have h0 := h i
    rw [hi, mul_zero, add_zero, mul_eq_zero] at h0
    refine h0.elim (fun ht => ?_) id
    have h1 := h (i + 1)
    have ht' : t = 1 := by
      rw [Complex.ofReal_eq_zero] at ht
      linarith
    rwa [ht, zero_mul, zero_add, ht', Complex.ofReal_one, one_mul, coordinate_succ_shift] at h1
  rw [map_zero]
  induction i with
  | zero => exact key 0 (coordinate_zero_shift v)
  | succ i ih => exact key (i + 1) ((coordinate_succ_shift v i).trans ih)

/-- The map of lines given by a map on the segment. -/
def projectiveTowardsShift (t : ℝ) : ℙ ℂ ComplexInfinity → ℙ ℂ ComplexInfinity :=
  Projectivization.map (towardsShift t) (injective_towardsShift t)

theorem continuous_projectiveTowardsShift :
    Continuous fun p : I × ℙ ℂ ComplexInfinity => projectiveTowardsShift p.1 p.2 := by
  refine canonicalLine.isQuotientMap_mk.continuous_lift_prod_right ?_
  have h : Continuous fun p : I × {v : ComplexInfinity // v ≠ 0} => towardsShift p.1 p.2.1 := by
    have ht : Continuous fun p : I × {v : ComplexInfinity // v ≠ 0} => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hv : Continuous fun p : I × {v : ComplexInfinity // v ≠ 0} => p.2.1 :=
      continuous_subtype_val.comp continuous_snd
    exact ((Complex.continuous_ofReal.comp (continuous_const.sub ht)).smul hv).add
      ((Complex.continuous_ofReal.comp ht).smul
        ((continuous_linearMap (shift.restrictScalars ℝ)).comp hv))
  have h' : Continuous fun p : I × {v : ComplexInfinity // v ≠ 0} =>
      (⟨towardsShift p.1 p.2.1, fun hp => p.2.2 (injective_towardsShift _
        (hp.trans (map_zero _).symm))⟩ : {v : ComplexInfinity // v ≠ 0}) :=
    h.subtype_mk _
  exact canonicalLine.isQuotientMap_mk.continuous.comp h'

/-- The shift as a map of `CP^∞`. -/
def projectiveShift : C(ℙ ℂ ComplexInfinity, ℙ ℂ ComplexInfinity) :=
  (⟨_, continuous_projectiveTowardsShift⟩ : C(I × ℙ ℂ ComplexInfinity, ℙ ℂ ComplexInfinity)).comp
    ⟨fun L => (1, L), by fun_prop⟩

theorem projectiveTowardsShift_zero (L : ℙ ℂ ComplexInfinity) : projectiveTowardsShift 0 L = L := by
  induction L using Projectivization.ind with
  | h v hv =>
    rw [projectiveTowardsShift, Projectivization.map_mk]
    congr 1
    simp [towardsShift]

/-- On `CP^∞` the shift is homotopic to the identity. -/
theorem homotopic_projectiveShift :
    (ContinuousMap.id (ℙ ℂ ComplexInfinity)).Homotopic projectiveShift :=
  ⟨{ toFun := fun p => projectiveTowardsShift p.1 p.2
     continuous_toFun := continuous_projectiveTowardsShift
     map_zero_left := fun L => projectiveTowardsShift_zero L
     map_one_left := fun _ => rfl }⟩

end ComplementaryLemmas.ComplexInfinity
