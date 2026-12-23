import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.DG.SemifreeModule

/-!
# The two-term complex of a cycle

For a cycle `f` of degree zero of a dg algebra, the semifree module on generators `e₀` and `e₁` of
degrees zero and one with `d e₁ = f e₀`.  Over a commutative algebra in degree zero it is the
complex given by multiplication by `f`.

## Main definitions

* `DerivedGeometry.DGExamples.twoTerm A hf hd`: the module, with the values `twoTerm_d_zero` and
  `twoTerm_d_one` of its differential;
* `DerivedGeometry.DGExamples.multiplication k f`: the complex of an element of an algebra.
-/

universe u v

namespace DerivedGeometry.DGExamples

open SemifreeModule

section General

variable {k : Type v} [CommRing k] (A : DGAlgCat.{u} k) {f : A.carrier}

/-- The semifree module on `e₀`, `e₁` of degrees zero and one with `d e₁ = f e₀`. -/
@[reducible] noncomputable def twoTerm (hf : f ∈ A.deg 0) (hd : A.d f = 0) : SemifreeModule A where
  basis := ULift.{u} (Fin 2)
  degree i := i.down.val
  rank i := i.down.val
  differential i := if i.down = 1 then Finsupp.single ⟨0⟩ f else 0
  differential_mem i j := by
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    fin_cases i
    · simp
    · fin_cases j
      · simpa using hf
      · simp
  rank_lt i j h := by
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    fin_cases i
    · simp at h
    · fin_cases j
      · simp
      · simp at h
  differential_sq i := by
    obtain ⟨i⟩ := i
    fin_cases i
    · simp
    · simp [extendD_single, hd]

variable (hf : f ∈ A.deg 0) (hd : A.d f = 0)

/-- The coefficient of `e₀` in a boundary. -/
theorem twoTerm_d_zero (x : ULift.{u} (Fin 2) →₀ A.carrier) :
    (show ULift.{u} (Fin 2) →₀ A.carrier from (twoTerm A hf hd).toDGModule.d x) ⟨0⟩ =
      A.d (x ⟨0⟩) + Twist.twist A (x ⟨1⟩) * f := by
  show extendD A (twoTerm A hf hd).differential x ⟨0⟩ = _
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply, Finsupp.add_apply, map_add, map_add,
      add_mul]
    abel
  | single i c =>
    obtain ⟨i⟩ := i
    fin_cases i
    · simp [extendD_single]
    · simp [extendD_single]

/-- The coefficient of `e₁` in a boundary. -/
theorem twoTerm_d_one (x : ULift.{u} (Fin 2) →₀ A.carrier) :
    (show ULift.{u} (Fin 2) →₀ A.carrier from (twoTerm A hf hd).toDGModule.d x) ⟨1⟩ =
      A.d (x ⟨1⟩) := by
  show extendD A (twoTerm A hf hd).differential x ⟨1⟩ = _
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply, map_add]
  | single i c =>
    obtain ⟨i⟩ := i
    fin_cases i
    · simp [extendD_single]
    · simp [extendD_single]

end General

section Algebra

variable {k : Type u} [CommRing k] {P : Type u} [CommRing P] [Algebra k P]

/-- Multiplication by `f`, as a complex with generators in degrees zero and one. -/
noncomputable abbrev multiplication (k : Type u) [CommRing k] [Algebra k P] (f : P) :
    SemifreeModule (CommDGAlgCat.ofAlgebra k P).obj :=
  twoTerm (CommDGAlgCat.ofAlgebra k P).obj (CommDGAlgCat.mem_degreeZeroDeg_zero f) rfl

/-- The coefficients of a boundary of the complex. -/
theorem multiplication_d_zero (f : P) (u : ULift.{u} (Fin 2) →₀ P) :
    (show ULift.{u} (Fin 2) →₀ P from (multiplication k f).toDGModule.d u) ⟨0⟩ = u ⟨1⟩ * f := by
  refine (twoTerm_d_zero (CommDGAlgCat.ofAlgebra k P).obj _ _ u).trans ?_
  rw [Twist.twist_apply (CommDGAlgCat.mem_degreeZeroDeg_zero _)]
  show (0 : P) + _ = _
  simp

theorem multiplication_d_one (f : P) (u : ULift.{u} (Fin 2) →₀ P) :
    (show ULift.{u} (Fin 2) →₀ P from (multiplication k f).toDGModule.d u) ⟨1⟩ = 0 :=
  twoTerm_d_one (CommDGAlgCat.ofAlgebra k P).obj _ _ u

end Algebra

end DerivedGeometry.DGExamples
