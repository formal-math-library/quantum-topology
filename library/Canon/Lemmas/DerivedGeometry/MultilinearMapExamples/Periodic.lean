import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Ring.Int.Parity

/-!
# Periodic complexes of copies of the structure sheaf

Cochain complexes of modules on a scheme with the structure sheaf in every degree: one with zero
differential, and for an integer `s` one with the identity out of the degrees `n` with `n + s`
even and zero out of the others.

## Main definitions

* `AlgebraicGeometry.Scheme.constantComplex X`;
* `AlgebraicGeometry.Scheme.alternatingComplex X s`;
* `AlgebraicGeometry.Scheme.constantAlternating X`: the pair of the two.
-/

universe u

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.Scheme

/-- The structure sheaf, as a sheaf of modules. -/
abbrev periodicUnitModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- The structure sheaf in every degree, with zero differential. -/
def constantComplex (X : Scheme.{u}) : CochainComplex X.Modules ℤ :=
  CochainComplex.of (fun _ => periodicUnitModule X) (fun _ => 0) fun _ => Limits.zero_comp

/-- The differential out of degree `n`: the identity if `n + s` is even, otherwise zero. -/
def alternatingStep (X : Scheme.{u}) (s n : ℤ) : periodicUnitModule X ⟶ periodicUnitModule X :=
  if Even (n + s) then 𝟙 _ else 0

/-- The structure sheaf in every degree; the differential is the identity out of the degrees `n`
with `n + s` even and zero out of the others. -/
def alternatingComplex (X : Scheme.{u}) (s : ℤ) : CochainComplex X.Modules ℤ :=
  CochainComplex.of (fun _ => periodicUnitModule X) (alternatingStep X s) fun n => by
    by_cases h : Even (n + s)
    · rw [show alternatingStep X s (n + 1) = 0 from if_neg (by
        rw [add_right_comm, Int.even_add_one]; exact not_not.2 h),
        Limits.comp_zero]
    · rw [show alternatingStep X s n = 0 from if_neg h, Limits.zero_comp]

/-- The differential of the constant complex vanishes. -/
theorem constantComplex_d (X : Scheme.{u}) (n : ℤ) :
    (constantComplex X).d n (n + 1) = 0 :=
  CochainComplex.of_d (fun _ => periodicUnitModule X) (fun _ => 0) n

/-- The differential of the alternating complex out of a degree `n` with `n + s` even is
the identity. -/
theorem alternatingComplex_d_even (X : Scheme.{u}) {s n : ℤ} (h : Even (n + s)) :
    (alternatingComplex X s).d n (n + 1) = 𝟙 (periodicUnitModule X) :=
  (CochainComplex.of_d (fun _ => periodicUnitModule X) (alternatingStep X s) n).trans (if_pos h)

/-- The differential of the alternating complex out of the other degrees vanishes. -/
theorem alternatingComplex_d_odd (X : Scheme.{u}) {s n : ℤ} (h : ¬ Even (n + s)) :
    (alternatingComplex X s).d n (n + 1) = 0 :=
  (CochainComplex.of_d (fun _ => periodicUnitModule X) (alternatingStep X s) n).trans (if_neg h)

/-- A section of the constant complex in one degree, as a function. -/
def asFunction {X : Scheme.{u}} {U : X.Opens} {n : ℤ} (v : Γ((constantComplex X).X n, U)) :
    Γ(X, U) :=
  v

/-- The constant complex followed by the alternating one that starts in odd degrees. -/
def constantAlternating (X : Scheme.{u}) : Fin 2 → CochainComplex X.Modules ℤ :=
  ![constantComplex X, alternatingComplex X 1]

end AlgebraicGeometry.Scheme
