/-
The hook subquotient complexes of a knot complex, which model large surgeries on a knot.
-/
import Canon.HeegaardFloer.Holomorphic.HatComplex
import Canon.KnotFloer.MappingCone

/-!
# The hook complexes of large surgeries

A knot complex `C` gives the full complex `CFK^∞`, whose basis element `[x, a]` has the level
`(i, j) = (a, a + A x)` in the plane.  For an integer `s` the levels with `max (i, j - s) = 0`
form a hook, which is neither closed upwards nor downwards but contains every level between two
of its levels; so they span a subquotient of the full complex.

## Main definition

* `FloerAnalysis.hatSurgeryHomology C s`: the homology of the subquotient complex
  `C{max (i, j - s) = 0}`.
-/

open KnotFloer Finsupp

namespace FloerAnalysis

variable {G : Type*}

/-- The levels `(i, j)` of the plane with `max (i, j - s) = 0`. -/
def hookRegion (s : ℤ) : Set (ℤ × ℤ) :=
  {p | max p.1 (p.2 - s) = 0}

/-- A level between two levels of the hook of `s` lies on it. -/
theorem ordConnected_hookRegion (s : ℤ) : (hookRegion s).OrdConnected :=
  ⟨fun _ hx _ hy _ hz => le_antisymm
    ((max_le_max hz.2.1 (sub_le_sub_right hz.2.2 s)).trans_eq hy)
    (hx.symm.le.trans (max_le_max hz.1.1 (sub_le_sub_right hz.1.2 s)))⟩

/-- The homology `H(C{max (i, j - s) = 0})` of the **hook subquotient complex** of a knot complex
`C` at an integer `s`, over the field with two elements and without a grading.

The full complex has the basis `[x, a]`, of level `(i, j) = (a, a + A x)`, and its differential
raises neither `i` nor `j`.  Those with `max (i, j - s) ≤ 0` span a subcomplex, those with
`max (i, j - s) < 0` a smaller one.  The quotient has the basis of the `[x, a]` with
`max (i, j - s) = 0` and the differential with all other terms dropped, as in `KnotFloer.region`;
it is the source's `CFK⁰` at the label `s`.

Here `j - i` is the Alexander grading of `C`, so that `s` is the source's `m`.

It is a construction from `C` alone, the algebraic side of the large surgery theorem; neither
the surgery nor that isomorphism enters the definition.

See more: ozsvath-szabo-knot-floer-homology p.17 ; ozsvath-szabo-knot-invariants p.26
Convention: over 𝔽₂, grading forgotten, j - i the Alexander grading, s the source's m; C is any algebraic knot complex; this is only the hook complex's homology, its isomorphism with a summand of the hat Floer homology of a large surgery being a theorem, not part of the definition. -/
noncomputable def hatSurgeryHomology (C : KnotComplex G) (s : ℤ) : ModuleCat (ZMod 2) :=
  HeegaardFloer.differentialHomology
    (region C (hookRegion s) (ordConnected_hookRegion s)).differential

end FloerAnalysis
