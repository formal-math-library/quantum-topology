/-
Homotopy equivalence of bigraded complexes over a polynomial ring in one variable.
-/
import Canon.BorderedKnot.VHomology

/-!
# Homotopy equivalence of bigraded complexes

Two bigraded complexes over `F[v]`, `F` the field with two elements, have the same homotopy type if
there are bigraded chain maps between them that are inverse to each other up to bigraded homotopies.

## Main definitions

* `FurtherNotions.BigradedHomotopyEquivalent`: homotopy equivalence of bigraded complexes.
-/

namespace FurtherNotions

open BorderedKnot Polynomial

set_option maxSynthPendingDepth 3

variable {w : ℚ}

/-- The map raises the Maslov grading by `e` and keeps the Alexander grading: the image of an
element of bidegree `(d, s)` has bidegree `(d + e, s)`. -/
def HasMaslovDegree (C C' : BigradedVComplex w) (e : ℤ)
    (f : (C.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C'.Gen →₀ (ZMod 2)[X]) : Prop :=
  ∀ d s z, C.IsHomogeneous d s z → C'.IsHomogeneous (d + e) s (f z)

/-- Two bigraded complexes over `F[v]` are *homotopy equivalent*, or have the same bigraded
homotopy type: there are chain maps `f` and `g` between them, in the two directions, and homotopies
`h` and `h'` from their composites to the identities.  All four are linear over `F[v]` and keep the
Alexander grading; the chain maps keep the Maslov grading, and the homotopies raise it by one.

See more: ozsvath-szabo-knot-floer-integer-surgeries p.12
See more: ozsvath-szabo-kauffman-states-bordered p.106
Convention: the plain complexes of the source are here bigraded over the polynomials in `v`, so all maps are linear over these and bigraded, the homotopies of bidegree `(1, 0)`.  The sign of `∂ h - h ∂` does not matter over `F`.  That both sides are complexes is part of the relation. -/
def BigradedHomotopyEquivalent (C C' : BigradedVComplex w) : Prop :=
  C.IsComplex ∧ C'.IsComplex ∧
    ∃ (f : (C.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C'.Gen →₀ (ZMod 2)[X])
      (g : (C'.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C.Gen →₀ (ZMod 2)[X])
      (h : (C.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C.Gen →₀ (ZMod 2)[X])
      (h' : (C'.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C'.Gen →₀ (ZMod 2)[X]),
      (HasMaslovDegree C C' 0 f ∧ C'.differential ∘ₗ f = f ∘ₗ C.differential) ∧
      (HasMaslovDegree C' C 0 g ∧ C.differential ∘ₗ g = g ∘ₗ C'.differential) ∧
      (HasMaslovDegree C C 1 h ∧
        g ∘ₗ f - LinearMap.id = C.differential ∘ₗ h + h ∘ₗ C.differential) ∧
      HasMaslovDegree C' C' 1 h' ∧
        f ∘ₗ g - LinearMap.id = C'.differential ∘ₗ h' + h' ∘ₗ C'.differential

end FurtherNotions
