/-
The real part of the maximal cyclotomic subfield of a field.
-/
import Canon.FieldTheory.MaxCyclotomic

/-!
# The real subfield of the maximal cyclotomic subfield

For a field `k` of characteristic zero, Drinfeld, Gelaki, Nikshych and Ostrik write
`k_cyc^R` for the subfield of the maximal cyclotomic subfield `k_cyc` whose elements are
fixed by complex conjugation; it is the largest totally real subfield of `k_cyc`.

## Main definitions

* `maxCyclotomicReal k : Subfield k`: the elements of `maxCyclotomic k` fixed by
  `cyclotomicConj k`.
-/

/-- The subfield `k_cyc^R` of a field `k`: the elements `z` of the maximal cyclotomic
subfield `maxCyclotomic k` with `z̄ = z`, where `z ↦ z̄` is the complex conjugation
`cyclotomicConj k`. It is a subfield of `k`, contained in `maxCyclotomic k`.

See more: dgno-braided-fusion-i p.9
Convention: defined for every field `k`, not only for algebraically closed fields of characteristic zero as in the source; where `cyclotomicConj k` is the identity by default, which happens only in positive characteristic, it is all of `maxCyclotomic k`. -/
noncomputable def maxCyclotomicReal (k : Type*) [Field k] : Subfield k :=
  (RingHom.eqLocusField (cyclotomicConj k : maxCyclotomic k →+* maxCyclotomic k)
    (RingHom.id (maxCyclotomic k))).map (maxCyclotomic k).subtype
