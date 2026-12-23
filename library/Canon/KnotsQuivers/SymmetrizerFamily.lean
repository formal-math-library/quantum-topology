/-
The finite categorified Young symmetrizers of one row.
-/
import Canon.Lemmas.Soergel.NullHom
import Canon.Lemmas.Soergel.Symmetrizer.Interface
import Canon.Soergel.Rouquier

/-!
# Families of finite categorified symmetrizers

Hogancamp's finite complexes of Soergel bimodules that categorify renormalised Young symmetrizers
of one row. They colour a link by symmetric powers of the vector representation.

* `KnotsQuivers.IsSymmetrizerFamily K`: `K l` is such a complex for every `l`, built one strand at
  a time.
-/

noncomputable section

namespace KnotsQuivers

open Soergel Soergel.BimoduleComplex Soergel.Symmetrizer

/-- The family `K` of complexes of graded bimodules, one over `l` variables for each `l`, is a
family of finite categorified symmetrizers of one row:

* `K 1` is the regular bimodule;
* every bimodule `B i` of a simple transposition kills `K l` from both sides;
* for `l ≥ 1`, with `X` the complex of the positive braid `σ_0 ⋯ σ_{l-1}` on `l + 1` strands,
  `Y` that of the inverse letters and `q` the shift by two of the internal degree, the complex
  `K (l + 1)` moved by `T^(-l) Q^l` is the cone of a chain map `q Y (K l)[y] → X (K l)[y]`.

All is up to homotopy equivalence.

See more: elias-hogancamp-torus-link-homology p.20
See more: elias-hogancamp-torus-link-homology p.21
Convention: the recursion is the rotated one of Remark 2.20, with `t^(-l/2) = T^(-l) Q^l`, the new strand last and `K l` multiplied from the right; nothing is asked of `K 0`, and the coefficient ring is any commutative ring. -/
def IsSymmetrizerFamily {k : Type} [CommRing k] (K : (l : ℕ) → BimoduleComplex k l) : Prop :=
  HtpyEquiv (K 1) (regular k 1) ∧
    (∀ l (i : Fin (l - 1)), Contractible ((soergel k l i).tensor (K l)) ∧
      Contractible ((K l).tensor (soergel k l i))) ∧
    ∀ l : ℕ, 1 ≤ l →
      IsCone ((K (l + 1)).shift l (-l))
        (((rouquierEH k (l + 1) (rising (l + 1) 0 l false)).tensor (K l).extend).shift 2 0)
        ((rouquierEH k (l + 1) (rising (l + 1) 0 l true)).tensor (K l).extend)

end KnotsQuivers
