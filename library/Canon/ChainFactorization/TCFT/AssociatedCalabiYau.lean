/-
The extended Calabi–Yau category of an open TCFT.
-/
import Canon.ChainFactorization.TCFT.QuasiEquivalence
import Canon.Lemmas.ChainFactorization.OpenPresentation.HomotopyInverse

/-!
# The extended Calabi–Yau A∞ category of an open TCFT

Open TCFTs and unital extended Calabi–Yau A∞ categories form quasi-equivalent categories.  The first
functor of the quasi-equivalence evaluates an open theory on the objects of sequences of intervals
and on the generators of `O^d_Λ`: the identifications of sequences and the discs beside strips.

## Main definitions

* `ChainFactorization.openTCFTToCalabiYau`: the quasi-equivalence.
-/

universe u

noncomputable section

namespace ChainFactorization

open CategoryTheory

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- The **quasi-equivalence of open TCFTs and unital extended Calabi–Yau categories**.  Its first
functor takes an open TCFT `Φ` to the category whose complex at a sequence `α` of intervals is
`Φ(α)`, with the comparison maps `Φ(α) ⊗ Φ(β) → Φ(α ∐ β)` of `Φ`, and whose operations, units,
pairing and inverse pairing are the values of `Φ` at the generating discs placed beside the identity
strips of `α`.

See more: costello-tcft-calabi-yau p.43
See more: costello-tcft-calabi-yau p.42
See more: costello-tcft-calabi-yau p.36
Convention: the `n`-th operation is `(-1)^n` times the disc with `n` incoming points first, outgoing last, so oriented; p.42 leaves signs and orientations open. Units, pairings: the discs. The inverse functor is chosen; any two are quasi-isomorphic. -/
def openTCFTToCalabiYau :
    QuasiEquivalence (theoryQuasiIso.{u, u, u, u} K (Open K d L))
      (UnitalExtendedCalabiYau.quasiIso.{u, u, u} (K := K) (Λ := L) (dim := d)) where
  toFunctor := TheoryCalabiYau.extendedCategory K d L
  inverse := (exists_areHomotopyInverse_extendedCategory K d L).choose
  areHomotopyInverse := (exists_areHomotopyInverse_extendedCategory K d L).choose_spec

end ChainFactorization

end
