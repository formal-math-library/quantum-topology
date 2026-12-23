import Canon.Lemmas.Braid.BandCanonicalForm

/-!
# Cycling and decycling of a braid

Birman, Ko and Lee write every braid `W` on `n` strands in exactly one way as
`W = δ ^ u * (A₁ * ⋯ * Aₖ)`, its left-canonical form for the band generators. Two conjugates
of `W` are read off this form. The cycling of `W` moves the first factor `A₁` to the end, and
the decycling moves the last factor `Aₖ` to the front; since `δ` does not commute with the
factors, the factor that moves past `δ ^ u` is twisted by a power of the automorphism
`τ X = δ⁻¹ * X * δ`. Repeated cycling and decycling bring a braid into the super summit set of
its conjugacy class.

## Main definitions

* `Braid.bandShift n`: the automorphism `τ` of the braid group on `n` strands.
* `Braid.bandLeftCanonicalForm W`: the exponent `u` and the list of factors of the
  left-canonical form of `W`.
* `BraidGroup.cycling W`, `BraidGroup.decycling W`: the cycling and the decycling of `W`.

The relations `Garside.IsCycling` and `Garside.IsDecycling` of `Canon.Garside.Cycling`, taken
for the band generators and `δ`, are the graphs of these two functions.
-/

namespace Braid

variable {n : ℕ}

/-- The index-shifting automorphism `τ` of the braid group on `n` strands: conjugation by the
element `δ`, in the form `τ X = δ⁻¹ * X * δ`. -/
def bandShift (n : ℕ) : MulAut (BraidGroup n) :=
  MulAut.conj (dualGarside n)⁻¹

/-- The left-canonical form of the braid `W` for the band generators and the element `δ`, as
the pair of its exponent `u` and its list `[A₁, …, Aₖ]` of canonical factors, so that
`W = δ ^ u * (A₁ * ⋯ * Aₖ)`. Every braid has such a form, and exactly one when `n ≥ 2`; for
`n ≤ 1` the braid group is trivial and the forms are the pairs `(u, [])`. -/
noncomputable def bandLeftCanonicalForm (W : BraidGroup n) : ℤ × List (BraidGroup n) :=
  Classical.choose (show ∃ p : ℤ × List (BraidGroup n),
    Garside.IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W p.1 p.2 from
    exists_isLeftCanonicalForm_band W)

end Braid

namespace BraidGroup

open Braid

variable {n : ℕ}

/-- The cycling `c(W)` of the braid `W` on `n` strands. If `W = δ ^ u * (A₁ * A₂ * ⋯ * Aₖ)` is
the left-canonical form of `W` for the band generators and `k ≥ 1`, then
`c(W) = δ ^ u * (A₂ * ⋯ * Aₖ) * τ ^ (-u) A₁`, where `τ X = δ⁻¹ * X * δ`: the first factor is
taken away from the front and its image under `τ ^ (-u)` is put at the end. If `k = 0`, so that
`W = δ ^ u`, then `c(W) = W`.

See more: birman-brendle-braids-survey p.65
Convention: strands and generators are numbered from 0; every braid has a left-canonical form, one is chosen, and it is the only one when `n ≥ 2` (Birman–Ko–Lee, Theorem 3.10); for `n ≤ 1` the braid group is trivial, every form has `k = 0`, and `c(W) = W = 1`. -/
noncomputable def cycling (W : Braid.BraidGroup n) : Braid.BraidGroup n :=
  match bandLeftCanonicalForm W with
  | (_, []) => W
  | (u, A :: l) => dualGarside n ^ u * l.prod * (bandShift n ^ (-u)) A

/-- The decycling `d(W)` of the braid `W` on `n` strands. If `W = δ ^ u * (A₁ * ⋯ * Aₖ₋₁ * Aₖ)`
is the left-canonical form of `W` for the band generators and `k ≥ 1`, then
`d(W) = δ ^ u * τ ^ u Aₖ * (A₁ * ⋯ * Aₖ₋₁)`, where `τ X = δ⁻¹ * X * δ`: the last factor is taken
away from the end and its image under `τ ^ u` is put right after `δ ^ u`. If `k = 0`, so that
`W = δ ^ u`, then `d(W) = W`.

See more: birman-brendle-braids-survey p.65
Convention: strands and generators are numbered from 0; every braid has a left-canonical form, one is chosen, and it is the only one when `n ≥ 2` (Birman–Ko–Lee, Theorem 3.10); for `n ≤ 1` the braid group is trivial, every form has `k = 0`, and `d(W) = W = 1`. -/
noncomputable def decycling (W : Braid.BraidGroup n) : Braid.BraidGroup n :=
  match bandLeftCanonicalForm W with
  | (u, l) =>
    match l.getLast? with
    | none => W
    | some A => dualGarside n ^ u * (bandShift n ^ u) A * l.dropLast.prod

end BraidGroup
