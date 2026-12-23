import Canon.Braid.Band

/-!
# The positive braid monoid on the band generators, by generators and relations

Birman, Ko and Lee present a monoid `B_n^+` by one generator `a t s` for every pair of strands
`s < t` and two families of relations between words of length two. This file writes that
presentation down in the form in which it is usually printed: one relation for the commuting
pairs and two relations for every triple of strands.

## Main definitions

* `Braid.BandPositiveRel n`: the defining relations, as a relation between words.
* `Braid.BandPositiveMonoid n`: the monoid that they present.
* `Braid.BandPositiveMonoid.a t s h`: its generators.

The same monoid is `Braid.BandMonoid n` of `Canon.Braid.Band`, whose relations are written with
a letter function that is defined for every pair of strands; the isomorphism, which matches
the generators, and the properties that it carries over are in
`Canon.Braid.BandPositive.Sanity`.
-/

namespace Braid

open FreeMonoid

/-- The defining relations of the band presentation, between words `u` and `v` in the letters
`(t, s)`, `s < t`, of the free monoid. Either `u` is `(t, s) (r, q)` and `v` is `(r, q) (t, s)`
for two letters such that the integer `(t - r) * (t - q) * (s - r) * (s - q)` is positive; or,
for some `r < s < t`, `u` is `(t, s) (s, r)` and `v` is `(t, r) (t, s)`, or `u` is
`(t, r) (t, s)` and `v` is `(s, r) (t, r)`. -/
def BandPositiveRel (n : ℕ) (u v : FreeMonoid (BandIndex n)) : Prop :=
  (∃ (t s r q : Fin n) (hts : s < t) (hrq : q < r),
      0 < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q) ∧
        u = of ⟨(t, s), hts⟩ * of ⟨(r, q), hrq⟩ ∧ v = of ⟨(r, q), hrq⟩ * of ⟨(t, s), hts⟩) ∨
    ∃ (t s r : Fin n) (hts : s < t) (hsr : r < s),
      (u = of ⟨(t, s), hts⟩ * of ⟨(s, r), hsr⟩ ∧
          v = of ⟨(t, r), hsr.trans hts⟩ * of ⟨(t, s), hts⟩) ∨
        (u = of ⟨(t, r), hsr.trans hts⟩ * of ⟨(t, s), hts⟩ ∧
          v = of ⟨(s, r), hsr⟩ * of ⟨(t, r), hsr.trans hts⟩)

/-- The positive braid monoid on the band generators, `B_n^+` of Birman, Ko and Lee, as a
presented monoid. It has one generator `a t s` for every pair of strands `s < t` among `n`, and
two families of defining relations. First, `a t s * a r q = a r q * a t s` whenever the integer
`(t - r) * (t - q) * (s - r) * (s - q)` is positive, which happens exactly when the pairs
`{s, t}` and `{q, r}` are disjoint and do not interlace. Second,
`a t s * a s r = a t r * a t s = a s r * a t r` for `r < s < t`. So an element is a positive
word in the generators, two words giving the same element exactly when finitely many
applications of the relations, in either direction, turn one into the other; the product joins
two words, and the unit is the word without letters.

See more: standard textbooks
Convention: strands are numbered from 0, so the generator of the strands `s < t` is a_{t+1,s+1} of the page; for `n ≤ 1`, which the page leaves out, there is no generator and the monoid is trivial. -/
def BandPositiveMonoid (n : ℕ) : Type :=
  PresentedMonoid (BandPositiveRel n)
deriving Monoid

namespace BandPositiveMonoid

/-- The generator `a t s` of the positive braid monoid on the band generators that belongs to
the strands `s < t`: the element of the one-letter word `(t, s)`. -/
def a {n : ℕ} (t s : Fin n) (h : s < t) : BandPositiveMonoid n :=
  PresentedMonoid.of (BandPositiveRel n) ⟨(t, s), h⟩

end BandPositiveMonoid

end Braid
