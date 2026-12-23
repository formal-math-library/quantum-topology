import Canon.Braid.Band

/-!
# Word length and the identity word for the band generators

The braid group on `n` strands is presented by the band generators `a_{ts}`, one for every pair
of strands `s < t`. A word in this presentation is a finite sequence of band generators and
inverses of band generators. The word length of a freely reduced word is its number of letters,
and the word without letters is the identity word.

## Main definitions

* `Braid.bandWordLength W`: the word length `|W|` of a word in the band generators.
* `Braid.identityBandWord n`: the identity word `e`, the word without letters.
-/

namespace Braid

/-- The word length `|W|` of a word `W` in the band generators of the braid group on `n` strands
and their inverses: the number of letters of `W`. A word is a finite sequence of letters
`(a, ε)`, in which `a` is a pair of strands `s < t`, standing for the band generator `a_{ts}`,
and `ε` is `true` for the generator itself and `false` for its inverse.

See more: standard textbooks
Convention: strands are numbered from 0, so the pair `(t, s)` stands for a_{t+1,s+1} of the source; the source speaks of the length of freely reduced words only, and here every letter of a word that is not freely reduced is counted as well; the length belongs to the word, not to the braid that it represents. -/
def bandWordLength {n : ℕ} (W : List (BandIndex n × Bool)) : ℕ :=
  W.length

/-- The identity word `e` in the band generators of the braid group on `n` strands and their
inverses: the empty word, the one without letters.

See more: standard textbooks -/
def identityBandWord (n : ℕ) : List (BandIndex n × Bool) :=
  []

end Braid
