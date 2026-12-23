import Canon.Braid.Band
import Canon.Garside.Basic

/-!
# The super summit set is an invariant of the conjugacy class

For the band generators and the element `δ_n`, conjugate braids have the same super summit
set.
-/

namespace Braid

/-- **The super summit set is a conjugacy invariant** (Birman, Ko and Lee). Let `n ≥ 1` and let
`W` and `W'` be conjugate braids on `n` strands. The super summit sets of `W'` and of `W`, taken
for the band generators and the element `δ_n`, are equal.

Catalogue: qt-lem-the-super-summit-set-is-a-conjugacy-invariant
First proved or stated (we believe): Elrifai, Morton (1994), Algorithms for positive braids; Birman, Ko, Lee (1998), A new approach to the word and conjugacy problems in the braid groups (band-generator version). -/
theorem superSummitSet_eq_of_isConj (n : ℕ) (hn : 1 ≤ n) (W W' : BraidGroup n)
    (h : IsConj W W') :
    Garside.superSummitSet (bandGenerators n) (dualGarside n) W' =
      Garside.superSummitSet (bandGenerators n) (dualGarside n) W := sorry

end Braid
