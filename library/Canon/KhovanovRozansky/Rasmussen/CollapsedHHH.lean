import Canon.KhovanovRozansky.Rasmussen
import Canon.Soergel.Hochschild
import Canon.Soergel.Rouquier

/-!
# The triply graded homology of a braid word with the `sl(n)` bigrading

Rasmussen's spectral sequence starts at the triply graded homology of a link and converges to
its `sl(n)` homology, which has two gradings only, a homological degree and a quantum degree.
On the triply graded homology these two are collapsed from the three gradings: the quantum
degree of a class is its `q`-exponent plus `n` times its `a`-exponent, and its homological
degree is one fixed combination of the three exponents, the same for every link.

## Main definitions

* `KhovanovRozansky.Rasmussen.collapsedHHH`: the triply graded homology of the Rouquier complex
  of a braid word, in homological degree `i` and quantum degree `j` of the collapsed bigrading.
-/

namespace KhovanovRozansky
namespace Rasmussen

/-- The triply graded homology of the closed braid of the braid word `w` on `m` strands with its
triple grading collapsed to the bigrading of `sl(n)` homology, in homological degree `i` and
quantum degree `j`: the direct sum of the groups `HHH^{c, h, b}` of the Rouquier complex of `w`
over the tridegrees that collapse to `(i, j)`. A class of internal degree `c`, Hochschild degree
`h` and homological degree `b` has `a`-exponent `A = e - m + 2 h`, `q`-exponent `Q = c + 2 h + m`
and third exponent `T = 2 b - e - m`, where `e` is the writhe of `w`, the number of its letters
that are generators minus the number of those that are inverses. Its quantum degree is `Q + n A`,
the `q`-exponent plus `n` times the `a`-exponent, and its homological degree is
`(T - A) / 2 = b - e - h`, the same combination of the three exponents for every link. So the
tridegrees that collapse to `(i, j)` are listed by the Hochschild degree `h`, with
`c = j - 2 h - m - n (e - m + 2 h)` and `b = i + e + h`. The number of strands and the writhe
enter only as the shifts that make the triply graded homology of a braid word an invariant of
the link that the braid closes to. For the unknot, the closed braid of the empty word on one
strand, the triply graded homology is `ℚ[x] ⊗ Λ[θ]` with `x` of `q`-exponent `2`: the collapsed
homology is a line `a⁻¹ q^(2k+1)` in homological degree `0` and a line `a q^(2k+1)` in
homological degree `-1` for every `k ≥ 0`, and zero in the other bidegrees.

See more: Rasmussen, Some differentials on Khovanov-Rozansky homology (arXiv:math/0607544), Theorem 2
Convention: unnormalised `Soergel.HHH` in degrees `(c, h, b)` has `a`-exponent `e - m + 2 h`, `q`-exponent `c + 2 h + m`, homological degree `b - e - h`, for writhe `e` and `m` strands; the unknot is `a⁻¹ q^(2k+1)` in homological degree `0` and `a q^(2k+1)` in degree `-1`. -/
noncomputable def collapsedHHH (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool)) (i j : ℤ) :
    ModuleCat ℚ :=
  ModuleCat.of ℚ (DirectSum ℤ fun h =>
    Soergel.HHH (Soergel.rouquierEH ℚ m w) (j - 2 * h - m - n * (writhe w - m + 2 * h)) h
      (i + writhe w + h))

end Rasmussen
end KhovanovRozansky
