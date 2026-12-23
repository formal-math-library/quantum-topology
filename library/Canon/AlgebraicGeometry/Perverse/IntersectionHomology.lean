import Canon.AlgebraicTopology.IntersectionHomology.Basic

universe w

noncomputable section

namespace Perversity

/-- The (lower) middle perversity `m̄(k) = ⌊(k - 2) / 2⌋` for codimensions `k ∈ {2, …, n}`, so
`m̄(2k) = k - 1` and `m̄(2k + 1) = k - 1`. BBD allow `p(2k + 1) ∈ {k - 1, k}` indifferently, since
all their strata have even dimension and only even codimensions occur; the lower value is taken.
For `n < 2` the domain is empty and this is the empty function.

See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, p. 7.
Catalogue: rt-def-middle-perversity-intersection-homology. -/
def middle (n : ℕ) : Perversity n where
  toFun k := (k.1 - 2) / 2
  map_two _ := show (2 - 2) / 2 = 0 by norm_num
  map_succ i _ _ := show (i + 1 - 2) / 2 = (i - 2) / 2 ∨ (i + 1 - 2) / 2 = (i - 2) / 2 + 1 by
    omega

end Perversity

namespace Pseudomanifold

variable {X : Type w} [TopologicalSpace X] {n : ℕ}

/-- The middle-perversity rational intersection homology `IH_i(X) = I^{m̄}H_i(X; ℚ)` of an
`n`-dimensional pseudomanifold `X`. BBD write `IH^p_i(X) ⊗ ℚ`; here the chains have coefficients
in `ℚ` from the start, which agrees with `⊗ ℚ` by the universal coefficient theorem (`ℚ` is flat
over `ℤ`). `X` is a Goresky–MacPherson pseudomanifold (`Pseudomanifold`: closed filtration with
smooth strata and the local cone condition), not an oriented PL pseudomanifold.

See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, p. 7.
Catalogue: rt-def-middle-perversity-intersection-homology. -/
def middleIntersectionHomology (P : Pseudomanifold X n) (i : ℕ) : ModuleCat.{w} ℚ :=
  P.intersectionHomology ℚ (Perversity.middle n) i

end Pseudomanifold
