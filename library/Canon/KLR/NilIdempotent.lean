import Canon.KLR.Algebra
import Canon.Lemmas.KLR.Basic

/-!
# The idempotent `e_{i,m}` of `R(m i)`

For a vertex `i` and `m ≥ 0` all strands of `R(m i)` have the colour `i`, and `R(m i)` is the
nilHecke ring `NH_m` on the generators `x_a`, `τ_a`. This file defines the element
`e_{i,m} = x_1^{m-1} x_2^{m-2} ⋯ x_{m-1} τ_{w_0}`, where `τ_{w_0}` is the product of crossings
along a reduced word of the longest permutation `w_0` of the `m` strands.
-/

universe u v

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- The product of dots `x_1^{n-1} x_2^{n-2} ⋯ x_{n-1}` of `R(ν)`, `n = |ν|`: the `a`-th strand
from the left (counted from `0`) carries `n - 1 - a` dots. -/
noncomputable def stairDots (ν : Multiset I) : KLRAlgebra Q ν :=
  (List.ofFn fun a : Fin (Multiset.card ν) => dotSum Q a ^ (Multiset.card ν - 1 - a.1)).prod

/-- The product of crossings `τ_{w_0}` of `R(ν)` along the reduced word
`(s_1) (s_2 s_1) (s_3 s_2 s_1) ⋯ (s_{n-1} ⋯ s_1)` of the longest permutation `w_0` of the
`n = |ν|` strands. -/
noncomputable def longCross (ν : Multiset I) : KLRAlgebra Q ν :=
  (List.ofFn fun m : Fin (Multiset.card ν) =>
    (List.ofFn fun a : Fin m.1 =>
      crossSum Q ⟨m.1 - 1 - a.1, by have := a.2; have := m.2; omega⟩).prod).prod

/-- The idempotent `e_{i,m}` of `R(m i)`, which corresponds to
`e_m = x_1^{m-1} x_2^{m-2} ⋯ x_{m-1} ∂_{w_0}` under the identification of `R(m i)` with the
nilHecke ring `NH_m` (`x_a` the dots, `∂_a` the crossings).

See more: khovanov-lauda-i p.11
See more: khovanov-lauda-i p.12 -/
noncomputable def nilIdem (i : I) (m : ℕ) : KLRAlgebra Q (m • ({i} : Multiset I)) :=
  stairDots Q (m • ({i} : Multiset I)) * longCross Q (m • ({i} : Multiset I))

end KLRAlgebra
