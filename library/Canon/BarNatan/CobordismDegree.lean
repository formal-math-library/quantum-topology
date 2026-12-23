/-
The degree of a cobordism between smoothings.
-/
import Canon.BarNatan.Cobordism

/-!
# The degree of a cobordism

Bar-Natan grades the cobordisms between the smoothings with a given set `B` of boundary points:
the degree of a cobordism `C` is `χ(C) - |B| / 2`, its Euler characteristic minus half the
number of the boundary points.

## Main definitions

* `BarNatan.Cobordism.eulerChar`: the Euler characteristic of the surface of a cobordism.
* `BarNatan.Cobordism.deg`: the degree of a cobordism.
-/

namespace BarNatan

namespace Cobordism

variable {k : ℕ} {O O' : Smoothing k}

/-- The Euler characteristic `χ(C)` of the surface of a cobordism: a component of genus `g` that
is bounded by `b` circles of the boundary curve contributes `2 - 2 * g - b`, and a component
without boundary of genus `g` contributes `2 - 2 * g`. The components with boundary are given by
their sets of ports, and the genus is the same at all the ports of a component. -/
def eulerChar (C : Cobordism O O') : ℤ :=
  ∑ K ∈ Finset.univ.image C.cls, (2 - 2 * ((K.sup C.genus : ℕ) : ℤ) - circleCount O O' K) +
    (C.closed.map fun g : ℕ => 2 - 2 * (g : ℤ)).sum

/-- The degree of a cobordism `C` between two smoothings with the set `B` of boundary points:
`deg C = χ(C) - |B| / 2`, the Euler characteristic of the surface `C` minus half the number of
the points of `B`.

Convention: the cobordisms are those of `BarNatan.Cobordism`, given by their components and genera, and the set `B` is recorded by its number `k` of points; `k` is even as soon as there is a smoothing, since the arcs pair the boundary points, so the half `k / 2` is taken among the natural numbers and the degree is an integer.

See more: bar-natan-tangles-cobordisms p.26
See more: bar-natan-tangles-cobordisms p.26 -/
def deg (C : Cobordism O O') : ℤ :=
  C.eulerChar - (k / 2 : ℕ)

end Cobordism

end BarNatan
