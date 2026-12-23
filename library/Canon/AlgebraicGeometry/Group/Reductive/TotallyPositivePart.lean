import Canon.AlgebraicGeometry.Group.Reductive.Pinning
import Canon.RepresentationTheory.QuantumGroup.PBW

/-!
# The totally positive parts `U⁺(ℝ>0)` and `H(ℝ>0)` of a pinned split group over `ℝ`

Let `G` be a split reductive group over `ℝ`, given by its Hopf algebra of functions `H` with a
split maximal torus and a root datum (`HopfAlgebra.SplitReductiveGroup`), so that the group of
real points of `G` is `HopfAlgebra.Points ℝ H ℝ`. A pinning `p` of `G` fixes a base of simple
roots and, for every simple root `α_i`, the one-parameter subgroup `x_i : ℝ → G(ℝ)`,
`x_i(t) = rootPoint (p.rootHom i) t`.

* `HopfAlgebra.SplitReductiveGroup.Pinning.positiveUnipotent p` is Lusztig's totally positive
  part `U⁺(ℝ>0)` of the unipotent radical of the Borel subgroup of the pinning: the products
  `x_{i_1}(t_1) ⋯ x_{i_N}(t_N)` with all `t_j > 0`, along the reduced expressions
  `s_{i_1} ⋯ s_{i_N}` of the longest element of the Weyl group.
* `HopfAlgebra.SplitReductiveGroup.positiveTorus G` is the positive part `H(ℝ>0)` of the split
  maximal torus: the real points of the torus on which every character is positive.
-/

noncomputable section

universe u

namespace HopfAlgebra.SplitReductiveGroup

variable {H : Type u} [CommRing H] [HopfAlgebra ℝ H] {ι X Y : Type*} [Finite ι]
  [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]

/-- `H(ℝ>0)`, the positive part of the Cartan group (the split maximal torus) of a split
reductive group `G` over `ℝ`: the set of real points `h` of the torus with `χ(h) > 0` for every
character `χ` of the torus. A real point of the torus with character lattice `X` is a
homomorphism `t : X → ℝˣ`, read as the point `torusPoint G.torus t` of `G(ℝ)`, and `χ(h)` is the
value `t χ`; so `H(ℝ>0)` consists of the points `torusPoint G.torus t` with `t χ > 0` for all
`χ ∈ X`.
See more: fock-goncharov-moduli-local-systems p.13 -/
def positiveTorus (G : SplitReductiveGroup ℝ H ι X Y) : Set (Points ℝ H ℝ) :=
  {h | ∃ t : Multiplicative X →* ℝ, (∀ χ, 0 < t χ) ∧
    h = torusPoint (G.torus : H →ₐ[ℝ] AddMonoidAlgebra ℝ X) t}

/-- `U⁺(ℝ>0)`, Lusztig's totally positive part of the maximal unipotent subgroup `U⁺` of a split
reductive group `G` over `ℝ` with a pinning `p`: the set of all products
`x_{i_1}(t_1) ⋯ x_{i_N}(t_N)` in `G(ℝ)` with `t_1, …, t_N > 0`, where `s_{i_1} ⋯ s_{i_N}` is a
reduced expression of the longest element of the Weyl group in the simple reflections of the base
of `p` (`RootPairing.Base.IsReducedWordOfLongest`) and `x_i(t) = rootPoint (p.rootHom i) t` is
the one-parameter subgroup of the simple root `α_i` given by the pinning. The products are taken
along every reduced expression of the longest element; no reduced expression is chosen.
See more: fock-goncharov-moduli-local-systems p.13 -/
def Pinning.positiveUnipotent {G : SplitReductiveGroup ℝ H ι X Y} [G.rootDatum.IsReduced]
    (p : G.Pinning) : Set (Points ℝ H ℝ) :=
  {g | ∃ l : List (p.base.support × ℝ),
    p.base.IsReducedWordOfLongest (l.map fun a => (a.1 : ι)) ∧ (∀ a ∈ l, 0 < a.2) ∧
      g = (l.map fun a => rootPoint (p.rootHom a.1) a.2).prod}

end HopfAlgebra.SplitReductiveGroup
