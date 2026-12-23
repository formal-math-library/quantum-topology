import Canon.ClassicalLanglands.BorelTorus
import Canon.ClassicalLanglands.LoopQuotientSheaf

/-!
# Orbits in the affine Grassmannian

For a Borel subgroup of `G = Spec H` with a maximal torus and unipotent radical `N`, a cocharacter
`l` of the torus gives the point `t^l` of the affine Grassmannian `LG/L⁺G`. This file defines, as
sets of `k`-points, the orbit of `t^l` under `L⁺G` and its orbit under `N(k((t)))`.

## Main definitions

* `HopfAlgebra.BorelTorus.grassmannianPoint`: the point `t^l`.
* `HopfAlgebra.BorelTorus.arcOrbit`: the orbit `Gr^l`.
* `HopfAlgebra.BorelTorus.semiInfiniteOrbit`: the orbit `S_l`.
-/

noncomputable section

universe u

open CategoryTheory

namespace HopfAlgebra.BorelTorus

open AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)

/-- The element `t^l = l(t)` of `G(k((t)))` of a cocharacter `l` of the torus. -/
def loopPoint (l : X →+ ℤ) : LoopGroup k H k :=
  AffineGrassmannian.tPow k H (P.cocharacterHom l)

/-- The point `t^l` of the affine Grassmannian given by a cocharacter `l` of the torus.

See more: zhu-intro-affine-grassmannians p.23 -/
def grassmannianPoint (l : X →+ ℤ) : (loopQuotient k H).obj (CommAlgCat.of k k) :=
  loopQuotientPoint k H (CommAlgCat.of k k) (P.loopPoint l)

/-- The orbit `Gr^l` of `t^l` under `L⁺G`, on `k`-points: the classes of `g t^l` for
`g ∈ G(k⟦t⟧)`.

See more: zhu-intro-affine-grassmannians p.24, decataldo-migliorini-decomposition p.72, beilinson-drinfeld-hitchin p.193
Convention: the orbit is the set of its `k`-points; as `k` is algebraically closed, they determine it as a reduced locally closed subscheme of the affine Grassmannian, open in its closure. -/
def arcOrbit (l : X →+ ℤ) : Set ((loopQuotient k H).obj (CommAlgCat.of k k)) :=
  Set.range fun g : ArcGroup k H k => loopQuotientPoint k H (CommAlgCat.of k k)
    (ArcGroup.toLoopGroup k H k g * P.loopPoint l)

/-- The semi-infinite orbit `S_l`: the classes of `n t^l` for the points `n` of the unipotent
radical `N` of the Borel subgroup with values in `k((t))`.

See more: zhu-intro-affine-grassmannians p.64 -/
def semiInfiniteOrbit (l : X →+ ℤ) : Set ((loopQuotient k H).obj (CommAlgCat.of k k)) :=
  (fun n => loopQuotientPoint k H (CommAlgCat.of k k) (n * P.loopPoint l)) ''
    {n : LoopGroup k H k | ∀ a ∈ P.radical, n.val.ofConv a = 0}

end HopfAlgebra.BorelTorus
