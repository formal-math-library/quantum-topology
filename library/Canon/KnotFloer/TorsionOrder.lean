/-
The torsion order and the torsion distance of minus knot Floer homology.
-/
import Canon.Grid.Link
import Canon.Grid.MarkedMinusHomology
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.ZMod.Basic

/-!
# Torsion order and torsion distance

The minus knot Floer homology of a knot is a module over `F₂[v]`.  Its torsion order is the least
power of `v` that kills its torsion, and the torsion distance of two knots is the least power
`v ^ d` whose images in the two modules are isomorphic.

Knot Floer homology is taken in its combinatorial form: for a grid diagram `G` that presents the
knot and the column `c` of one of its `O`s, the module is `G.markedMinusHomology` over `ZMod 2`
with the single variable acting as that of the column `c`.

## Main definitions

* `Module.powTorsionOrder v M`: the least `k` with `v ^ k` killing the torsion of `M`.
* `Module.powRangeDistance v M N`: the least `d` with `v ^ d • M` isomorphic to `v ^ d • N`.
* `KnotFloer.torsionOrder K`, `KnotFloer.torsionDistance K K'`: the same numbers for knots.
-/

open scoped Manifold

namespace Module

/-- The torsion order `Ord_v(M)` of a module `M` for the scalar `v`: the least natural number `k`
such that `v ^ k • x = 0` for every torsion element `x` of `M`, and `⊤` when there is none.

See more: jmz-knot-cobordisms-bridge p.5
Convention: the source's ring is `F₂[v]`; any commutative ring and any scalar `v` are allowed, torsion being that by non-zero-divisors. -/
noncomputable def powTorsionOrder {R : Type*} [CommRing R] (v : R) (M : Type*) [AddCommGroup M]
    [Module R M] : ℕ∞ :=
  sInf (((↑) : ℕ → ℕ∞) '' {k : ℕ | ∀ x ∈ Submodule.torsion R M, v ^ k • x = 0})

/-- The least natural number `d` for which the submodules `v ^ d • M` and `v ^ d • N` are
isomorphic modules, and `⊤` when there is none.

See more: jmz-knot-cobordisms-bridge p.9
Convention: the source's ring is `F₂[v]`; any commutative ring and any scalar `v` are allowed; the isomorphism is one of modules, no grading being asked. -/
noncomputable def powRangeDistance {R : Type*} [CommRing R] (v : R) (M N : Type*) [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] : ℕ∞ :=
  sInf (((↑) : ℕ → ℕ∞) '' {d : ℕ | Nonempty (LinearMap.range (LinearMap.lsmul R M (v ^ d)) ≃ₗ[R]
    LinearMap.range (LinearMap.lsmul R N (v ^ d)))})

end Module

namespace KnotFloer

/-- The torsion order `Ord_v(K)` of a knot `K` of the 3-sphere: the torsion order of its minus
knot Floer homology `HFK⁻(K)` over `F₂[v]`.

For a grid diagram `G` and a column `c` such that `G` presents `K` with the `O` of column `c` on
it, `HFK⁻(K)` is the minus grid homology of `G` over `ZMod 2`, a module over the polynomial ring in
one variable `v` that acts as the variable of column `c`.  The value is the infimum over all such
`(G, c)`, all of which give the same module up to isomorphism.

The source's module comes from a Heegaard diagram of `K` with two basepoints `w`, `z`: it is the
homology of the free module over `F₂[v]` on the points of `T_α ∩ T_β`, whose differential counts the
holomorphic disks of Maslov index one off `w` with the weight `v^{n_z}`.  For every such diagram its
torsion order is this number, by `KnotFloer.torsionOrder_le_iff_of_holomorphicDisks`.

See more: jmz-knot-cobordisms-bridge p.5
Convention: `HFK⁻` is read in its combinatorial form, minus grid homology modulo two, which is the source's module by the theorem of Manolescu, Ozsváth and Sarkar and the symmetry of `U` and `V`; a value `⊤` is allowed as in the source. -/
noncomputable def torsionOrder
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : ℕ∞ :=
  ⨅ (n : ℕ) (G : Grid.Diagram n) (c : Fin n) (_ : G.PresentsAt ![c] K),
    Module.powTorsionOrder (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))
      (G.markedMinusHomology (ZMod 2) (fun _ => 1) ![c])

/-- The torsion distance `d_t(K, K')` of two knots of the 3-sphere: the least `d` for which
`v ^ d • HFK⁻(K)` and `v ^ d • HFK⁻(K')` are isomorphic modules over `F₂[v]`, and `⊤` when there
is none.  The modules are those of `KnotFloer.torsionOrder`, and the value is the infimum over the
grid diagrams of the two knots, which all give the same.

See more: jmz-knot-cobordisms-bridge p.9
Convention: `HFK⁻` in its combinatorial form over `ZMod 2`, as for the torsion order; isomorphism of modules, with no grading asked. -/
noncomputable def torsionDistance
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : ℕ∞ :=
  ⨅ (n : ℕ) (G : Grid.Diagram n) (c : Fin n) (_ : G.PresentsAt ![c] K)
    (n' : ℕ) (G' : Grid.Diagram n') (c' : Fin n') (_ : G'.PresentsAt ![c'] K'),
    Module.powRangeDistance (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))
      (G.markedMinusHomology (ZMod 2) (fun _ => 1) ![c])
      (G'.markedMinusHomology (ZMod 2) (fun _ => 1) ![c'])

end KnotFloer
