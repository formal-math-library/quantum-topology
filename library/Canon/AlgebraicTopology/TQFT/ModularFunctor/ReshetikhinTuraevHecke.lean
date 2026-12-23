import Canon.Lemmas.ComplementaryLemmas.ExtendedWenzl.ColumnTableau
import Canon.Lemmas.ComplementaryLemmas.ExtendedWenzl.Coupon
import Canon.Published.Hecke.WenzlMatrix

/-!
# Tangles to a Young diagram and Wenzl's modules

Let `H` be Blanchet's category of `SU(N)` at level `K`, at `q = exp (2πi / (N + K))`. The morphisms
`H(n, μ)` from `n` upward points to the object of a diagram `μ` form a module of the Hecke algebra
on `n` strands. It is isomorphic to a module of Wenzl, that of the diagram with `n` cells that
arises from `μ` when full columns of height `N` are put before it.

* `ComplementaryLemmas.PointHom N K n μ`: the space `H(n, μ)`.
* `ComplementaryLemmas.SkeinWenzlIsomorphism N K n μ ν`: an isomorphism of Hecke modules from `H(n, μ)`
  onto Wenzl's module of `ν`.
* `Homfly.ExtendedWenzlIsomorphism hK hμ Ψ l`: the extension of such an isomorphism `Ψ` of
  `H(|μ|, μ)` to `|μ| + N l` points.
-/

open BraidRep CategoryTheory HeckeAlgebra Homfly Published.Hecke Published.Young YoungDiagram

noncomputable section

namespace ComplementaryLemmas

variable (N K : ℕ)

/-- One upward point, as an object of the category `H` of `SU(N)` at level `K`. The parameters of
the category are `x = q ^ (-1 / 2N)` and `s = q ^ (1 / 2)`, for `q = exp (2πi / (N + K))`. -/
abbrev levelPoint :
    SUNSkeinCategory ℂ N (andersenUenoParameter N K)⁻¹ (andersenUenoParameter N K ^ N) :=
  upwardPoint _ _

/-- The space `H(n, μ)` of the morphisms from `n` upward points to the object of the diagram `μ`. -/
abbrev PointHom (n : ℕ) (μ : YoungDiagram) : Type :=
  tensorPow (levelPoint N K) n ⟶ SUNSkeinCategory.young _ _ μ

/-- The idempotent `e_i = (q - g_i) / (q + 1)` of the Hecke algebra on `n` upward points, where
`g_i = q ^ (1 / 2 + 1 / 2N) σ_i` for the positive crossing `σ_i` of the points `i` and `i + 1`. -/
def levelIdempotent (n : ℕ) (i : Fin (n - 1)) :
    tensorPow (levelPoint N K) n ⟶ tensorPow (levelPoint N K) n :=
  let p : ℂ := andersenUenoParameter N K
  (p ^ (2 * N) + 1)⁻¹ • (p ^ (2 * N) • 𝟙 (tensorPow (levelPoint N K) n) -
    p ^ (N + 1) • (rep (levelPoint N K) n (Braid.BraidGroup.σ i)).hom)

/-- An isomorphism of modules of the Hecke algebra on `n` strands from `H(n, μ)` onto Wenzl's module
of a diagram `ν` with `n` cells, which has the basis of the admissible standard tableaux of `ν`. The
idempotents `e_i`, which generate the algebra, act on `H(n, μ)` by composition, and on Wenzl's
module by his matrices. -/
structure SkeinWenzlIsomorphism (n : ℕ) (μ ν : YoungDiagram) where
  /-- The linear isomorphism. -/
  toLinearEquiv : PointHom N K n μ ≃ₗ[ℂ] (AdmissibleTableau N (N + K) ν n → ℂ)
  /-- It is linear over the Hecke algebra. -/
  map_idempotent : ∀ (i : Fin (n - 1)) (f : PointHom N K n μ),
    toLinearEquiv (levelIdempotent N K n i ≫ f) =
      ((wenzlMatrix N (N + K) ν n i).map Complex.ofReal).mulVec (toLinearEquiv f)

end ComplementaryLemmas

open ComplementaryLemmas

/-- The extension of an isomorphism `Ψ` of Hecke modules from `H(|μ|, μ)` onto Wenzl's module of `μ`
to `n = |μ| + N l` points: an isomorphism of Hecke modules from `H(n, μ)` onto Wenzl's module of the
diagram with `n` cells that arises from `μ` when `l` columns of height `N` are put before it. It
agrees with `Ψ` along two inclusions. The first puts `l` coupons, each with `N` points, to the left
of a morphism. The second takes a standard tableau of `μ` to the one that fills the `l` new columns
first, from left to right and each from top to bottom.

See more: standard textbooks
See more: andersen-ueno-rt-from-cft p.20
See more: andersen-ueno-rt-from-cft p.21 -/
structure Homfly.ExtendedWenzlIsomorphism {N K : ℕ} (hK : 1 ≤ K) {μ : YoungDiagram}
    (hμ : μ ∈ admissible N K) (Ψ : SkeinWenzlIsomorphism N K μ.cells.card μ μ) (l : ℕ) extends
    SkeinWenzlIsomorphism N K (μ.cells.card + N * l) μ (attachColumns N l μ hμ.2.le) where
  /-- It agrees with `Ψ`. -/
  map_besideCopies : ∀ f : PointHom N K μ.cells.card μ,
    toLinearEquiv (besideCopies (coupon _ _) l f) =
      Function.extend (admissibleColumnsFirst hK) (Ψ.toLinearEquiv f) 0

end
