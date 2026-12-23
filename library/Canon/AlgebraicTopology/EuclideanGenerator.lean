/-
The canonical generators of the cohomology of Euclidean spaces relative to the complement of the
origin.
-/
import Canon.AlgebraicTopology.CohomologyCrossProduct
import Canon.Lemmas.RelativeCohomology.LineGenerator
import Canon.Lemmas.RelativeCohomology.ProductPairs

/-!
# The canonical generator of `H^n(ℝ^n, ℝ^n ∖ 0)`

The punctured line `ℝ ∖ 0` is the union of the two open half-lines.  Excision of the negative
half-line identifies `H^0(ℝ ∖ 0, (-∞, 0))` with `H^0((0, ∞))`, and the coboundary homomorphism of
the triple `(ℝ, ℝ ∖ 0, (-∞, 0))` sends the class `u` corresponding to the unit to a class `e` of
`H^1(ℝ, ℝ ∖ 0)`.  The canonical generator of `H^n(ℝ^n, ℝ^n ∖ 0)` is the `n`-fold cross product of
`e` with itself.

The signs are those of Milnor and Stasheff.  Their coboundary of a cochain `c` of degree `n` is
`(-1)^(n+1) c ∘ ∂`: in degree `0` it gives the opposite of the connecting homomorphism
`connecting` of this library, which is built on the coboundary `c ∘ ∂`.  Their cross product of
classes of degrees `p` and `q` is `(-1)^(pq)` times the product `crossProduct` of this library,
which is built on the cup product without sign.  With these signs `e_n` takes the value
`(-1)^(n(n+1)/2)` on the cube `[-1, 1]^n`.

The half-lines, with the excision isomorphism, are in
`Canon.Lemmas.RelativeCohomology.LineGenerator`.

## Main definitions

* `AlgebraicTopology.relativeCohomology.puncturedLineUnit`: the class `u`.
* `AlgebraicTopology.relativeCohomology.lineGenerator`: the class `e`.
* `AlgebraicTopology.euclideanSplitLast`: the map `ℝ^(n+1) → ℝ^n × ℝ` splitting off the last
  coordinate.
* `AlgebraicTopology.relativeCohomology.euclideanGenerator`: the canonical generator `e_n`.
-/

universe w

namespace AlgebraicTopology

variable (R : Type w) [CommRing R]

namespace relativeCohomology

/-- The class `u` of `H^0(ℝ ∖ 0, (-∞, 0); R)` that the excision isomorphism
`H^0(ℝ ∖ 0, (-∞, 0)) → H^0((0, ∞))` sends to the unit class. -/
noncomputable def puncturedLineUnit :
    relativeCohomology R ↥({0}ᶜ : Set ℝ) R negativeHalfLine 0 :=
  (LinearEquiv.ofBijective _ (bijective_map_positiveHalfLineInclusion R 0)).symm
    (unitClass R positiveHalfLineInclusion_preimage)

/-- The class `e` of `H^1(ℝ, ℝ ∖ 0; R)`: the image `δ u` of the class `u` under the coboundary
homomorphism `δ : H^0(ℝ ∖ 0, (-∞, 0)) → H^1(ℝ, ℝ ∖ 0)` of the triple `(ℝ, ℝ ∖ 0, (-∞, 0))`, where
`u` is the class that excision of the negative half-line sends to the unit of `H^0((0, ∞))`.
The homomorphism `δ` is induced by the coboundary of cochains of Milnor and Stasheff, which is
`c ↦ (-1)^(n+1) c ∘ ∂` in degree `n`: in degree `0` it is the opposite of the connecting
homomorphism `connecting`, built on the coboundary `c ↦ c ∘ ∂`. -/
noncomputable def lineGenerator : relativeCohomology R ℝ R ({0}ᶜ : Set ℝ) 1 :=
  -connecting R R ({0}ᶜ : Set ℝ) negativeHalfLine 0 (puncturedLineUnit R)

end relativeCohomology

/-- The map `ℝ^(n+1) → ℝ^n × ℝ` that splits off the last coordinate:
`x ↦ ((x_0, …, x_(n-1)), x_n)`. -/
def euclideanSplitLast (n : ℕ) : C(Fin (n + 1) → ℝ, (Fin n → ℝ) × ℝ) :=
  ⟨fun x => (fun i => x i.castSucc, x (Fin.last n)),
    (continuous_pi fun i => continuous_apply i.castSucc).prodMk (continuous_apply (Fin.last n))⟩

/-- Splitting off the last coordinate maps the complement of the origin of `ℝ^(n+1)` into the
points of `ℝ^n × ℝ` with a first or a second component other than zero. -/
theorem mapsTo_euclideanSplitLast (n : ℕ) :
    Set.MapsTo (euclideanSplitLast n) ({0}ᶜ : Set (Fin (n + 1) → ℝ))
      (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℝ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) := by
  intro x hx
  by_contra h
  rw [Set.mem_union, not_or] at h
  have h1 : (fun i : Fin n => x i.castSucc) = 0 := not_not.1 h.1
  have h2 : x (Fin.last n) = 0 := not_not.1 h.2
  exact hx (funext fun i => Fin.lastCases h2 (fun j => congrFun h1 j) i)

/-- In the one-point space `ℝ^0` the complement of the origin is empty. -/
theorem compl_zero_eq_empty_of_fin_zero : ({0}ᶜ : Set (Fin 0 → ℝ)) = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx => hx (Subsingleton.elim x 0)

/-- The **canonical generator** `e_n` of `H^n(ℝ^n, ℝ^n ∖ 0; R)`, `ℝ^n` the functions `Fin n → ℝ`:
the `n`-fold cross product `e × ⋯ × e` of the class `e` of `H^1(ℝ, ℝ ∖ 0; R)`, formed by
recursion: `e_(n+1)` is `e_n × e`, read on `ℝ^(n+1)` by splitting off the last coordinate, which
identifies the pairs.  Here `e = δ u`, where `u` is the class of `H^0(ℝ ∖ 0, (-∞, 0))` that
excision of `(-∞, 0)` sends to the unit of `H^0((0, ∞))` and `δ` is the coboundary homomorphism of
the triple `(ℝ, ℝ ∖ 0, (-∞, 0))`.  Both `δ` and `×` have the signs of Milnor and Stasheff: their
product of classes of degrees `n` and `1` is `(-1)^n` times `relativeCohomology.crossProduct`,
which is built on the cup product without sign.  The class `e_n` takes the value
`(-1)^(n(n+1)/2)` on the cube `[-1, 1]^n` with its usual orientation.  Default: for `n = 0`,
outside the source's range, the unit class of `H^0(ℝ^0)`.

See more: standard textbooks
Convention: the signs of Milnor–Stasheff: `δc = (-1)^(n+1) c∘∂`, so `e` is -1 on paths from negative to positive numbers, and `×` is (-1)^(pq) times the sign-free `crossProduct`, so `e_n` is (-1)^(n(n-1)/2) times the sign-free power of `e` and `e_2` is -1 on an anticlockwise square; default: `e_0` is the unit class. -/
noncomputable def relativeCohomology.euclideanGenerator :
    (n : ℕ) → relativeCohomology R (Fin n → ℝ) R ({0}ᶜ : Set (Fin n → ℝ)) n
  | 0 => relativeCohomology.unitClass R compl_zero_eq_empty_of_fin_zero
  | n + 1 => relativeCohomology.map R R (n + 1) (euclideanSplitLast n)
      (mapsTo_euclideanSplitLast n)
      ((-1 : R) ^ n • relativeCohomology.crossProduct R
        (isOpen_preimage_fst_of_isOpen isOpen_compl_singleton _)
        (isOpen_preimage_snd_of_isOpen _ isOpen_compl_singleton)
        (relativeCohomology.euclideanGenerator n) (relativeCohomology.lineGenerator R))

end AlgebraicTopology
