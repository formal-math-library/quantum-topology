/-
The augmentation variety and the augmentation polynomial of a knot or link.
-/
import Canon.AlgebraicSet.PurePart
import Canon.Braid.Perm
import Canon.KnotContact.DGA
import Mathlib.Analysis.Complex.Basic

/-!
# Augmentations

* `KnotContact.augmentationSet n w k`: the points with `k` coordinates at which the DGA has an
  augmentation to `ℂ`. For `k = 2 r + 1` this is the augmentation variety in `(ℂˣ)^(2 r + 1)` of a
  link with `r` components, and for `k = 4` that of a knot in homogeneous coordinates.
* `KnotContact.IsAugmentationPolynomial n w A`: for a knot, `A` cuts out the part of codimension one
  of the variety, in three variables or in the homogeneous coordinates.
* `KnotContact.IsSlicedAugmentationPolynomial n w A`: the same on a slice, in two or three
  variables.
-/

noncomputable section

namespace KnotContact

open MvPolynomial

/-- The closure of the word is a knot: there is a strand, and the permutation of the braid is one
cycle through all of them. -/
def IsKnotWord (n : ℕ) (w : List (Fin (n - 1) × Bool)) : Prop :=
  0 < n ∧ ∀ i j,
    (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w))).SameCycle i j

/-- The DGA with the differential `d` has an augmentation to `ℂ`: a unital map of algebras `ε` that
vanishes on the generators of non-zero degree and satisfies `ε ∘ d = 0`. -/
abbrev HasAugmentation {n : ℕ}
    (d : FreeAlgebra ℂ (Generator (Fin n)) →ₗ[ℂ] FreeAlgebra ℂ (Generator (Fin n))) : Prop :=
  ∃ ε : FreeAlgebra ℂ (Generator (Fin n)) →ₐ[ℂ] ℂ,
    (∀ g : Generator (Fin n), g.degree ≠ 0 → ε (FreeAlgebra.ι ℂ g) = 0) ∧ ∀ x, ε (d x) = 0

/-- The augmentation variety, before any closure, of the link that the braid word `w` closes to: the
points of `ℂ ^ k` whose coordinates are the values of the variables of its DGA under an augmentation
to `ℂ`. With `r` components there are `k = 2 r + 1` variables: `μ` for each component, `λ` for each
component, both in the order of the first strands, and `Q`. No link has `k = 4`: there a knot has
its variety in homogeneous coordinates `λ`, `μ`, `U`, `V` of weights `1`, `1`, `1`, `-1`, the
variables of the form of its DGA that has `Q = U` at `V = 1`. Otherwise the set is empty.

See more: aenv-topological-strings-d p.28
See more: aenv-topological-strings-d p.29
See more: aenv-topological-strings-d p.27
Convention: the set before any closure, the DGA evaluated at `p`; `k = 4`, which no link has, is a default for knots, links having the empty set there: `V_K` in homogeneous coordinates `λ, μ, U, V` of weights `1, 1, 1, -1`, that is its inverse image under `(μV, λV, UV)`, `V_K` itself having `V = 1`, `U = Q`. -/
def augmentationSet (n : ℕ) (w : List (Fin (n - 1) × Bool)) (k : ℕ := 4) : Set (Fin k → ℂ) :=
  match k with
  | 4 => {p | IsKnotWord n w ∧ ∃ lam μ U V : ℂˣ, p = ![(lam : ℂ), (μ : ℂ), (U : ℂ), (V : ℂ)] ∧
      HasAugmentation (differential n lam μ U V w)}
  | k => {p : Fin k → ℂ | ∃ (lam μ : Fin n → ℂˣ) (Q : ℂˣ),
      (∀ i j, SameComponent w i j → lam i = lam j ∧ μ i = μ j) ∧
      List.ofFn p = (firstStrands n w).map (fun i => (μ i : ℂ)) ++
        (firstStrands n w).map (fun i => (lam i : ℂ)) ++ [(Q : ℂ)] ∧
      HasAugmentation (linkDifferential n w lam μ Q)}

/-- The polynomial `A` has coprime coefficients, no repeated factor and no factor that is a
variable, and its zero set is the union of the `d`-dimensional components of the Zariski closure of
`S`. -/
abbrev CutsOut {k : ℕ} (A : MvPolynomial (Fin k) ℤ) (d : ℕ) (S : Set (Fin k → ℂ)) : Prop :=
  (∀ d : ℤ, C d ∣ A → IsUnit d) ∧ Squarefree (map (Int.castRingHom ℂ) A) ∧ (∀ i, ¬ X i ∣ A) ∧
    zeroLocus ℂ (Ideal.span {map (Int.castRingHom ℂ) A}) = purePart ℂ d S

/-- The integer polynomial `A` is the augmentation polynomial of the knot that the braid word `w`
closes to. In three variables `λ`, `μ`, `Q` it cuts out the surfaces of the Zariski closure of the
augmentation variety. In four, `λ`, `μ`, `U`, `V`, it is the same polynomial in the homogeneous
coordinates of Ng's framed knot DGA, whose value at `V = 1` is the former; four are meant if their
number is left open. The closure of `w` is a knot, and `A` is determined up to sign.

See more: aenv-topological-strings-d p.29
See more: aenv-topological-strings-d p.28
See more: standard textbooks
Convention: three variables: AENV's `Aug_K(λ, μ, Q)`; four, a default outside their domain: standard form in both `U`, `V`, equivalent as its pullback by `(λV, μV, UV)`, up to monomials; knots only, others having none; closure in `ℂᵏ`, on the torus the closure there; no component of codimension one: `A = ±1`. -/
def IsAugmentationPolynomial {k : ℕ} (n : ℕ) (w : List (Fin (n - 1) × Bool))
    (A : MvPolynomial (Fin k) ℤ)
    (_ : k = 3 ∨ k = 4 := by first | exact .inr rfl | exact .inl rfl) : Prop :=
  match k, A with
  | 3, A => IsKnotWord n w ∧ CutsOut A 2 {p | ![p 1, p 0, p 2] ∈ augmentationSet n w 3}
  | k, A => IsKnotWord n w ∧ CutsOut A (k - 1) (augmentationSet n w k)

/-- The integer polynomial `A` in two or three variables is the augmentation polynomial of a slice
for the knot that the braid word `w` closes to. With two variables `λ`, `μ` it is the two-variable
augmentation polynomial, which cuts out the curves of the slice `Q = 1` of the augmentation variety.
With three variables `λ`, `μ`, `Q` it cuts out the surfaces of the slice `U = 1`, `V = Q` of the
variety in homogeneous coordinates, which are those of the variety itself with `λ` and `μ` inverted.
The closure is a knot, and `A` is determined up to sign.

See more: aganagic-vafa-large-n-duality p.15
See more: aenv-topological-strings-d p.29
Convention: two variables: AENV's `Aug_K(λ, μ)` at `Q = 1`; three: `Aug_K(λ, μ, Q)` with `λ`, `μ` inverted, or in equivalent coordinates `(λQ, μQ, Q)`: the DGA at `U = 1`, `V = Q`, as compared with HOMFLY-PT, `Q` free; other numbers: none; knots only; components taken after slicing, repeated factors omitted. -/
def IsSlicedAugmentationPolynomial {k : ℕ} (n : ℕ) (w : List (Fin (n - 1) × Bool))
    (A : MvPolynomial (Fin k) ℤ) : Prop :=
  match k, A with
  | 2, A => IsKnotWord n w ∧ CutsOut A 1 {p | ![p 1, p 0, 1] ∈ augmentationSet n w 3}
  | 3, A => IsKnotWord n w ∧ CutsOut A 2 {p | ![p 0, p 1, 1, p 2] ∈ augmentationSet n w}
  | _, _ => False

end KnotContact
