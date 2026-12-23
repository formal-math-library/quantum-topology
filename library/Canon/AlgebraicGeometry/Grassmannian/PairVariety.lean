/-
Closed subvarieties of a product of two Grassmannians, through their Plücker coordinates.
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Grassmannian
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Closed subvarieties of a product of two Grassmannians

For a vector space `V` over a field `K` a point `W` of Mathlib's Grassmannian `G(l, V; K)` is a
subspace of codimension `l`.  A coframe of `W` is a family of `l` linear forms whose common kernel
is `W`; the Plücker coordinate of a coframe `φ` at a family `v` of `l` vectors is `det (φ_i v_j)`.
The Plücker coordinates embed the Grassmannian into the projective space of the alternating forms,
so they describe its Zariski topology and the regular maps between its closed subsets.

## Main definitions

* `Module.Grassmannian.IsCoframe W φ`, `Module.Grassmannian.pluckerCoord φ v`.
* `Module.Grassmannian.classicalTopology`: the quotient topology of the coframes.
* `Module.Grassmannian.IsZariskiClosedPair S`: `S` is Zariski closed in `G(a, V) × G(b, V)`.
* `Module.Grassmannian.IsRegularPairMap S T g`: `g : S → T` is a morphism of varieties.
-/

open Module MvPolynomial

namespace Module.Grassmannian

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {a b l : ℕ}

/-- The family `φ` of linear forms is a coframe of the point `W` of the Grassmannian: its common
kernel is `W`.  Its members are then linearly independent, there being as many as the codimension
of `W`. -/
def IsCoframe (W : Grassmannian K V l) (φ : Fin l → Dual K V) : Prop :=
  (⨅ i, LinearMap.ker (φ i)) = W.toSubmodule

/-- The Plücker coordinate at the family `v` of vectors of the coframe `φ`: the determinant of
the matrix `φ_i (v_j)`. -/
def pluckerCoord (φ : Fin l → Dual K V) (v : Fin l → V) : K :=
  (Matrix.of fun i j => φ i (v j)).det

/-- The Plücker coordinates of a pair of coframes, the coordinates of the first followed by those
of the second. -/
def pairCoord (φ : Fin a → Dual K V) (ψ : Fin b → Dual K V) :
    (Fin a → V) ⊕ (Fin b → V) → K :=
  Sum.elim (pluckerCoord φ) (pluckerCoord ψ)

variable (K V l) in
/-- The **classical topology** of the Grassmannian over a topological field, for example the
Euclidean topology over `ℂ`: a set of subspaces is open when the linearly independent coframes of
its members form an open set, the space of linear forms having its module topology.

See more: standard textbooks
Convention: `K` is any field with a topology; for `ℝ` or `ℂ` and finite-dimensional `V` it is the manifold topology. -/
@[instance_reducible]
noncomputable def classicalTopology [TopologicalSpace K] :
    TopologicalSpace (Grassmannian K V l) :=
  letI : TopologicalSpace (Dual K V) := moduleTopology K (Dual K V)
  .induced (fun W => W.toSubmodule)
    (.coinduced (fun φ : {φ : Fin l → Dual K V // LinearIndependent K φ} =>
      ⨅ i, LinearMap.ker (φ.1 i)) inferInstance)

/-- The set `S` is **Zariski closed** in the product `G(a, V) × G(b, V)` of Grassmannians: some
set of polynomials in the Plücker coordinates of the two factors vanishes, at any choice of
coframes, exactly at the points of `S`.  As the condition is asked at every choice of coframes,
the common zero set is stable under scaling in each factor, so it is the same as a common zero
set of bihomogeneous polynomials.

See more: standard textbooks
Convention: any field, as a set of points, without a scheme structure; a point is a subspace of the given codimension, as in Mathlib's `Module.Grassmannian`. -/
def IsZariskiClosedPair (S : Set (Grassmannian K V a × Grassmannian K V b)) : Prop :=
  ∃ P : Set (MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) K),
    ∀ (W : Grassmannian K V a × Grassmannian K V b) (φ : Fin a → Dual K V) (ψ : Fin b → Dual K V),
      W.1.IsCoframe φ → W.2.IsCoframe ψ → (W ∈ S ↔ ∀ p ∈ P, eval (pairCoord φ ψ) p = 0)

variable {V' : Type*} [AddCommGroup V'] [Module K V'] {a' b' : ℕ}

/-- A map between subsets of products of two Grassmannians is a **regular map**, a morphism of
varieties, when near every point it is given by polynomials in the Plücker coordinates: around
each point `x` there are polynomials, one for each Plücker coordinate of each factor of the
target, not all vanishing at `x` in either factor, whose values are proportional to the Plücker
coordinates of the image at every point of the source.

See more: standard textbooks
Convention: the subsets, closed ones in the applications, are sets of points with the structure of reduced varieties. -/
def IsRegularPairMap (S : Set (Grassmannian K V a × Grassmannian K V b))
    (T : Set (Grassmannian K V' a' × Grassmannian K V' b')) (g : S → T) : Prop :=
  ∀ x : S, ∃ (F : (Fin a' → V') → MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) K)
      (G : (Fin b' → V') → MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) K),
    (∀ φ ψ, x.1.1.IsCoframe φ → x.1.2.IsCoframe ψ →
      (∃ v, eval (pairCoord φ ψ) (F v) ≠ 0) ∧ ∃ w, eval (pairCoord φ ψ) (G w) ≠ 0) ∧
    ∀ (y : S) (φ : Fin a → Dual K V) (ψ : Fin b → Dual K V) (φ' : Fin a' → Dual K V')
      (ψ' : Fin b' → Dual K V'), y.1.1.IsCoframe φ → y.1.2.IsCoframe ψ →
      (g y).1.1.IsCoframe φ' → (g y).1.2.IsCoframe ψ' →
      (∀ v v', pluckerCoord φ' v * eval (pairCoord φ ψ) (F v') =
        pluckerCoord φ' v' * eval (pairCoord φ ψ) (F v)) ∧
      ∀ w w', pluckerCoord ψ' w * eval (pairCoord φ ψ) (G w') =
        pluckerCoord ψ' w' * eval (pairCoord φ ψ) (G w)

end Module.Grassmannian
