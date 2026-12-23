import Canon.InfinityCat.Simplices
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# CoCartesian edges and coCartesian fibrations of simplicial sets

For a map `p : X ⟶ S` of simplicial sets we define `p`-coCartesian edges through their
horn-filling characterisation, coCartesian fibrations, the fibres of `p`, and the functors
between fibres that are associated to an edge of `S`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S : SSet.{u}}

/-- The fibre of `p : X ⟶ S` over a vertex `s` of `S`, as a subcomplex of `X`: the simplices
of `X` whose image is a degeneracy of `s`. -/
def fibre (p : X ⟶ S) (s : S _⦋0⦌) : X.Subcomplex :=
  (Subcomplex.ofSimplex s).preimage p

/-- An edge `e` of `X` is *`p`-coCartesian*, for a map `p : X ⟶ S`, if for every `n ≥ 2` each
horn `Λ[n, 0] ⟶ X` whose edge from the vertex `0` to the vertex `1` is `e`, lying over a
simplex `Δ[n] ⟶ S`, extends to a simplex `Δ[n] ⟶ X` over it.  For an inner fibration `p` this
is the dual of the horn-filling description of Cartesian edges.  Equivalently, as in the source, the
map of slices `X_{e/} ⟶ X_{x/} ×_{S_{p x/}} S_{p e/}` is a trivial Kan fibration:
`FoundationalLemmas.CoCartesianSlice.trivialFibrations_sliceMap_iff`.

See more: lurie-htt p.134 ; lurie-htt p.136 ; lurie-htt p.133 -/
def IsCoCartesianEdge (p : X ⟶ S) (e : X _⦋1⦌) : Prop :=
  ∀ (n : ℕ) (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X) (τ : Δ[n + 2] ⟶ S),
    σ₀ ≫ p = Λ[n + 2, 0].ι ≫ τ → σ₀.app _ (hornInitialEdge n) = e →
      ∃ σ : Δ[n + 2] ⟶ X, Λ[n + 2, 0].ι ≫ σ = σ₀ ∧ σ ≫ p = τ

/-- A map `p : X ⟶ S` is a *coCartesian fibration* if it is an inner fibration and every edge
of `S` whose source is the image of a vertex `x` of `X` lifts to a `p`-coCartesian edge with
source `x`. Equivalently, the opposite of `p` is a Cartesian fibration, as the source defines it:
`InfinityCat.isCoCartesianFibration_iff_op`. Every functor between infinity-categories is associated
to such a fibration over the 1-simplex, whose fibres are isomorphic to its source and its target:
`InfinityCat.exists_isCoCartesianFibration_stdSimplex_one`.

See more: lurie-htt p.139 -/
def IsCoCartesianFibration (p : X ⟶ S) : Prop :=
  InnerFibration p ∧ ∀ (x : X _⦋0⦌) (f : S _⦋1⦌), S.δ 1 f = p.app _ x →
    ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ p.app _ e = f ∧ IsCoCartesianEdge p e

/-- A map `h : K ⊗ Δ[1] ⟶ X` is a *`p`-coCartesian transformation over the edge `f`* of `S`
if its composite with `p` is `f` on the `Δ[1]` factor and, for every vertex `k` of `K`, the
edge of `X` obtained by restricting `h` to `{k} × Δ[1]` is `p`-coCartesian. -/
def IsCoCartesianTransformation (p : X ⟶ S) (f : S _⦋1⦌) {K : SSet.{u}} (h : K ⊗ Δ[1] ⟶ X) :
    Prop :=
  h ≫ p = snd K Δ[1] ≫ yonedaEquiv.symm f ∧
    ∀ k : K _⦋0⦌, IsCoCartesianEdge p (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ h))

/-- A map `F` from the fibre of `p : X ⟶ S` over `s` to the fibre over `t` is *associated to
the edge `f : s ⟶ t`* of `S` if there is a `p`-coCartesian transformation over `f`, defined on
the fibre over `s` times `Δ[1]`, from the inclusion of that fibre to `F` followed by the
inclusion of the fibre over `t`. Over any base and for a coCartesian fibration this is the condition
of the source for the base change along the edge:
`InfinityCat.isAssociatedFunctor_iff_exists_pullback`. Every functor between infinity-categories is
associated, up to isomorphisms of the fibres, to the edge of the 1-simplex for some coCartesian
fibration over it: `InfinityCat.exists_isCoCartesianFibration_stdSimplex_one`.

See more: lurie-htt p.361 ; lurie-htt p.358 ; lurie-htt p.283
Convention: the coCartesian dual of HTT Definition 5.2.1.1 (HTT §5.2.2), between the fibres of `p` themselves; over an edge `f` of any base `S` the transformation lies over `f` and its components are `p`-coCartesian edges of `X`; over the 1-simplex and its non-degenerate edge this is the source's condition. -/
def IsAssociatedFunctor (p : X ⟶ S) {s t : S _⦋0⦌} (f : Edge s t)
    (F : (fibre p s : SSet.{u}) ⟶ (fibre p t : SSet.{u})) : Prop :=
  ∃ h : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ X, IsCoCartesianTransformation p f.edge h ∧
    ι₀ ≫ h = (fibre p s).ι ∧ ι₁ ≫ h = F ≫ (fibre p t).ι

end InfinityCat
