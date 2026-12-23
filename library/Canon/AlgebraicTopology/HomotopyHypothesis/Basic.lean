import Canon.AlgebraicTopology.HigherGroupoid.Truncation
import Canon.AlgebraicTopology.HomologyTheory.EilenbergSteenrod
import Canon.AlgebraicTopology.SimplicialCategory.HomotopyHypothesis
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.LinearAlgebra.Dimension.LinearMap

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Topology
  Topology.Homotopy

namespace TopCat

/-- The fundamental `n`-groupoid `π≤n X` (Kan complex model): `Sing X` with two `m`-simplices
identified when a homotopy `Δ[m] ⊗ Δ[1] ⟶ Sing X` joins them and is constant on every simplex of
dimension `< n`, i.e. `SSet.groupoidTruncation n (Sing X)`. Objects are points, `k`-morphisms
(`k < n`) are singular simplices (paths, homotopies, …), and `n`-morphisms are classes rel boundary.
See more: Lurie, On the classification of topological field theories, Example 1.3.1, continued
  (p. 15).
See more: Lurie, On the classification of topological field theories, Example 1.3.1 (cont.)
  (p. 15).
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §6,
  unnumbered (p. 18), cited [39].
Catalogue: qt-def-fundamental-n-groupoid. -/
noncomputable abbrev fundamentalNGroupoid (n : ℕ) (X : TopCat.{u}) : SSet.{u} :=
  SSet.groupoidTruncation n (toSSet.obj X)

/-- The quotient map `Sing X ⟶ π≤n X` sending a singular simplex to its class, i.e.
`SSet.groupoidTruncation.π n (Sing X)`.
See more: Lurie, On the classification of topological field theories, Example 1.3.1, continued
  (p. 15).
Catalogue: qt-def-fundamental-n-groupoid. -/
noncomputable abbrev fundamentalNGroupoid.π (n : ℕ) (X : TopCat.{u}) :
    toSSet.obj X ⟶ fundamentalNGroupoid n X :=
  SSet.groupoidTruncation.π _ _

/-- The action of `f : X ⟶ Y` on fundamental `n`-groupoids: `toSSet.map f` on singular simplices
passes to the quotients, since `H ↦ H ≫ toSSet.map f` preserves homotopies rel the
`(n-1)`-skeleton.
See more: Lurie, On the classification of topological field theories, Example 1.3.1, continued
  (p. 15).
Catalogue: qt-def-fundamental-n-groupoid. -/
noncomputable def fundamentalNGroupoid.map (n : ℕ) {X Y : TopCat.{u}} (f : X ⟶ Y) :
    fundamentalNGroupoid n X ⟶ fundamentalNGroupoid n Y where
  app m := TypeCat.ofHom <| Quot.lift (fun a => Quot.mk _ ((toSSet.map f).app m a))
    fun a b ⟨H, h₀, h₁, h⟩ => Quot.sound ⟨H ≫ toSSet.map f,
      by rw [← Category.assoc, h₀, SSet.yonedaEquiv_symm_comp],
      by rw [← Category.assoc, h₁, SSet.yonedaEquiv_symm_comp],
      fun k hk s => by
        rw [← Category.assoc, h k hk, Category.assoc, Category.assoc,
          SSet.yonedaEquiv_symm_comp]⟩
  naturality m m' g := by
    ext x
    induction x using Quot.ind
    rfl

/-- The fundamental `n`-groupoid as a functor `TopCat ⥤ SSet`, `X ↦ π≤n X`.
See more: Lurie, On the classification of topological field theories, Example 1.3.1, continued
  (p. 15).
Catalogue: qt-def-fundamental-n-groupoid. -/
noncomputable def fundamentalNGroupoidFunctor (n : ℕ) : TopCat.{u} ⥤ SSet.{u} where
  obj := fundamentalNGroupoid n
  map := fundamentalNGroupoid.map n
  map_id X := by
    ext m x
    induction x using Quot.ind
    rfl
  map_comp f g := by
    ext m x
    induction x using Quot.ind
    rfl

end TopCat

namespace PointedTopCat

/-- A pointed space `X` is a `(k-1)`-connected `(n+k)`-type, for `k ≥ 1`: path-connected,
`πᵢ(X, x) = 0` for `0 < i < k`, and `πᵢ(X, x) = 0` for `i > n + k`, at every `x`.
The conjunct `0 < k` makes the predicate false at `k = 0`: Baez–Dolan's `nHot_0` is the
unpointed homotopy `n`-types, `TopCat.NType n`, not this predicate at `k = 0`.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §6,
  p. 22, prose.
Catalogue: qt-def-the-category-nhot-k-of-k-1-connected-homotopy-n-k-types. -/
def IsConnectedNType (n k : ℕ) (X : PointedTopCat.{u}) : Prop :=
  (0 < k ∧ PathConnectedSpace X.right) ∧
    (∀ i : ℕ, 0 < i → i < k → ∀ x : X.right, Subsingleton (π_ i X.right x)) ∧
    TopCat.IsNType ((n + k : ℕ) : ℕ∞) X.right

/-- `nHot_k` for `k ≥ 1`: the category of pointed `(k-1)`-connected homotopy `(n+k)`-types, the
full subcategory of pointed spaces on `IsConnectedNType n k`. Morphisms are based continuous maps,
not homotopy classes; the category of homotopy types, its localisation at `weakEquivalences`, is
not built here. At `k = 0` it is empty: it is not Baez–Dolan's `nHot_0`, which is
`TopCat.NType n`.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §6,
  p. 22, prose.
Catalogue: qt-def-the-category-nhot-k-of-k-1-connected-homotopy-n-k-types. -/
abbrev ConnectedNType (n k : ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory (IsConnectedNType.{u} n k)

/-- The weak equivalences of `nHot_k`: based maps that are weak homotopy equivalences
(vacuous at `k = 0`, where `ConnectedNType n 0` is empty).
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §6,
  p. 22, prose.
Catalogue: qt-def-the-category-nhot-k-of-k-1-connected-homotopy-n-k-types. -/
def ConnectedNType.weakEquivalences (n k : ℕ) : MorphismProperty (ConnectedNType.{u} n k) :=
  fun _ _ f => ((ObjectProperty.ι _).map f).right.hom.IsWeakHomotopyEquiv

end PointedTopCat

namespace SSet

/-- A `k`-tuply monoidal weak `n`-groupoid: a weak `(n+k)`-groupoid (a Kan complex in which
every horn `Λ[m+1, i]` with `m + 1 > n + k` has a unique filler) with exactly one `j`-simplex for
each `j < k`, i.e. one `j`-morphism for `j < k`.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §6,
  p. 22, prose.
Catalogue: qt-not-ngpd-k-the-category-of-k-tuply-monoidal-weak-n-groupoids. -/
structure IsKTuplyMonoidalNGroupoid (n k : ℕ) (X : SSet.{u}) : Prop where
  /-- The simplicial set is a Kan complex. -/
  kanComplex : KanComplex X
  /-- Horn fillers are unique in dimensions `> n + k`. -/
  filler_unique (m : ℕ) (i : Fin (m + 2)) (σ τ : Δ[m + 1] ⟶ X) (hm : n + k ≤ m) :
    Λ[m + 1, i].ι ≫ σ = Λ[m + 1, i].ι ≫ τ → σ = τ
  /-- There is exactly one `j`-simplex for each `j < k`. -/
  unique_simplex (j : ℕ) (hj : j < k) : Nonempty (Unique (X _⦋j⦌))

/-- `nGpd_k`: the category of `k`-tuply monoidal weak `n`-groupoids and simplicial maps.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §6,
  p. 22, prose.
Catalogue: qt-not-ngpd-k-the-category-of-k-tuply-monoidal-weak-n-groupoids. -/
abbrev KTuplyMonoidalNGroupoid (n k : ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory (IsKTuplyMonoidalNGroupoid.{u} n k)

/-- The weak equivalences of `nGpd_k`: maps whose realisations are weak homotopy equivalences.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §6,
  p. 22, prose.
Catalogue: qt-not-ngpd-k-the-category-of-k-tuply-monoidal-weak-n-groupoids. -/
def KTuplyMonoidalNGroupoid.weakEquivalences (n k : ℕ) :
    MorphismProperty (KTuplyMonoidalNGroupoid.{u} n k) :=
  fun _ _ f => (SSet.toTop.map ((ObjectProperty.ι _).map f)).hom.IsWeakHomotopyEquiv

end SSet

section ThinHomotopy

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- `F : M × ℝ → N` is a `d`-thin homotopy from `f` to `g`: it is smooth, `F(x, 0) = f x`,
`F(x, 1) = g x`, and its differential has rank at most `d` at every point of `M × ℝ`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, p. 2, prose (repeated p. 5).
Catalogue: qt-def-thin-homotopy. -/
def IsThinHomotopy (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (d : ℕ)
    (f g : M → N) (F : M × ℝ → N) : Prop :=
  ContMDiff (I.prod 𝓘(ℝ, ℝ)) J ∞ F ∧ (∀ x, F (x, 0) = f x) ∧
    (∀ x, F (x, 1) = g x) ∧ ∀ p, LinearMap.rank (mfderiv (I.prod 𝓘(ℝ, ℝ)) J F p :
      TangentSpace (I.prod 𝓘(ℝ, ℝ)) p →ₗ[ℝ] TangentSpace J (F p)) ≤ d

end ThinHomotopy
