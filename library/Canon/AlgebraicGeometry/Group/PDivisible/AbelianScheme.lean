import Canon.AlgebraicGeometry.Group.FiniteFlat.Basic
import Canon.AlgebraicGeometry.Variety.GoodReduction
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.RingTheory.DiscreteValuationRing.Basic

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry

/-- An abelian scheme over a scheme `S`: a group scheme `A ⟶ S` (a group object of `Over S`)
which is smooth and proper with geometrically connected fibres; a family of abelian varieties
parametrised by `S`.
See more: brinon-conrad-cmi, p. 83, prose (parenthetical remark before §7.1).
Original citation: Poonen (2017), Rational points on varieties, Definition 5.7.23.
See more: Morel, Shimura varieties, arXiv:2310.16184, Definition 1.23; Bhatt, Abelian varieties,
Definition 1.3.1.
Catalogue: nt-def-abelian-scheme. -/
class IsAbelianScheme {S : Scheme.{u}} (A : Over S) [GrpObj A] : Prop extends
    Smooth A.hom, IsProper A.hom, GeometricallyConnected A.hom

namespace GroupScheme

variable {S : Scheme.{u}} (A : Over S) [GrpObj A] [IsCommMonObj A]

/-- Multiplication by `N`, `[N] = (𝟙 A)^N : A ⟶ A`, is a homomorphism of a commutative group
scheme (needed for `GrpObj.ker ((𝟙 A) ^ N)` below). -/
instance isMonHom_pow_id (N : ℕ) : IsMonHom ((𝟙 A) ^ N) := by
  induction N with
  | zero => rw [pow_zero, Hom.one_def]; infer_instance
  | succ N ih => rw [pow_succ, Hom.mul_def]; infer_instance

/-- The `pⁿ`-torsion `A[pⁿ] = ker([pⁿ] : A ⟶ A)` of a commutative group scheme, the `n`-th level
of `A[p^∞]` (written `G[pⁿ]` for the `n`-th level `Gₙ` of a `p`-divisible group).
See more: brinon-conrad-cmi, p. 91, prose.
Catalogue: nt-not-shorthand-g-pn-and-a-p-for-p-divisible-groups. -/
noncomputable abbrev pPowTorsion (p n : ℕ) : Over S := GrpObj.ker ((𝟙 A) ^ p ^ n)

end GroupScheme

section IntegralModel

variable (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]

/-- `Spec K̄ ⟶ Spec K ⟶ Spec R`, the geometric generic point of `Spec R`, as an `R`-scheme.
See more: brinon-conrad-cmi, p. 89, prose, unnumbered.
Catalogue: nt-def-integral-model. -/
noncomputable abbrev geometricGenericPoint : Over (Spec (.of R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R K)))

variable {R K} in
/-- The `R`-automorphism `Spec(σ)` of `Spec K̄` of `σ ∈ G_K`; it acts on `K̄`-points by
`x ↦ Spec(σ) ≫ x`, i.e. `σ ∘ x` on coordinate rings.
See more: brinon-conrad-cmi, p. 89, prose, unnumbered.
Catalogue: nt-def-integral-model. -/
noncomputable def galoisPointMap (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    geometricGenericPoint R K ⟶ geometricGenericPoint R K :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
    dsimp only [Over.mk_hom]
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    ext x
    exact σ.commutes x)

/-- An integral model over `R` (`= O_K`) of a finite `G_K`-module `M`: a finite flat
(commutative) group scheme `𝓜` over `R` whose generic fibre is étale, with a `G_K`-equivariant
isomorphism `M ≃ 𝓜(K̄)`, so that `𝓜_K` is the finite étale `K`-group attached to `M`.
See more: brinon-conrad-cmi, p. 89, prose, unnumbered.
Catalogue: nt-def-integral-model. -/
structure GroupScheme.IntegralModel (M : Type u) [AddCommGroup M]
    [DistribMulAction (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) M] where
  /-- The group scheme `𝓜` over `R`. -/
  model : Over (Spec (.of R))
  [grpObj : GrpObj model]
  /-- `𝓜` is finite flat over `R`. -/
  isFiniteFlat : GroupScheme.IsFiniteFlat model
  /-- The generic fibre `𝓜_K` is étale over `K`. -/
  etale_genericFiber :
    Etale (pullback.snd model.hom (Spec.map (CommRingCat.ofHom (algebraMap R K))))
  /-- The isomorphism `M ≃ 𝓜(K̄)`. -/
  pointsEquiv : M ≃+ Additive (geometricGenericPoint R K ⟶ model)
  /-- It is `G_K`-equivariant. -/
  pointsEquiv_smul (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (m : M) :
    (pointsEquiv (σ • m)).toMul = galoisPointMap σ ≫ (pointsEquiv m).toMul

attribute [instance] GroupScheme.IntegralModel.grpObj

end IntegralModel

section Semistable

open MvPolynomial

variable (k : Type u) [Field k]

/-- The ideal `(∏_{i ∈ s} t_i) ⊆ k[t₀, …, t_{n-1}]` of the union of the coordinate hyperplanes
`t_i = 0`, `i ∈ s`.
See more: brinon-conrad-cmi, p. 136, prose, unnumbered (motivating §9.2).
See more: fontaine-semistables, §6.2.5, unnumbered (Remarque).
Catalogue: nt-def-semistable-reduction. -/
noncomputable def normalCrossingIdeal (n : ℕ) (s : Finset (Fin n)) :
    Ideal (MvPolynomial (Fin n) k) :=
  Ideal.span {∏ i ∈ s, X i}

/-- The normal-crossings local model `k[t₀, …, t_{n-1}]/(∏_{i ∈ s} t_i)`.
See more: brinon-conrad-cmi, p. 136, prose, unnumbered (motivating §9.2).
See more: fontaine-semistables, §6.2.5, unnumbered (Remarque).
Catalogue: nt-def-semistable-reduction. -/
abbrev NormalCrossingModel (n : ℕ) (s : Finset (Fin n)) : Type u :=
  MvPolynomial (Fin n) k ⧸ normalCrossingIdeal k n s

variable {k} in
/-- A `k`-scheme `g : Y ⟶ Spec k` has normal crossings: every point lies in the image of an étale
`φ : U ⟶ Y` with a `k`-morphism `U ⟶ Spec k[t₀, …, t_{n-1}]/(∏_{i ∈ s} t_i)` that is étale,
`s ≠ ∅`.
See more: brinon-conrad-cmi, p. 136, prose, unnumbered (motivating §9.2).
See more: fontaine-semistables, §6.2.5, unnumbered (Remarque).
Catalogue: nt-def-semistable-reduction. -/
def Scheme.HasNormalCrossings {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) : Prop :=
  ∀ y : Y, ∃ (U : Scheme.{u}) (φ : U ⟶ Y) (n : ℕ) (s : Finset (Fin n))
    (ψ : U ⟶ Spec (.of (NormalCrossingModel k n s))), Etale φ ∧ Etale ψ ∧ s.Nonempty ∧
    y ∈ Set.range φ ∧ ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap k _)) = φ ≫ g

end Semistable

end AlgebraicGeometry

namespace ComplementaryLemmas

open AlgebraicGeometry MvPolynomial

variable {R : Type u} [CommRing R]

/-- The local model `R[t₀, …, t_{n-1}]/(∏_{i ∈ s} t_i - π)` of a semistable scheme over a discrete
valuation ring `R` with uniformizer `π`.
See more: fontaine-semistables, §6.2.5, unnumbered (Remarque).
Catalogue: nt-def-semistable-reduction. -/
abbrev SemistableModel (π : R) (n : ℕ) (s : Finset (Fin n)) : Type u :=
  MvPolynomial (Fin n) R ⧸ Ideal.span {∏ i ∈ s, X i - C π}

/-- A scheme `g : 𝒳 ⟶ Spec R` over a discrete valuation ring is semistable if it is étale-locally
isomorphic to `Spec R[t₀, …, t_{n-1}]/(∏_{i ∈ s} t_i - π)`, `π` a uniformizer of `R`: every point
of `𝒳` lies in the image of an étale `φ : U ⟶ 𝒳` with an étale `R`-morphism from `U` to such a
local model. So `𝒳` is regular and flat over `R`, and its special fibre has normal crossings.
See more: fontaine-semistables, §6.2.5, unnumbered (Remarque).
Catalogue: nt-def-semistable-reduction. -/
def IsSemistable {𝒳 : Scheme.{u}} (g : 𝒳 ⟶ Spec (.of R)) : Prop :=
  ∀ x : 𝒳, ∃ (U : Scheme.{u}) (φ : U ⟶ 𝒳) (π : R) (n : ℕ) (s : Finset (Fin n))
    (ψ : U ⟶ Spec (.of (SemistableModel π n s))), Irreducible π ∧ Etale φ ∧ Etale ψ ∧
    x ∈ Set.range φ ∧ ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) = φ ≫ g

end ComplementaryLemmas

namespace AlgebraicGeometry

/-- A smooth `K`-scheme `X` has semistable reduction over the discrete valuation ring `R` (`= O_K`)
with fraction field `K` if it is the generic fibre of a proper `R`-scheme that is semistable, i.e.
étale-locally isomorphic to `Spec R[t₀, …, t_{n-1}]/(∏_{i ∈ s} t_i - π)`, `π` a uniformizer.
See more: brinon-conrad-cmi, p. 136, prose, unnumbered (motivating §9.2).
See more: fontaine-semistables, §6.2.5, unnumbered (Remarque).
Catalogue: nt-def-semistable-reduction. -/
def HasSemistableReduction (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) : Prop :=
  Smooth f ∧ ∃ 𝒳 : IntegralModel R f, ComplementaryLemmas.IsSemistable 𝒳.hom

end AlgebraicGeometry
