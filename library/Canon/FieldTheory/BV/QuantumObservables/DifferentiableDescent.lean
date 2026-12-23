/-
Descent for Weiss covers in differentiable cochain complexes.
-/
import Canon.FieldTheory.ConvenientSpace
import Canon.FieldTheory.WeissDescent.Completed
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Weiss descent in differentiable cochain complexes

The values of a prefactorization algebra in differentiable cochain complexes are convenient vector
spaces, its differential and its products are smooth, and a map to a value from a manifold is smooth
when its values under the linear forms are.  Such a prefactorization algebra, with a complete
filtration, is a factorization algebra when the value on an open set is computed by the Čech complex
of each Weiss cover as a complex of such spaces: not only does every class on the open set come from
the cover, but classes that depend smoothly on a point of a manifold come from classes that do.

## Main definitions

* `HasDifferentiableValues`: prefactorization algebras in differentiable cochain complexes.
* `IsDifferentiableFiltration`: those in differentiable pro-cochain complexes.
* `IsSmoothCechFamily`: the smooth maps to the completed Čech complex of a cover.
* `SatisfiesDifferentiableWeissDescent`: descent for Weiss covers in differentiable complexes.
-/

open TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

universe u v w

namespace FurtherNotions.PrefactorizationAlgebra

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X]
  (F : PrefactorizationAlgebra.{v} R X) (S : ℕ → ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p))
  (probe : ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p → ℝ))

/-- With the sets `probe` of linear forms `F` is a **prefactorization algebra in differentiable
cochain complexes**: the forms make its values convenient vector spaces, and the differential, the
extension maps and the products of finite families of disjoint opens, the unit for the empty family,
are smooth, that is bounded. -/
def HasDifferentiableValues [Algebra ℝ R] : Prop :=
  (∀ (U : Opens X) (p : ℤ),
    letI := Module.compHom ((F.obj U).X p) (algebraMap ℝ R)
    IsConvenientOn (fun φ : probe U p => φ.1) Set.univ) ∧
  (∀ (U : Opens X) (p : ℤ),
    IsScalarlyBoundedMap (fun φ : probe U p => φ.1) (fun φ : probe U (p + 1) => φ.1) Set.univ
      ((F.obj U).d p (p + 1))) ∧
  (∀ {U W : Opens X} (h : U ≤ W) (p : ℤ),
    IsScalarlyBoundedMap (fun φ : probe U p => φ.1) (fun φ : probe W p => φ.1) Set.univ
      ((F.extend h).f p)) ∧
  ∀ {k : ℕ} {U : Fin k → Opens X} {W : Opens X} (hU : ∀ i, U i ≤ W)
    (h : Pairwise fun i j => Disjoint (U i) (U j)) {p : Fin k → ℤ} {r : ℤ} (hr : ∑ i, p i = r)
    (B : ∀ i, Set ((F.obj (U i)).X (p i))),
    (∀ i, IsScalarlyBounded (fun φ : probe (U i) (p i) => φ.1) (B i)) →
      IsScalarlyBounded (fun φ : probe W r => φ.1) (F.prod U hU h hr '' Set.univ.pi B)

/-- The filtration `S` makes such an `F` a **prefactorization algebra in differentiable pro-cochain
complexes**: it is complete, its steps are convenient vector spaces and the extension maps respect
them, and smooth maps from a manifold to a value that become compatible modulo the steps have a
smooth limit.  So each value is the limit of its quotients by the steps as a differentiable vector
space. -/
def IsDifferentiableFiltration [Algebra ℝ R] : Prop :=
  IsCompleteFiltration F S ∧
  (∀ (k : ℕ) (U : Opens X) (p : ℤ),
    letI := Module.compHom ((F.obj U).X p) (algebraMap ℝ R)
    IsConvenientOn (fun φ : probe U p => φ.1) (S k U p) ∧
      ∀ (W : Opens X) (h : U ≤ W), ∀ a ∈ S k U p, (F.extend h).f p a ∈ S k W p) ∧
  ∀ (d : ℕ) (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] [SecondCountableTopology N] (U : Opens X) (p : ℤ)
    (b : ℕ → N → (F.obj U).X p),
    (∀ k, ∀ φ ∈ probe U p, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ fun t => φ (b k t)) →
      (∀ k t, b (k + 1) t - b k t ∈ S k U p) →
        ∃ c : N → (F.obj U).X p,
          (∀ φ ∈ probe U p, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ fun t => φ (c t)) ∧
            ∀ k t, c t - b k t ∈ S k U p

/-- The elements `c t` of degree `m` of the completed Čech complex of a cover **depend smoothly** on
the point `t` of the manifold `N` of dimension `d`: they do so on each intersection of members, and
for each step of the filtration all but finitely many intersections carry, near a given point, only
elements of that step.  These are the smooth maps to the completed direct sum. -/
def IsSmoothCechFamily {ι : Type w} (V : ι → Opens X) (d : ℕ) {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] (m : ℤ) (c : N → CechFamily F V) : Prop :=
  (∀ t (p : ℕ) i q, q ≠ m + p → c t p i q = 0) ∧
    (∀ k t₀, ∃ W ∈ 𝓝 t₀,
      {σ : Σ p : ℕ, Fin (p + 1) → ι | ∃ t ∈ W, c t σ.1 σ.2 (m + σ.1) ∉ S k _ _}.Finite) ∧
    ∀ p i q, ∀ φ ∈ probe _ q, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ fun t => φ (c t p i q)

/-- With the linear forms `probe` and the filtration `S`, which make it a prefactorization algebra
in differentiable pro-cochain complexes, `F` **satisfies descent for Weiss covers in differentiable
cochain complexes**: for every Weiss cover of an open `U` the map of the completed Čech complex to
the complex of `U` is, on each step of the filtration, a quasi-isomorphism of differentiable cochain
complexes, that is, one on the smooth maps from every manifold `N`, or equivalently on the stalks,
the germs at zero of the smooth maps from Euclidean spaces
(`FurtherNotions.PrefactorizationAlgebra.satisfiesDifferentiableWeissDescent_iff_stalk`).  So a
cocycle on `U` that depends smoothly on a point of `N` is, up to the boundary of an element that
does, the image of a cocycle of the cover that does, and a cocycle of the cover that depends
smoothly on the point and whose image bounds an element that does bounds one itself.  If `N` is a
point this is descent with completed direct sums.  The classical observables satisfy it
(`FurtherNotions.PrefactorizationAlgebra.satisfiesDifferentiableWeissDescent_observables`), and so do
the quantum observables
(`FurtherNotions.PrefactorizationAlgebra.satisfiesDifferentiableWeissDescent_quantumObservables`).

See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 1, differentiable cochain complexes and their quasi-isomorphisms; 2, factorization algebras in differentiable pro-cochain complexes)
Convention: differentiable vector spaces are the convenient ones, given by their bounded linear forms; a map to one from a manifold is smooth if its values under these forms are. -/
def SatisfiesDifferentiableWeissDescent [Algebra ℝ R] : Prop :=
  (HasDifferentiableValues F probe ∧ IsDifferentiableFiltration F S probe) ∧
    ∀ (d : ℕ) (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
      [IsManifold (𝓡 d) ∞ N] [T2Space N] [SecondCountableTopology N]
      (U : Opens X) (ι : Type w) (V : ι → Opens X) (hV : U.IsWeissCover V) (k : ℕ),
      IsQuasiIsoOn
        (fun m => {c : N → CechFamily F V |
          IsSmoothCechFamily F S probe V d m c ∧ ∀ t p i q, c t p i q ∈ S k _ q})
        (fun m c t => cechDifferential F S V m (c t))
        (fun m => {b : N → ∀ q, (F.obj U).X q | (∀ t q, q ≠ m → b t q = 0) ∧
          (∀ q, ∀ φ ∈ probe U q, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ fun t => φ (b t q)) ∧
            ∀ t q, b t q ∈ S k U q})
        (fun _ b t q => (F.obj U).d (q - 1) q (b t (q - 1)))
        fun c t => cechAugmentation F S V hV.1 (c t)

end FurtherNotions.PrefactorizationAlgebra
