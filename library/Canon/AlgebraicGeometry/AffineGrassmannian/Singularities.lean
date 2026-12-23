import Canon.LinearAlgebra.TateVectorSpace.Basic
import Mathlib.Algebra.Category.ModuleCat.Topology.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Topology.Algebra.IsUniformGroup.Defs

universe u

open CategoryTheory Topology

section Tate

variable (k : Type u) [Field k] [TopologicalSpace k]

/-- A Tate vector space over the discrete field `k`, as an object of `TopModuleCat k`: `V` with its
group uniformity is an `IsTateVectorSpace` (Hausdorff, complete, linearly topologised, with a base
of neighbourhoods of `0` consisting of pairwise commensurable subspaces, `dim U / (U ∩ U') < ∞`).
Discrete spaces and `k((t))` are Tate spaces.
The field `k` must be discrete: over a non-discrete `k` only the zero space would qualify.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Remark 1.5.2.
Catalogue: rt-def-tate-vector-spaces-exact-category. -/
def IsTateSpace [DiscreteTopology k] : ObjectProperty (TopModuleCat.{u} k) := fun V =>
  letI := IsTopologicalAddGroup.rightUniformSpace V
  haveI := isUniformAddGroup_of_addCommGroup (G := V)
  IsTateVectorSpace k V

variable [DiscreteTopology k]

/-- The category of Tate vector spaces over `k`, with continuous linear maps as morphisms.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Remark 1.5.2.
Catalogue: rt-def-tate-vector-spaces-exact-category. -/
abbrev TateSpace := (IsTateSpace k).FullSubcategory

namespace TateSpace

variable {k}

/-- An admissible monomorphism of Tate spaces: a closed embedding.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Remark 1.5.2.
Catalogue: rt-def-tate-vector-spaces-exact-category. -/
def IsAdmissibleMono {U V : TateSpace k} (f : U ⟶ V) : Prop :=
  IsClosedEmbedding f.hom.hom

/-- An admissible epimorphism of Tate spaces: an open surjection.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Remark 1.5.2.
Catalogue: rt-def-tate-vector-spaces-exact-category. -/
def IsAdmissibleEpi {V W : TateSpace k} (g : V ⟶ W) : Prop :=
  Function.Surjective g.hom.hom ∧ IsOpenMap g.hom.hom

/-- A conflation (admissible short exact sequence) `U ↣ V ↠ W` of Tate spaces: `f` is an admissible
monomorphism, `g` an admissible epimorphism, and `ker g = im f`. These are the conflations of the
exact structure on Tate spaces.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Remark 1.5.2.
Catalogue: rt-def-tate-vector-spaces-exact-category. -/
def IsConflation {U V W : TateSpace k} (f : U ⟶ V) (g : V ⟶ W) : Prop :=
  IsAdmissibleMono f ∧ IsAdmissibleEpi g ∧ Function.Exact f.hom.hom g.hom.hom

end TateSpace

end Tate

namespace Derivation

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The exterior derivative `dω` of a rational `2`-form `ω` (a `K`-bilinear form on the rational
vector fields `Der_k(K)`), evaluated on `D₁ D₂ D₃` by the Cartan formula.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Remark 2.3.10.
Catalogue: rt-def-symplectic-singularities. -/
def cartanDifferential (ω : Derivation k K K →ₗ[K] Derivation k K K →ₗ[K] K)
    (D₁ D₂ D₃ : Derivation k K K) : K :=
  D₁ (ω D₂ D₃) - D₂ (ω D₁ D₃) + D₃ (ω D₁ D₂) - ω ⁅D₁, D₂⁆ D₃ + ω ⁅D₁, D₃⁆ D₂ - ω ⁅D₂, D₃⁆ D₁

/-- A rational `2`-form `ω` is regular on a subring `O ⊆ K` if `ω(D₁, D₂) ∈ O` whenever `D₁, D₂`
preserve `O` (for `O` a smooth local ring these are the vector fields on `Spec O`).
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Remark 2.3.10.
Catalogue: rt-def-symplectic-singularities. -/
def IsRegularTwoFormOn (ω : Derivation k K K →ₗ[K] Derivation k K K →ₗ[K] K)
    (O : Subring K) : Prop :=
  ∀ D₁ D₂ : Derivation k K K, (∀ a ∈ O, D₁ a ∈ O) → (∀ a ∈ O, D₂ a ∈ O) → ω D₁ D₂ ∈ O

/-- A rational `2`-form `ω` is symplectic on a (smooth local) subring `O ⊆ K` if it is regular on
`O` and every `a ∈ O` has a Hamiltonian vector field `H` preserving `O` with `ι_H ω = da`; this
makes `ω : T_O → Ω_O` surjective, hence an isomorphism.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Remark 2.3.10.
Catalogue: rt-def-symplectic-singularities. -/
def IsSymplecticTwoFormOn (ω : Derivation k K K →ₗ[K] Derivation k K K →ₗ[K] K)
    (O : Subring K) : Prop :=
  IsRegularTwoFormOn ω O ∧
    ∀ a ∈ O, ∃ H : Derivation k K K, (∀ b ∈ O, H b ∈ O) ∧ ∀ D, ω H D = D a

end Derivation

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]

/-- The `k`-algebra structure on the function field `k(X)` of an integral `k`-scheme.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Remark 2.3.10.
Catalogue: rt-def-symplectic-singularities. -/
@[instance_reducible]
noncomputable def functionFieldAlgebra (f : X ⟶ Spec (.of k)) : Algebra k X.functionField :=
  ((ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom.toAlgebra

/-- The local ring `O_{X,x}`, as a subring of the function field `k(X)`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Remark 2.3.10.
Catalogue: rt-def-symplectic-singularities. -/
noncomputable def localSubring (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

/-- A resolution of singularities of `f : X ⟶ Spec k`: an integral scheme `Y`, smooth over `k`,
with a proper birational map `Y ⟶ X`; birationality is an identification `k(X) ≅ k(Y)` compatible
with the maps of local rings (which forces the map to be dominant).
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Remark 2.3.10.
Catalogue: rt-def-symplectic-singularities. -/
structure Resolution (f : X ⟶ Spec (.of k)) where
  /-- The smooth scheme `Y`. -/
  Y : Scheme.{u}
  [isIntegral : IsIntegral Y]
  /-- The resolving map `Y ⟶ X`. -/
  map : Y ⟶ X
  isProper : IsProper map
  smooth : Smooth (map ≫ f)
  /-- The identification of function fields. -/
  fieldEquiv : X.functionField ≃+* Y.functionField
  fieldEquiv_algebraMap (y : Y) (a : X.presheaf.stalk (map y)) :
    fieldEquiv (algebraMap (X.presheaf.stalk (map y)) X.functionField a) =
      algebraMap (Y.presheaf.stalk y) Y.functionField ((map.stalkMap y).hom a)

attribute [instance] Resolution.isIntegral

/-- A normal variety `f : X ⟶ Spec k` over a field of characteristic zero (Beauville's setting)
has symplectic singularities (Beauville): a closed rational `2`-form `ω`, symplectic on the smooth
locus, whose pullback to every resolution is regular. A variety is integral, separated and of
finite type (locally of finite presentation and quasi-compact) over `k`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Remark 2.3.10.
Catalogue: rt-def-symplectic-singularities. -/
structure SymplecticSingularities [CharZero k] (f : X ⟶ Spec (.of k)) where
  [locallyOfFinitePresentation : LocallyOfFinitePresentation f]
  [quasiCompact : QuasiCompact f]
  isSeparated : IsSeparated f
  isIntegrallyClosed (x : X) : IsIntegrallyClosed (X.presheaf.stalk x)
  /-- The rational symplectic form `ω`. -/
  form : letI := functionFieldAlgebra f
    Derivation k X.functionField X.functionField →ₗ[X.functionField]
      Derivation k X.functionField X.functionField →ₗ[X.functionField] X.functionField
  form_self : letI := functionFieldAlgebra f; ∀ D, form D D = 0
  form_closed : letI := functionFieldAlgebra f
    ∀ D₁ D₂ D₃, Derivation.cartanDifferential form D₁ D₂ D₃ = 0
  isSymplectic : letI := functionFieldAlgebra f
    ∀ x ∈ f.smoothLocus, Derivation.IsSymplecticTwoFormOn form (localSubring x)
  isRegular_resolution : letI := functionFieldAlgebra f
    ∀ (R : Resolution f) (y : R.Y),
      Derivation.IsRegularTwoFormOn form ((localSubring y).comap R.fieldEquiv.toRingHom)

/-- `X` has symplectic singularities (`k` of characteristic zero).
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Remark 2.3.10.
Catalogue: rt-def-symplectic-singularities. -/
def HasSymplecticSingularities [CharZero k] (f : X ⟶ Spec (.of k)) : Prop :=
  Nonempty (SymplecticSingularities f)

end AlgebraicGeometry.Scheme
