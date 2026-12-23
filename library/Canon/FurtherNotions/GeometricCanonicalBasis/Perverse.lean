import Canon.FurtherNotions.GeometricCanonicalBasis.AdicSheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.Topology.KrullDimension

/-!
# Perverse sheaves with `ℓ`-adic coefficients

A perverse sheaf on a scheme `X` of finite type over a field is a bounded complex `K` of sheaves of
`ℚ̄_ℓ`-modules with constructible cohomology sheaves such that the support of the `i`-th one has
dimension at most `-i`, and such that `K` satisfies the dual condition.

## Main definitions

* `AdicComplex.IsPerverse`: perverse sheaves for the middle perversity.
* `AdicComplex.IsSimplePerverse`: simple perverse sheaves.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

/-- The support of a sheaf of `ℚ̄_ℓ`-modules: the complement of the largest open subset on which the
sheaf vanishes. -/
def AdicSheaf.support (F : AdicSheaf ℓ X) : Set X :=
  {x | ∀ U : X.Opens, x ∈ U →
    ∃ (V : X.ProEt) (_ : V ⟶ Scheme.ProEt.mk U.ι), Nontrivial (F.val.obj (op V))}

/-- A sheaf of `ℚ̄_ℓ`-modules is lisse if it is locally free of finite rank for the pro-étale
topology. -/
def AdicSheaf.IsLisse (F : AdicSheaf ℓ X) : Prop :=
  ∃ (J : Type (u + 1)) (V : J → X.ProEt), (Scheme.ProEt.topology X).CoversTop V ∧
    ∀ j, ∃ (I : Type (u + 1)) (_ : Finite I), Nonempty (F.over (V j) ≅ SheafOfModules.free I)

/-- A sheaf of `ℚ̄_ℓ`-modules is constructible if the scheme is a finite union of locally closed
subschemes to which the sheaf restricts as a lisse sheaf. -/
def AdicSheaf.IsConstructible (F : AdicSheaf ℓ X) : Prop :=
  ∃ (n : ℕ) (Z : Fin n → Scheme.{u}) (i : ∀ j, Z j ⟶ X),
    (∀ j, IsImmersion (i j)) ∧ (∀ x : X, ∃ j, x ∈ Set.range (i j)) ∧
      ∀ j, ((AdicSheaf.pullback ℓ (i j)).obj F).IsLisse

/-- A complex of sheaves of `ℚ̄_ℓ`-modules is constructible if it is bounded and its cohomology
sheaves are constructible. -/
def AdicComplex.IsConstructible (K : AdicComplex ℓ X) : Prop :=
  (∃ n : ℤ, K.IsLE n) ∧
    ∀ i, AdicSheaf.IsConstructible ((DerivedCategory.Plus.homologyFunctor _ i).obj K)

/-- The support condition of the middle perversity, shifted by `n`: for every `i` the support of the
`i`-th cohomology sheaf has dimension at most `n - i`. -/
def AdicComplex.SupportLE (K : AdicComplex ℓ X) (n : ℤ) : Prop :=
  ∀ (i : ℤ) (d : ℕ), d ≤ topologicalKrullDim
    (AdicSheaf.support ((DerivedCategory.Plus.homologyFunctor _ i).obj K)) → d ≤ n - i

/-- A perverse sheaf (for the middle perversity) on a scheme of finite type over a field in which
`ℓ` is invertible: a bounded constructible complex `K` whose `i`-th cohomology sheaf has support of
dimension at most `-i`, for every `i`, and that satisfies the dual condition. The complexes `K` that
satisfy the first condition and those that satisfy the second one are the two halves of a
t-structure. So the dual condition says that `K` receives no nonzero morphism from a complex `L`
that satisfies the first condition strictly: the `i`-th cohomology sheaf of `L` has support of
dimension less than `-i`, for every `i`.

See more: bbd-faisceaux-pervers p.103
See more: bbd-faisceaux-pervers p.31 -/
structure AdicComplex.IsPerverse (K : AdicComplex ℓ X) : Prop where
  isConstructible : K.IsConstructible
  supportLE : K.SupportLE 0
  eq_zero (L : AdicComplex ℓ X) (f : L ⟶ K) : L.IsConstructible → L.SupportLE (-1) → f = 0

/-- A simple perverse sheaf: a nonzero perverse sheaf `P` without proper nonzero subobjects in the
category of perverse sheaves. The short exact sequences `0 → A → P → B → 0` of perverse sheaves are
the distinguished triangles with perverse vertices.

See more: bbd-faisceaux-pervers p.32 -/
structure AdicComplex.IsSimplePerverse (P : AdicComplex ℓ X) : Prop where
  isPerverse : P.IsPerverse
  not_isZero : ¬ IsZero P
  isZero_or_isZero {A B : AdicComplex ℓ X} (f : A ⟶ P) (g : P ⟶ B) (h : B ⟶ A⟦(1 : ℤ)⟧) :
    Triangle.mk f g h ∈ distTriang (AdicComplex ℓ X) → A.IsPerverse → B.IsPerverse →
      IsZero A ∨ IsZero B

end ComparisonTheorems.GeometricCanonicalBasis
