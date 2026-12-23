import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Kaehler.Basic

/-!
# Poisson schemes and their Lagrangian subschemes

A Poisson scheme over `k` is a scheme over `k` with a Poisson bracket on the rings of sections of
its structure sheaf, compatible with restriction.  The bracket is symplectic on an open subscheme
when that subscheme is smooth over `k` and the bracket turns its Kähler differentials into its
vector fields.  An open symplectic leaf is a largest connected open subscheme of this kind, and a
Lagrangian subscheme is a geometrically reduced subscheme of such a leaf which is coisotropic there
and of half the dimension of the leaf.

## Main definitions

* `PoissonAlgebra.hamiltonianMap P`: the derivation `f ↦ {f, ·}` into the derivations.
* `AlgebraicGeometry.PoissonScheme k`: a Poisson scheme over `k`.
* `AlgebraicGeometry.PoissonScheme.IsSymplectic X U`: the bracket is symplectic on the open `U`.
* `AlgebraicGeometry.PoissonScheme.IsOpenSymplecticLeaf X U`: `U` is an open symplectic leaf.
* `AlgebraicGeometry.PoissonScheme.IsLagrangian X i`: the immersion `i` is a Lagrangian
  subscheme of `X`.
-/

noncomputable section

universe u v w

namespace PoissonAlgebra

variable {R : Type v} {A : Type w} [CommRing R] [CommRing A] [Algebra R A]

/-- The Hamiltonian derivation of an element of a Poisson algebra: `f` goes to the derivation
`{f, ·}`, and this assignment is itself a derivation with values in the derivations. -/
def hamiltonianMap (P : PoissonAlgebra R A) : Derivation R A (Derivation R A A) :=
  Derivation.mk'
    { toFun := fun f =>
        Derivation.mk' (P.bracket f) fun a b => by
          rw [P.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (P.bracket f a), add_comm]
      map_add' := fun f g => by ext a; simp
      map_smul' := fun r f => by ext a; simp }
    fun f g => by
      have anti : ∀ x y : A, P.bracket x y = -P.bracket y x := fun x y => by
        have h := P.bracket_self (x + y)
        simp only [map_add, LinearMap.add_apply, P.bracket_self, add_zero, zero_add] at h
        exact eq_neg_of_add_eq_zero_right h
      ext a
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.coe_mk', Derivation.add_apply,
        Derivation.smul_apply, smul_eq_mul]
      rw [anti (f * g) a, P.leibniz, anti a f, anti a g]
      ring

/-- A Poisson bracket is non-degenerate when `df ↦ {f, ·}` is a bijection from the Kähler
differentials onto the derivations.  On a smooth algebra these are the brackets of symplectic forms
(`PoissonAlgebra.isNondegenerate_iff_existsUnique_form`). -/
def IsNondegenerate (P : PoissonAlgebra R A) : Prop :=
  Function.Bijective P.hamiltonianMap.liftKaehlerDifferential

end PoissonAlgebra

namespace AlgebraicGeometry

open CategoryTheory TopologicalSpace

/-- The `k`-algebra structure on the sections over `U` of a scheme with a morphism to `Spec k`. -/
abbrev Scheme.Hom.sectionsAlgebra {k : Type u} [CommRing k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (U : X.Opens) : Algebra k Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra

/-- A *Poisson scheme* over a commutative ring `k`: a scheme over `k` together with a Poisson
bracket, `k`-bilinear, on its sections over each open set, compatible with restriction.

See more: gjs-finiteness-skein-modules p.27 -/
structure PoissonScheme (k : Type u) [CommRing k] where
  /-- The underlying scheme. -/
  toScheme : Scheme.{u}
  /-- The morphism to the spectrum of the base ring. -/
  structureMap : toScheme ⟶ Spec (.of k)
  /-- The Poisson bracket on the sections over an open set. -/
  bracket (U : toScheme.Opens) :
    @PoissonAlgebra k Γ(toScheme, U) _ _ (structureMap.sectionsAlgebra U)
  /-- The brackets commute with restriction. -/
  map_bracket {U V : toScheme.Opens} (h : V ≤ U) (f g : Γ(toScheme, U)) :
    letI := structureMap.sectionsAlgebra U
    letI := structureMap.sectionsAlgebra V
    (toScheme.presheaf.map (homOfLE h).op).hom ((bracket U).bracket f g) =
      (bracket V).bracket ((toScheme.presheaf.map (homOfLE h).op).hom f)
        ((toScheme.presheaf.map (homOfLE h).op).hom g)

namespace PoissonScheme

variable {k : Type u} [Field k] (X : PoissonScheme k)

/-- The bracket of two sections over an open set of a Poisson scheme. -/
def sectionBracket (U : X.toScheme.Opens) (f g : Γ(X.toScheme, U)) : Γ(X.toScheme, U) :=
  letI := X.structureMap.sectionsAlgebra U
  (X.bracket U).bracket f g

/-- The bracket is symplectic on the open set `U`: the open subscheme is smooth over `k`, and on
each of its affine open sets the bracket is non-degenerate, so that its inverse is a symplectic
form there. -/
def IsSymplectic (U : X.toScheme.Opens) : Prop :=
  Smooth (U.ι ≫ X.structureMap) ∧ ∀ V : X.toScheme.Opens, IsAffineOpen V → V ≤ U →
    letI := X.structureMap.sectionsAlgebra V
    (X.bracket V).IsNondegenerate

/-- An open set is an open symplectic leaf when it is connected, the bracket is symplectic on it
and it lies in no larger connected open set on which the bracket is symplectic. -/
def IsOpenSymplecticLeaf (U : X.toScheme.Opens) : Prop :=
  _root_.IsConnected (U : Set X.toScheme) ∧ X.IsSymplectic U ∧
    ∀ W : X.toScheme.Opens, U ≤ W → _root_.IsConnected (W : Set X.toScheme) → X.IsSymplectic W → W = U

/-- A subscheme `L` of a Poisson scheme `X` over a field, given by an immersion `i`, is
*Lagrangian* when it lies in an open symplectic leaf `U` and is Lagrangian in the symplectic
scheme `U`: over every open set the sections that vanish on `L` are closed under the bracket, at
each closed point of `L` the dimension of `L` is half that of `X`, and `L` is geometrically reduced.
The symplectic form then vanishes on `L` wherever `L` is smooth, which is a dense open set.

See more: standard textbooks
See more: gjs-finiteness-skein-modules p.27
Convention: an open leaf is a maximal connected open where the scheme is smooth and the bracket non-degenerate; Lagrangian for the form inverse to the bracket means coisotropic (vanishing sections closed under bracket) of half dimension at each closed point, also for singular L; k is a field; L is geometrically reduced over k, as a variety is. -/
def IsLagrangian {L : Scheme.{u}} (i : L ⟶ X.toScheme) [IsImmersion i] : Prop :=
  ∃ U : X.toScheme.Opens, X.IsOpenSymplecticLeaf U ∧ Set.range i ⊆ U ∧
    (∀ (V : X.toScheme.Opens) (f g : Γ(X.toScheme, V)),
      (i.app V).hom f = 0 → (i.app V).hom g = 0 → (i.app V).hom (X.sectionBracket V f g) = 0) ∧
    (∀ x : L, IsClosed ({x} : Set L) →
      ringKrullDim (L.presheaf.stalk x) + ringKrullDim (L.presheaf.stalk x) =
        ringKrullDim (X.toScheme.presheaf.stalk (i x))) ∧
    GeometricallyReduced (i ≫ X.structureMap)

end PoissonScheme

end AlgebraicGeometry
