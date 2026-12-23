import Canon.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Unramified.LocalRing

universe u

open CategoryTheory IsLocalRing

/-- A local homomorphism `R → S` of local rings (the structure map of an `R`-algebra `S`) is
unramified if `𝔪_R S = 𝔪_S` and the residue field extension `κ(S)/κ(R)` is finite and separable.
No finiteness condition is imposed on `S` over `R`.
Original citation: Poonen, Rational Points on Varieties, §3.5.7.
See more: Stacks Project, Definition 3.1.
Original citation: Milne, Lectures on Étale Cohomology, §2.4.
See more: Stacks Project, Tag 024M.
Catalogue: nt-def-unramified-homomorphism-of-local-rings. -/
class Algebra.IsUnramifiedLocalHom (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)] : Prop where
  map_maximalIdeal : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S
  finite_residueField : Module.Finite (ResidueField R) (ResidueField S)
  isSeparable_residueField : Algebra.IsSeparable (ResidueField R) (ResidueField S)

/-- A local inclusion `A ⊆ B` of discrete valuation rings is unramified if a uniformiser `π_A`
of `A` generates the maximal ideal of `B`, and the extension of residue fields is separable
algebraic (finite separable when it is finite).
Original citation: Poonen, Rational Points on Varieties, §3.5.7.
See more: Stacks Project, chapter more-algebra; Kindler and Rülling, Introductory course on ℓ-adic
sheaves and their ramification theory on curves, arXiv:1409.6899; Sharifi, Algebraic Number Theory,
Definition 6.1.18.
Catalogue: nt-def-unramified-extension-7. -/
class IsDiscreteValuationRing.IsUnramifiedExtension (A B : Type*) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] : Prop where
  span_algebraMap_eq : ∀ ϖ : A, Irreducible ϖ → Ideal.span {algebraMap A B ϖ} = maximalIdeal B
  isSeparable_residueField : Algebra.IsSeparable (ResidueField A) (ResidueField B)

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- A morphism `f : X ⟶ Y` is unramified at `x : X` if `f` is locally of finite type on an open
neighbourhood of `x` and the stalk map `𝒪_{Y,f(x)} → 𝒪_{X,x}` is an unramified local
homomorphism.
Original citation: Poonen, Rational Points on Varieties, §3.5.7.
See more: Stacks Project, Tag 02G3, Definition 29.35.1 and Lemma 29.35.14 ([SP, Tag 02G4]); Lenstra,
Galois theory for schemes, 6.7.
Catalogue: nt-def-unramified-morphism-2. -/
def Scheme.Hom.UnramifiedAt (f : X ⟶ Y) (x : X) : Prop :=
  (∃ U : X.Opens, x ∈ U ∧ LocallyOfFiniteType (U.ι ≫ f)) ∧
    letI := (f.stalkMap x).hom.toAlgebra
    haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
      inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
    Algebra.IsUnramifiedLocalHom (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)

/-- A morphism `f : X ⟶ Y` is unramified if it is unramified at every point of its source.
Original citation: Poonen, Rational Points on Varieties, §3.5.7.
See more: Stacks Project, Tag 02G3, Definition 29.35.1 and Lemma 29.35.14 ([SP, Tag 02G4]); Lenstra,
Galois theory for schemes, 6.7.
Catalogue: nt-def-unramified-morphism-2. -/
class Unramified (f : X ⟶ Y) : Prop where
  unramifiedAt : ∀ x, f.UnramifiedAt x

/-- A morphism `f : X ⟶ Y` is G-unramified at `x : X` if it is unramified at `x` and locally of
finite presentation on an open neighbourhood of `x`. This is EGA IV₄ 17.3.1's ⸢unramified⸣.
Original citation: Poonen, Rational Points on Varieties, §3.5.7.
See more: Stacks Project, Tag 02G3, Definition 29.35.1 and Lemma 29.35.14; Achinger, Fundamental
groups in algebraic geometry, Definition 4.1.4.
Catalogue: nt-def-g-unramified-morphism. -/
def Scheme.Hom.GUnramifiedAt (f : X ⟶ Y) (x : X) : Prop :=
  f.UnramifiedAt x ∧ ∃ U : X.Opens, x ∈ U ∧ LocallyOfFinitePresentation (U.ι ≫ f)

/-- A morphism `f : X ⟶ Y` is G-unramified if it is G-unramified at every point of its source.
Original citation: Poonen, Rational Points on Varieties, §3.5.7.
See more: Stacks Project, Tag 02G3, Definition 29.35.1 and Lemma 29.35.14; Achinger, Fundamental
groups in algebraic geometry, Definition 4.1.4.
Catalogue: nt-def-g-unramified-morphism. -/
class GUnramified (f : X ⟶ Y) : Prop where
  gUnramifiedAt : ∀ x, f.GUnramifiedAt x

/-- A morphism `f : X ⟶ Y` is étale at `x : X` if it is flat at `x` (the stalk map
`𝒪_{Y,f(x)} → 𝒪_{X,x}` is flat) and G-unramified at `x`. A morphism étale at every point is
Mathlib's `AlgebraicGeometry.Etale`.
Original citation: Poonen, Rational Points on Varieties, §3.5.8.
See more: Stacks Project, Tag 02GH, Lemma 29.36.16 and Definition 29.36.1; Lenstra, Galois theory for
schemes, 6.8.
Catalogue: nt-def-tale-morphism-6. -/
def Scheme.Hom.EtaleAt (f : X ⟶ Y) (x : X) : Prop :=
  (f.stalkMap x).hom.Flat ∧ f.GUnramifiedAt x

/-- A morphism `f : X ⟶ Y` is formally étale if the infinitesimal lifting map is bijective. For
every ring `A`, nilpotent ideal `I ⊆ A`, morphism `g : Spec A ⟶ Y` and `Y`-morphism
`a : Spec (A ⧸ I) ⟶ X`, there is exactly one `Y`-morphism `Spec A ⟶ X` restricting to `a`.
Formally unramified (injective lifting map) is Mathlib's `FormallyUnramified`.
The usual lifting criterion has two clauses, (i) local finite presentation and (ii) lifting. It
characterizes étale and G-unramified morphisms by clause (i) together with the bijective or injective
form of clause (ii). This class is the bijective form of clause (ii) alone, without clause (i):
local finite presentation is not required.
Original citation: Poonen, Rational Points on Varieties, §3.5.9.
See more: Achinger, Fundamental groups in algebraic geometry, Definition 4.1.4; Stacks Project, Tag
02HG.
Catalogue: nt-def-formally-unramified-morphism. -/
class FormallyEtale (f : X ⟶ Y) : Prop where
  existsUnique_lift : ∀ {A : CommRingCat.{u}} (I : Ideal A), IsNilpotent I →
    ∀ (a : Spec (.of (A ⧸ I)) ⟶ X) (g : Spec A ⟶ Y),
      a ≫ f = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ g →
      ∃! l : Spec A ⟶ X, Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ l = a ∧ l ≫ f = g

/-- The normalization `X' ⟶ X` of an integral scheme `X` in a field extension `K'` of its
function field `K`. It is the relative normalization (integral closure of `𝒪_X` in `K'`) of
the composite `Spec K' ⟶ Spec K ⟶ X`.
The construction is general: `X` is any integral scheme and `K'` any field over `K`. A standard treatment
uses it for `X` normal, connected and locally noetherian and `K'`
finite separable over `K`. That context is required by `Scheme.IsUnramifiedAbove`, not here.
Original citation: Poonen, Rational Points on Varieties, §3.5.9.
See more: Stacks Project, Tag 0BAK; Lenstra, Galois theory for schemes.
Catalogue: nt-def-unramified-above-x. -/
noncomputable def Scheme.normalizationIn (X : Scheme.{u}) [IsIntegral X] (K' : Type u) [Field K']
    [Algebra X.functionField K'] :=
  Scheme.Hom.fromNormalization
    (Spec.map (CommRingCat.ofHom (algebraMap X.functionField K')) ≫
      X.fromSpecStalk (genericPoint X))

/-- A finite separable extension `K'` of the function field `K` of a normal, locally noetherian,
integral scheme `X` is unramified above `X` if the normalization `X' ⟶ X` of `X` in `K'` is
unramified.
The hypotheses of the usual setting are taken as hypotheses of the definition; the body does
not use them. `_hX` (every local ring of `X` is integrally closed) is normality of `X`: it is
`AlgebraicGeometry.IsNormal X`, whose other clause, that the local rings are domains, holds for
an integral scheme. `IsNormal` is not available at this point, so the condition is written out
here. The usual connectedness hypothesis is contained in `IsIntegral X`, which the function
field needs. `K'` finite and separable over `K` are the two instance hypotheses on the
extension.
Without these hypotheses the same body says more than the usual notion: for a normal `X` the
normalization of `X` in the rational function field `K(t)` is `X` itself, so `K(t)`, which is
not finite over `K`, would be unramified above `X`.
Original citation: Poonen, Rational Points on Varieties, §3.5.9.
See more: Stacks Project, Tag 0BSC; Lenstra, Galois theory for schemes.
Catalogue: nt-def-unramified-above-x. -/
def Scheme.IsUnramifiedAbove (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    (_hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (K' : Type u) [Field K']
    [Algebra X.functionField K'] [FiniteDimensional X.functionField K']
    [Algebra.IsSeparable X.functionField K'] : Prop :=
  Unramified (X.normalizationIn K')

/-- A morphism `f : X ⟶ Y` is standard étale if it is isomorphic to `Spec C ⟶ Spec A`, where
`p ∈ A[t]` is monic, `B = A[t]/(p)`, `C = B[q⁻¹]` for some `q ∈ B`, and `p'` is a unit of `C`.
That is, `C` is the ring of a `StandardEtalePair A`.
Original citation: Poonen, Rational Points on Varieties, §3.5.8.
See more: Stacks Project, Tag 02GH, Definition 29.36.1(3); Achinger, Fundamental groups in algebraic
geometry, Definition 4.1.6; Anschütz, Lecture notes on étale cohomology, Definition 10.24.
Original citation: Milne, Lectures on Étale Cohomology, p. 22.
See more: Stacks Project, Tag 02GI; Achinger, Fundamental groups in algebraic geometry, Definition
4.1.6; Gille, Introduction to reductive group schemes over rings, 21.4.1.
Catalogue: nt-def-standard-tale-morphism. -/
def Scheme.Hom.IsStandardEtale (f : X ⟶ Y) : Prop :=
  ∃ (A : CommRingCat.{u}) (P : StandardEtalePair A) (eX : X ≅ Spec (.of P.Ring)) (eY : Y ≅ Spec A),
    f ≫ eY.hom = eX.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A P.Ring))

end AlgebraicGeometry
