import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.RegularLocalRing.Defs

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- A scheme `X` is regular if it is locally noetherian and every local ring `𝒪_{X,x}` is a
regular local ring.
Original citation: Poonen, Rational Points on Varieties, §3.5.
See more: Stacks Project, Tag 02IR, Definition 28.9.1 and Lemma 28.9.2; Sutherland, 18.782
Introduction to Arithmetic Geometry, Lecture 18, Definition 18.1; Anschütz, Lecture notes on étale
cohomology, Definition 3.2.
Catalogue: nt-def-regular-scheme. -/
class Scheme.IsRegular (X : Scheme.{u}) : Prop extends IsLocallyNoetherian X where
  isRegularLocalRing_stalk : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)

variable {X Y : Scheme.{u}}

/-- A morphism `f : X ⟶ Y` is smooth of relative dimension `n` at `x : X` if `f` restricted to
some open neighbourhood `U` of `x` is smooth of relative dimension `n`. Locally, `U → Y` is then a
standard smooth map `Spec(A[t₁,…,t_m]/(g₁,…,g_{m-n})) → Spec A` whose Jacobian has full rank.
A standard definition is a condition at the one point `x` (the rank of a Jacobian matrix at
`x`) on a local model, after shrinking both `X` and `S`. That definition is replaced here: this
declaration asks Mathlib's `SmoothOfRelativeDimension n` of a whole open neighbourhood `U` of
`x`, over the whole target `Y`. That the two agree (by the local structure of smooth morphisms
and the openness of the smooth locus) is not proved here.
Original citation: Poonen, Rational Points on Varieties, §3.5.
See more: Ribet, Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties.
Catalogue: nt-def-smooth-morphism-2. -/
def Scheme.Hom.SmoothOfRelativeDimensionAt (n : ℕ) (f : X ⟶ Y) (x : X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ SmoothOfRelativeDimension n (U.ι ≫ f)

/-- A morphism `f : X ⟶ Y` is smooth at `x : X` if `f` restricted to some open neighbourhood of
`x` is smooth. Equivalently, `f` is smooth of some relative dimension at `x`.
A standard definition of the smooth locus relies on a notion of smoothness at a point;
that notion is a condition at
the one point `x`, the rank of a Jacobian matrix on a local model. That clause is replaced here:
this declaration asks Mathlib's `Smooth` of the restriction of `f` to a whole open
neighbourhood of `x`, over the whole target `Y` (`SmoothOfRelativeDimensionAt` does the same for
its own clause). That this agrees with the usual notion at a point is not proved here.
Original citation: Poonen, Rational Points on Varieties, §3.5.
See more: Ribet, Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties.
Catalogue: nt-def-smooth-locus. -/
def Scheme.Hom.SmoothAt (f : X ⟶ Y) (x : X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ Smooth (U.ι ≫ f)

/-- The smooth locus `X^smooth` of an arbitrary morphism `f : X ⟶ Y`: the open set of points at
which `f` is smooth. No finiteness hypothesis is imposed on `f`.
In a standard treatment the smooth locus is a subset, and its openness is a separate
proposition. Here the locus is an `X.Opens`, with the openness in the type. That openness
comes from this library's own point notion `SmoothAt` (a neighbourhood clause), not from the
separate proposition. The underlying set is that of `SmoothAt`, which replaces the usual
notion of smoothness at a point, as explained at `SmoothAt`.
Original citation: Poonen, Rational Points on Varieties, §3.5.
See more: Ribet, Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties.
Catalogue: nt-def-smooth-locus. -/
def Scheme.Hom.pointwiseSmoothLocus (f : X ⟶ Y) : X.Opens where
  carrier := {x | f.SmoothAt x}
  is_open' := isOpen_iff_forall_mem_open.mpr fun _ ⟨U, hx, hU⟩ ↦
    ⟨U, fun _ hy ↦ ⟨U, hy, hU⟩, U.isOpen, hx⟩

/-- The singular (nonsmooth) locus `X^sing` of `f : X ⟶ Y`: the complement of the smooth locus.
Here it is the complement of
`pointwiseSmoothLocus`, so it rests on this library's point notion `SmoothAt` and not on the
usual notion of smoothness at a point, as explained at `SmoothAt`.
Original citation: Poonen, Rational Points on Varieties, §3.5.
See more: Ribet, Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties.
Catalogue: nt-def-smooth-locus. -/
def Scheme.Hom.singularLocus (f : X ⟶ Y) : Set X :=
  (f.pointwiseSmoothLocus : Set X)ᶜ

/-- A morphism `f : X ⟶ Y` is formally smooth if it has the infinitesimal lifting property. For
every ring `A`, nilpotent ideal `I ⊆ A`, morphism `g : Spec A ⟶ Y` and `Y`-morphism
`a : Spec (A ⧸ I) ⟶ X`, there is a `Y`-morphism `Spec A ⟶ X` restricting to `a`. Equivalently,
`X(A) → X(A/I)` is surjective on `Y`-points. No finiteness condition is imposed.
Original citation: Poonen, Rational Points on Varieties, §3.5.
See more: Achinger, Fundamental groups in algebraic geometry, Definition 4.1.4; Stacks Project,
chapter More on Morphisms.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.11.1, unnumbered.
See more: Arinkin et al., Proof of the geometric Langlands conjecture II, §3.1, 3.1.8.
Catalogue: nt-def-formally-smooth-morphism. -/
class FormallySmooth (f : X ⟶ Y) : Prop where
  exists_lift : ∀ {A : CommRingCat.{u}} (I : Ideal A), IsNilpotent I →
    ∀ (a : Spec (.of (A ⧸ I)) ⟶ X) (g : Spec A ⟶ Y),
      a ≫ f = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ g →
      ∃ l : Spec A ⟶ X, Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ l = a ∧ l ≫ f = g

/-- Membership in the smooth locus is smoothness at the point.
Original citation: Poonen, Rational Points on Varieties, §3.5.
See more: Ribet, Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties.
Catalogue: nt-def-smooth-locus. -/
@[simp]
lemma Scheme.Hom.mem_pointwiseSmoothLocus (f : X ⟶ Y) (x : X) :
    x ∈ f.pointwiseSmoothLocus ↔ f.SmoothAt x := Iff.rfl

end AlgebraicGeometry
