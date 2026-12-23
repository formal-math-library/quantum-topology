import Canon.AlgebraicGeometry.Variety.Geometric
import Canon.AlgebraicGeometry.AlgebraicCycle.TateConjecture
import Mathlib.Algebra.DirectSum.Ring

universe u

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The group `C(X) = ⨁_{r ≥ 0} C^r(X)` of algebraic cycles on `X`, graded by codimension.
Here `C^r(X) = Scheme.cycles X r` is the group of cycles of codimension `r`.
Original citation: Milne, Lectures on Étale Cohomology, §23.
See more: Stacks Project, Tag 0FE2; Stacks Project, Tag 02QR; Bauer, Characteristic classes in
topology, geometry, and algebra.
Original citation: Poonen, Rational Points on Varieties, §7.6.1.
See more: Stacks Project, Chow Homology and Chern Classes, §42; Definition 8.1; Edixhoven, van der
Geer, Moonen, Abelian Varieties (preliminary version); Schapira, An introduction to D-modules.
Catalogue: nt-def-group-of-algebraic-cycles. -/
abbrev Scheme.CycleGroup (X : Scheme.{u}) : Type u :=
  DirectSum ℕ fun r ↦ X.cycles r

/-- A smooth pair `(Z, X)` of `k`-varieties: a smooth `k`-variety `f : X ⟶ Spec k` with a closed
subscheme `i : Z ⟶ X` which is itself smooth over `k`.
Original citation: Milne, Lectures on Étale Cohomology, §16.
See more: Antieau and Elmanto, A primer for unstable motivic homotopy theory, arXiv:1605.00929,
Definition 7.1.
Catalogue: nt-def-smooth-pair. -/
structure Scheme.Hom.IsSmoothPair {Z : Scheme.{u}} (i : Z ⟶ X) (f : X ⟶ Spec (.of k)) :
    Prop where
  isVariety : IsVariety f
  smooth : Smooth f
  isClosedImmersion : IsClosedImmersion i
  smooth_comp : Smooth (i ≫ f)

/-- `(Z, X)` has codimension `c`: every connected component of `Z` has codimension `c` in the
component of `X` containing it, `dim C(i z) = dim C(z) + c`. Vacuous for `Z` empty.
Original citation: Milne, Lectures on Étale Cohomology, §16.
See more: Antieau and Elmanto, A primer for unstable motivic homotopy theory, arXiv:1605.00929,
Definition 7.1.
Catalogue: nt-def-smooth-pair. -/
def Scheme.Hom.HasCodimension {Z : Scheme.{u}} (i : Z ⟶ X) (c : ℕ) : Prop :=
  ∀ z : Z, topologicalKrullDim (connectedComponent (i z)) =
    topologicalKrullDim (connectedComponent z) + (c : WithBot ℕ∞)

/-- An intersection product on the Chow groups of a `k`-scheme `f : X ⟶ Spec k`. It is a graded
commutative ring structure on `r ↦ CH^r(X)` whose unit is the class of `[X]`. It computes the
proper intersection of smooth closed subvarieties `Z`, `W` of codimensions `r`, `s` as the cycle
`[Z ×_X W]` of the scheme-theoretic intersection. These conditions do not determine the product,
so `ChowRing`, `intersectionPairing` and `NumericalGroup` are relative to the chosen `P`.
Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Friedl, Algebraic topology I-VI; Edixhoven, van der Geer and
Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
structure IntersectionProduct (f : X ⟶ Spec (.of k)) [NoetherianSpace X] where
  /-- The graded product `CH^r(X) × CH^s(X) → CH^{r+s}(X)` with its ring laws. -/
  [gcommRing : DirectSum.GCommRing fun r : ℕ ↦ X.ChowGroup r]
  /-- The unit is the class of the fundamental cycle `[X]`. -/
  one_eq (h : Scheme.Hom.fundamentalCycle (𝟙 X) ∈ X.cycles 0) :
    GradedMonoid.GOne.one (A := fun n : ℕ ↦ X.ChowGroup n) = QuotientAddGroup.mk ⟨_, h⟩
  /-- Proper intersections of smooth closed subvarieties: `[Z] · [W] = [Z ×_X W]`. -/
  mul_fundamentalCycle {Z W : Scheme.{u}} (ιZ : Z ⟶ X) (ιW : W ⟶ X) [IsClosedImmersion ιZ]
    [IsClosedImmersion ιW] [NoetherianSpace Z] [NoetherianSpace W]
    [NoetherianSpace (pullback ιZ ιW : Scheme.{u})] [Smooth (ιZ ≫ f)] [Smooth (ιW ≫ f)]
    {r s : ℕ}
    (hZ : ιZ.fundamentalCycle ∈ X.cycles r) (hW : ιW.fundamentalCycle ∈ X.cycles s)
    (hZW : (pullback.fst ιZ ιW ≫ ιZ).fundamentalCycle ∈ X.cycles (r + s)) :
    GradedMonoid.GMul.mul (A := fun n : ℕ ↦ X.ChowGroup n)
      (QuotientAddGroup.mk ⟨_, hZ⟩ : X.ChowGroup r)
      (QuotientAddGroup.mk ⟨_, hW⟩ : X.ChowGroup s) =
      (QuotientAddGroup.mk ⟨_, hZW⟩ : X.ChowGroup (r + s))

namespace IntersectionProduct

variable {f : X ⟶ Spec (.of k)} [NoetherianSpace X] (P : IntersectionProduct f)

/-- The Chow ring `CH^•(X) = ⨁_r CH^r(X)` with the intersection product `P`.
Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Friedl, Algebraic topology I-VI; Edixhoven, van der Geer and
Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
@[nolint unusedArguments]
def ChowRing (_P : IntersectionProduct f) : Type u :=
  DirectSum ℕ fun r ↦ X.ChowGroup r

/-- The ring structure of the Chow ring.
Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Friedl, Algebraic topology I-VI; Edixhoven, van der Geer and
Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
instance : CommRing P.ChowRing :=
  letI := P.gcommRing
  DirectSum.commRing _

/-- The inclusion `CH^r(X) → CH^•(X)` of the classes of codimension `r`.
Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Friedl, Algebraic topology I-VI; Edixhoven, van der Geer and
Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
def of (r : ℕ) : X.ChowGroup r →+ P.ChowRing :=
  DirectSum.of (fun n ↦ X.ChowGroup n) r

/-- The intersection product `CH^r(X) × CH^s(X) → CH^{r+s}(X)` of `P`, biadditive.
Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0B0G; Friedl, Algebraic topology I-VI; Edixhoven, van der Geer and
Moonen, Abelian Varieties.
Catalogue: nt-def-chow-ring. -/
def mul {r s : ℕ} : X.ChowGroup r →+ X.ChowGroup s →+ X.ChowGroup (r + s) :=
  letI := P.gcommRing
  DirectSum.gMulHom fun n ↦ X.ChowGroup n

end IntersectionProduct

/-- The degree `deg (Σ n_x [x]) = Σ_{x closed} n_x [κ(x) : k]` of a cycle on a quasi-compact
`k`-scheme `f : X ⟶ Spec k`: the coefficient of the proper push-forward `f_*` to the point
`Spec k` (weights `Order.height`, which vanishes exactly at the closed points).
Original citation: Milne, Lectures on Étale Cohomology, p. 142.
See more: Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group; Poonen, Lectures on
rational points on curves.
Catalogue: nt-con-degree-map-and-intersection-pairing-on-the-chow-ring. -/
def Scheme.Hom.cycleDegree (f : X ⟶ Spec (.of k)) [CompactSpace X] :
    AlgebraicCycle X ℤ →+ ℤ :=
  AddMonoidHom.mk'
    (fun c ↦ ∑ᶠ x, c x * (AlgebraicCycle.mapCoeff f Order.height Order.height x : ℤ))
    fun c d ↦ by
      have hfin (e : AlgebraicCycle X ℤ) : (Function.support fun x ↦
          e x * (AlgebraicCycle.mapCoeff f Order.height Order.height x : ℤ)).Finite :=
        (e.locallyFiniteSupport.finite_inter_support_of_isCompact isCompact_univ).subset
          fun x hx ↦ ⟨trivial, left_ne_zero_of_mul hx⟩
      simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, add_mul]
      exact finsum_add_distrib (hfin c) (hfin d)

section Pairing

variable (f : X ⟶ Spec (.of k)) [CompactSpace X]
  (hdeg : ∀ n, (X.rationalEquivalence n).addSubgroupOf (X.cycles n) ≤
    (f.cycleDegree.comp (X.cycles n).subtype).ker)

/-- The degree `CH^n(X) → ℤ`, through which the degree of cycles factors (`hdeg`; a theorem for
`X` proper); for `n = dim X` the degree of zero-cycle classes.
Original citation: Milne, Lectures on Étale Cohomology, p. 142.
See more: Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group; Poonen, Lectures on
rational points on curves.
Catalogue: nt-con-degree-map-and-intersection-pairing-on-the-chow-ring. -/
def Scheme.Hom.chowDegree (n : ℕ) : X.ChowGroup n →+ ℤ :=
  QuotientAddGroup.lift _ (f.cycleDegree.comp (X.cycles n).subtype) (hdeg n)

variable {f} [NoetherianSpace X] (P : IntersectionProduct f)

/-- The intersection pairing `CH^r(X) × CH^s(X) → ℤ`, `(Z, Y) ↦ deg (Z · Y)`; the usual
pairing is the case `s = dim X - r`. It is relative to `P`, whose laws do not determine the
product: it is the usual pairing when `P` is the intersection product.
Original citation: Milne, Lectures on Étale Cohomology, p. 142.
See more: Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group; Poonen, Lectures on
rational points on curves.
Catalogue: nt-con-degree-map-and-intersection-pairing-on-the-chow-ring. -/
def IntersectionProduct.intersectionPairing (r s : ℕ) :
    X.ChowGroup r →+ X.ChowGroup s →+ ℤ :=
  P.mul.compr₂ (f.chowDegree hdeg (r + s))

/-- The classes `Z ∈ CH^r(X)` numerically equivalent to zero: `(Z · Y) = 0` for every cycle
class `Y` of every codimension. It is relative to `P` (through `intersectionPairing`), whose laws
do not determine the product: it is the usual notion when `P` is the intersection product.
Original citation: Milne, Lectures on Étale Cohomology, p. 142.
See more: Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group; Poonen, Lectures on
rational points on curves.
Catalogue: nt-def-numerical-equivalence-of-algebraic-cycles. -/
def IntersectionProduct.numericallyTrivial (r : ℕ) : AddSubgroup (X.ChowGroup r) :=
  ⨅ s : ℕ, (P.intersectionPairing hdeg r s).ker

/-- The group `N^r(X) = CH^r(X) / ≡_num` of codimension-`r` cycles modulo numerical equivalence.
Original citation: Milne, Lectures on Étale Cohomology, p. 142.
See more: Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group; Poonen, Lectures on
rational points on curves.
Catalogue: nt-def-numerical-equivalence-of-algebraic-cycles. -/
abbrev IntersectionProduct.NumericalGroup (r : ℕ) : Type u :=
  X.ChowGroup r ⧸ P.numericallyTrivial hdeg r

end Pairing

end AlgebraicGeometry
