import Canon.RingTheory.HopfAlgebra.Points
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Split reductive groups and pinnings

An affine group scheme `G` over a commutative ring `k` is given by its Hopf algebra of functions
`H`; its points with values in a `k`-algebra `R` form the group `HopfAlgebra.Points k H R`.

* `HopfAlgebra.SplitReductiveGroup` equips `G` with a closed split torus `T = Spec k[X]` and a
  root datum for which the root subgroups give a big cell `U⁻ × T × U⁺` in `G`.
* `HopfAlgebra.SplitReductiveGroup.Pinning` adds a Borel subgroup containing `T`, given by a base
  of the roots, with a coordinate on each simple root subgroup.
* `HopfAlgebra.ChevalleyGroupScheme` is a split reductive group over `ℤ` with given root datum.
-/

noncomputable section

open scoped TensorProduct

universe u

namespace HopfAlgebra
variable {k : Type*} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type*} [AddCommGroup X]

/-- The point of `G` with values in `R` that a homomorphism `t : X → R` defines through the
torus `Spec k[X] → G`. -/
def torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) {R : Type*} [CommRing R] [Algebra k R]
    (t : Multiplicative X →* R) : Points k H R :=
  Points.ofAlgHom k H ((AddMonoidAlgebra.lift k R X t).comp torus)

/-- The value `u(x)` at `x ∈ R` of a map `u : 𝔾_a → G`. -/
def rootPoint (u : H →ₐ[k] Polynomial k) {R : Type*} [CommRing R] [Algebra k R] (x : R) :
    Points k H R :=
  Points.ofAlgHom k H ((Polynomial.aeval x).comp u)

/-- The value at a unit `x` of the cocharacter `c`, as a point of the torus. -/
def cocharacterPoint (c : X →ₗ[ℤ] ℤ) {R : Type*} [CommRing R] (x : Rˣ) : Multiplicative X →* R :=
  (Units.coeHom R).comp ((zpowersHom Rˣ x).comp (AddMonoidHom.toMultiplicative c.toAddMonoidHom))

/-- The tautological point of the torus `Spec k[X]`, over `k[X][z]`. -/
def universalTorusPoint (k X : Type*) [CommRing k] [AddCommGroup X] :
    Multiplicative X →* Polynomial (AddMonoidAlgebra k X) :=
  (Polynomial.C : AddMonoidAlgebra k X →+* _).toMonoidHom.comp (AddMonoidAlgebra.of k X)

/-- The unit `z` of the Laurent polynomials `k[z, z⁻¹]`. -/
def universalUnit (k : Type*) [CommRing k] : (LaurentPolynomial k)ˣ :=
  (LaurentPolynomial.isUnit_T 1).unit

/-- `u : 𝔾_a → G` is a root homomorphism for `α`: a closed immersion and homomorphism with
`t u(z) t⁻¹ = u(α(t) z)` for all points `t` of the torus. -/
def IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k X) (α : X) (u : H →ₐ[k] Polynomial k) : Prop :=
  Function.Surjective u ∧
  rootPoint u (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) k) =
    rootPoint u (MvPolynomial.X 0) * rootPoint u (MvPolynomial.X 1) ∧
  torusPoint torus (universalTorusPoint k X) * rootPoint u Polynomial.X *
      (torusPoint torus (universalTorusPoint k X))⁻¹ =
    rootPoint u (universalTorusPoint k X (Multiplicative.ofAdd α) * Polynomial.X)

/-- The multiplication `U⁻ × T × U⁺ → G` on functions, for the given orders of the negative and of
the positive roots. -/
def bigCellMap {ι : Type*} (torus : H →ₐ[k] AddMonoidAlgebra k X)
    (u : ι → (H →ₐ[k] Polynomial k)) (lneg lpos : List ι) :
    H →ₐ[k] MvPolynomial ι (AddMonoidAlgebra k X) :=
  WithConv.ofConv ((lneg.map fun i => rootPoint (u i) (MvPolynomial.X i)).prod *
    torusPoint torus ((MvPolynomial.C : AddMonoidAlgebra k X →+* _).toMonoidHom.comp
      (AddMonoidAlgebra.of k X)) *
    (lpos.map fun i => rootPoint (u i) (MvPolynomial.X i)).prod).val

/-- `Spec A → Spec H` is an open immersion onto a scheme-theoretically dense principal open. -/
def IsDenseBasicOpenImmersion {A : Type*} [CommRing A] [Algebra k A] (m : H →ₐ[k] A) : Prop :=
  Function.Injective m ∧ ∃ f : H, IsUnit (m f) ∧ ∀ a : A, ∃ (h : H) (n : ℕ), a * m f ^ n = m h

/-- A split reductive group over `k`, that is, a connected reductive group `G = Spec H` together
with a splitting (déploiement): a split torus
`T = Spec k[X]`, closed in `G`, and a root datum `(X, Φ, Y, Φ^∨)` such that each root `α` has a root
subgroup `u_α : 𝔾_a → G`, those of `α` and `-α` giving the coroot `α^∨` as in `SL₂`, and such
that the big cell `U⁻ × T × U⁺ → G` is an open immersion onto a dense principal open.
Convention: reductive is stated by the big-cell criterion of SGA 3 over any commutative ring `k`; connectedness of `G` over a field and maximality of the torus follow from it and are no fields; the splitting is kept as data, and `G` is split when one exists, that is, when this is inhabited for some root datum.
See more: standard; Demazure–Grothendieck, SGA 3, Exposé XXII, Définition 1.13 -/
structure SplitReductiveGroup (k : Type*) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]
    (ι X Y : Type*) [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
    [Module.Finite ℤ Y] where
  rootDatum : RootDatum ι X Y
  torus : H →ₐc[k] AddMonoidAlgebra k X
  torus_surjective : Function.Surjective torus
  exists_rootHom : ∃ u : ι → (H →ₐ[k] Polynomial k),
    (∀ i, IsRootHom (torus : H →ₐ[k] _) (rootDatum.root i) (u i)) ∧
    (∀ i, (rootPoint (u i) (universalUnit k : LaurentPolynomial k) *
        rootPoint (u (rootDatum.reflectionPerm i i))
          (-(↑(universalUnit k)⁻¹ : LaurentPolynomial k)) *
        rootPoint (u i) (universalUnit k : LaurentPolynomial k)) *
      (rootPoint (u i) (1 : LaurentPolynomial k) *
        rootPoint (u (rootDatum.reflectionPerm i i)) (-1 : LaurentPolynomial k) *
        rootPoint (u i) (1 : LaurentPolynomial k))⁻¹ =
      torusPoint (torus : H →ₐ[k] _)
        (cocharacterPoint (rootDatum.coroot' i) (universalUnit k))) ∧
    ∃ (b : rootDatum.Base) (lneg lpos : List ι), lneg.Nodup ∧ lpos.Nodup ∧
      (∀ i, i ∈ lneg ↔ ¬ b.IsPos i) ∧ (∀ i, i ∈ lpos ↔ b.IsPos i) ∧
      IsDenseBasicOpenImmersion (bigCellMap (torus : H →ₐ[k] AddMonoidAlgebra k X) u lneg lpos)

namespace SplitReductiveGroup
variable {ι Y : Type*} [Finite ι] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  (G : SplitReductiveGroup k H ι X Y)

/-- The roots of `(G, T)`. -/
def roots : Set X := Set.range G.rootDatum.root

/-- The coroots of `(G, T)`. -/
def coroots : Set Y := Set.range G.rootDatum.coroot

/-- The positive roots for a base. -/
def positiveRoots (b : G.rootDatum.Base) : Set X := G.rootDatum.root '' {i | b.IsPos i}

/-- The positive coroots for a base. -/
def positiveCoroots (b : G.rootDatum.Base) : Set Y := G.rootDatum.coroot '' {i | b.IsPos i}

/-- The cocharacter `y ∈ Y` of the torus, on functions. -/
def cocharacter (y : Y) : AddMonoidAlgebra k X →ₐc[k] AddMonoidAlgebra k ℤ :=
  AddMonoidAlgebra.mapDomainBialgHom k (G.rootDatum.toLinearMap.flip y).toAddMonoidHom

/-- A pinning of `(G, T)`: a Borel subgroup containing `T`, given by a base of the roots, and for
each simple root `α` an isomorphism `x_α : 𝔾_a → U_α` onto its root subgroup.
See more: standard textbooks -/
structure Pinning where
  base : G.rootDatum.Base
  rootHom : base.support → (H →ₐ[k] Polynomial k)
  isRootHom : ∀ i : base.support,
    IsRootHom (G.torus : H →ₐ[k] _) (G.rootDatum.root i) (rootHom i)

end SplitReductiveGroup

/-- A Chevalley group scheme with root datum `P`: a split reductive group over `ℤ` with that root
datum. -/
structure ChevalleyGroupScheme {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y] (P : RootDatum ι X Y) where
  H : Type u
  [commRing : CommRing H]
  [hopfAlgebra : HopfAlgebra ℤ H]
  split : SplitReductiveGroup ℤ H ι X Y
  rootDatum_eq : split.rootDatum = P

attribute [instance] ChevalleyGroupScheme.commRing ChevalleyGroupScheme.hopfAlgebra

/-- The functions `k ⊗ ℤ[G]` of the base change of a Chevalley group scheme to `k`. -/
abbrev ChevalleyGroupScheme.BaseChange {ι X Y : Type*} [Finite ι] [AddCommGroup X]
    [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y] {P : RootDatum ι X Y}
    (G : ChevalleyGroupScheme.{u} P) (k : Type*) [CommRing k] : Type _ :=
  @TensorProduct ℤ _ k G.H _ _ Algebra.toModule Algebra.toModule

end HopfAlgebra
