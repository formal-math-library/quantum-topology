import Canon.AlgebraicTopology.Localization.Space
import Canon.Topology.CWComplex.Classical.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Square
import Mathlib.RingTheory.Localization.Module

universe u

open CategoryTheory

namespace PointedTopCat

/-- `[K, X]_f`: for a based CW complex `K` of dimension `n` and a based map `f : K → X`, the set of
based homotopy classes `g ∈ [K, X]` whose restriction to the `(n-1)`-skeleton `K^(n-1)` equals
`f|K^(n-1)` in `[K^(n-1), X]`, i.e. some representative of `g` restricted to `K^(n-1)` is homotopic
to `f|K^(n-1)` relative to the basepoint. For `n = 0` the skeleton is empty and the set is all of
`[K, X]`. The same set is written `[K, X]_g` in the context of completions.
Original citation: May, Ponto, More Concise Algebraic Topology, Theorem 6.3.2.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Original citation: May, Ponto, More Concise Algebraic Topology, §11.3.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-k-x-f-homotopy-classes-agreeing-with-f-below-the-top-skeleto.
Catalogue: ht-def-homotopy-classes-of-maps-agreeing-with-g-on-the-top-skeleton. -/
def homotopyClassesAgreeingBelowTop (K X : PointedTopCat.{u}) [Topology.CWSpace K.right] (n : ℕ)
    (_hn : (∀ m, n < m → IsEmpty (Topology.RelCWComplex.cell (Set.univ : Set K.right) m)) ∧
      Nonempty (Topology.RelCWComplex.cell (Set.univ : Set K.right) n))
    (f : K ⟶ X) :
    Set ((Quotient.functor homotopic).obj K ⟶ (Quotient.functor homotopic).obj X) :=
  {c | ∃ g : K ⟶ X, (Quotient.functor homotopic).map g = c ∧
    (g.right.hom.restrict (Topology.CWComplex.skeletonLT (Set.univ : Set K.right) n)).HomotopicRel
      (f.right.hom.restrict (Topology.CWComplex.skeletonLT (Set.univ : Set K.right) n))
      {a | (a : K.right) = K.pt}}

/-- `Z = ∏_{p ∈ T} X_p`: the product of a family of based spaces indexed by the primes in `T`, with
the product topology, based at the family of basepoints. For `T = ∅` it is a point.
Original citation: May, Ponto, More Concise Algebraic Topology, §13.3.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-not-abbreviations-z-and-z0-for-the-product-of-completions-at-t-a. -/
def primeProduct (T : Set ℕ) (X : {p : ℕ // p.Prime ∧ p ∈ T} → PointedTopCat.{u}) :
    PointedTopCat.{u} :=
  of (∀ p, ((X p).right : Type u)) fun p => (X p).pt

/-- `Z₀ = (∏_{p ∈ T} X_p)₀`: a based space `Z₀` with a rationalization `φ₀ : Z → Z₀` of
`Z = ∏_{p ∈ T} X_p`, i.e. a localization at the empty set of primes (`Z₀` is rational and `φ₀` is
a rational homology isomorphism).
Original citation: May, Ponto, More Concise Algebraic Topology, §13.3.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-not-abbreviations-z-and-z0-for-the-product-of-completions-at-t-a. -/
structure ProductRationalization (T : Set ℕ) (X : {p : ℕ // p.Prime ∧ p ∈ T} → PointedTopCat.{u})
    where
  /-- The space `Z₀`. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  /-- The basepoint of `Z₀`. -/
  pt : carrier
  /-- The based map `φ₀ : Z → Z₀`. -/
  toFun : ContinuousMap.BasedMap (primeProduct T X).pt pt
  /-- `φ₀` is a localization at the empty set of primes. -/
  isRationalization : ContinuousMap.IsTLocalization ∅ toFun

attribute [instance] ProductRationalization.topologicalSpace

end PointedTopCat

namespace AddCommGroup

/-- The *arithmetic square* of an abelian group `A`: the commutative square of abelian groups
```
A ──(φ_p)──→ ∏_p A_(p)
│φ               │
↓                ↓
A₀ ──────→ (∏_p A_(p))₀
```
over all primes `p`, where `A_(p) = A ⊗ ℤ_(p)` and `A₀ = A ⊗ ℚ` are the localizations, the right
map is the rationalization of the product and the bottom map is the rationalization of `(φ_p)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §7.5.
See more: Ronan, A double coset formula for the genus of a nilpotent group, arXiv:2210.10497, §1.1,
reference diagram (T_i = {p_i}, S = ∅); Zhang, Analogs of Dirichlet L-functions in chromatic
homotopy theory, arXiv:1910.14582, Construction 3.2.7.
Catalogue: ht-con-arithmetic-square. -/
noncomputable def arithmeticSquare (A : Type u) [AddCommGroup A] : Square AddCommGrpCat.{u} :=
  letI : DistribMulAction ℤ (∀ p : Nat.Primes, LocalizationAt {(p : ℕ)} A) :=
    Module.toDistribMulAction
  { X₁ := .of A
    X₂ := .of (∀ p : Nat.Primes, LocalizationAt {(p : ℕ)} A)
    X₃ := .of (LocalizationAt ∅ A)
    X₄ := .of (LocalizationAt ∅ (∀ p : Nat.Primes, LocalizationAt {(p : ℕ)} A))
    f₁₂ := AddCommGrpCat.ofHom (AddMonoidHom.mk'
      (fun a (p : Nat.Primes) => toLocalizationAt {(p : ℕ)} A a)
      fun a b => funext fun p => map_add _ a b)
    f₁₃ := AddCommGrpCat.ofHom (toLocalizationAt ∅ A)
    f₂₄ := AddCommGrpCat.ofHom (toLocalizationAt ∅ _)
    f₃₄ := AddCommGrpCat.ofHom (LocalizedModule.map (Int.primeToSubmonoid ∅)
      (AddMonoidHom.mk' (fun a (p : Nat.Primes) => toLocalizationAt {(p : ℕ)} A a)
        fun a b => funext fun p => map_add _ a b).toIntLinearMap).toAddMonoidHom
    fac := by
      ext a
      simp [toLocalizationAt] }

end AddCommGroup
