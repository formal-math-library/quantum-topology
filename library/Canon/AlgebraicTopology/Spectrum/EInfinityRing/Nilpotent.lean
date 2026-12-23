import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Adic
import Canon.AlgebraicTopology.Chromatic.Ambidexterity
import Mathlib.CategoryTheory.ObjectProperty.Basic

universe u

open CategoryTheory Simplicial

namespace EInfinityRingSpace.RingSpaceHomotopyModule

variable {P : Operad.EInfinityPair.{u}} {A : EInfinityRingSpace P}

/-- An `A`-module `M` is *`I`-nilpotent*, `I ⊆ π₀A` an ideal, if `M[t⁻¹] = colim(M →ᵗ M →ᵗ ⋯)`
vanishes for every `t ∈ I`. For every representative `a ∈ A` of `t`, every level `i` and every
based sphere `γ : (Iᵏ, ∂Iᵏ) → (Mᵢ, ∗)`, some iterate `(a·)^m ∘ γ` is null as a map of the sphere
`Iᵏ/∂Iᵏ`. That is, it is homotopic to a constant map through maps constant on `∂Iᵏ`.
See more: Lurie, Elliptic Cohomology III, Definition 1.1.26.
Catalogue: ht-def-i-nilpotent-module. -/
def IsNilpotent (M : A.RingSpaceHomotopyModule) (R : A.Pi0Ring) (I : Ideal R.ring) : Prop :=
  ∀ x ∈ I, ∀ a : A.carrier, ZerothHomotopy.mk a = R.equiv x →
    ∀ (i k : ℕ) (γ : C(Fin k → unitInterval, M.seq.space i)),
      (∀ v ∈ Cube.boundary (Fin k), γ v = M.seq.base i) →
      ∃ (m : ℕ) (c : M.seq.space i),
        ((⟨(fun y => M.act i (a, y))^[m],
            ((M.act i).continuous.comp (continuous_const.prodMk continuous_id)).iterate m⟩ :
              C(M.seq.space i, M.seq.space i)).comp γ).HomotopicWith (ContinuousMap.const _ c)
          (fun h => ∀ v ∈ Cube.boundary (Fin k), ∀ w ∈ Cube.boundary (Fin k), h v = h w)

/-- An `A`-module `M` is *`p`-complete*, `p` a prime, if it is `(p)`-complete for the principal
ideal `(p) ⊆ π₀A`.
See more: Lurie, Elliptic Cohomology III, Warning 1.1.27.
Catalogue: ht-def-p-complete-module. -/
def IsPComplete (M : A.RingSpaceHomotopyModule) (R : A.Pi0Ring) (p : ℕ) [Fact p.Prime] :
    Prop :=
  M.IsComplete R (Ideal.span {(p : R.ring)})

variable (A) in
/-- The *`p`-nilpotent* `A`-modules: `M[1/p]` vanishes, i.e. `M` is `(p)`-nilpotent. The full
subcategory `Mod_A^{Nil(p)}` they span is `(nilP A R p).FullSubcategory`.
See more: Lurie, Elliptic Cohomology III, Corollary 5.5.3, unnumbered (prose).
Catalogue: ht-not-p-nilpotent-object-and-the-nil-p-full-subcategory. -/
def nilP (R : A.Pi0Ring) (p : ℕ) [Fact p.Prime] : ObjectProperty A.RingSpaceHomotopyModule :=
  fun M => M.IsNilpotent R (Ideal.span {(p : R.ring)})

end EInfinityRingSpace.RingSpaceHomotopyModule

namespace SSet

/-- `X` is an `S`-finite `(k - 2)`-type. At `k = 0`, `X` is contractible (`X ⟶ *` is a
trivial fibration). At `k + 1`, `X` is a Kan complex with finitely many components, every prime
dividing the number of components of a loop space `P_{x,x}` (the order of `π₁(X, x)`) lies in
`S`, and every path space `P_{x,y}` is an `S`-finite `(k - 3)`-type.
See more: Lurie, Elliptic Cohomology III, Definition 1.1.25.
Catalogue: ht-def-s-finite-space-for-s-a-set-of-primes. -/
def IsSFiniteTypeAux (S : Set ℕ) : ℕ → SSet.{u} → Prop
  | 0, X => trivialFibrations (CartesianMonoidalCategory.toUnit X)
  | k + 1, X => KanComplex X ∧ Finite (π₀ X) ∧
      (∀ x : X _⦋0⦌, ∀ q : ℕ, q.Prime → q ∣ Nat.card (π₀ (pathSpace X x x)) → q ∈ S) ∧
      ∀ x y : X _⦋0⦌, IsSFiniteTypeAux S k (pathSpace X x y)

/-- A Kan complex `X` is *`S`-finite*, for a set `S` of primes, if it is `π`-finite (finite `π₀`,
finite homotopy groups, truncated) and every prime dividing the order of a homotopy group
`π_n(X, x)`, `n > 0`, lies in `S`. It is stated by the recursion `IsSFiniteTypeAux` on path
spaces, `π_{n+1}(X, x) ≅ π_n(P_{x,x})`, as for `SSet.IsPFinite`.
See more: Lurie, Elliptic Cohomology III, Definition 1.1.25.
Catalogue: ht-def-s-finite-space-for-s-a-set-of-primes. -/
def IsSFinite (S : Set ℕ) (X : SSet.{u}) : Prop :=
  ∃ k : ℕ, IsSFiniteTypeAux S (k + 1) X

end SSet
