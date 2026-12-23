/-
The varieties of Cautis and Kamnitzer for sl(2), through their functors of points.
-/
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# The varieties `Y_n` of Cautis and Kamnitzer

Let `z` be the nilpotent endomorphism of `V = ℂ^{2N}` with two Jordan blocks of size `N`.  The
variety `Y_n` parametrises the chains `0 = L₀ ⊆ L₁ ⊆ ⋯ ⊆ L_n ⊆ V` of subspaces with `dim L i = i`
and `z L (i+1) ⊆ L i`.  It is given here by its points in every commutative algebra `A` over `ℂ`:
chains of direct summands of `A^{2N}`.  For `N = m` and `n = 2m` these are the complete flags of
the `(m, m)` Springer fibre.

## Main definitions

* `CautisKamnitzer.shift A N`: the endomorphism `z` over `A`.
* `CautisKamnitzer.Chain A N n`: the chains over `A`.
* `CautisKamnitzer.IsBaseChange f L L'`: the chain `L'` is the image of `L` under `f`.
* `CautisKamnitzer.PointsModel N n p`: the scheme over `ℂ` has these chains as points.
* `AlgebraicGeometry.complexProjectiveSpace m`: the projective space `ℙ^m` over `ℂ`.
* `AlgebraicGeometry.IsProjectiveOverComplex p`: a scheme over `ℂ` embeds in some `ℙ^m`.
-/

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry

/-- The **points** with values in the `ℂ`-algebra `A` of the scheme `p : Y → Spec ℂ`: the
morphisms `Spec A → Y` over `ℂ`.

See more: standard textbooks -/
abbrev complexAlgebraPoints {Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ)) (A : Type) [CommRing A]
    [Algebra ℂ A] : Type :=
  {g : Spec (.of A) ⟶ Y // g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap ℂ A))}

end AlgebraicGeometry

namespace CautisKamnitzer

/-- The nilpotent endomorphism `z` of `A^{2N}` with two Jordan blocks of size `N`.  The basis
vector with index `(0, j)` is `e_{j+1}`, that with index `(1, j)` is `f_{j+1}`; `z` sends
`e_{j+1}` to `e_j` and `e_1` to `0`, and likewise for the `f`.

See more: cautis-kamnitzer-knot-homology-derived p.4
Convention: vectors are functions on `Fin 2 × Fin N`, the indices counted from zero. -/
def shift (A : Type) [CommRing A] (N : ℕ) : (Fin 2 × Fin N → A) →ₗ[A] (Fin 2 × Fin N → A) where
  toFun v p := if h : (p.2 : ℕ) + 1 < N then v (p.1, ⟨(p.2 : ℕ) + 1, h⟩) else 0
  map_add' v w := by
    funext p
    by_cases h : (p.2 : ℕ) + 1 < N <;> simp [h]
  map_smul' c v := by
    funext p
    by_cases h : (p.2 : ℕ) + 1 < N <;> simp [h]

/-- A point of `Y_n` with values in the `ℂ`-algebra `A`: submodules `0 = L 0 ⊆ L 1 ⊆ ⋯ ⊆ L n` of
`A^{2N}` such that `z` maps `L (i+1)` into `L i` and the quotient by `L i` is finitely generated
projective of rank `2N - i` everywhere, so that `L i` is a direct summand of rank `i`.  For `A = ℂ`
these are the chains of subspaces with `dim L i = i` and `z L (i+1) ⊆ L i`.

See more: cautis-kamnitzer-knot-homology-derived p.4
Convention: the chain is recorded with `L 0 = 0`; families of subspaces over a base are direct summands; any `N` is allowed, the source asking `N` large. -/
@[ext]
structure Chain (A : Type) [CommRing A] (N n : ℕ) where
  /-- The member `L i` of the chain. -/
  space : Fin (n + 1) → Submodule A (Fin 2 × Fin N → A)
  space_zero : space 0 = ⊥
  le_succ : ∀ i : Fin n, space i.castSucc ≤ space i.succ
  map_shift_le : ∀ i : Fin n, (space i.succ).map (shift A N) ≤ space i.castSucc
  finite_quotient : ∀ i, Module.Finite A ((Fin 2 × Fin N → A) ⧸ space i)
  projective_quotient : ∀ i, Module.Projective A ((Fin 2 × Fin N → A) ⧸ space i)
  rankAtStalk_quotient : ∀ (i : Fin (n + 1)) (q : PrimeSpectrum A),
    Module.rankAtStalk ((Fin 2 × Fin N → A) ⧸ space i) q + (i : ℕ) = 2 * N

/-- The chain `L'` over `B` is the **base change** of the chain `L` over `A` along `f : A → B`:
each of its members is spanned by the images of the vectors of the member of `L`.

See more: cautis-kamnitzer-knot-homology-derived p.4
Convention: pull-back of a family of subspaces; for direct summands the span of the images is the tensor product. -/
def IsBaseChange {A B : Type} [CommRing A] [CommRing B] {N n : ℕ} (f : A →+* B)
    (L : Chain A N n) (L' : Chain B N n) : Prop :=
  ∀ i, L'.space i = Submodule.span B ((fun v => f ∘ v) '' (L.space i : Set (Fin 2 × Fin N → A)))

/-- The scheme `p : Y → Spec ℂ` has the chains as its points: for every commutative `ℂ`-algebra
`A` the morphisms `Spec A → Y` over `ℂ` correspond bijectively to the chains over `A`, compatibly
with the maps of algebras.  By the Yoneda lemma this determines the scheme over `ℂ`, and it is
the variety `Y_n`; for `N = m`, `n = 2m` it is the `(m, m)` Springer fibre of complete flags.

See more: cautis-kamnitzer-knot-homology-derived p.4
Convention: the variety is given by its functor of points rather than as a subvariety of a product of Grassmannians, which it is. -/
structure PointsModel (N n : ℕ) {Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ)) where
  /-- The chain of a point. -/
  pointsEquiv : ∀ (A : Type) [CommRing A] [Algebra ℂ A], complexAlgebraPoints p A ≃ Chain A N n
  natural : ∀ (A B : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B)
    (g : complexAlgebraPoints p A) (g' : complexAlgebraPoints p B),
    g'.1 = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ g.1 →
      IsBaseChange f.toRingHom (pointsEquiv A g) (pointsEquiv B g')

variable {A : Type} [CommRing A] {N n : ℕ}

/-- The chain of length `n` obtained from one of length `n + 1` by forgetting its last member; on
points this is the projection `Y_{n+1} → Y_n`.

See more: cautis-kamnitzer-knot-homology-derived p.4 -/
def Chain.truncate (L : Chain A N (n + 1)) : Chain A N n where
  space i := L.space i.castSucc
  space_zero := L.space_zero
  le_succ i := L.le_succ i.castSucc
  map_shift_le i := L.map_shift_le i.castSucc
  finite_quotient i := L.finite_quotient i.castSucc
  projective_quotient i := L.projective_quotient i.castSucc
  rankAtStalk_quotient i q := L.rankAtStalk_quotient i.castSucc q

/-- The subspace `z⁻¹(L n)` in which the next member of a chain has to lie.

See more: cautis-kamnitzer-knot-homology-derived p.4 -/
def Chain.preimageLast (L : Chain A N n) : Submodule A (Fin 2 × Fin N → A) :=
  (L.space (Fin.last n)).comap (shift A N)

/-- The fibre `E_n = z⁻¹(L n) / L n` at a chain, whose lines are the possible next members of the
chain.

See more: cautis-kamnitzer-knot-homology-derived p.4
Convention: over an algebra it is the module of sections; for `n < N` it is projective of rank two. -/
abbrev Chain.lastQuotient (L : Chain A N n) : Type :=
  L.preimageLast ⧸ (L.space (Fin.last n)).comap L.preimageLast.subtype

/-- The submodule `P` gives a **line subbundle** of `z⁻¹(L n) / L n`: it lies between `L n` and
`z⁻¹(L n)`, and `z⁻¹(L n) / P` is finitely generated projective of rank one everywhere.

See more: cautis-kamnitzer-knot-homology-derived p.4
Convention: a line subbundle of a bundle of rank two is given by its invertible quotient. -/
def Chain.IsLineSubbundle (L : Chain A N n) (P : Submodule A (Fin 2 × Fin N → A)) : Prop :=
  L.space (Fin.last n) ≤ P ∧ P ≤ L.preimageLast ∧
    Module.Finite A (L.preimageLast ⧸ P.comap L.preimageLast.subtype) ∧
    Module.Projective A (L.preimageLast ⧸ P.comap L.preimageLast.subtype) ∧
    ∀ q : PrimeSpectrum A,
      Module.rankAtStalk (L.preimageLast ⧸ P.comap L.preimageLast.subtype) q = 1

/-- Chains in `A^{2N}` and in `A^{2N'}` **agree below `k`**: two vectors with the same first `k`
coordinates in each block and all the others zero lie in corresponding members together.

See more: cautis-kamnitzer-knot-homology-derived p.4
Convention: the identification of the chains inside `ker z^k` for different `N`, meant for `k ≤ N` and `k ≤ N'`; by default it is false when `N ≠ N'` and `k` exceeds the smaller of them, as a coordinate then has no partner. -/
def Chain.AgreeBelow {N' : ℕ} (k : ℕ) (L : Chain A N n) (L' : Chain A N' n) : Prop :=
  ∀ (i : Fin (n + 1)) (v : Fin 2 × Fin N → A) (v' : Fin 2 × Fin N' → A),
    (∀ (b : Fin 2) (j : Fin N), k ≤ (j : ℕ) → v (b, j) = 0) →
    (∀ (b : Fin 2) (j : Fin N'), k ≤ (j : ℕ) → v' (b, j) = 0) →
    (∀ (b : Fin 2) (j : Fin N) (j' : Fin N'), (j : ℕ) = (j' : ℕ) → v (b, j) = v' (b, j')) →
    (v ∈ L.space i ↔ v' ∈ L'.space i)

end CautisKamnitzer

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The **projective space** `ℙ^m` over `ℂ`: the homogeneous spectrum of `ℂ[X₀, …, X_m]` with its
structure morphism to `Spec ℂ`.

See more: standard textbooks -/
def complexProjectiveSpace (m : ℕ) : Over (Spec (.of ℂ)) :=
  Over.mk (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℂ) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℂ 0))))

/-- A scheme over `ℂ` is **projective** if it has a closed immersion over `ℂ` into some projective
space `ℙ^m`.

See more: standard textbooks -/
def IsProjectiveOverComplex {Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ)) : Prop :=
  ∃ (m : ℕ) (i : Y ⟶ (complexProjectiveSpace m).left),
    IsClosedImmersion i ∧ i ≫ (complexProjectiveSpace m).hom = p

end AlgebraicGeometry
