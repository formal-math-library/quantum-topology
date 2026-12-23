import Canon.Cluster.CoordinateSeed
import Canon.Cluster.GVector
import Canon.Cluster.LaurentClusterMonomial
import Canon.Cluster.LogCanonical
import Canon.Cluster.Scattering.ClusterChamber
import Canon.Cluster.Scattering.MiddleAlgebra
import Canon.Cluster.Scattering.MiddleProduct
import Canon.Cluster.Scattering.PrincipalCoefficients
import Canon.FurtherTheorems.ThetaBases.ClusterComplex
import Canon.FurtherTheorems.ThetaBases.MiddleAlgebra
import Mathlib.Algebra.CharZero.Defs
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# Theta bases of cluster algebras

The theorems of Gross, Hacking, Keel and Kontsevich on the theta functions of cluster scattering
diagrams: positivity, cluster monomials, the middle cluster algebra and its structure constants.

The coordinates are those of `Cluster.Wall`.  The lattice `M°` is `ℤ ^ ι` through
`Cluster.dualBasisPoint`, and `M̃° = M° ⊕ N` is `ℤ ^ (ι ⊕ ι)` through the same map for the
multipliers on two copies of `ι`.  Fixed data with a seed are a `Cluster.CoordinateSeed` with
positive integers as multipliers.
-/

open MvPolynomial Filter Topology
open FurtherTheorems.ThetaBases

namespace Cluster

/-- **Positivity of theta functions.** Let `ε` be an `n × n` integer matrix and `ex` the set of
the exchangeable indices, with `d i * ε i j = -d j * ε j i` whenever `i` and `j` are not both
frozen; the entries at two frozen indices are a choice of the map `p*`. Consider the cluster
scattering diagrams with principal coefficients, over `ℚ`; there is one, and any two are
equivalent. Every seed reached from the variables `x` with the exchange matrix `(εᵗ; 1)`, by
mutations at exchangeable indices, has g-vectors. They span `M°`, and the cluster chamber of the
seed is the cone on them; at frozen indices all real coefficients occur. For every exponent `m` in
`M°`:

* at every end point off the walls the coefficients of the theta function of `m` are
  non-negative integers, and its terms have non-negative exponents in the coefficients `t`;
* `Θ` consists of the `m` with finitely many broken lines at every general point of every
  cluster chamber; for these one rational function `f` is obtained, for every seed and every
  such point `Q`, from the theta function at `Q` by putting the cluster variables in place of
  the monomials of their g-vectors. So `f` is a Laurent polynomial with non-negative integer
  coefficients in every seed.

Catalogue: qt-thm-w-positivity-of-theta-functions-of-the-cluster-sca
Convention: in the second part `Q` is general, its coordinates linearly independent over `ℚ`, for at special points broken lines through joints are lost and the assertion is false; finitely many lines and finitely many non-zero terms are the same by positivity.
First proved or stated (we believe): Gross, Hacking, Keel, Kontsevich (2014), Canonical bases for cluster algebras. -/
theorem thetaFunction_positivity {n : ℕ} (ex : Finset (Fin n)) (d : Fin n → ℕ+)
    (ε : Matrix (Fin n) (Fin n) ℤ)
    (hε : ∀ i j, i ∈ ex ∨ j ∈ ex → ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i)) :
    let dd : Fin n ⊕ Fin n → ℕ+ := Sum.elim d d
    let B := principalCoefficientMatrix (Matrix.of fun i (j : ex) => dualBasisPoint d (ε j) i) d
    let B₀ : Matrix (Fin (n + n)) (ex.map (Fin.castAddEmb n) : Finset (Fin (n + n))) ℤ :=
      Matrix.of fun i j => Sum.elim (fun a => ε (Sum.elim id id (finSumFinEquiv.symm j.1)) a)
        (fun a => if a = Sum.elim id id (finSumFinEquiv.symm j.1) then 1 else 0)
        (finSumFinEquiv.symm i)
    let x₀ : Fin (n + n) → FractionRing (MvPolynomial (Fin n ⊕ Fin n) ℚ) := fun i =>
      algebraMap (MvPolynomial (Fin n ⊕ Fin n) ℚ) _ (X (finSumFinEquiv.symm i))
    let seed := fun ks : List ex => ks.foldl (fun S (k : ex) => SkewSymmetrizableSeed.mutationAt
      ⟨Fin.castAddEmb n k, Finset.mem_map_of_mem _ k.2⟩ S.1 S.2) (x₀, B₀)
    let chamber : List ex → Set (Fin n ⊕ Fin n → ℝ) := fun ks =>
      interior ((fun Q => Q ∘ Sum.inl) ⁻¹' fockGoncharovChamber ε ks)
    (∀ ks, ∃ g : Fin n → Fin n → ℤ, (∀ i, IsGVector ε ((seed ks).1 (Fin.castAdd n i)) (g i)) ∧
      Submodule.span ℤ (Set.range g) = ⊤ ∧
        fockGoncharovChamber ε ks = {x | ∃ c : Fin n → ℝ, (∀ i ∈ ex, 0 ≤ c i) ∧
          x = ∑ i, c i • fun a => (dualBasisPoint d (g i) a : ℝ)}) ∧
    (∃ 𝔇 : ScatteringDiagram B ℚ, 𝔇.IsClusterDiagram dd) ∧
    (∀ 𝔇 𝔇' : ScatteringDiagram B ℚ, 𝔇.IsClusterDiagram dd → 𝔇'.IsClusterDiagram dd →
      𝔇.IsEquivalent dd 𝔇') ∧
    ∀ (𝔇 : ScatteringDiagram B ℚ) (h𝔇 : 𝔇.IsClusterDiagram dd) (m : Fin n → ℤ),
      (∀ Q : Fin n ⊕ Fin n → ℝ, Q ∉ 𝔇.support → ∀ a : Fin n ⊕ Fin n → ℤ,
        (∃ c : ℕ, 𝔇.multiplierTheta dd Q (dualBasisPoint dd (Sum.elim m 0)) a = c) ∧
        (𝔇.multiplierTheta dd Q (dualBasisPoint dd (Sum.elim m 0)) a ≠ 0 →
          ∃ (b : Fin n → ℤ) (e : Fin n → ℕ),
            a = dualBasisPoint dd (Sum.elim b fun j => (e j : ℤ)))) ∧
      (dualBasisPoint dd (Sum.elim m 0) ∈ 𝔇.thetaIndexSet h𝔇 ↔
        ∀ ks, ∀ Q ∈ chamber ks, LinearIndependent ℚ Q →
          Finite (MultiplierBrokenLine 𝔇 dd (dualBasisPoint dd (Sum.elim m 0)) Q)) ∧
      (dualBasisPoint dd (Sum.elim m 0) ∈ 𝔇.thetaIndexSet h𝔇 →
        ∃ f : FractionRing (MvPolynomial (Fin n ⊕ Fin n) ℚ),
          ∀ ks (g : Fin n → Fin n → ℤ),
            (∀ i, IsGVector ε ((seed ks).1 (Fin.castAdd n i)) (g i)) →
            ∀ Q ∈ chamber ks, LinearIndependent ℚ Q →
              ∃ P : (Fin n → ℤ) × (Fin n → ℕ) →₀ ℕ,
                (∀ b e, (P (b, e) : ℚ) = 𝔇.multiplierTheta dd Q (dualBasisPoint dd (Sum.elim m 0))
                  (dualBasisPoint dd (Sum.elim (∑ i, b i • g i) fun j => (e j : ℤ)))) ∧
                f = P.sum fun y c => (c : FractionRing (MvPolynomial (Fin n ⊕ Fin n) ℚ)) *
                  (∏ i, (seed ks).1 (Fin.castAdd n i) ^ y.1 i) *
                  ∏ j, x₀ (Fin.natAdd n j) ^ y.2 j) := sorry

/-- **Cluster monomials are theta functions.** Let `B` be an integer matrix with rows labelled by
`1, …, m` and columns by a non-empty set `ex` of these labels, with injective action on `ℤ ^ ex`,
which is full rank, and let the positive integers `d j` satisfy `d i * B i j = -d j * B j i` on
`ex`. The multipliers `e` of the fixed data are `L / d j` at `j` in `ex`, with `L` the least common
multiple of the `d j`, and `1` elsewhere: then `B'` is the matrix of fixed data whose vectors
`v k = p*(e k)` are the columns of `B`, and the hyperplanes of its walls are those of
`∑ k, a k * d k * g k = 0`. Then there is a cluster scattering diagram and, for each of them and
each general point `Q` of the open positive chamber, every cluster monomial is a theta function
with finitely many non-zero terms.

Catalogue: qt-thm-w-cluster-monomials-are-theta-functions-grosshacki
Convention: a general point has coordinates linearly independent over `ℚ`; exponents are written in the basis of `M°` dual to that of `N°`.
First proved or stated (we believe): Gross, Hacking, Keel, Kontsevich (2014), Canonical bases for cluster algebras. -/
theorem clusterMonomial_eq_thetaFunction {m : ℕ} {ex : Finset (Fin m)} (hex : ex.Nonempty)
    (B : Matrix (Fin m) ex ℤ) (hrank : Function.Injective B.mulVec) (d : ex → ℕ+)
    (hB : ∀ i j : ex, ((d i : ℕ) : ℤ) * B i j = -(((d j : ℕ) : ℤ) * B j i)) :
    let e : Fin m → ℕ+ := fun i => if h : i ∈ ex then
      ((Finset.univ.lcm fun j => (d j : ℕ)) / d ⟨i, h⟩).toPNat' else 1
    let B' : Matrix (Fin m) ex ℤ := Matrix.of fun i j => dualBasisPoint e (fun a => B a j) i
    let x₀ : Fin m → FractionRing (MvPolynomial (Fin m) ℚ) := fun i =>
      algebraMap (MvPolynomial (Fin m) ℚ) _ (X i)
    (∃ 𝔇 : ScatteringDiagram B' ℚ, 𝔇.IsClusterDiagram e) ∧
    ∀ 𝔇 : ScatteringDiagram B' ℚ, 𝔇.IsClusterDiagram e →
      ∀ Q ∈ interior (positiveChamber ex), LinearIndependent ℚ Q →
        ∀ M ∈ SkewSymmetrizableSeed.laurentClusterMonomials (x₀, B), ∃ g : Fin m → ℤ,
          (Function.support (𝔇.multiplierTheta e Q (dualBasisPoint e g))).Finite ∧
          ∑ᶠ b : Fin m → ℤ,
            algebraMap ℚ (FractionRing (MvPolynomial (Fin m) ℚ))
                (𝔇.multiplierTheta e Q (dualBasisPoint e g) (dualBasisPoint e b)) *
              ∏ i, x₀ i ^ b i = M := sorry

/-- **The theta functions give a basis of the middle cluster algebra.** Let `s` be fixed data with
an initial seed, with the multipliers `d` and exchangeable indices `ex`, and `P` the matrix in the
bases `e` and `f` of a map `p* : N → M°` of these data: a free choice between two frozen indices,
and `ε j i` at `(i, j)` otherwise, as `p*(e j) = {e j, ·}` says there. There is a cluster
scattering diagram with principal coefficients over the field `k` of characteristic `0`. For each
of them a point `p` of `M° ⊕ N` is in the set `Θ` of `A_prin` if and only if finitely many broken
lines for `p` end at `Q`, whatever general point `Q` inside a chamber of the cluster complex is
taken. Each of the varieties `A_prin`, `A` and `X` has a middle cluster algebra, an associative and
commutative `k`-algebra with the basis `ϑ_p` for `p` in the set `Θ` of the variety, in which the
structure constants `α(p, q, r)` are the coefficients of `ϑ_p * ϑ_q`. Its unit is `ϑ_0`. For `p` and
`q` in `Θ` all the constants `α(p, q, r)` exist and are finite, all but finitely many of them are
`0`, and so are those with `r` outside `Θ`. The lattices are `M° ⊕ N` for `A_prin`, `M°` for `A` and
`N` for `X`.

Catalogue: qt-thm-w-theta-functions-give-a-basis-of-the-middle-clust
Convention: a general point has coordinates linearly independent over `ℚ`; broken lines and `Θ` for `A` and `X` are those of Construction 7.11 and Definitions 7.12 and 7.14 of the source, at general points of the space of `A_prin`.
First proved or stated (we believe): Gross, Hacking, Keel, Kontsevich (2014), Canonical bases for cluster algebras. -/
theorem thetaFunctions_basis_middleClusterAlgebra.{u, v} {k : Type u} [Field k] [CharZero k]
    {ι : Type v} [Fintype ι] [DecidableEq ι] (s : CoordinateSeed ι) (d : ι → ℕ+)
    (hd : ∀ i, s.d i = (d i : ℕ)) {ex : Finset ι} (hex : ∀ i, i ∈ ex ↔ i ∉ s.frozen)
    (P : Matrix ι ι ℤ) (hP : ∀ i j, i ∉ s.frozen ∨ j ∉ s.frozen → (P i j : ℚ) = s.ε j i) :
    let dd : ι ⊕ ι → ℕ+ := Sum.elim d d
    let B : Matrix ι ex ℤ := Matrix.of fun i j => dualBasisPoint d (fun a => P a j) i
    (∃ 𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k, 𝔇.IsClusterDiagram dd) ∧
    ∀ (𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k) (h : 𝔇.IsClusterDiagram dd),
      (∀ (ks : List ex) (Q : ι ⊕ ι → ℝ), LinearIndependent ℚ Q →
        Q ∘ Sum.inl ∈ interior (fockGoncharovChamber P.transpose ks) → ∀ p,
          dualBasisPoint dd p ∈ 𝔇.thetaIndexSet h ↔
            Finite (MultiplierBrokenLine 𝔇 dd (dualBasisPoint dd p) Q)) ∧
      (∃ (M : Type (max u v)) (_ : CommRing M) (_ : Algebra k M) (Θ : Set (ι ⊕ ι → ℤ))
        (ϑ : Module.Basis Θ k M) (h₀ : 0 ∈ Θ), IsMiddleAlgebraPrin 𝔇 h ϑ ∧ ϑ ⟨0, h₀⟩ = 1 ∧
        let α := fun (p q r : ι ⊕ ι → ℤ) (c : k) => 𝔇.HasStructureConstant dd
          (dualBasisPoint dd p) (dualBasisPoint dd q) (dualBasisPoint dd r) c
        ∀ p q : Θ, {r | ¬ α p q r 0}.Finite ∧ ∀ r, ∃ c, α p q r c ∧
          (∀ hr : r ∈ Θ, ϑ.repr (ϑ p * ϑ q) ⟨r, hr⟩ = c) ∧ (r ∉ Θ → c = 0)) ∧
      (∃ (M : Type (max u v)) (_ : CommRing M) (_ : Algebra k M) (Θ : Set (ι → ℤ))
        (ϑ : Module.Basis Θ k M) (h₀ : 0 ∈ Θ), IsMiddleAlgebraA 𝔇 h ϑ ∧ ϑ ⟨0, h₀⟩ = 1 ∧
        let α := fun (p q r : ι → ℤ) (c : k) => 𝔇.HasAStructureConstant h p q r c
        ∀ p q : Θ, {r | ¬ α p q r 0}.Finite ∧ ∀ r, ∃ c, α p q r c ∧
          (∀ hr : r ∈ Θ, ϑ.repr (ϑ p * ϑ q) ⟨r, hr⟩ = c) ∧ (r ∉ Θ → c = 0)) ∧
      ∃ (M : Type (max u v)) (_ : CommRing M) (_ : Algebra k M) (Θ : Set (ι → ℤ))
        (ϑ : Module.Basis Θ k M) (h₀ : 0 ∈ Θ),
        IsMiddleAlgebraX s hd hex P hP 𝔇 h ϑ ∧ ϑ ⟨0, h₀⟩ = 1 ∧
        let α := fun (p q r : ι → ℤ) (c : k) => 𝔇.HasStructureConstant dd
          (xTropicalPoint s d hd P hP p) (xTropicalPoint s d hd P hP q)
          (xTropicalPoint s d hd P hP r) c
        ∀ p q : Θ, {r | ¬ α p q r 0}.Finite ∧ ∀ r, ∃ c, α p q r c ∧
          (∀ hr : r ∈ Θ, ϑ.repr (ϑ p * ϑ q) ⟨r, hr⟩ = c) ∧ (r ∉ Θ → c = 0) := sorry

/-- **The structure constants of the theta basis are non-negative integers.** Let `s` be fixed data
with an initial seed, with the multipliers `d` and exchangeable indices `ex`, and let `E` hold the
integers `ε j i` for exchangeable `j`. There is a cluster scattering diagram with principal
coefficients over the field `k` of characteristic `0`. For each of them let `Θ` be the set of the
`q` in `M°` whose lift `(q, 0)` is in the set `Θ` of `A_prin`: it has finitely many broken lines
to general points of the open positive chamber. Then `mid(A)` has its product on the vector space
with the basis `Θ`: for `p`, `q`, `r` in `Θ` the pairs of broken lines that give `α(p, q, r)`,
over all translations `n` in `N`, are finitely many and their sum, the coefficient of `ϑ_r` in
`ϑ_p * ϑ_q`, is a non-negative integer, and the product is associative and commutative with unit
`ϑ_0`.

Catalogue: qt-thm-w-theta-basis-of-the-middle-cluster-algebra-has-no
Convention: a general point has coordinates linearly independent over `ℚ`; the form between two frozen indices does not enter; a theta function is a finite sum when it has finitely many broken lines.
First proved or stated (we believe): Gross, Hacking, Keel, Kontsevich (2014), Canonical bases for cluster algebras. -/
theorem thetaBasis_structureConstants_nonneg {k : Type*} [Field k] [CharZero k]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (s : CoordinateSeed ι) (d : ι → ℕ+)
    (hd : ∀ i, s.d i = (d i : ℕ)) {ex : Finset ι} (hex : ∀ i, i ∈ ex ↔ i ∉ s.frozen)
    (E : Matrix ι ex ℤ) (hE : ∀ i, ∀ j : ex, (E i j : ℚ) = s.ε j i) :
    let dd : ι ⊕ ι → ℕ+ := Sum.elim d d
    let B : Matrix ι ex ℤ := Matrix.of fun i j => dualBasisPoint d (fun a => E a j) i
    (∃ 𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k, 𝔇.IsClusterDiagram dd) ∧
    ∀ (𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k) (h : 𝔇.IsClusterDiagram dd)
      (Θ : Set (ι → ℤ)), Θ = {q | dualBasisPoint dd (Sum.elim q 0) ∈ 𝔇.thetaIndexSet h} →
      ∃ (h₀ : 0 ∈ Θ) (mul : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)),
        𝔇.IsMiddleProductA h mul ∧
        (∀ p q r : Θ, ∃ α : ℕ, mul (Finsupp.single p 1) (Finsupp.single q 1) r = α ∧
          𝔇.HasAStructureConstant h p.1 q.1 r.1 α) ∧
        (∀ u v w, mul (mul u v) w = mul u (mul v w)) ∧ (∀ u v, mul u v = mul v u) ∧
        ∀ u, mul (Finsupp.single ⟨0, h₀⟩ 1) u = u := sorry

end Cluster
