import Canon.AlgebraicGeometry.AbelianVariety.TateModule
import Canon.NumberTheory.GaloisRepresentation.Basic
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Topology.KrullDimension

open CategoryTheory MonObj

noncomputable section

universe u v

namespace LAdicRep

variable {ℓ : ℕ} [Fact ℓ.Prime] {K Ks : Type*} [Field K] [Field Ks] [Algebra K Ks]
  [IsSepClosure K Ks]

/-- The field `L = (K^s)^{Ker ρ}` cut out by an `ℓ`-adic representation `ρ` of
`Γ = Gal(K^s/K)`: the fixed field of the kernel of `ρ : Γ → GL(V)`. By the infinite Galois
correspondence it is the (possibly infinite) Galois extension of `K` with `Gal(K^s/L) = Ker ρ`
(`Ker ρ` being closed); for the trivial representation it is `K`.
Original citation: Milne (2008), Abelian Varieties, §3.
See more: Arias-de-Reyna, Gajda, Petersen, Big monodromy theorem for abelian varieties over finitely
generated fields, arXiv:1201.2335, §1.
Catalogue: nt-def-adic-galois-representation-4. -/
def kernelField (V : LAdicRep ℓ (Field.absoluteGaloisGroupOf K Ks)) : IntermediateField K Ks :=
  IntermediateField.fixedField (MonoidHom.ker V.obj.ρ)

end LAdicRep

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A] [IsCommMonObj A]

/-- The `p`-rank of a commutative group scheme `A` (the source: an `n`-dimensional abelian
variety) over a field `k` of characteristic `p`: the integer `j` with `#A_p(k̄) = p^j`, where
`A_p(k̄)` is the group of `p`-torsion points of `A` with values in `k̄` (for an abelian variety,
`0 ≤ j ≤ n`).
See more: clay-harmonic-analysis-trace-formula, §8.3, unnumbered (p. 612, prose).
Catalogue: nt-def-p-rank-of-an-abelian-variety. -/
def pRank (p : ℕ) [Fact p.Prime] [CharP k p] : ℕ :=
  Nat.log p (Nat.card (torsionPoints A p (AlgebraicClosure k)))

/-- A commutative group scheme `A` (the source: an `n`-dimensional abelian variety) over a field
`k` of characteristic `p` is ordinary when its `p`-rank equals `n = dim A`, the largest possible
value for an abelian variety.
See more: clay-harmonic-analysis-trace-formula, §8.3, unnumbered (p. 612, prose).
Catalogue: nt-def-ordinary-abelian-variety. -/
def IsOrdinary (p : ℕ) [Fact p.Prime] [CharP k p] : Prop :=
  (pRank A p : WithBot ℕ∞) = topologicalKrullDim A.left

variable {S : Scheme.{u}} (B : Over S) [GrpObj B] [IsCommMonObj B]

/-- The `p`-rank of a commutative group scheme `B` over a scheme `S` at a point `x ∈ S`: the
`p`-rank of its fibre at the geometric point `x̄ : Spec κ(x)‾ → Spec κ(x) → S`, i.e. `log_p` of
the number of `p`-torsion points of `B(x̄)`, the `S`-morphisms `Spec κ(x)‾ → B` with the group
law of `B`. For the universal abelian scheme over the special fibre of a Shimura variety, it is
the `p`-rank of the abelian variety parametrised by `x̄`.
See more: clay-harmonic-analysis-trace-formula, §8.3, unnumbered (p. 612, prose).
Catalogue: nt-def-p-rank-stratification. -/
def pRankAt (p : ℕ) [Fact p.Prime] (x : S) : ℕ :=
  Nat.log p (Nat.card (AddSubgroup.torsionBy
    (Additive (Over.mk (Spec.map (CommRingCat.ofHom
      (algebraMap (S.residueField x) (AlgebraicClosure (S.residueField x))))
        ≫ S.fromSpecResidueField x) ⟶ B)) p))

/-- The stratum of `p`-rank `j` of a commutative group scheme `B` over `S` (the source: the
universal abelian scheme over the special fibre `Sh_{𝔽̄_p}` of the Siegel modular variety with
Iwahori level at `p`): the level set `{x ∈ S | p-rank of B at x̄ = j}`. The strata, for
`j = 0, 1, …`, form the `p`-rank stratification of `S`.
See more: clay-harmonic-analysis-trace-formula, §8.3, unnumbered (p. 612, prose).
Catalogue: nt-def-p-rank-stratification. -/
def pRankStratum (p : ℕ) [Fact p.Prime] (j : ℕ) : Set S :=
  {x | pRankAt B p x = j}

end AlgebraicGeometry.GroupScheme
