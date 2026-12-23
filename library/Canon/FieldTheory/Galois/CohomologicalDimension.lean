import Canon.FieldTheory.Galois.Cohomology
import Canon.FieldTheory.Galois.EtaleAlgebra
import Mathlib.Data.ENat.Lattice
import Mathlib.GroupTheory.Torsion

open CategoryTheory

namespace Field

variable (k Ks : Type) [Field k] [Field Ks] [Algebra k Ks] [IsSepClosure k Ks]

/-- The *Galois cohomology group* `H^q(k, A) = H^q(G_k, A)` of a field `k`: the continuous
cohomology of the absolute Galois group `G_k = Gal(k_s/k)` (Krull topology) with coefficients in a
discrete `G_k`-module `A`. For a commutative group scheme `A` over `k` the usual coefficients
are the discrete module `A(k_s)`; the definition takes the module.

Original citation: Poonen, Rational Points on Varieties, Definition 1.3.14.
See more: Stacks Project, Tag 04JR; Sharifi, Group and Galois Cohomology, Definition 2.2.11.
See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered, p. 21.
Catalogue: nt-def-galois-cohomology. -/
noncomputable def galoisCohomology (A : DiscreteRep ℤ (absoluteGaloisGroupOf k Ks)) (q : ℕ) :
    ModuleCat ℤ :=
  A.cohomology q

end Field

namespace ContinuousCohomology

variable (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The *`p`-cohomological dimension* `cd_p(G) ∈ ℕ ∪ {∞}` of a topological (usually,
profinite) group `G`: the smallest `n` such that `H^q(G, A)[p^∞] = 0` for every torsion discrete
`G`-module `A` and every `q > n`, and `∞` if there is none.

Original citation: Poonen, Rational Points on Varieties, Definition 1.4.1(i)–(ii).
See more: Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group; Koya, An analogue of Brumer's
criterion for hypercohomology groups and class formations, §1, first paragraph.
Catalogue: nt-def-p-cohomological-dimension. -/
noncomputable def pCohomologicalDimension : ℕ∞ :=
  sInf {n : ℕ∞ | ∀ A : DiscreteRep ℤ G, IsAddTorsion A.obj → ∀ q : ℕ, n < q →
    AddCommGroup.primaryComponent (A.cohomology q) p = ⊥}

/-- The *strict `p`-cohomological dimension* `scd_p(G) ∈ ℕ ∪ {∞}`: as `cd_p(G)`, with `A` ranging
over all discrete `G`-modules, not only the torsion ones.

Original citation: Poonen, Rational Points on Varieties, Definition 1.4.1(i)–(ii).
See more: Koya, An analogue of Brumer's criterion for hypercohomology groups and class formations
(Pacific J. Math. 217), §1, first paragraph; Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck
group.
Catalogue: nt-def-p-cohomological-dimension. -/
noncomputable def strictPCohomologicalDimension : ℕ∞ :=
  sInf {n : ℕ∞ | ∀ A : DiscreteRep ℤ G, ∀ q : ℕ, n < q →
    AddCommGroup.primaryComponent (A.cohomology q) p = ⊥}

/-- The *cohomological dimension* `cd(G) = sup_p cd_p(G)`, the supremum over all primes `p`.

Original citation: Poonen, Rational Points on Varieties, Definition 1.4.1(iii)–(iv).
See more: Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group (2019 draft).
Original citation: Milne, Lectures on Étale Cohomology, §15.
See more: Wilkes, Profinite rigidity for Seifert fibre spaces, arXiv:1512.05587, Definition 3.4.
Catalogue: nt-def-cohomological-dimension. -/
noncomputable def cohomologicalDimension : ℕ∞ :=
  ⨆ (p : ℕ) (_ : p.Prime), pCohomologicalDimension p G

/-- The *strict cohomological dimension* `scd(G) = sup_p scd_p(G)`, over all primes `p`.

Original citation: Poonen, Rational Points on Varieties, Definition 1.4.1(iii)–(iv).
See more: Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group (2019 draft).
Original citation: Milne, Lectures on Étale Cohomology, §15.
See more: Wilkes, Profinite rigidity for Seifert fibre spaces, arXiv:1512.05587, Definition 3.4.
Catalogue: nt-def-cohomological-dimension. -/
noncomputable def strictCohomologicalDimension : ℕ∞ :=
  ⨆ (p : ℕ) (_ : p.Prime), strictPCohomologicalDimension p G

end ContinuousCohomology

namespace Field

variable (p : ℕ) (k Ks : Type) [Field k] [Field Ks] [Algebra k Ks] [IsSepClosure k Ks]

/-- The *`p`-cohomological dimension of a field* `cd_p(k) = cd_p(G_k)`, `G_k = Gal(k_s/k)`.

Original citation: Poonen, Rational Points on Varieties, Definition 1.4.3.
See more: Wikipedia, Cohomological dimension; Stacks Project, Tag 0F0P.
Original citation: Milne, Lectures on Étale Cohomology, §15.
See more: Wilkes, Profinite rigidity for Seifert fibre spaces, arXiv:1512.05587, Definition 3.4.
Catalogue: nt-not-cohomological-dimension-of-a-field. -/
noncomputable def pCohomologicalDimension : ℕ∞ :=
  ContinuousCohomology.pCohomologicalDimension p (absoluteGaloisGroupOf k Ks)

/-- The *strict `p`-cohomological dimension of a field* `scd_p(k) = scd_p(G_k)`.

Original citation: Poonen, Rational Points on Varieties, Definition 1.4.3.
See more: Wikipedia, Cohomological dimension; Stacks Project, Tag 0F0P.
Original citation: Milne, Lectures on Étale Cohomology, §15.
See more: Wilkes, Profinite rigidity for Seifert fibre spaces, arXiv:1512.05587, Definition 3.4.
Catalogue: nt-not-cohomological-dimension-of-a-field. -/
noncomputable def strictPCohomologicalDimension : ℕ∞ :=
  ContinuousCohomology.strictPCohomologicalDimension p (absoluteGaloisGroupOf k Ks)

/-- The *cohomological dimension of a field* `cd(k) = cd(G_k)`.

Original citation: Poonen, Rational Points on Varieties, Definition 1.4.3.
See more: Wikipedia, Cohomological dimension; Stacks Project, Tag 0F0P.
Original citation: Milne, Lectures on Étale Cohomology, §15.
See more: Wilkes, Profinite rigidity for Seifert fibre spaces, arXiv:1512.05587, Definition 3.4.
Catalogue: nt-not-cohomological-dimension-of-a-field. -/
noncomputable def cohomologicalDimension : ℕ∞ :=
  ContinuousCohomology.cohomologicalDimension (absoluteGaloisGroupOf k Ks)

/-- The *strict cohomological dimension of a field* `scd(k) = scd(G_k)`.

Original citation: Poonen, Rational Points on Varieties, Definition 1.4.3.
See more: Wikipedia, Cohomological dimension; Stacks Project, Tag 0F0P.
Original citation: Milne, Lectures on Étale Cohomology, §15.
See more: Wilkes, Profinite rigidity for Seifert fibre spaces, arXiv:1512.05587, Definition 3.4.
Catalogue: nt-not-cohomological-dimension-of-a-field. -/
noncomputable def strictCohomologicalDimension : ℕ∞ :=
  ContinuousCohomology.strictCohomologicalDimension (absoluteGaloisGroupOf k Ks)

end Field
