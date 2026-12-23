import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Module.Defs
import Mathlib.Data.ENat.Lattice
import Mathlib.GroupTheory.GroupAction.ConjAct

universe u v w x

namespace Subgroup

/-- An A-central π-series of length `q` in a π-group `G`: subgroups `G = H 0 ⊇ H 1 ⊇ ⋯ ⊇ H q = 1`,
each a π-subgroup, such that each `H j / H (j + 1)` is central in `G / H (j + 1)`, lies in `A`, and
carries the trivial action of `π`. Normality of each `H j` in `G` follows from centrality.
Original citation: May, Ponto, More Concise Algebraic Topology, §3.1.
See more: Ronan, Localisations and completions of nilpotent G-spaces, Definitions 3.36–3.37 (ambient
group trivial).
Catalogue: ht-def-a-central-series-and-a-nilpotent-group. -/
structure IsACentralSeries {G : Type u} [Group G] (A : ∀ (M : Type v) [CommGroup M], Prop)
    (π : Type w) [Group π] [MulDistribMulAction π G] (H : ℕ → Subgroup G) (q : ℕ) : Prop where
  /-- The series starts at `G`. -/
  zero_eq_top : H 0 = ⊤
  /-- The series ends at the trivial subgroup after `q` steps. -/
  length_eq_bot : H q = ⊥
  /-- The series is descending. -/
  succ_le : ∀ j < q, H (j + 1) ≤ H j
  /-- `H j / H (j + 1)` is central in `G / H (j + 1)`. -/
  commutator_mem : ∀ j < q, ∀ g ∈ H j, ∀ x : G, g * x * g⁻¹ * x⁻¹ ∈ H (j + 1)
  /-- Each term is a π-subgroup. -/
  smul_mem : ∀ j ≤ q, ∀ (σ : π), ∀ g ∈ H j, σ • g ∈ H j
  /-- `π` acts trivially on `H j / H (j + 1)`. -/
  smul_mul_inv_mem : ∀ j < q, ∀ (σ : π), ∀ g ∈ H j, σ • g * g⁻¹ ∈ H (j + 1)
  /-- `H j / H (j + 1)` is isomorphic to a member of `A`. -/
  quotient_mem : ∀ j < q, ∃ (M : Type v) (_ : CommGroup M) (p : H j →* M),
    A M ∧ Function.Surjective p ∧ p.ker = (H (j + 1)).subgroupOf (H j)

end Subgroup

namespace MulDistribMulAction

variable (A : ∀ (M : Type v) [CommGroup M], Prop) (π : Type w) (G : Type u) [Group π] [Group G]
  [MulDistribMulAction π G]

/-- A π-group `G` is A-nilpotent (the action of `π` on `G` is A-nilpotent) if it has an
A-central π-series of some finite length.
Original citation: May, Ponto, More Concise Algebraic Topology, §3.1.
See more: Ronan, Localisations and completions of nilpotent G-spaces, Definitions 3.36–3.37 (ambient
group trivial).
Catalogue: ht-def-a-central-series-and-a-nilpotent-group. -/
def IsANilpotent : Prop :=
  ∃ (H : ℕ → Subgroup G) (q : ℕ), Subgroup.IsACentralSeries A π H q

/-- The A-nilpotency class of a π-group: the least length of an A-central π-series, and `⊤` when
`G` is not A-nilpotent.
Original citation: May, Ponto, More Concise Algebraic Topology, §3.1.
See more: Ronan, Localisations and completions of nilpotent G-spaces, Definitions 3.36–3.37 (ambient
group trivial); Ronan, Nilpotent Groups, Spaces and G-Spaces (PhD thesis, Warwick 2023), Definition
2.1.11.
Catalogue: ht-def-a-central-series-and-a-nilpotent-group. -/
noncomputable def nilpotencyClass : ℕ∞ :=
  ⨅ (q : ℕ) (_ : ∃ H : ℕ → Subgroup G, Subgroup.IsACentralSeries A π H q), (q : ℕ∞)

/-- A nilpotent π-group: an Ab-nilpotent π-group, `Ab` being the collection of all abelian groups.
Original citation: May, Ponto, More Concise Algebraic Topology, §3.1.
See more: Ronan, Nilpotent Groups, Spaces and G-Spaces (PhD thesis, Warwick 2023), Definition 2.3.2
and convention after it; R-modules: example i) after Lemma 1.0.9; Ronan, Localisations and
completions of nilpotent G-spaces.
Catalogue: ht-not-nilpotent-group-and-r-nilpotent-group-abbreviations. -/
def IsNilpotent : Prop :=
  IsANilpotent (fun (M : Type u) [CommGroup M] => True) π G

/-- An R-nilpotent π-group: an `A_R`-nilpotent π-group, `A_R` being the collection of abelian
groups that are `R`-modules (for `R` a subring of `ℚ` an abelian group has at most one such
structure, so this is a property of the group).
Original citation: May, Ponto, More Concise Algebraic Topology, §3.1.
See more: Ronan, Nilpotent Groups, Spaces and G-Spaces (PhD thesis, Warwick 2023), Definition 2.3.2
and convention after it; R-modules: example i) after Lemma 1.0.9; Ronan, Localisations and
completions of nilpotent G-spaces.
Catalogue: ht-not-nilpotent-group-and-r-nilpotent-group-abbreviations. -/
def IsRNilpotent (R : Type*) [Semiring R] : Prop :=
  IsANilpotent (fun (M : Type u) [CommGroup M] => Nonempty (Module R (Additive M))) π G

end MulDistribMulAction

/-- A group `G` (ignoring π) is A-nilpotent if `G` acting on itself by inner automorphisms
`x • g = x g x⁻¹` is an A-nilpotent π-group (with `π = G`).
Original citation: May, Ponto, More Concise Algebraic Topology, §3.1.
See more: Ronan, Nilpotent Groups, Spaces and G-Spaces (PhD thesis, Warwick 2023), Definition 2.3.2 (π
= 1); remark after Definition 2.3.4; Druţu–Kapovich, Geometric Group Theory, Remark 13.52; Sharifi,
Abstract Algebra, Definition 7.4.5.
Catalogue: ht-def-a-nilpotent-group-plain-group-ignoring. -/
def Group.IsANilpotent (A : ∀ (M : Type v) [CommGroup M], Prop) (G : Type u) [Group G] : Prop :=
  MulDistribMulAction.IsANilpotent A (ConjAct G) G

set_option linter.checkUnivs false in
/-- A category `A` of abelian groups. Its objects are abelian groups with a further structure:
`Str M` are the structures with which the abelian group `M` is an object of `A` (for modules over a
ring, the module structures on `M`). Its maps are some of the homomorphisms between such groups,
among them the identities, and they are closed under composition. In a subcategory of the category
of abelian groups each group has at most one structure.
Original citation: May, Ponto, More Concise Algebraic Topology, §4.3.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: infrastructure (the category `A` of ht-def-a-morphism-of-a-nilpotent-groups). -/
structure CommGroupSubcategory where
  /-- The structures with which an abelian group is an object of `A`. -/
  Str : ∀ (M : Type v) [CommGroup M], Type w
  /-- The homomorphisms that are maps of `A`, for given structures on source and target. -/
  Hom : ∀ {M N : Type v} [CommGroup M] [CommGroup N], Str M → Str N → (M →* N) → Prop
  /-- Identities are maps in `A`. -/
  id_mem : ∀ {M : Type v} [CommGroup M] (s : Str M), Hom s s (MonoidHom.id M)
  /-- Maps in `A` compose. -/
  comp_mem : ∀ {M N P : Type v} [CommGroup M] [CommGroup N] [CommGroup P] {s : Str M} {t : Str N}
    {r : Str P} {f : M →* N} {g : N →* P}, Hom s t f → Hom t r g → Hom s r (g.comp f)

/-- The collection of abelian groups underlying a category `A` of abelian groups: the groups that
carry a structure of `A`.
Original citation: May, Ponto, More Concise Algebraic Topology, §4.3.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: infrastructure (the category `A` of ht-def-a-morphism-of-a-nilpotent-groups). -/
def CommGroupSubcategory.Obj (A : CommGroupSubcategory.{v, w}) (M : Type v) [CommGroup M] : Prop :=
  Nonempty (A.Str M)

/-- The quotients `H j / H (j + 1)`, `j < q`, of a series of subgroups as objects of a category `A`
of abelian groups: for each `j` an object of `A` and a surjection of `H j` onto it with kernel
`H (j + 1)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §4.3.
See more: Asok–Fasel–Hopkins, Localization and nilpotent spaces in A^1-homotopy theory,
arXiv:1909.05185, Definition 2.1.1.
Catalogue: infrastructure (the quotients in ht-def-a-morphism-of-a-nilpotent-groups). -/
structure ComplementaryLemmas.SeriesQuotients (A : CommGroupSubcategory.{v, w}) {G : Type u} [Group G]
    (H : ℕ → Subgroup G) (q : ℕ) where
  /-- The abelian group `H j / H (j + 1)`. -/
  carrier : Fin q → Type v
  /-- Its multiplication. -/
  [commGroup : ∀ j, CommGroup (carrier j)]
  /-- The structure with which it is an object of `A`. -/
  str : ∀ j, A.Str (carrier j)
  /-- The quotient map. -/
  proj : ∀ j : Fin q, H j →* carrier j
  /-- The quotient map is onto. -/
  proj_surjective : ∀ j, Function.Surjective (proj j)
  /-- The kernel of the quotient map is `H (j + 1)`. -/
  ker_proj : ∀ j : Fin q, (proj j).ker = (H (j + 1)).subgroupOf (H j)

/-- The quotients of a series, given as objects of a category of abelian groups, are abelian
groups. -/
instance {A : CommGroupSubcategory.{v, w}} {G : Type u} [Group G] {H : ℕ → Subgroup G} {q : ℕ}
    (S : ComplementaryLemmas.SeriesQuotients A H q) (j : Fin q) : CommGroup (S.carrier j) :=
  S.commGroup j

/-- An A-morphism `f : G → K` of A-nilpotent π-groups, for given A-central π-series `G_j`, `K_j` of
the same length whose quotients are given as objects of the category `A`: a π-equivariant
homomorphism with `f(G_j) ⊆ K_j` for which each induced homomorphism
`G_j / G_{j+1} → K_j / K_{j+1}` is a map in `A`.
The usual definition asks only that there be such series. As the terms of a series may repeat, this holds for
every π-equivariant homomorphism of A-nilpotent π-groups once the trivial homomorphisms are in `A`
(the series of `K` can begin where that of `G` ends). So the series are part of the data here.
Original citation: May, Ponto, More Concise Algebraic Topology, §4.3.
See more: Asok–Fasel–Hopkins, Localization and nilpotent spaces in A^1-homotopy theory,
arXiv:1909.05185, Definition 2.1.1.
Catalogue: ht-def-a-morphism-of-a-nilpotent-groups. -/
def MonoidHom.IsAMorphism (A : CommGroupSubcategory.{v, w}) (π : Type x) [Group π] {G K : Type u}
    [Group G] [Group K] [MulDistribMulAction π G] [MulDistribMulAction π K]
    {HG : ℕ → Subgroup G} {HK : ℕ → Subgroup K} {q : ℕ} (S : ComplementaryLemmas.SeriesQuotients A HG q)
    (T : ComplementaryLemmas.SeriesQuotients A HK q) (f : G →* K) : Prop :=
  (∀ (σ : π) (g : G), f (σ • g) = σ • f g) ∧
    Subgroup.IsACentralSeries A.Obj π HG q ∧ Subgroup.IsACentralSeries A.Obj π HK q ∧
    (∀ j ≤ q, (HG j).map f ≤ HK j) ∧
    ∀ j, ∃ φ : S.carrier j →* T.carrier j, A.Hom (S.str j) (T.str j) φ ∧
      ∀ (g : HG j) (k : HK j), f g = k → φ (S.proj j g) = T.proj j k
