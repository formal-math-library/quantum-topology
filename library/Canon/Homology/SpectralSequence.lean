import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# The spectral sequence of a filtered complex

Everything here is local: it concerns three modules joined by two linear maps
`A → B → C`, each with a family of submodules indexed by the integers (a decreasing
filtration, `F p ⊇ F (p + 1)`, in the cohomological convention), and describes the terms
of the spectral sequence at the middle module `B`.

* For a filtered cochain complex take three consecutive terms.
* For a filtered differential module `(M, d, F)` take `A = B = C = M` and both maps `d`.
* An increasing filtration `G` is used through `F p = G (-p)`.

The terms, their differentials, the terms `E_∞^p` and the graded pieces of the homology are
formed for arbitrary families of submodules and arbitrary maps; they are the usual objects when
the filtrations decrease, the maps respect them and consecutive maps compose to zero.
Convergence is a property that terms of a filtered complex may have or lack; it includes these
laws.

## Main definitions

* `FilteredComplex.page`: the term `E_r^p`.
* `FilteredComplex.pageDifferential`: the differential `d_r : E_r^p → E_r^(p + r)`.
* `FilteredComplex.pageInfty`: the term `E_∞^p`.
* `FilteredComplex.grHomology`: the `p`-th graded piece of the homology for the induced
  filtration.
* `FilteredComplex.Converges`: the property that, for terms of a filtered complex, the term
  `E_∞^p` is the graded piece of the homology, classes of one element corresponding.
-/

namespace FilteredComplex

variable {R : Type*} [Ring R]
variable {A B C D : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

/-- `cycles d FB FC r p` is the submodule `Z_r^p` of the elements of `FB p` that `d` sends
into `FC (p + r)`: the cycles up to filtration `r`. -/
def cycles (d : B →ₗ[R] C) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (r p : ℤ) :
    Submodule R B :=
  FB p ⊓ (FC (p + r)).comap d

/-- `boundaries dIn dOut FA FB FC r p` is the submodule `Z_(r-1)^(p+1) + dIn (Z_(r-1)^(p-r+1))`
of the middle module by which `Z_r^p` is divided to form the term `E_r^p`. -/
def boundaries (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (r p : ℤ) : Submodule R B :=
  cycles dOut FB FC (r - 1) (p + 1) ⊔ (cycles dIn FA FB (r - 1) (p - r + 1)).map dIn

/-- The term `E_r^p` of the spectral sequence of a decreasing filtration, at the middle module
of `A → B → C`: the quotient `Z_r^p / (Z_(r-1)^(p+1) + dIn (Z_(r-1)^(p-r+1)))`, where
`Z_r^p` consists of the elements of filtration degree `p` whose image has filtration degree
`p + r`. For a filtered complex the terms with `r ≤ 0` are the graded pieces `F^p/F^(p+1)`. It is
the quotient `(Z_r^p + F^(p+1)) / (d Z_(r-1)^(p-r+1) + F^(p+1))` of the usual definition
(`FilteredComplex.exists_page_equiv_sup`), and its homology is the next page
(`FilteredComplex.nonempty_homology_pageDifferential_equiv`). For `r ≥ 1` it is the term of the
derived couple of the exact couple of the filtration, `k⁻¹(Im i^(r-1)) / j(Ker i^(r-1))`
(`Checks.ExactCouple.pageEquiv_mk`).

See more: standard textbooks
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.521.
See more: Stacks Project, Tag 012M; Miller, Lectures on Algebraic Topology, Theorem 61.1; Rognes,
Spectral Sequences, Definition 3.1.1
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.511.
See more: Stacks Project, Tag 012M
Convention: the usual cohomological form: a decreasing filtration `F^p` is its increasing `F_p = F^(-p)`, `E_r^p` is its `E^r_(-p)`, and the term takes the classical form `Z_r^p/(Z_(r-1)^(p+1) + d Z_(r-1)^(p-r+1))`; formed for any maps, families of submodules and integer `r`. -/
abbrev page (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (r p : ℤ) : Type _ :=
  ↥(cycles dOut FB FC r p) ⧸
    (boundaries dIn dOut FA FB FC r p).submoduleOf (cycles dOut FB FC r p)

instance page.instAddCommMonoid (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (r p : ℤ) :
    AddCommMonoid (page dIn dOut FA FB FC r p) :=
  Submodule.Quotient.addCommMonoid _

instance page.instAddCommGroup (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (r p : ℤ) :
    AddCommGroup (page dIn dOut FA FB FC r p) :=
  Submodule.Quotient.addCommGroup _

instance page.instModule (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (r p : ℤ) :
    Module R (page dIn dOut FA FB FC r p) :=
  Submodule.Quotient.module _

/-- The map that `d` induces from `Z_r^p` of the middle module to `Z_r^(p+r)` of the next one;
it needs that the next map kills the image of `d`. -/
def cyclesMap (dOut : B →ₗ[R] C) (dNext : C →ₗ[R] D) (FB : ℤ → Submodule R B)
    (FC : ℤ → Submodule R C) (FD : ℤ → Submodule R D) (hOut : dNext ∘ₗ dOut = 0) (r p : ℤ) :
    ↥(cycles dOut FB FC r p) →ₗ[R] ↥(cycles dNext FC FD r (p + r)) :=
  (dOut.domRestrict (cycles dOut FB FC r p)).codRestrict (cycles dNext FC FD r (p + r))
    (fun z => ⟨z.2.2, by
      have h : dNext (dOut z.1) = 0 := LinearMap.congr_fun hOut z.1
      simp [h]⟩)

/-- The differential `d_r : E_r^p → E_r^(p + r)` of the spectral sequence, induced by the
map `B → C` on representatives. It is defined for four modules `A → B → C → D` in which both
composites vanish, and goes from the term at `B` to the term at `C`. The homology of a page for it
is the next page (`FilteredComplex.nonempty_homology_pageDifferential_equiv`), and it is the
differential of the derived couples of the filtration
(`Checks.ExactCouple.pageEquiv_pageDifferential`).

See more: standard textbooks
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.522.
See more: Stacks Project, Lemma 24.2; Miller, Lectures on Algebraic Topology, Theorem 61.1; May, A
primer on spectral sequences, Definition 1.2
Convention: the usual cohomological form, as for `page`: with `F_p = F^(-p)` its `d^r : E^r_p → E^r_(p-r)` is this map `E_r^(-p) → E_r^(-p+r)`, the degree of the decreasing filtration going up by `r`; formed for any maps with both composites zero, any families of submodules and any integer `r`. -/
def pageDifferential (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (dNext : C →ₗ[R] D)
    (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C)
    (FD : ℤ → Submodule R D) (hIn : dOut ∘ₗ dIn = 0) (hOut : dNext ∘ₗ dOut = 0) (r p : ℤ) :
    page dIn dOut FA FB FC r p →ₗ[R] page dOut dNext FB FC FD r (p + r) :=
  Submodule.mapQ _ _ (cyclesMap dOut dNext FB FC FD hOut r p) (by
    rintro ⟨z, hz⟩ hmem
    change dOut z ∈ boundaries dOut dNext FB FC FD r (p + r)
    change z ∈ boundaries dIn dOut FA FB FC r p at hmem
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨a, -, rfl⟩ := hv
    have h0 : dOut (dIn a) = 0 := LinearMap.congr_fun hIn a
    rw [map_add, h0, add_zero]
    refine Submodule.mem_sup_right ⟨u, ?_, rfl⟩
    have e : p + r - r + 1 = p + 1 := by ring
    rw [e]
    exact hu)

/-- The term `E_∞^p` at the middle module of `A → B → C`, the limit term of the exact couple of
every filtered complex (`Checks.ExactCouple.exists_pageInfty_equiv`): the quotient `Z_∞/B_∞` of the
classes of the first page that survive to every page by those that are killed on some page.  It is
written as a subquotient of the middle module.  An element of `FB p` survives to every page when,
for every `r`, it is the sum of an element of `Z_r^p` and an element of `FB (p + 1)`; such elements
are taken modulo `FB (p + 1)` together with the union over `r` of the images
`dIn (Z_(r-1)^(p-r+1))`, where `r` runs over the natural numbers.  For filtrations of finite length
the terms `E_r^p` are isomorphic to it once `r` is large
(`FilteredComplex.nonempty_page_equiv_pageInfty_of_le`).  If the filtration of a complex reaches
zero, this is the quotient (24.7.4) of the source (`FilteredComplex.exists_pageInfty_equiv_iInf`);
in general that quotient is another one (`FilteredComplex.exists_isEmpty_pageInfty_equiv_iInf`).

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.506.
See more: Stacks Project, Homological Algebra, Definition 20.2(1) (Tag 011O); Lemma 24.6; Löh, Group
Cohomology & Bounded Cohomology, Definition 1.10.2; Beaudry–Campbell, A guide for computing stable
homotopy groups, arXiv:1801.07530
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.522.
See more: Stacks Project, Homological Algebra, §24 before Lemma 24.2; Definition 24.5, (24.5.2); Lemma
24.6
Convention: cohomological, as `page`: `F^p = F_(-p)`, and this is `E^∞_(-p) = Z^∞/B^∞` as a subquotient of the middle module; `F^(p+1)` is added before intersecting over `r`, in (24.7.4) after: the same if the filtration reaches zero, not always; any maps and families; `r = 0` adds nothing for filtered maps. -/
abbrev pageInfty (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (p : ℤ) : Type _ :=
  ↥(⨅ r : ℕ, (cycles dOut FB FC r p ⊔ FB (p + 1))) ⧸
    ((⨆ r : ℕ, (cycles dIn FA FB (r - 1) (p - r + 1)).map dIn) ⊔ FB (p + 1)).submoduleOf
      (⨅ r : ℕ, (cycles dOut FB FC r p ⊔ FB (p + 1)))

/-- The `p`-th graded piece of the homology `ker dOut / im dIn` for the filtration induced by
`FB`.  It is the quotient `F^p H / F^(p+1) H`, where `F^q H` consists of the classes of the cycles
in `FB q`, by `Checks.ExactCouple.exists_grHomology_equiv`; it is written as the cycles in `FB p`
modulo the cycles in `FB (p + 1)` and the boundaries in `FB p`.

See more: rasmussen-slice-genus p.6
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.510.
See more: Stacks Project, Tag 012P
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.522.
See more: Stacks Project, Lemma 24.2; Miller, Lectures on Algebraic Topology, Theorem 61.1; May, A
primer on spectral sequences, Definition 1.2
Convention: decreasing filtration, as in Rasmussen's `S_i/S_(i+1)`: the step `p` of the filtration induced on the homology modulo the smaller step `p + 1`; May–Ponto's increasing `F_pH/F_(p-1)H` is the index `-p` for `F_p = F^(-p)`, as for `page`; formed for any maps and any family of submodules. -/
abbrev grHomology (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FB : ℤ → Submodule R B) (p : ℤ) :
    Type _ :=
  ↥(FB p ⊓ LinearMap.ker dOut) ⧸
    ((FB (p + 1) ⊓ LinearMap.ker dOut) ⊔ (FB p ⊓ LinearMap.range dIn)).submoduleOf
      (FB p ⊓ LinearMap.ker dOut)

/-- The property of a filtered complex that its spectral sequence converges to its homology,
stated at the middle module of three consecutive terms `A → B → C`.  It says that the limit term of
the exact couple is the graded homology
(`Checks.ExactCouple.converges_iff_exists_limitTerm_equiv`).  A filtered complex may have this
property or lack it.  It asks two things.  First, the three modules are terms of a filtered
complex: the composite of the two maps is zero, every step of each of the three families of
submodules contains the next step, and each map carries the step `p` of its source into the step
`p` of its target.  Second, for every `p` the term `E_∞^p` is the `p`-th graded piece of the
homology, both being quotients of submodules of `B`, and the classes of one element on the
two sides correspond.  That is, there is an isomorphism `e` from `E_∞^p` onto the graded piece
with this property: whenever an element of `B` has a class in `E_∞^p`, as it lies in
`Z_r^p + FB (p + 1)` for every `r`, and a class in the graded piece, as it is a cycle in `FB p`, the
isomorphism `e` carries the first class to the second.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.511.
See more: Stacks Project, Tag 012M and Tag 012U; Rognes, Spectral Sequences, Definition 1.2.8; Löh,
Group Cohomology & Bounded Cohomology, Definition 1.10.8
Convention: a property that a filtered complex may have or lack, of three consecutive terms with its laws (composite zero, decreasing families, filtered maps); Theorem 24.3.3 proves it for exhaustive filtrations reaching zero, some others fail it; cohomological, as `page`; classes of one element correspond. 

Theorem 24.3.3 is `FilteredComplex.converges_of_exhaustive`, and
`FilteredComplex.exists_not_converges` has filtrations that lack the property. -/
def Converges (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) : Prop :=
  (dOut ∘ₗ dIn = 0 ∧ (∀ p : ℤ, FA (p + 1) ≤ FA p) ∧ (∀ p : ℤ, FB (p + 1) ≤ FB p) ∧
      (∀ p : ℤ, FC (p + 1) ≤ FC p) ∧ (∀ p : ℤ, FA p ≤ (FB p).comap dIn) ∧
      ∀ p : ℤ, FB p ≤ (FC p).comap dOut) ∧
    ∀ p : ℤ, ∃ e : pageInfty dIn dOut FA FB FC p ≃ₗ[R] grHomology dIn dOut FB p,
      ∀ (x : ↥(⨅ r : ℕ, (cycles dOut FB FC r p ⊔ FB (p + 1)))) (y : ↥(FB p ⊓ LinearMap.ker dOut)),
        (x : B) = y → e (Submodule.Quotient.mk x) = Submodule.Quotient.mk y

end FilteredComplex
