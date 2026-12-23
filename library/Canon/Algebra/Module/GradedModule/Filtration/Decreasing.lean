import Canon.Algebra.Module.GradedModule.Filtration

open scoped DirectSum

namespace GradedModule

variable (R : Type*) [Ring R] (A : ℤ → Type*) [∀ n, AddCommGroup (A n)]
  [∀ n, Module R (A n)]

/-- A decreasing (cohomology) filtration `{F^p A}` of a graded `R`-module `A` is a shrinking
sequence of graded submodules, `F^{p+1} A ⊆ F^p A`, indexed by `p ∈ ℤ`. Here `piece p n` is the
degree-`n` part `F^p ∩ A^n`. The filtration need not be exhaustive or Hausdorff.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 9.19.
See more: Stacks Project, Homological Algebra, Definition 19.1(1),(9) and §24;
Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, arXiv:1103.5628, A.2.3.
Catalogue: ht-def-decreasing-filtration. -/
structure DecreasingFiltration where
  /-- The degree-`n` part `F^p ∩ A^n` of the `p`-th filtration submodule. -/
  piece : ℤ → ∀ n, Submodule R (A n)
  /-- The sequence shrinks: `F^q A ⊆ F^p A` whenever `p ≤ q`. -/
  anti : Antitone piece

namespace DecreasingFiltration

variable {R A}

/-- A decreasing filtration `F` of a graded module `A` is convergent when the union of the `F^p`
is `A` and their intersection is `0`. Both conditions are checked in each degree `n`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 9.19.
See more: Stacks Project, Homological Algebra, Definition 19.1(1),(9) and §24;
Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, arXiv:1103.5628, A.2.3.
Catalogue: ht-def-decreasing-filtration. -/
def IsConvergent (F : DecreasingFiltration R A) : Prop :=
  ∀ n : ℤ, (⨆ p, F.piece p n) = ⊤ ∧ (⨅ p, F.piece p n) = ⊥

/-- The bigrading of a decreasing filtration of a graded module, `F^{p,q} = F^p ∩ A^{p+q}`. It is
a submodule of `A^{p+q}`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 9.19.
See more: Stacks Project, Homological Algebra, Definition 19.1(1),(9) and §24;
Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, arXiv:1103.5628, A.2.3.
Catalogue: ht-def-decreasing-filtration. -/
def bigraded (F : DecreasingFiltration R A) (pq : ℤ × ℤ) : Submodule R (A (pq.1 + pq.2)) :=
  F.piece pq.1 (pq.1 + pq.2)

/-- The associated graded module of a decreasing filtration, `Gr(A, F)^p = F^p / F^{p+1}`. For
each `p` it is a graded module whose degree `n` part is the quotient of `F^p ∩ A^n` by its
intersection with `F^{p+1} ∩ A^n`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 9.20.
See more: Stacks Project, Homological Algebra, §19, text before Lemma 19.12; Schapira, An introduction
to D-modules.
Catalogue: ht-def-associated-graded. -/
abbrev associatedGraded (F : DecreasingFiltration R A) (p n : ℤ) : Type _ :=
  F.piece p n ⧸ (F.piece (p + 1) n).comap (F.piece p n).subtype

end DecreasingFiltration

namespace Filtration

/-- A filtration of a graded module, graded by any index type, is convergent when the union of
the `F_p A` is `A` and their intersection is `0`. Both conditions are imposed in each degree
`n`, on the parts `F_p A ∩ A_n`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.253.
See more: Stacks Project, Tag 0121; Miličić, Lectures on Algebraic Theory of D-Modules; Löh, Group
Cohomology & Bounded Cohomology, Definition 1.10.8
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.268.
See more: Stacks Project, Tag 0121; Miličić, Lectures on Algebraic Theory of D-Modules; Löh, Group
Cohomology & Bounded Cohomology, Definition 1.10.8
Convention: for the increasing chain of the `F_p A ∩ A_n` the union is their supremum; the grading type may be any type, abelian groups such as `ℤ` or `ℤ/4` being special cases. -/
def IsConvergent {R : Type*} [Ring R] {Γ : Type*} {A : Γ → Type*} [∀ n, AddCommGroup (A n)]
    [∀ n, Module R (A n)] (F : Filtration R A) : Prop :=
  ∀ n, (⨆ p, F.piece p n) = ⊤ ∧ (⨅ p, F.piece p n) = ⊥

variable {R A}

/-- A filtration is bounded below if `F_s = 0` for some `s`, that is, `F_s ∩ A_n = 0` in every
degree `n` for one `s`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 242.
See more: Kendall, Crossing change maps in filtered grid homology, arXiv:2303.04227; Rognes, Spectral
Sequences.
Catalogue: ht-def-bounded-filtration. -/
def IsBoundedBelow (F : Filtration R A) : Prop :=
  ∃ s : ℤ, ∀ n, F.piece s n = ⊥

/-- A filtration is bounded above if `F_t = A` for some `t`, that is, `F_t ∩ A_n = A_n` in every
degree `n` for one `t`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 242.
See more: Kendall, Crossing change maps in filtered grid homology, arXiv:2303.04227; Rognes, Spectral
Sequences.
Catalogue: ht-def-bounded-filtration. -/
def IsBoundedAbove (F : Filtration R A) : Prop :=
  ∃ t : ℤ, ∀ n, F.piece t n = ⊤

/-- A filtration is bounded if it is both bounded below and bounded above.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 242.
See more: Kendall, Crossing change maps in filtered grid homology, arXiv:2303.04227; Rognes, Spectral
Sequences.
Catalogue: ht-def-bounded-filtration. -/
def IsBounded (F : Filtration R A) : Prop :=
  F.IsBoundedBelow ∧ F.IsBoundedAbove

/-- The bigrading of a filtration of a graded module, `F_{p,q} = F_p ∩ A_{p+q}`. It is a
submodule of `A_{p+q}`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 242.
See more: May–Ponto, A Primer on Spectral Sequences, §3; Stacks Project, chapter homology.
Catalogue: ht-def-bigrading-of-a-filtration-on-a-graded-module. -/
def bigraded (F : Filtration R A) (pq : ℤ × ℤ) : Submodule R (A (pq.1 + pq.2)) :=
  F.piece pq.1 (pq.1 + pq.2)

/-- The total-degree regrading `E^⊕A` of the associated bigraded module `E⁰A`, given by
`E^⊕_n A = ⨁_{p+q=n} E⁰_{p,q} A`. It is the graded `R`-module whose degree `n` part is the
direct sum of the `E⁰_{p,q} A` over all `(p, q)` with `p + q = n`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 456.
See more: May, Hopf algebra notes, Ch. 3, §2, after Definition 2.1; Rognes, Spectral Sequences,
Definition 1.2.7.
Catalogue: ht-not-total-degree-regrading-e-a-of-the-associated-graded-of-a-fil. -/
abbrev totalAssociatedGraded (F : Filtration R A) (n : ℤ) : Type _ :=
  ⨁ pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n}, F.associatedGraded pq.1

end Filtration

end GradedModule
