import Canon.Algebra.Central.Brauer
import Canon.Algebra.Central.Involution
import Canon.Algebra.Central.PositiveInvolution
import Canon.Algebra.Central.Semisimple
import Canon.Algebra.Central.Simple
import Canon.RingTheory.Discriminant.Basic
import Canon.RingTheory.SimpleModule.FiniteDimensionalAlgebra
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Dynamics.PeriodicPts.Defs

universe u

open Module
open scoped TensorProduct

namespace Algebra

/-- A `k`-algebra `A` is *split* if it is isomorphic to a matrix algebra `M_n(k)` with `n ≥ 1`.
Original citation: Poonen (2017), Rational points on varieties, Definition 1.5.5.
See more: Stacks Project, Tag 074Y; Edixhoven, van der Geer, Moonen, Abelian Varieties; Booher, Brauer
Groups: Talk 1.
Original citation: Milne (2020), Class Field Theory, p. 131.
See more: Stacks Project, Tag 074Y; Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary
version).
Catalogue: nt-def-splitting-field. -/
def IsSplit (k A : Type*) [CommSemiring k] [Semiring A] [Algebra k A] : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ Nonempty (A ≃ₐ[k] Matrix (Fin n) (Fin n) k)

/-- A field extension `L` of `k` is a *splitting field* of the `k`-algebra `A` (`L` splits `A`)
if the base change `L ⊗[k] A` is isomorphic to `M_n(L)` for some `n ≥ 1`.
Original citation: Poonen (2017), Rational points on varieties, Definition 1.5.5.
See more: Stacks Project, Tag 074Y; Edixhoven, van der Geer, Moonen, Abelian Varieties; Booher, Brauer
Groups: Talk 1.
Original citation: Milne (2020), Class Field Theory, p. 131.
See more: Stacks Project, Tag 074Y; Edixhoven, van der Geer, Moonen, Abelian Varieties; Booher, Brauer
Groups: Talk 1.
Catalogue: nt-def-splitting-field. -/
def IsSplitBy (k A L : Type*) [Field k] [Ring A] [Algebra k A] [Field L] [Algebra k L] : Prop :=
  IsSplit L (L ⊗[k] A)

/-- The *index* (Schur index) of a `k`-algebra `A ≅ M_n(D)`, `n ≥ 1`, `D` a finite-dimensional
central division algebra over `k`: the positive integer `d` with `[D : k] = d²`, the index of
`D`. It is `0` unless `A` has this form (i.e. unless `A` is finite-dimensional central simple):
a non-central field such as `𝔽₁₆` over `𝔽₂` gets `0`, and `index k A ≠ 0` forces `A` central
and simple.
Original citation: Poonen (2017), Rational points on varieties, Definition 1.5.15.
See more: Auel, Brussel, Garibaldi, Vishne, Open problems on central simple algebras, arXiv:1006.3304,
§0, Basic definitions; Edixhoven, van der Geer, Moonen, Abelian Varieties; Reichstein, Scavia,
Specialization and rigidity, arXiv:2506.22314, 7.2.
Catalogue: nt-def-index-of-a-central-simple-algebra. -/
noncomputable def index (k : Type*) (A : Type u) [Field k] [Ring A] [Algebra k A] : ℕ :=
  sInf {d : ℕ | ∃ (n : ℕ) (D : Type u) (_ : DivisionRing D) (_ : Algebra k D)
    (_ : FiniteDimensional k D) (_ : Algebra.IsCentral k D), n ≠ 0 ∧
      Nonempty (A ≃ₐ[k] Matrix (Fin n) (Fin n) D) ∧ finrank k D = d ^ 2}

open scoped Classical in
/-- The *reduced trace* `Trd_{A/k} : A → k` of a central simple `k`-algebra `A`: `Trd(a)` is the
trace of `u(1 ⊗ a)` for an isomorphism `u : k̄ ⊗_k A ≅ M_n(k̄)` of `k̄`-algebras over the
algebraic closure, which lies in `k` and does not depend on `u`. If no such `u` and value in `k`
exist (`A` not central simple), the value is `0`.
Original citation: Poonen (2017), Rational points on varieties, §1.5.3.
See more: Clark, Noncommutative algebra, §7.1; Edixhoven, van der Geer, Moonen, Abelian Varieties,
A.7.
Catalogue: nt-con-reduced-trace. -/
noncomputable def reducedTrace (k A : Type*) [Field k] [Ring A] [Algebra k A] (a : A) : k :=
  if h : ∃ (c : k) (n : ℕ) (u : AlgebraicClosure k ⊗[k] A ≃ₐ[AlgebraicClosure k]
      Matrix (Fin n) (Fin n) (AlgebraicClosure k)),
      algebraMap k (AlgebraicClosure k) c = (u (1 ⊗ₜ a)).trace then h.choose else 0

end Algebra

namespace Module

/-- The *trace map* of a module `M` over a `k`-algebra `B`: the `k`-linear map
`b ↦ Tr_k(b | M)`, the trace of the action of `b` on `M` as a `k`-linear endomorphism (`0`
if `M` is not free of finite rank over `k`, Mathlib's convention for `LinearMap.trace`).
See more: clay-harmonic-analysis-trace-formula, p. 322-323, prose.
See more: milne-intro-shimura-varieties, p. 79, prose.
Catalogue: nt-def-trace-map-of-a-module-over-a-semisimple-algebra. -/
noncomputable def traceMap (k B M : Type*) [CommRing k] [Ring B] [Algebra k B] [AddCommGroup M]
    [Module k M] [Module B M] [IsScalarTower k B M] : B →ₗ[k] k :=
  LinearMap.trace k M ∘ₗ (Algebra.lsmul k k M : B →ₐ[k] Module.End k M).toLinearMap

end Module

namespace BrauerGroup

section Group

variable (K : Type u) [Field K]

/-- The unit of the Brauer group `Br K`: the class of `K` (equivalently of any `M_n(K)`).
Original citation: Poonen (2017), Rational points on varieties, §1.5.4.
See more: Stacks Project, Brauer Groups, §5, after Lemma 5.1; Definition 5.2; Clark, Noncommutative
Algebra; Weibel, The K-book, Chapter III.
Original citation: Milne (2020), Class Field Theory, p. 130.
See more: Stacks Project, Tag 074L; Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group,
Theorem 1.2.7; Clark, Noncommutative Algebra.
Catalogue: nt-def-brauer-group. -/
instance : One (BrauerGroup.{u, u} K) := ⟨Quotient.mk _ ⟨AlgCat.of K K⟩⟩

open scoped Classical in
/-- The product of the Brauer group: `[A] · [B] = [A ⊗_K B]`, the class of a central simple
`K`-algebra isomorphic to `A ⊗_K B` for representatives `A`, `B` (independent of the choices).
Original citation: Poonen (2017), Rational points on varieties, §1.5.4.
See more: Stacks Project, Brauer Groups, §5, after Lemma 5.1; Definition 5.2; Clark, Noncommutative
Algebra; Weibel, The K-book, Chapter III.
Original citation: Milne (2020), Class Field Theory, p. 130.
See more: Stacks Project, Tag 074L; Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group,
Theorem 1.2.7; Clark, Noncommutative Algebra.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered, 'Division algebras; the Brauer
group'.
Catalogue: nt-def-brauer-group. -/
noncomputable instance : Mul (BrauerGroup.{u, u} K) where
  mul x y := if h : ∃ (C A B : CSA.{u, u} K), Quotient.mk _ A = x ∧ Quotient.mk _ B = y ∧
      Nonempty (C ≃ₐ[K] A ⊗[K] B) then Quotient.mk _ h.choose else 1

/-- The inverse of the Brauer group: `[A]⁻¹ = [Aᵒᵖ]`, the class of the opposite algebra
(well defined since `M_n(Aᵒᵖ) ≅ M_n(A)ᵒᵖ`).
Original citation: Poonen (2017), Rational points on varieties, §1.5.4.
See more: Stacks Project, Brauer Groups, §5, after Lemma 5.1; Definition 5.2; Clark, Noncommutative
Algebra; Weibel, The K-book, Chapter III.
Original citation: Milne (2020), Class Field Theory, p. 130.
See more: Stacks Project, Tag 074L; Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group,
Theorem 1.2.7; Clark, Noncommutative Algebra.
Catalogue: nt-def-brauer-group. -/
noncomputable instance : Inv (BrauerGroup.{u, u} K) where
  inv := Quotient.map (fun A => ⟨AlgCat.of K (MulOpposite A)⟩) fun A B h => by
    obtain ⟨n, m, hn, hm, ⟨e⟩⟩ := h
    exact ⟨n, m, hn, hm, ⟨AlgEquiv.mopMatrix.trans (e.op.trans AlgEquiv.mopMatrix.symm)⟩⟩

end Group

/-- The *period* (exponent) of a Brauer class `x = [A]`: its order in `Br K`, the least
`n ≥ 1` with `xⁿ = 1` (`0` if there is none, Mathlib's `orderOf` convention).
Original citation: Poonen (2017), Rational points on varieties, Definition 1.5.16.
See more: Auel, Brussel, Garibaldi, Vishne, Open problems on central simple algebras, arXiv:1006.3304,
§0, Basic definitions; Edixhoven, van der Geer, Moonen, Abelian Varieties; Reichstein, Scavia,
Specialization and rigidity, arXiv:2506.22314, 7.2.
Catalogue: nt-def-period-of-a-central-simple-algebra. -/
noncomputable def period {K : Type u} [Field K] (x : BrauerGroup.{u, u} K) : ℕ :=
  Function.minimalPeriod (x * ·) 1

end BrauerGroup
