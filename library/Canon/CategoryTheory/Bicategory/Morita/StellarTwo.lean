import Canon.AlgebraicTopology.TQFT.JAlgebra.GNF
import Canon.CategoryTheory.Linear.DifferentialGraded.AInfinity

universe w u v u'

section GNF

variable {F : Type u} [Field F] {V : ℕ → Type v} [∀ i, AddCommGroup (V i)]
  [∀ i, Module F (V i)] [∀ i, FiniteDimensional F (V i)]

/-- The unit map `ε : F → A₀`, `c ↦ c • 1`, of a GNF*-algebra `A`, where `1 = ε(1_F)` is the unit
element `A.one` of `A` (the source's notation `1 := ε(1_F) ∈ A₀`); `ε` is a left unit for `µ`.
See more: Juhász, Defining and classifying TQFTs via surgery, p. 43, prose (just before
Lemma 5.9).
Catalogue: qt-not-the-unit-element-1-of-a-gnf-algebra. -/
def GNFAlgebra.unitMap (A : GNFAlgebra F V) : F →ₗ[F] V 0 :=
  LinearMap.toSpanSingleton F (V 0) A.one

end GNF

namespace CategoryTheory

open Quiver GradedLinearQuiver

namespace AInfinityCategory

variable {k : Type w} [CommRing k] {Q : GradedLinearQuiver.{w, u'} k}

/-- `e ∈ hom⁰(X, X)` is a strict unit of the object `X` of the A∞-category `A`:
`(-1)^{|a|} μ²(e, a) = a` for `a : W → X`, `μ²(a, e) = a` for `a : X → W`, and
`μ^d(a_d, …, e, …, a₁) = 0` whenever `e` is one of `d ≠ 2` inputs (for `d = 1`: `μ¹ e = 0`,
`e` is closed). Costello's unsigned `m₂(α ⊗ 1_A) = α` is the first law in Seidel's signs.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §7.1,
unnumbered.
Catalogue: qt-def-unital-a-category. -/
def IsStrictUnit (A : AInfinityCategory Q) (X : Q.Obj) (e : Q.homDeg X X 0) : Prop :=
  (∀ (W : Q.Obj) (n : ℤ) (a : Q.homDeg W X n),
      (n.negOnePow : ℤ) • A.mu2 ⟨n, a⟩ ⟨0, e⟩ = (a : Q.Hom W X)) ∧
    (∀ (W : Q.Obj) (n : ℤ) (a : Q.homDeg X W n), A.mu2 ⟨0, e⟩ ⟨n, a⟩ = (a : Q.Hom X W)) ∧
    ∀ {Y Z : Q.Obj} (p : Path Y X) (s : Path X Z), p.length + s.length ≠ 1 →
      A.μ ((p.cons ⟨0, e⟩).comp s) = 0

end AInfinityCategory

/-- A unital A∞-category: an A∞-category `D` with, for each object `X`, an element
`1_X ∈ Hom⁰(X, X)` that is a strict unit: closed, a two-sided unit for `m₂` (in Seidel's signs),
and killed by every `m_n` with `n ≠ 2` having `1_X` among its inputs.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §7.1,
unnumbered.
Catalogue: qt-def-unital-a-category. -/
structure UnitalAInfinityCategory {k : Type w} [CommRing k] (Q : GradedLinearQuiver.{w, u'} k)
    extends AInfinityCategory Q where
  /-- The unit `1_X ∈ Hom⁰(X, X)`. -/
  unit : ∀ X : Q.Obj, Q.homDeg X X 0
  /-- `1_X` is a strict unit. -/
  isStrictUnit : ∀ X : Q.Obj, toAInfinityCategory.IsStrictUnit X (unit X)

end CategoryTheory
