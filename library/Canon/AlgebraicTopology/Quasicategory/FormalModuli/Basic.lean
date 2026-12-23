import Canon.AlgebraicTopology.HigherStack.Basic
import Canon.AlgebraicTopology.Quasicategory.DGAlgebra
import Canon.AlgebraicTopology.Quasicategory.Stable.Ind
import Canon.AlgebraicTopology.Spectrum.Excisive

universe u

open CategoryTheory Limits MonoidalClosed Simplicial Topology SSet

namespace Topology

variable (n : ℤ) (X : Type u) [TopologicalSpace X]

/-- `X` is `n`-connective (classically `(n-1)`-connected): for `n ≥ 0` it is nonempty and
`π_i(X, x)` is trivial for all `i < n` and every `x`; every space is `n`-connective for `n < 0`.
See more: Lurie, Higher Algebra, p. 12, prose (Notation and Terminology).
See more: Lurie, Higher Algebra, §Notation and Terminology, unnumbered.
Catalogue: ht-def-n-connective-space-n-connective-map. -/
def IsConnective : Prop :=
  n < 0 ∨ Nonempty X ∧ ∀ i : ℕ, (i : ℤ) < n → ∀ x : X, Subsingleton (π_ i X x)

/-- `X` is `n`-truncated (`n ≥ -2`; `n < -2` is read as `-2`): `π_i(X, x)` is trivial for every
`i > n` and every `x`, and `X` is nonempty when `n = -2` (weakly contractible).
See more: Lurie, Higher Algebra, p. 12, prose (Notation and Terminology).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.8.1, unnumbered.
See more: Lurie, Higher topos theory, Terminology, unnumbered.
See more: Lurie, On the classification of topological field theories, Definition 1.3.3.
See more: Lurie, On the classification of topological field theories, Definition 3.5.2.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §3.1, p. 10.
See more: Lurie, Higher Algebra, §Notation and Terminology, unnumbered.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. xxiii, prose.
See more: Teleman, Five lectures on topological field theory, §3.11, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.8.1.
Catalogue: ht-def-n-truncated-space. -/
def IsTruncated : Prop :=
  (∀ i : ℕ, n < i → ∀ x : X, Subsingleton (π_ i X x)) ∧ (n ≤ -2 → Nonempty X)

end Topology

namespace ContinuousMap

variable {X' X Y' Y : Type u} [TopologicalSpace X'] [TopologicalSpace X]
  [TopologicalSpace Y'] [TopologicalSpace Y] {t : C(X', Y')} {l : C(X', X)}
  {r : C(Y', Y)} {b : C(X, Y)}

/-- `f : X → Y` is `n`-connective if every homotopy fibre `{(x, γ) : γ(0) = f x, γ(1) = y}` is.
See more: Lurie, Higher Algebra, p. 12, prose (Notation and Terminology).
See more: Lurie, Higher Algebra, §Notation and Terminology, unnumbered.
Catalogue: ht-def-n-connective-space-n-connective-map. -/
def IsHomotopyFiberConnective (n : ℤ) (f : C(X, Y)) : Prop :=
  ∀ y : Y, Topology.IsConnective n {q : X × C(unitInterval, Y) // q.2 0 = f q.1 ∧ q.2 1 = y}

/-- Gap map `X' → X ×ʰ_Y Y' = {(x, γ, y') : γ : b x ⇝ r y'}`, `x' ↦ (l x', H(·, x'), t x')`.
See more: Lurie, DAG X: Formal moduli problems, Definition 5.1.1.
Catalogue: ht-def-n-cartesian-square. -/
def Homotopy.gap (H : (b.comp l).Homotopy (r.comp t)) :
    C(X', {q : X × C(unitInterval, Y) × Y' // q.2.1 0 = b q.1 ∧ q.2.1 1 = r q.2.2}) where
  toFun x' := ⟨(l x', (H.toContinuousMap.comp prodSwap).curry x', t x'),
    by simp only [ContinuousMap.curry_apply, ContinuousMap.comp_apply, prodSwap_apply,
      Homotopy.coe_toContinuousMap, Homotopy.apply_zero],
    by simp only [ContinuousMap.curry_apply, ContinuousMap.comp_apply, prodSwap_apply,
      Homotopy.coe_toContinuousMap, Homotopy.apply_one]⟩
  continuous_toFun := (l.continuous.prodMk ((ContinuousMap.continuous _).prodMk
    t.continuous)).subtype_mk _

/-- The square `b ∘ l ≃ r ∘ t` (via `H`) is `n`-Cartesian if its gap map is `n`-truncated.
See more: Lurie, DAG X: Formal moduli problems, Definition 5.1.1.
Catalogue: ht-def-n-cartesian-square. -/
def Homotopy.IsCartesian (n : ℤ) (H : (b.comp l).Homotopy (r.comp t)) : Prop :=
  H.gap.IsTruncated n

end ContinuousMap

/-- The reflection `L0 : Fun(S^fin_*, S) → Sp` onto `Sp = Exc_*(S^fin_*, S)`
(`SSet.excSpectrumObjects`), the strongly excisive functors (excisive, carrying the initial object
`∗` to a final object), along its full inclusion `ι`: a unit `F → ι (L0 F)`, natural in `F`
(`ι (L0 f) ∘ η_F ≃ η_G ∘ f` for each edge `f : F → G`, through a common composite), through which
each `F → ι E` factors uniquely up to homotopy; so `L0` is the left adjoint of `ι`.
See more: Lurie, DAG X: Formal moduli problems, p. 141, prose following Theorem 5.1.9.
Catalogue: ht-con-the-spectrum-l0-x-e-associated-to-a-functor-x-sm-s. -/
structure SSet.SpectrumReflection where
  /-- The reflection `L0 : Fun(S^fin_*, S) → Sp`. -/
  L0 : (ihom (pointedFiniteSpaces.{u} : SSet.{u + 1})).obj (spaces.{u} : SSet.{u + 1}) ⟶
    (excSpectrumObjects.{u} spaces.{u} : SSet.{u + 1})
  /-- The unit `η_F : F → ι (L0 F)`. -/
  unit (F : ((ihom (pointedFiniteSpaces.{u} : SSet.{u + 1})).obj spaces.{u}) _⦋0⦌) :
    Edge F ((excSpectrumObjects spaces).ι.app _ (L0.app _ F))
  /-- Naturality: `η_G ∘ f` and `ι (L0 f) ∘ η_F` have a common composite `h`. -/
  unit_natural {F G : ((ihom (pointedFiniteSpaces.{u} : SSet.{u + 1})).obj spaces.{u}) _⦋0⦌}
    (f : Edge F G) :
    ∃ h : Edge F ((excSpectrumObjects spaces).ι.app _ (L0.app _ G)),
      Nonempty (Edge.CompStruct f (unit G) h) ∧
        Nonempty (Edge.CompStruct (unit F) ((f.map L0).map (excSpectrumObjects spaces).ι) h)
  /-- Every `φ : F → ι E` factors as `ι ψ ∘ η_F`. -/
  exists_lift {F} {E} (φ : Edge F ((excSpectrumObjects spaces).ι.app _ E)) :
    ∃ ψ : Edge (L0.app _ F) E,
      Nonempty (Edge.CompStruct (unit F) (ψ.map (excSpectrumObjects spaces).ι) φ)
  /-- The factorisation `ψ` is unique up to homotopy. -/
  lift_unique {F} {E} {φ : Edge F ((excSpectrumObjects spaces).ι.app _ E)}
    (ψ ψ' : Edge (L0.app _ F) E) :
    Nonempty (Edge.CompStruct (unit F) (ψ.map (excSpectrumObjects spaces).ι) φ) →
      Nonempty (Edge.CompStruct (unit F) (ψ'.map (excSpectrumObjects spaces).ι) φ) →
      Nonempty (Edge.CompStruct ψ (Edge.id E) ψ')

/-- The edge `{0} ⊆ {0, 1}` of the square `□² = N(P(Fin 2))`, as a map `Δ¹ → □²`.
See more: Lurie, DAG X: Formal moduli problems, Notation 4.0.5.
Catalogue: ht-not-the-augmentation-ideal-functor-m. -/
noncomputable def SSet.squareEdgeIncl : Δ[1] ⟶ (cube 2 : SSet.{u}) :=
  yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE
    (show (⟨{0}⟩ : ULift.{u} (Finset (Fin 2))) ≤ ⟨Finset.univ⟩ from Finset.subset_univ _)))

/-- Fibres of a family `e : X → Fun(Δ¹, M)` of edges `a → b`, functorial in `X`: squares
`q : X → Fun(□², M)`, each cartesian with `q({1})` a zero object and edge `{0} ⊆ {0, 1}` equal to
`e`, so that `q(∅) = fib(a → b)`.
See more: Lurie, DAG X: Formal moduli problems, Notation 4.0.5.
Catalogue: ht-not-the-augmentation-ideal-functor-m. -/
structure SSet.FiberSquares {X M : SSet.{u}} (e : X ⟶ (ihom Δ[1]).obj M) where
  /-- The squares `q : X → Fun(□², M)`. -/
  square : X ⟶ (ihom (cube 2)).obj M
  /-- The edge `{0} ⊆ {0, 1}` of the squares is `e`, as an equation of simplicial maps. -/
  edge_eq : square ≫ (pre squareEdgeIncl).app M = e
  /-- Each square `q_x` is cartesian with the corner `{1}` a zero object. -/
  isFiber (x : X _⦋0⦌) : IsCartesianCube (homOfVertex (square.app _ x)) ∧
    IsZeroVertex M ((homOfVertex (square.app _ x)).app _ (nerveEquiv.symm ⟨{1}⟩))

/-- The fibre functor `X → M`, `x ↦ q_x(∅)`, of a family of fibre squares.
See more: Lurie, DAG X: Formal moduli problems, Notation 4.0.5.
Catalogue: ht-not-the-augmentation-ideal-functor-m. -/
noncomputable def SSet.FiberSquares.fiber {X M : SSet.{u}} {e : X ⟶ (ihom Δ[1]).obj M}
    (q : FiberSquares e) : X ⟶ M :=
  q.square ≫ evalAt M (nerveEquiv.symm ⟨∅⟩)
