/-
The trigonometric r-matrix of a Belavin–Drinfeld triple.
-/
import Canon.Algebra.Lie.BelavinDrinfeld.Constant
import Canon.Algebra.Lie.YangBaxter.Spectral
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.ZMod.Basic

/-!
# Trigonometric r-matrices of Belavin–Drinfeld triples

For the trigonometric solutions of the classical Yang–Baxter equation that come from the extended
Dynkin diagram, the labels of a triple are the simple roots and minus the highest root, the Lie
algebra is graded by heights modulo the Coxeter number, and the iterates of the isomorphism attached
to the triple give the non-standard terms. The further solutions that come from twisted diagrams,
those of a nontrivial automorphism of the Dynkin diagram, are `FurtherNotions.coxeterRMatrix`, in the
file `Trigonometric/Twisted.lean`.

## Main definitions

* `LieAlgebra.BelavinDrinfeld.extendedSimpleRoot`: the labels of the extended diagram.
* `LieAlgebra.BelavinDrinfeld.coxeterCasimir`: the graded components `t_j` of the Casimir tensor.
* `LieAlgebra.BelavinDrinfeld.IsTripleIsomorphism`: the isomorphism attached to a triple.
* `LieAlgebra.BelavinDrinfeld.trigonometricRMatrix`: the solution.
* `LieAlgebra.IsHolomorphicallyEquivalent`: equivalence of solutions.
-/

noncomputable section

open TensorProduct Module

namespace LieAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- Two maps to `g ⊗ g` are **holomorphically equivalent** when there are nonzero `λ`, `μ` and a
holomorphic family `φ` of automorphisms of `g` with `r'(u - v) = λ (φ u ⊗ φ v)(r (μ (u - v)))`
for all `u`, `v` at which both sides are regular. This is symmetric
(`LieAlgebra.IsHolomorphicallyEquivalent.symm`), and transitive through a meromorphic map
(`LieAlgebra.IsHolomorphicallyEquivalent.trans`). A meromorphic map equivalent to a solution of the
classical Yang–Baxter equation is a solution as well
(`SharedLemmas.Trigonometric.isDifferenceYangBaxterSolution_of_isHolomorphicallyEquivalent`). For
meromorphic maps it is enough that for every `v` both sides agree as meromorphic maps of `u`
(`LieAlgebra.isHolomorphicallyEquivalent_iff_eventuallyEq`).

See more: Abedin, Burban, Algebraic geometry of Lie bialgebras defined by solutions of the classical
Yang-Baxter equation, arXiv:2012.05678, eqs. (38)–(39), and §6.4 (after Belavin, Drinfeld, 1982)
Convention: the usual definition compares meromorphic maps, for which the points where both sides are regular are all but isolated ones; values elsewhere play no role, so nothing is required when there are no such points.
-/
def IsHolomorphicallyEquivalent (r r' : ℂ → g ⊗[ℂ] g) : Prop :=
  ∃ (c μ : ℂ) (φ : ℂ → g ≃ₗ⁅ℂ⁆ g), c ≠ 0 ∧ μ ≠ 0 ∧
    (∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u => ξ (φ u x)) ∧
    ∀ u v : ℂ, IsRegularAt r' (u - v) → IsRegularAt r (μ * (u - v)) →
      r' (u - v) = c • TensorProduct.map (φ u : g →ₗ[ℂ] g) (φ v : g →ₗ[ℂ] g) (r (μ * (u - v)))

namespace BelavinDrinfeld

variable [FiniteDimensional ℂ g] (B : LinearMap.BilinForm ℂ g) {H : LieSubalgebra ℂ g}
  [H.IsCartanSubalgebra]

section Grading

variable [IsKilling ℂ g]

open Classical in
/-- For vectors `e` indexed by roots, the sum of `e_α ⊗ e_{-α}` over the roots of height congruent
to `j` modulo `h`, plus, when `j` is congruent to `0`, the Casimir tensor of the restriction of
`B` to `H`.  For normalised root vectors of an invariant nondegenerate form and the Coxeter number
`h` it is the component `t_j` of the Casimir tensor in `g_j ⊗ g_{-j}`, where `g_j` collects the
root spaces of height congruent to `j`, with `H` in `g_0`: a family is the family of these tensors
exactly if its members lie in `g_j ⊗ g_{-j}`, with `g_j` the eigenspaces of the Coxeter
automorphism, and add up to the Casimir tensor
(`LieAlgebra.BelavinDrinfeld.forall_eq_coxeterCasimir_iff`).

See more: Abedin, Burban, Algebraic geometry of Lie bialgebras defined by solutions of the classical
Yang-Baxter equation, arXiv:2012.05678, Corollary 3.3 and §6.4 (after Belavin, Drinfeld, 1982)
Convention: a generalisation of t_j by its formula. Source domain: B invariant symmetric nondegenerate, e root vectors with B(e_α, e_{-α}) = 1, h the Coxeter number; every such e gives t_j. Off it any e, B and h give the formula only, and h = 0 collects the roots of height exactly j.
-/
def coxeterCasimir (b : (IsKilling.rootSystem H).Base) (e : Dual ℂ H → g) (h : ℕ) (j : ZMod h) :
    g ⊗[ℂ] g :=
  (if j = 0 then
      TensorProduct.map (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) (cartanCasimir B H) else 0) +
    ∑ β : H.root, if (b.height β : ZMod h) = j then
      e ((IsKilling.rootSystem H).root β) ⊗ₜ[ℂ] e (-(IsKilling.rootSystem H).root β) else 0

end Grading

variable [IsSimple ℂ g]

/-- The labelled roots of the extended diagram of a simple Lie algebra: the simple roots of a base
and, for the extra label `none`, minus the highest root `θ`.  A base has exactly one root of
greatest height, the highest root (`LieAlgebra.IsKilling.existsUnique_forall_height_le`), so the
value depends on the base alone.  They are the simple weights of a Coxeter automorphism
(`FurtherNotions.simpleWeights_eq_range`), and those of every Coxeter automorphism whose fixed points
are a Cartan subalgebra are of this form
(`FurtherNotions.IsCoxeterAutomorphism.exists_simpleWeights_eq_range`).

See more: Abedin, Burban, Algebraic geometry of Lie bialgebras defined by solutions of the classical
Yang-Baxter equation, arXiv:2012.05678, Corollary 3.3 and §6.4 (after Belavin, Drinfeld, 1982)
Convention: the highest root is an argument together with the proof that its height is greatest; a simple algebra has exactly one such root.
-/
def extendedSimpleRoot (b : (IsKilling.rootSystem H).Base) (θ : H.root)
    (_hθ : ∀ β : H.root, b.height β ≤ b.height θ) (o : Option b.support) : Dual ℂ H :=
  o.elim (-(IsKilling.rootSystem H).root θ) (simpleRoot b)

variable {B} {b : (IsKilling.rootSystem H).Base} {θ : H.root}

/-- Membership in `Δ₁`, the roots that are combinations with natural coefficients of the extended
simple roots whose labels are in `Γ`; `Γ` is the first set `Γ₁` of a triple. When `Γ` misses a
label, as `Γ₁` does, these are the roots of the subalgebra that the root spaces of the labels in `Γ`
generate (`LieAlgebra.BelavinDrinfeld.isSourceRoot_iff_exists_mem`).

See more: Abedin, Burban, Algebraic geometry of Lie bialgebras defined by solutions of the classical
Yang-Baxter equation, arXiv:2012.05678, Corollary 3.3 and §6.4 (after Belavin, Drinfeld, 1982)
Convention: Γ may be any set of labels, the usual choice being Γ₁ of a triple, and the set reads nothing else of a triple; only natural coefficients are meant, as in the usual trigonometric formula, so for independent Γ the negatives of its members are not members.
-/
def IsSourceRoot (hθ : ∀ β : H.root, b.height β ≤ b.height θ) (Γ : Finset (Option b.support))
    (x : Dual ℂ H) : Prop :=
  (∃ β : H.root, x = (IsKilling.rootSystem H).root β) ∧
    ∃ c : Γ → ℕ, x = ∑ γ, c γ • extendedSimpleRoot b θ hθ γ

variable {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
variable (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ))

/-- The isomorphism attached to a triple and generators of the labels: the form is invariant and
nondegenerate, `E γ` and `F γ` lie in the root spaces of `γ` and `-γ` and pair to `1`, and `ϑ`
carries the subalgebra of `Γ₁` onto that of `Γ₂` with `E γ` sent to `E (T γ)` and `F γ` to
`F (T γ)`. A triple and such generators have exactly one attached isomorphism
(`LieAlgebra.BelavinDrinfeld.existsUnique_isTripleIsomorphism`).

See more: Abedin, Burban, Algebraic geometry of Lie bialgebras defined by solutions of the classical
Yang-Baxter equation, arXiv:2012.05678, Corollary 3.3 and §6.4 (after Belavin, Drinfeld, 1982)
Convention: false when B is degenerate or not invariant, or E, F are not normalised generators of the root spaces of the labels, all outside the usual setting.
-/
def IsTripleIsomorphism (E F : Option b.support → g)
    (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
      rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) : Prop :=
  B.Nondegenerate ∧ B.lieInvariant g ∧
    (∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
      F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1) ∧
    ∀ γ : T.source,
      (∃ hE : E γ ∈ rootSubalgebra (extendedSimpleRoot b θ hθ) T.source,
        (ϑ ⟨_, hE⟩ : g) = E (T.map γ)) ∧
      ∃ hF : F γ ∈ rootSubalgebra (extendedSimpleRoot b θ hθ) T.source,
        (ϑ ⟨_, hF⟩ : g) = F (T.map γ)

open Classical in
/-- The iterates of an isomorphism between two subalgebras as maps on `g`, with the value `0`
once the subalgebra of the domain has been left. -/
def iterateOn {L₁ L₂ : LieSubalgebra ℂ g} (ϑ : L₁ ≃ₗ⁅ℂ⁆ L₂) (k : ℕ) : g → g :=
  (fun x => if hx : x ∈ L₁ then (ϑ ⟨x, hx⟩ : g) else 0)^[k]

/-- The **trigonometric r-matrix** of a triple of the extended diagram, the isomorphism `ϑ`, root
vectors `e` and a Cartan part `r₀`: `r₀`, plus `(exp u - 1)⁻¹ ∑ exp (j u / h) t_j` over `0 ≤ j < h`,
plus, for `k ≥ 1` and roots `α` of `Δ₁` with `T^i α` in `Δ₁` for all `i < k`, the antisymmetrised
terms in `e_{-α}` and `ϑ^k e_α` weighted by `exp (∓ d(α) u / h)`.  Here `h` is one more than the
height of the highest root `θ` and `d(α)` is the sum of the coefficients of `α` on `Γ₁`.  It is the
standard solution when `e` are normalised root vectors, `ϑ` is the isomorphism of the triple and
`r₀` is compatible with it.  It is then a nondegenerate trigonometric solution of the classical
Yang–Baxter equation (`LieAlgebra.BelavinDrinfeld.trigonometricRMatrix_isSolution`), and it does not
depend on the normalised root vectors
(`LieAlgebra.BelavinDrinfeld.trigonometricRMatrix_independent`).

Convention: for the identity diagram automorphism alone; the other families are coxeterRMatrix. Generalised by formula to any e, ϑ, r₀, a root once per coefficient vector; the standard formula has e normalised, ϑ the triple's, r₀ compatible. Infinite sums, ϑ off its domain and (exp u - 1)⁻¹ at its poles read 0.

There is one family of solutions for each automorphism `σ` of the Dynkin diagram: they are
`FurtherNotions.coxeterRMatrix`.  This is the family of `σ = 1`, written with root vectors, and it
agrees with that one by `FurtherNotions.exists_coxeterRMatrix_eq_trigonometricRMatrix`.  Other families
contain solutions that are not equivalent to one of these.

See more: Abedin, Burban, Algebraic geometry of Lie bialgebras defined by solutions of the classical
Yang-Baxter equation, arXiv:2012.05678, Corollary 3.3 and §6.4 (after Belavin, Drinfeld, 1982) -/
def trigonometricRMatrix (e : Dual ℂ H → g)
    (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
      rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) (r₀ : H ⊗[ℂ] H) (u : ℂ) : g ⊗[ℂ] g :=
  let h : ℕ := (b.height θ).toNat + 1
  let root (c : T.source → ℕ) : Dual ℂ H := ∑ γ, c γ • extendedSimpleRoot b θ hθ γ
  let d (c : T.source → ℕ) : ℂ := ∑ γ, (c γ : ℂ)
  TensorProduct.map (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) r₀ +
    (Complex.exp u - 1)⁻¹ •
      ∑ j ∈ Finset.range h, Complex.exp (j * u / h) • coxeterCasimir B b e h (j : ZMod h) +
    ∑ᶠ p ∈ {p : ℕ × (T.source → ℕ) | 1 ≤ p.1 ∧ (∃ β : H.root,
        root p.2 = (IsKilling.rootSystem H).root β) ∧
        ∀ i < p.1, ∃ x, T.MapsPow i (root p.2) x ∧ IsSourceRoot hθ T.source x},
      (Complex.exp (-(d p.2 * u / h)) • (e (-root p.2) ⊗ₜ[ℂ] iterateOn ϑ p.1 (e (root p.2))) -
        Complex.exp (d p.2 * u / h) • (iterateOn ϑ p.1 (e (root p.2)) ⊗ₜ[ℂ] e (-root p.2)))

end BelavinDrinfeld

end LieAlgebra

end
