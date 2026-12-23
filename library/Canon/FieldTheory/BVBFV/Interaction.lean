/-
Interactions of BF-like theories.
-/
import Canon.FieldTheory.BVBFV.GradedWedge
import Canon.Manifold.DifferentialForm
import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# Interactions of BF-like theories

A BF-like theory on a manifold `M` of dimension `d = n + 1` has the fields `A^i` of total degree
one and `B_i` of total degree `d - 2`, `i` running over a basis of the coefficient space, and the
action `∫ B_i dA^i + ∫ V(A, B)` with `V` a polynomial in the fields without derivatives, of total
degree `d`, with differential forms as coefficients.

## Main definitions

* `BVBFV.Interaction n M ι`: such a polynomial, as a finite list of monomials.
* `BVBFV.Interaction.SatisfiesCME`: the classical master equation on closed manifolds.
* `BVBFV.Interaction.IsUnimodular`: the contraction of a short loop vanishes.
* `BVBFV.Interaction.bf`, `BVBFV.Interaction.splitChernSimons`: the two examples from Lie
  algebras.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

variable (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- The total degree of a field component: `1` for `A^i`, which is `Sum.inl i`, and `d - 2` for
`B_i`, which is `Sum.inr i`. -/
def fieldDegree {ι : Type*} : ι ⊕ ι → ℤ
  | Sum.inl _ => 1
  | Sum.inr _ => (n : ℤ) - 1

variable (ι : Type)

/-- An **interaction of a BF-like theory** with components indexed by `ι` on the manifold `M` of
dimension `d = n + 1`: a finite sum of monomials `c · φ₁ ⋯ φ_s` in the fields `A^i` (total degree
one) and `B_i` (total degree `d - 2`), without derivatives, with smooth closed differential forms
`c` as coefficients, each of total degree `d`, so that its top degree part has ghost number zero.

See more: cmr-perturbative-quantum-gauge p.48
Convention: `V` is polynomial in fields of shift `k = 1` (coefficients in degree zero); the master equation is separate, `SatisfiesCME`; the perturbation is scaled by a parameter `ε`, p.29, in which the states are series, and to first order in `ε` the master equation says that the coefficients are closed (constants for AKSZ, top forms for 2D Yang-Mills); a `V` with other coefficients can solve it for `ε = 1` and is left out: it violates the equation of p.59, see `interaction_tfae` and `mixedOrder_solves`; coefficients stand left of the fields, in listed order; monomials need not be symmetrised or distinct. -/
structure Interaction where
  /-- The monomials. -/
  Monomial : Type
  /-- There are finitely many monomials. -/
  [fintypeMonomial : Fintype Monomial]
  /-- The number of fields in a monomial. -/
  arity : Monomial → ℕ
  /-- The fields of a monomial, in order. -/
  field : (t : Monomial) → Fin (arity t) → ι ⊕ ι
  /-- The form degree of the coefficient. -/
  coeffDegree : Monomial → ℕ
  /-- The coefficient. -/
  coeff : (t : Monomial) → (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (coeffDegree t)]→L[ℝ] ℝ
  /-- The total degree is the dimension. -/
  degree_eq : ∀ t, (coeffDegree t : ℤ) + ∑ p, fieldDegree n (field t p) = (n : ℤ) + 1
  /-- The coefficients are smooth. -/
  isSmooth : ∀ [IsManifold (𝓡∂ (n + 1)) ∞ M], ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (coeff t)
  /-- The coefficients are closed. -/
  closed : ∀ [IsManifold (𝓡∂ (n + 1)) ∞ M], ∀ t, Manifold.extDeriv (𝓡∂ (n + 1)) (coeff t) = 0

instance {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    {ι : Type} (V : Interaction n M ι) : Fintype V.Monomial :=
  V.fintypeMonomial

variable {n M ι}

namespace Interaction

variable (V : Interaction n M ι)

/-- Degree and key of the coefficient and the fields of the monomial `t`, with the keys of the
fields given by `key`. -/
def termList (t : V.Monomial) (c : ℕ) (key : Fin (V.arity t) → ℕ) : List (ℤ × ℕ) :=
  ((V.coeffDegree t : ℤ), c) ::
    (List.finRange (V.arity t)).map fun p => (fieldDegree n (V.field t p), key p)

/-- The coefficient form of the monomial `t` at `x`, among the forms on the model space. -/
def coeffAt (t : V.Monomial) (x : M) : HomForm (EuclideanSpace ℝ (Fin (n + 1))) :=
  ⟨V.coeffDegree t, V.coeff t x⟩

variable [Fintype ι] [DecidableEq ι]

/-- The coefficient at the word `w` of the product `∂V/∂A^i · ∂V/∂B_i` of left derivatives, summed
over `i`, as a form evaluated at `x` on `v`: the sum over a derivative of each factor and over
the ways of matching the remaining fields with `w`, with Koszul signs. -/
def bracketCoefficient (w : List (ι ⊕ ι)) (x : M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ i : ι, ∑ s : V.Monomial, ∑ t : V.Monomial, ∑ a : Fin (V.arity s), ∑ b : Fin (V.arity t),
    ∑ σ : ({p // p ≠ a} ⊕ {p // p ≠ b}) → Fin w.length,
      if V.field s a = Sum.inl i ∧ V.field t b = Sum.inr i ∧ Function.Bijective σ ∧
          (∀ p, w.get (σ (Sum.inl p)) = V.field s p.1) ∧
          (∀ p, w.get (σ (Sum.inr p)) = V.field t p.1) then
        ((sortingSign (V.termList s 1 fun p => if p = a then 0 else 1) *
            sortingSign (V.termList t 1 fun p => if p = b then 0 else 1) *
            sortingSign (α := WithBot (Fin w.length))
              (((V.coeffDegree s : ℤ), ⊥) ::
                (List.finRange (V.arity s)).filterMap (fun p => if h : p ≠ a then
                    some (fieldDegree n (V.field s p),
                      ((σ (Sum.inl ⟨p, h⟩) : Fin w.length) : WithBot (Fin w.length))) else none) ++
                ((V.coeffDegree t : ℤ), ⊥) ::
                (List.finRange (V.arity t)).filterMap (fun p => if h : p ≠ b then
                    some (fieldDegree n (V.field t p),
                      ((σ (Sum.inr ⟨p, h⟩) : Fin w.length) : WithBot (Fin w.length))) else none)) :
            ℤˣ) : ℤ) * wedgeValue [V.coeffAt s x, V.coeffAt t x] v
      else 0

/-- The interaction satisfies the **classical master equation**: the action `∫ B dA + ε ∫ V` does so
on manifolds without boundary for every `ε`, that is, as the coefficients are closed,
`Σᵢ ∂V/∂A^i · ∂V/∂B_i` vanishes as a polynomial in the fields with forms as coefficients.

See more: cmr-perturbative-quantum-gauge p.59
Convention: both derivatives act from the left, with the Koszul rule; a right derivative changes all summands by one common sign. -/
def SatisfiesCME : Prop :=
  ∀ (w : List (ι ⊕ ι)) (x : M) (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
    V.bracketCoefficient w x v = 0

/-- The coefficient at the word `w` of `Σᵢ ∂²V/∂A^i∂B_i`, as a form evaluated at `x` on `v`: the
field derived by `A^i` stands first, then that by `B_i`, the coefficient and the fields of `w`. -/
def loopCoefficient (w : List (ι ⊕ ι)) (x : M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ i : ι, ∑ t : V.Monomial, ∑ a : Fin (V.arity t), ∑ b : Fin (V.arity t),
    ∑ σ : {p // p ≠ a ∧ p ≠ b} → Fin w.length,
      if V.field t a = Sum.inl i ∧ V.field t b = Sum.inr i ∧ Function.Bijective σ ∧
          (∀ p, w.get (σ p) = V.field t p.1) then
        ((sortingSign (α := WithBot (WithBot (WithBot (Fin w.length))))
            (((V.coeffDegree t : ℤ), WithBot.some (WithBot.some ⊥)) ::
              (List.finRange (V.arity t)).map fun p => (fieldDegree n (V.field t p),
                if h : p ≠ a ∧ p ≠ b then WithBot.some (WithBot.some (WithBot.some (σ ⟨p, h⟩)))
                else if p = a then ⊥ else WithBot.some ⊥)) : ℤˣ) : ℤ) *
          wedgeValue [V.coeffAt t x] v
      else 0

/-- The interaction is **unimodular**: the factor `Σᵢ ∂²V/∂A^i∂B_i` which a short loop, an edge
from a vertex to itself, puts into the weight of a graph vanishes, so that every Feynman graph
with a short loop contributes zero whatever form is assigned to such an edge.

See more: cmr-perturbative-quantum-gauge p.51
Convention: short loops are made harmless by the target alone; the other way out of the source, a vanishing Euler characteristic, is not used. -/
def IsUnimodular : Prop :=
  ∀ (w : List (ι ⊕ ι)) (x : M) (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
    V.loopCoefficient w x v = 0

end Interaction

/-- The constant function `c`, as a form of degree zero. -/
def constantForm (c : ℝ) (x : M) :
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin 0]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin 0) c

section examples

theorem isSmoothForm_constantForm [IsManifold (𝓡∂ (n + 1)) ∞ M] (c : ℝ) :
    Manifold.IsSmoothForm (𝓡∂ (n + 1)) (constantForm (n := n) (M := M) c) := by
  intro x₀
  have : Manifold.formInChartB (𝓡∂ (n + 1)) x₀ (constantForm (n := n) (M := M) c) =
      fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin 0) c := by
    funext z; ext v; rfl
  rw [this]; exact contDiffOn_const

theorem extDeriv_constantForm [IsManifold (𝓡∂ (n + 1)) ∞ M] (c : ℝ) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (constantForm (n := n) (M := M) c) = 0 := by
  funext x
  have : Manifold.formInChartB (𝓡∂ (n + 1)) x (constantForm (n := n) (M := M) c) =
      fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin 0) c := by
    funext z; ext v; rfl
  simp only [Manifold.extDeriv, this, Pi.zero_apply]
  simp [extDerivWithin]
  ext v
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rfl

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]

namespace Interaction

variable (n M) in
/-- The interaction `½ ⟨B, [A, A]⟩` of **non-abelian BF theory** of the Lie algebra `𝔤`, written
in a basis `b`: the sum of `½ f^a_{jk} B_a A^j A^k` with `[b_j, b_k] = f^a_{jk} b_a`.

See more: cmr-perturbative-quantum-gauge p.48
See more: cmr-perturbative-quantum-gauge p.67 -/
def bf (b : Module.Basis ι ℝ 𝔤) : Interaction n M ι where
  Monomial := ι × ι × ι
  fintypeMonomial := inferInstance
  arity _ := 3
  field t := ![Sum.inr t.1, Sum.inl t.2.1, Sum.inl t.2.2]
  coeffDegree _ := 0
  coeff t := constantForm (2⁻¹ * b.repr ⁅b t.2.1, b t.2.2⁆ t.1)
  degree_eq t := by simp [Fin.sum_univ_three, fieldDegree]
  isSmooth _ := isSmoothForm_constantForm _
  closed _ := extDeriv_constantForm _

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]

variable (M) in
/-- The interaction `⅙ (A, [A, A])` of **split Chern–Simons theory** in dimension three, for a
Lie algebra `𝔤` with the pairing `B` and a basis `e` adapted to a splitting `𝔤 = V ⊕ W` into
isotropic subspaces: the field is `Σ e_{inl i} A^i + Σ e_{inr i} B_i`, meant for `B` invariant,
symmetric, zero on `V` and on `W` and with `B (e (inl i)) (e (inr j)) = δᵢⱼ`.

See more: cmr-perturbative-quantum-gauge p.48
Convention: the formula is defined for any bilinear form and basis; the conditions on them are hypotheses of the statements that use it. -/
def splitChernSimons (B : LinearMap.BilinForm ℝ 𝔤) (e : Module.Basis (ι ⊕ ι) ℝ 𝔤) :
    Interaction 2 M ι where
  Monomial := (ι ⊕ ι) × (ι ⊕ ι) × (ι ⊕ ι)
  fintypeMonomial := inferInstance
  arity _ := 3
  field t := ![t.1, t.2.1, t.2.2]
  coeffDegree _ := 0
  coeff t := constantForm (6⁻¹ * B (e t.1) ⁅e t.2.1, e t.2.2⁆)
  degree_eq t := by
    have h : ∀ a : ι ⊕ ι, fieldDegree 2 a = 1 := by rintro (_ | _) <;> rfl
    simp [h]
  isSmooth _ := isSmoothForm_constantForm _
  closed _ := extDeriv_constantForm _

end Interaction

end examples

end BVBFV
