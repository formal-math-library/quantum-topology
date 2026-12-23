/-
BF-like theories.
-/
import Canon.FieldTheory.BVBFV.Interaction

/-!
# BF-like theories

A BF-like theory on a manifold `M` of dimension `d = n + 1` deforms copies of abelian BF theory.  Its
fields are `A^i` in `Ω(M)[k i]` and `B_i` in `Ω(M)[d - 1 - k i]`, and its action is
`∑ ∫ B_i dA^i + ∫ V(A, B)` with a polynomial `V` in the fields without derivatives, such that the
action solves the classical master equation.

## Main definitions

* `BVBFV.BFLikeTheory n M k`: a theory with the shifts `k`.
* `BVBFV.BFLikeTheory.IsUnimodular`: the contraction of a short loop vanishes.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

variable {n : ℕ} {ι : Type}

/-- The total degree of a field for the shifts `k` in dimension `d = n + 1`: `k i` for `A^i`, which
is `Sum.inl i`, and `d - 1 - k i` for `B_i`, which is `Sum.inr i`. -/
def shiftedDegree (n : ℕ) (k : ι → ℤ) : ι ⊕ ι → ℤ
  | Sum.inl i => k i
  | Sum.inr i => n - k i

open Classical in
/-- The coefficient at the word `w` of `∑ᵢ (-1) ^ (d k i) ∂V/∂A^i · ∂V/∂B_i`, a form evaluated on
`v`, for the polynomial `V` with the monomials `c t · field t 0 ⋯ field t (arity t - 1)` at a point.
The derivatives act from the left, `σ` matches the remaining fields with `w`, and all signs are
Koszul signs. -/
def masterCoefficient {T : Type} [Fintype T] (k : ι → ℤ) (arity : T → ℕ)
    (field : (t : T) → Fin (arity t) → ι ⊕ ι) (c : T → HomForm (EuclideanSpace ℝ (Fin (n + 1))))
    (w : List (ι ⊕ ι)) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ s : T, ∑ t : T, ∑ a : Fin (arity s), ∑ b : Fin (arity t),
    ∑ σ : ({p // p ≠ a} ⊕ {p // p ≠ b}) → Fin w.length,
      if (∃ i, field s a = Sum.inl i ∧ field t b = Sum.inr i) ∧ Function.Bijective σ ∧
          (∀ p, w.get (σ (Sum.inl p)) = field s p.1) ∧
          (∀ p, w.get (σ (Sum.inr p)) = field t p.1) then
        ((((n + 1) * shiftedDegree n k (field s a)).negOnePow *
            sortingSign ((((c s).1 : ℤ), 1) :: (List.finRange (arity s)).map fun p =>
              (shiftedDegree n k (field s p), if p = a then 0 else 1)) *
            sortingSign ((((c t).1 : ℤ), 1) :: (List.finRange (arity t)).map fun p =>
              (shiftedDegree n k (field t p), if p = b then 0 else 1)) *
            sortingSign (α := WithBot (Fin w.length))
              ((((c s).1 : ℤ), ⊥) ::
                (List.finRange (arity s)).filterMap (fun p => if h : p ≠ a then
                    some (shiftedDegree n k (field s p),
                      ((σ (Sum.inl ⟨p, h⟩) : Fin w.length) : WithBot (Fin w.length))) else none) ++
                (((c t).1 : ℤ), ⊥) ::
                (List.finRange (arity t)).filterMap (fun p => if h : p ≠ b then
                    some (shiftedDegree n k (field t p),
                      ((σ (Sum.inr ⟨p, h⟩) : Fin w.length) : WithBot (Fin w.length))) else none)) :
            ℤˣ) : ℤ) * wedgeValue [c s, c t] v
      else 0

variable (n) (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- A **BF-like theory** on the manifold `M` of dimension `d = n + 1`, with fields `A^i` in
`Ω(M)[k i]` and `B_i` in `Ω(M)[d - 1 - k i]`: a polynomial `V` in the fields without derivatives, of
total degree `d`, with forms on `M` as coefficients, such that the action
`∑ ∫ B_i dA^i + ε ∫ V(A, B)` solves the classical master equation on manifolds without boundary for
every value of the parameter `ε` of the perturbation.

See more: cmr-perturbative-quantum-gauge p.48
Convention: the perturbation is scaled by a parameter `ε`, p.29, so that the master equation holds in each order of `ε`: the coefficients of `V` are closed (constants for AKSZ theories, top forms else) and the equation of p.59 holds; `V` is polynomial, a finite list of monomials, which need be neither distinct nor symmetrised; the graded coefficient space is given by the shifts `k` of a basis, as on p.47. -/
structure BFLikeTheory [IsManifold (𝓡∂ (n + 1)) ∞ M] (k : ι → ℤ) where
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
  /-- The coefficient, which stands on the left of the fields. -/
  coeff : (t : Monomial) → (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (coeffDegree t)]→L[ℝ] ℝ
  /-- The total degree is the dimension. -/
  degree_eq : ∀ t, (coeffDegree t : ℤ) + ∑ p, shiftedDegree n k (field t p) = (n : ℤ) + 1
  /-- The coefficients are smooth. -/
  isSmooth : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (coeff t)
  /-- The classical master equation to first order in `ε`: the coefficients are closed. -/
  closed : ∀ t, Manifold.extDeriv (𝓡∂ (n + 1)) (coeff t) = 0
  /-- The classical master equation to second order in `ε`:
  `∑ᵢ (-1) ^ (d k i) ∂V/∂A^i · ∂V/∂B_i = 0`. -/
  masterEquation : ∀ (w : List (ι ⊕ ι)) (x : M) (q : ℕ)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
    masterCoefficient k arity field (fun t => ⟨coeffDegree t, coeff t x⟩) w v = 0

variable {n M} [IsManifold (𝓡∂ (n + 1)) ∞ M]

instance {k : ι → ℤ} (V : BFLikeTheory n M k) : Fintype V.Monomial :=
  V.fintypeMonomial

namespace BFLikeTheory

variable {k : ι → ℤ} (V : BFLikeTheory n M k)

/-- The coefficient of the monomial `t` at `x`, among the forms on the model space. -/
def coeffAt (t : V.Monomial) (x : M) : HomForm (EuclideanSpace ℝ (Fin (n + 1))) :=
  ⟨V.coeffDegree t, V.coeff t x⟩

open Classical in
/-- The **contraction of a short loop**, `∑ᵢ (-1) ^ (d k i) ∂²V/∂A^i∂B_i`, by which the vertex of an
edge from it to itself enters the weight of a graph: its coefficient at the word `w` of the other
fields, a form evaluated at `x` on `v`.  The field `A^i` is moved to the front and `B_i` behind it,
and `σ` matches the others with `w`, all with Koszul signs.

See more: cmr-perturbative-quantum-gauge p.51
Convention: the sign `(-1) ^ (d k i)` is that of the propagator for the shift `k i`, p.37. -/
def loopCoefficient (w : List (ι ⊕ ι)) (x : M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ t : V.Monomial, ∑ a : Fin (V.arity t), ∑ b : Fin (V.arity t),
    ∑ σ : {p // p ≠ a ∧ p ≠ b} → Fin w.length,
      if (∃ i, V.field t a = Sum.inl i ∧ V.field t b = Sum.inr i) ∧ Function.Bijective σ ∧
          (∀ p, w.get (σ p) = V.field t p.1) then
        ((((n + 1) * shiftedDegree n k (V.field t a)).negOnePow *
          sortingSign (α := WithBot (WithBot (WithBot (Fin w.length))))
            (((V.coeffDegree t : ℤ), WithBot.some (WithBot.some ⊥)) ::
              (List.finRange (V.arity t)).map fun p => (shiftedDegree n k (V.field t p),
                if h : p ≠ a ∧ p ≠ b then WithBot.some (WithBot.some (WithBot.some (σ ⟨p, h⟩)))
                else if p = a then ⊥ else WithBot.some ⊥)) : ℤˣ) : ℤ) *
          wedgeValue [V.coeffAt t x] v
      else 0

/-- The theory is **unimodular**: the contraction of a short loop vanishes, so that every Feynman
graph with one contributes zero, whatever form is assigned to its edge.

See more: cmr-perturbative-quantum-gauge p.51
Convention: the condition on the target; the other way out of the source, a vanishing Euler characteristic, is no part of it. -/
def IsUnimodular : Prop :=
  ∀ (w : List (ι ⊕ ι)) (x : M) (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
    V.loopCoefficient w x v = 0

end BFLikeTheory

end BVBFV
