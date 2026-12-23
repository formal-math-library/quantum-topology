/-
The state obtained by integrating out the boundary fields on a seam.
-/
import Canon.FieldTheory.BVBFV.BoundaryGluing
import Canon.FieldTheory.BVBFV.RegularFunctional

/-!
# Pairing states along a seam

The states of two pieces are paired along the seam `Σ`, oriented as boundary of the first, by the
Gaussian integral against `exp ((i/ħ) (-1) ^ d ∫_Σ 𝔹 𝔸)`.  Its two-point value is
`ν = iħ (-1) ^ d` times the inverse of the pairing of forms on `Σ`, so it contracts the dependence
of the first state on `𝔹` at the seam with that of the second on `𝔸`: if, as a function of the
seam fields `β₁, …, β_k`, the first is `∑ c ∫β₁ ∧ J₁ ⋯ ∫β_k ∧ J_k`, the forms `J` are inserted in
the second.

## Main definitions

* `BVBFV.IsSeamContraction G ħ f₁ f₂ a c z`: the value of the contraction on given outer fields.
* `BVBFV.IsSeamPairing G ħ f₁ f₂ f`: the function obtained by pairing two functions.
* `BVBFV.IsGluedState G ħ Ψ₁ Ψ₂ Ψ`: the glued half-density.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n}

/-- The fields on which the glued state depends before reduction: the residual fields of both
pieces and the boundary fields of the glued manifold.

See more: cmr-perturbative-quantum-gauge p.43
Convention: the product `V₁ × V₂` times the boundary fields of the glued manifold. -/
abbrev gluedFields (_G : BoundaryGluing P₁ P₂ P) : GradedSpace.{0} :=
  (GradedSpace.ofDegrees (PairResidual P₁ P₂)).prod (boundaryFields P)

/-- A form given on each of two manifolds, as a form on their disjoint union. -/
def sumForm {q : ℕ} (β₁ : (x : P₁.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ)
    (β₂ : (x : P₂.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) :
    (x : P₁.N ⊕ P₂.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ
  | Sum.inl y => (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from β₁ y)
  | Sum.inr y => (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from β₂ y)

/-- The vectors `x₁` and `x₂` are the restrictions to the two pieces of a vector `x` of the glued
fields: the components for residual fields, and forms vanishing on the seam that pull back to the
form for boundary fields. -/
def IsFieldRestriction (G : BoundaryGluing P₁ P₂ P) (x : (gluedFields G).Point)
    (x₁ : (stateFields P₁).Point) (x₂ : (stateFields P₂).Point) : Prop :=
  match x with
  | ⟨Sum.inl ⟨g⟩, v⟩ => x₁ = ⟨Sum.inl ⟨g⟩, v.1⟩ ∧ x₂ = ⟨Sum.inl ⟨g⟩, v.2⟩
  | ⟨Sum.inr (Sum.inl q), α⟩ => ∃ (α₁ : formsOn P₁ P₁.aPart q) (α₂ : formsOn P₂ P₂.aPart q),
      x₁ = ⟨Sum.inr (Sum.inl q), α₁⟩ ∧ x₂ = ⟨Sum.inr (Sum.inl q), α₂⟩ ∧
      (∀ s, α₁.1 (G.seam₁ s) = 0 ∧ α₂.1 (G.seam₂ s) = 0) ∧
      α.1 = Manifold.pullback (𝓡 n) (𝓡 n) G.outer (sumForm α₁.1 α₂.1)
  | ⟨Sum.inr (Sum.inr q), β⟩ => ∃ (β₁ : formsOn P₁ P₁.bPart q) (β₂ : formsOn P₂ P₂.bPart q),
      x₁ = ⟨Sum.inr (Sum.inr q), β₁⟩ ∧ x₂ = ⟨Sum.inr (Sum.inr q), β₂⟩ ∧
      (∀ s, β₁.1 (G.seam₁ s) = 0 ∧ β₂.1 (G.seam₂ s) = 0) ∧
      β.1 = Manifold.pullback (𝓡 n) (𝓡 n) G.outer (sumForm β₁.1 β₂.1)

/-- A `𝔹`-field on the seam of the first piece. -/
def seamFieldB (G : BoundaryGluing P₁ P₂ P) {q : ℕ}
    (β : formsOn P₁ (Set.range G.seam₁) q) : (stateFields P₁).Point :=
  ⟨Sum.inr (Sum.inr q), ⟨β.1, β.2.1, fun y hy => β.2.2 y fun h => hy (G.seam₁_spec.2.2.2.2 h)⟩⟩

/-- An `𝔸`-field on the seam of the second piece. -/
def seamFieldA (G : BoundaryGluing P₁ P₂ P) {q : ℕ}
    (α : formsOn P₂ (Set.range G.seam₂) q) : (stateFields P₂).Point :=
  ⟨Sum.inr (Sum.inl q), ⟨α.1, α.2.1, fun y hy => α.2.2 y fun h => hy (G.seam₂_spec.2.2.2.2 h)⟩⟩

/-- The integral `∫_Σ β ∧ J` over the seam. -/
def seamIntegral (G : BoundaryGluing P₁ P₂ P) {p q : ℕ}
    (β : formsOn P₁ (Set.range G.seam₁) p) (J : formsOn P₂ (Set.range G.seam₂) q) : ℝ :=
  Manifold.integral (𝓡 n) G.seamOrientation (Manifold.wedgeForms
    (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ β.1) (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ J.1))

/-- The sign of `k` contractions of seam fields of degrees `q` past outer fields of degree `e`:
with `π = d + q` the parity of either field of a pair, it is `∏ (-1) ^ (π (1 + q))` times
`(-1) ^ (∑_{i<j} πᵢ πⱼ + (∑ π) e)`. -/
def contractionSign (n : ℕ) {k : ℕ} (q : Fin k → Fin (n + 1)) (e : ℤ) : ℂ :=
  ((((∑ i, ((n + 1 + (q i : ℕ) : ℕ) : ℤ) * (1 + (q i : ℕ))) +
    (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      ((n + 1 + (q i : ℕ) : ℕ) : ℤ) * ((n + 1 + (q j : ℕ) : ℕ) : ℤ)) +
    (∑ i, ((n + 1 + (q i : ℕ) : ℕ) : ℤ)) * e).negOnePow : ℤˣ) : ℤ)

/-- The two-point value `ν = iħ (-1) ^ d` of the Gaussian integral along the seam. -/
def seamValue (n : ℕ) (ħ : ℝ) : ℂ :=
  Complex.I * ħ * (-1) ^ (n + 1)

/-- The number `z` is the **contraction along the seam** of `f₁` and `f₂` on the outer fields `a`
of the first piece and `c` of the second: for some `K` the first vanishes on `a` preceded by more
than `K` seam fields, for every list `q` of at most `K` degrees it is on seam fields `β` of these
degrees a finite sum `∑ coeff t · ∏ ∫_Σ β i ∧ J t i`, and `z` is the sum over `q` of
`ν ^ k / k!` times the sign times `∑ coeff t · f₂ (J t ++ c)`, with `ν = iħ (-1) ^ d`.

See more: cmr-perturbative-quantum-gauge p.43
See more: standard textbooks
Convention: Gaussian integral by Wick's rule, seam oriented as boundary of the first piece, the source's `M₂`, so its `(-1) ^ (d - 1)` becomes `(-1) ^ d`; asked only for polynomial finite-rank dependence on seam fields, as in abelian theory; for formal functions the value is independent of the representation. -/
def IsSeamContraction (G : BoundaryGluing P₁ P₂ P) (ħ : ℝ)
    (f₁ : List (stateFields P₁).Point → ℂ) (f₂ : List (stateFields P₂).Point → ℂ)
    (a : List (stateFields P₁).Point) (c : List (stateFields P₂).Point) (z : ℂ) : Prop :=
  ∃ (K : ℕ) (T : ∀ k, (Fin k → Fin (n + 1)) → ℕ)
    (coeff : ∀ k q, Fin (T k q) → ℂ)
    (J : ∀ k (q : Fin k → Fin (n + 1)), Fin (T k q) →
      ∀ i : Fin k, formsOn P₂ (Set.range G.seam₂) (n - (q i : ℕ))),
    (∀ k, K < k → ∀ (q : Fin k → ℕ) (β : ∀ i, formsOn P₁ (Set.range G.seam₁) (q i)),
      f₁ (List.ofFn (fun i => seamFieldB G (β i)) ++ a) = 0) ∧
    (∀ k ≤ K, ∀ (q : Fin k → Fin (n + 1))
      (β : ∀ i, formsOn P₁ (Set.range G.seam₁) (q i : ℕ)),
      f₁ (List.ofFn (fun i => seamFieldB G (β i)) ++ a) =
        ∑ t, coeff k q t * ∏ i, (seamIntegral G (β i) (J k q t i) : ℂ)) ∧
    z = ∑ k ∈ Finset.range (K + 1), seamValue n ħ ^ k / (k.factorial : ℂ) *
      ∑ q : Fin k → Fin (n + 1), contractionSign n q ((stateFields P₁).listDegree a) *
        ∑ t, coeff k q t * f₂ (List.ofFn (fun i => seamFieldA G (J k q t i)) ++ c)

/-- The formal function `f` of the glued fields is the **pairing along the seam** of `f₁` and
`f₂`: its value on a list is the sum, over the ways of sending the entries to the two pieces by
restriction, of the Koszul sign times the contraction along the seam.

See more: cmr-perturbative-quantum-gauge p.43
Convention: restrictions of outer boundary fields vanish on the seam; the coefficient of the first factor stands first. -/
def IsSeamPairing (G : BoundaryGluing P₁ P₂ P) (ħ : ℝ)
    (f₁ : List (stateFields P₁).Point → ℂ) (f₂ : List (stateFields P₂).Point → ℂ)
    (f : List (gluedFields G).Point → ℂ) : Prop :=
  f ∈ formalFunctions (gluedFields G) ℂ ∧
    ∃ (r₁ : (gluedFields G).Point → (stateFields P₁).Point)
      (r₂ : (gluedFields G).Point → (stateFields P₂).Point),
      (∀ x, IsFieldRestriction G x (r₁ x) (r₂ x)) ∧
      ∀ l, ∃ z : List (gluedFields G).Point → List (gluedFields G).Point → ℂ,
        (∀ s ∈ splits ℂ l, IsSeamContraction G ħ f₁ f₂ (s.1.map r₁) (s.2.1.map r₂) (z s.1 s.2.1)) ∧
        f l = ((splits ℂ l).map fun s => s.2.2 * z s.1 s.2.1).sum

/-- The half-density `Ψ` on `V₁ × V₂` is the **glued state** of `Ψ₁` and `Ψ₂`: in a basis made of
bases of `V₁` and of `V₂` it is their pairing along the seam.

See more: cmr-perturbative-quantum-gauge p.42
Convention: half-densities of a product multiply in product bases. -/
def IsGluedState (G : BoundaryGluing P₁ P₂ P) (ħ : ℝ)
    (Ψ₁ : GradedBasis (ResidualFields P₁) → List (stateFields P₁).Point → ℂ)
    (Ψ₂ : GradedBasis (ResidualFields P₂) → List (stateFields P₂).Point → ℂ)
    (Ψ : GradedBasis (PairResidual P₁ P₂) → List (gluedFields G).Point → ℂ) : Prop :=
  IsHalfDensity Ψ ∧ ∀ e₁ e₂ e,
    (∀ g, Set.range (e g) =
      Set.range (fun i => ((e₁ g i, 0) : PairResidual P₁ P₂ g)) ∪
        Set.range (fun i => ((0, e₂ g i) : PairResidual P₁ P₂ g))) →
    IsSeamPairing G ħ (Ψ₁ e₁) (Ψ₂ e₂) (Ψ e)

end BVBFV
