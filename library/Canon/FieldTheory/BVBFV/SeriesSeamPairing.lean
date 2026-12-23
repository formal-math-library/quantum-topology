/-
Pairing the states of two BF-like theories along a seam.
-/
import Canon.FieldTheory.BVBFV.FeynmanState
import Canon.FieldTheory.BVBFV.GluedState

/-!
# Pairing states along a seam

Let `M` be cut along a closed hypersurface `Σ` into `M₁` and `M₂`, with `Σ` in the part of `∂M₁`
where states are functions of `𝔸` and in the part of `∂M₂` where they are functions of `𝔹`.  The
states of the pieces are paired by the Gaussian integral over the fields `𝔸` and `𝔹` on `Σ` with
the weight `exp ((i/ħ) (-1) ^ (d - 1) ∫_Σ 𝔹 𝔸)`.  Its two-point function is a multiple of the delta
form of the diagonal, so it matches the boundary vertices on `Σ`: if the dependence of each state on
`k` fields on `Σ` is given by a form on `Σ ^ k`, the two forms are multiplied and integrated.

## Main definitions

* `BVBFV.IsSeriesSeamPairing`: a functional is the pairing of two functionals along the seam.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} (G : BoundaryGluing M₂ M₁ M)

/-- A complex form of some degree on `Σ ^ k`. -/
abbrev SeamForm (k : ℕ) : Type :=
  Σ r : ℕ, (Fin k → G.S) → PowerVector n k [⋀^Fin r]→L[ℝ] ℂ

section

variable {G} {k N : ℕ}

/-- The product of some real forms at `y` with the complex form `κ`, on the vectors `w`. -/
def SeamForm.value (κ : SeamForm G k) (l : List (HomForm (PowerVector n k))) (y : Fin k → G.S)
    (w : Fin N → PowerVector n k) : ℂ :=
  wedgeValue (l ++ [⟨κ.1, Complex.reCLM.compContinuousAlternatingMap (κ.2 y)⟩]) w +
    Complex.I * wedgeValue (l ++ [⟨κ.1, Complex.imCLM.compContinuousAlternatingMap (κ.2 y)⟩]) w

/-- The product of two complex forms at `y`, on the vectors `w`. -/
def SeamForm.mulValue (κ κ' : SeamForm G k) (y : Fin k → G.S) (w : Fin N → PowerVector n k) : ℂ :=
  κ'.value [⟨κ.1, Complex.reCLM.compContinuousAlternatingMap (κ.2 y)⟩] y w +
    Complex.I * κ'.value [⟨κ.1, Complex.imCLM.compContinuousAlternatingMap (κ.2 y)⟩] y w

end

/-- A form of top degree on `Σ ^ k`, given by its values, as an integrand on configurations of
points of `M` and of `Σ`, none of them in `M`. -/
def seamIntegrand {k : ℕ}
    (F : (Fin k → G.S) → (Fin (0 * (n + 1) + k * n) → PowerVector n k) → ℂ) :
    (Fin 0 → M.M) → (Fin k → G.S) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ :=
  fun _ y w => F y fun a => (w a).2

variable {ι ρ₁ ρ₂ : Type} {deg₁ : ρ₁ → ℕ} {deg₂ : ρ₂ → ℕ}

/-- The forms `κ` are the **kernels** of the functional `f` on fields on the seam followed by the
variables `a`: on fields `β₁, …, β_k` of the components `i` and the form degrees `p` the coefficient
of `λ ^ K ħ ^ e` is the integral of `π₁*β₁ ∧ ⋯ ∧ π_k*β_k ∧ κ`, which converges absolutely.  At each
point the degree of `κ` is complementary to that of the field.  The seam lies in the boundary of the
piece `P` by `j`; its fields are `𝔸` if `inA` is true and `𝔹` otherwise. -/
def IsSeamKernel {P : PolarisedManifold n} {ρ : Type} {deg : ρ → ℕ} (j : G.S → P.N) (inA : Bool)
    (f : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing)
    (a : List (compositeSpace n P.N ι ρ P.aPart deg).Point)
    (κ : ∀ k, (Fin k → ι) → (Fin k → Fin (n + 1)) → ℕ → ℤ → SeamForm G k) : Prop :=
  ∀ k i p K e,
    (∀ y (c : Fin k → ℝ) w, (κ k i p K e).2 y (fun b r => c r • w b r) =
      (∏ r, c r ^ (n - (p r : ℕ))) • (κ k i p K e).2 y w) ∧
    ∀ β : ∀ r, sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) (p r),
      (∀ r, ∀ z ∉ Set.range j, (β r).1 z = 0) →
        let F := seamIntegrand G fun y => (κ k i p K e).value (List.ofFn fun r => ⟨p r,
          (show EuclideanSpace ℝ (Fin n) [⋀^Fin (p r)]→L[ℝ] ℝ from
            Manifold.pullback (𝓡 n) (𝓡 n) j (β r).1 (y r)).compContinuousLinearMap
              (ContinuousLinearMap.proj r)⟩) y
        IsConfigurationIntegrable M.orientation (-G.seamOrientation) F ∧
        (PowerSeries.coeff K (f (List.ofFn (fun r =>
          ⟨Sum.inr (inA, ⟨[i r], List.cons_ne_nil _ _⟩, p r), β r⟩) ++ a))).coeff e =
            configurationIntegral M.orientation (-G.seamOrientation) F

/-- The sign of Wick's rule for fields `𝔹` of the form degrees `q` and fields `𝔸` of complementary
degrees on the seam, with variables of total degree `e` between them.  It comes from the sign of the
weight, from moving each `𝔸` to its `𝔹`, both of the parity of `x`, and from writing the product of
the integrals over the single points as an integral over `Σ ^ k`. -/
def wickSign (n : ℕ) {k : ℕ} (q : Fin k → Fin (n + 1)) (e : ℤ) : ℤˣ :=
  let x := fun r => (1 + n + (q r : ℕ) : ℤ)
  (∑ r, (n + x r * (1 + (q r : ℕ) + e) + ∑ s ∈ Finset.Ioi r,
    (x r * x s + (n - (q r : ℕ)) * (q s : ℕ)))).negOnePow

/-- The product of kernels for `k` fields `𝔹` and for `k` fields `𝔸` on the seam, added over their
form degrees with the signs of Wick's rule. -/
def contractionIntegrand {k : ℕ} (κ₂ κ₁ : (Fin k → Fin (n + 1)) → SeamForm G k) (e : ℤ) :
    (Fin 0 → M.M) → (Fin k → G.S) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ :=
  seamIntegrand G fun y w => ∑ q, wickSign n q e • (κ₂ q).mulValue (κ₁ fun r => (q r).rev) y w

/-- The series `w` is the **Gaussian integral** of the product of `Ψ₂` and `Ψ₁` over the fields `𝔹`
and `𝔸` on the seam, at the variables `a` and `c`, by Wick's rule: both are given by kernels, and at
each order in the vertex variable `λ` only finitely many matter. -/
def IsSeamIntegral [Fintype ι]
    (Ψ₂ : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing)
    (Ψ₁ : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing)
    (a : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point)
    (c : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point) (w : StateRing) : Prop :=
  ∃ κ₂ κ₁ : ∀ k, (Fin k → ι) → (Fin k → Fin (n + 1)) → ℕ → ℤ → SeamForm G k,
    IsSeamKernel G G.seam₁ false Ψ₂ a κ₂ ∧ IsSeamKernel G G.seam₂ true Ψ₁ c κ₁ ∧
    let F := fun k (i : Fin k → ι) K₂ e₂ K₁ e₁ => contractionIntegrand G
      (fun q => κ₂ k i q K₂ e₂) (fun q => κ₁ k i q K₁ e₁) (GradedSpace.listDegree _ a)
    (∀ k i K₂ e₂ K₁ e₁, IsConfigurationIntegrable M.orientation (-G.seamOrientation)
      (F k i K₂ e₂ K₁ e₁)) ∧
    ∀ K : ℕ, ∃ m : ℕ,
      (∀ k i q, ∀ K' ≤ K, ∀ e : ℤ, m < k ∨ m < |e| → (κ₂ k i q K' e).2 = 0) ∧
      ∀ e : ℤ, (PowerSeries.coeff K w).coeff e =
        ∑ k ∈ Finset.range (m + 1), Complex.I ^ k / (k.factorial : ℂ) *
          ∑ i, ∑ K₂ ∈ Finset.range (K + 1), ∑ e₂ ∈ Finset.Icc (-m : ℤ) m,
            configurationIntegral M.orientation (-G.seamOrientation)
              (F k i K₂ e₂ (K - K₂) (e - e₂ - k))

/-- The variable `x` of the state of `M` is the variable `v` of the state of one of the pieces: the
same residual coordinate, or a boundary field that vanishes on the seam, extended by zero. -/
def IsOuterVariable (x : (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point) :
    (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point ⊕
      (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → Prop
  | Sum.inl ⟨Sum.inl (inA, i, r), t⟩ => x = ⟨Sum.inl (inA, i, Sum.inl r), t⟩
  | Sum.inr ⟨Sum.inl (inA, i, r), t⟩ => x = ⟨Sum.inl (inA, i, Sum.inr r), t⟩
  | Sum.inl ⟨Sum.inr (inA, I, q), α⟩ =>
      let α₂ : sideForms n M₂.N (bif inA then M₂.aPart else M₂.aPartᶜ) q := α
      (∀ s, α₂.1 (G.seam₁ s) = 0) ∧ ∃ γ : sideForms n M.N (bif inA then M.aPart else M.aPartᶜ) q,
        x = ⟨Sum.inr (inA, I, q), γ⟩ ∧
          γ.1 = Manifold.pullback (𝓡 n) (𝓡 n) G.outer (sumForm α₂.1 fun _ => 0)
  | Sum.inr ⟨Sum.inr (inA, I, q), α⟩ =>
      let α₁ : sideForms n M₁.N (bif inA then M₁.aPart else M₁.aPartᶜ) q := α
      (∀ s, α₁.1 (G.seam₂ s) = 0) ∧ ∃ γ : sideForms n M.N (bif inA then M.aPart else M.aPartᶜ) q,
        x = ⟨Sum.inr (inA, I, q), γ⟩ ∧
          γ.1 = Manifold.pullback (𝓡 n) (𝓡 n) G.outer (sumForm (fun _ => 0) α₁.1)

/-- The functional `Ψ` is the **pairing along the seam** of the states `Ψ₂` and `Ψ₁`: the integral
of `exp ((i/ħ) (-1) ^ (d - 1) ∫_Σ 𝔹 𝔸) Ψ₂ Ψ₁` over the fields `𝔹` of `M₂` and `𝔸` of `M₁` on the
seam `Σ`, which is oriented as a part of `∂M₁`.  On variables of `M₂` followed by variables of `M₁`
it is the Gaussian integral of the states at these, and so on all variables, since `Ψ` is linear in
each and graded symmetric.

See more: cmr-perturbative-quantum-gauge p.43
See more: cmr-perturbative-quantum-gauge p.51
Convention: for `k = 1`; a formal integral by Wick's rule, order by order in the vertices, normalised to one for constants; over fields at distinct points of the seam, without composite fields, which gluing does not see (p. 53), so on a seam of points only for one field at each; the order of the factors does not matter for states, which are even; residual fields and the fields on the boundary of `M` are parameters. -/
def IsSeriesSeamPairing [Fintype ι]
    (Ψ₂ : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing)
    (Ψ₁ : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing)
    (Ψ : List (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point → StateRing) :
    Prop :=
  Ψ ∈ formalFunctions _ StateRing ∧
    ∀ l a c, List.Forall₂ (IsOuterVariable G) l (a.map Sum.inl ++ c.map Sum.inr) →
      IsSeamIntegral G Ψ₂ Ψ₁ a c (Ψ l)

end BVBFV
