/-
Pairing the states of two BF-like theories along a seam.
-/
import Canon.FieldTheory.BVBFV.FeynmanData
import Canon.FieldTheory.BVBFV.GluedState

/-!
# Pairing states along a seam

The states of two pieces are paired along the seam `Σ`, oriented as boundary of the piece in whose
`B`-part it lies, by the Gaussian integral over the boundary fields on `Σ` with the weight
`exp ((i/ħ) (-1)^d ∫_Σ 𝔹 𝔸)`.  Only the principal parts on the seam enter: one-letter fields.  By
Wick's rule the dependence of each state on `k` seam fields, given by a form on the configurations
of `k` points of `Σ`, is contracted with that of the other by integrating the product of the two
forms.

## Main definitions

* `BVBFV.IsSeamKernelB`, `BVBFV.IsSeamKernelA`: a form gives the dependence on seam fields.
* `BVBFV.IsCompositeSeamContraction`: the contraction on given outer variables.
* `BVBFV.IsCompositeSeamPairing`: the functional obtained by pairing two functionals.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {ι : Type}

/-- A complex form on `Σ ^ k`, given pointwise by its degree and its real and imaginary parts. -/
abbrev SeamKernel (k : ℕ) : Type :=
  Σ r : ℕ, ((Fin k → G.S) → PowerVector n k [⋀^Fin r]→L[ℝ] ℝ) ×
    ((Fin k → G.S) → PowerVector n k [⋀^Fin r]→L[ℝ] ℝ)

/-- A form on the seam as a form on `Σ ^ k` through the `a`th factor. -/
def seamFactor {k q : ℕ} (β : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin q]→L[ℝ] ℝ) (a : Fin k)
    (y : Fin k → G.S) : HomForm (PowerVector n k) :=
  ⟨q, (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from
    β (y a)).compContinuousLinearMap (ContinuousLinearMap.proj a)⟩

/-- The product of some forms with a complex kernel, as an integrand on configurations of `k`
points of the seam. -/
def kernelIntegrand {k : ℕ} (fs : (Fin k → G.S) → List (HomForm (PowerVector n k)))
    (κ : SeamKernel G k) :
    (Fin 0 → P.M) → (Fin k → G.S) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ := fun _ y w =>
  (wedgeValue (fs y ++ [⟨κ.1, κ.2.1 y⟩]) (fun a => (w a).2) : ℂ) +
    Complex.I * (wedgeValue (fs y ++ [⟨κ.1, κ.2.2 y⟩]) fun a => (w a).2 : ℂ)

/-- The product of two complex kernels, as an integrand on configurations of `k` points. -/
def kernelProduct {k : ℕ} (κ κ' : SeamKernel G k) :
    (Fin 0 → P.M) → (Fin k → G.S) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ := fun x y w =>
  kernelIntegrand G (fun y => [⟨κ.1, κ.2.1 y⟩]) κ' x y w +
    Complex.I * kernelIntegrand G (fun y => [⟨κ.1, κ.2.2 y⟩]) κ' x y w

/-- A `𝔹`-field of one component on the seam, as a variable of the first piece. -/
def seamVariableB (i : ι) {q : ℕ} (β : formsOn P₁ (Set.range G.seam₁) q) :
    (c₁.gaugeData.variables ι).Point :=
  ⟨Sum.inr (false, ⟨[i], List.cons_ne_nil _ _⟩, q),
    (⟨β.1, β.2.1, fun y hy => β.2.2 y fun h => hy (G.seam₁_spec.2.2.2.2 h)⟩ :
      sideForms n P₁.N P₁.aPartᶜ q)⟩

/-- An `𝔸`-field of one component on the seam, as a variable of the second piece. -/
def seamVariableA (i : ι) {q : ℕ} (α : formsOn P₂ (Set.range G.seam₂) q) :
    (c₂.gaugeData.variables ι).Point :=
  ⟨Sum.inr (true, ⟨[i], List.cons_ne_nil _ _⟩, q),
    (⟨α.1, α.2.1, fun y hy => α.2.2 y fun h => hy (G.seam₂_spec.2.2.2.2 h)⟩ :
      sideForms n P₂.N P₂.aPart q)⟩

/-- The form has degree `deg r` in the vectors at the `r`th point. -/
def IsBlockHomogeneous {k : ℕ} (κ : SeamKernel G k) (deg : Fin k → ℕ) : Prop :=
  ∀ (y : Fin k → G.S) (c : Fin k → ℝ) (w : Fin κ.1 → PowerVector n k),
    κ.2.1 y (fun a r => c r • w a r) = (∏ r, c r ^ deg r) * κ.2.1 y w ∧
      κ.2.2 y (fun a r => c r • w a r) = (∏ r, c r ^ deg r) * κ.2.2 y w

/-- The complex form `κ` on configurations of `k` points of the seam gives the coefficient of
`λ ^ K ħ ^ e` of the functional `f` on `𝔹`-fields `β` of the components `i` and degrees `q` on the
seam followed by the variables `a`: it is the integral of `π₁*β₁ ∧ ⋯ ∧ π_k*β_k ∧ κ`.
The kernel stands to the right of the fields and has the degree complementary to the field at
each point, so it is unique up to a null set; the integrals must converge absolutely. -/
def IsSeamKernelB (f : List (c₁.gaugeData.variables ι).Point → StateRing)
    (a : List (c₁.gaugeData.variables ι).Point) {k : ℕ} (i : Fin k → ι)
    (q : Fin k → Fin (n + 1)) (K : ℕ) (e : ℤ) (κ : SeamKernel G k) : Prop :=
  IsBlockHomogeneous G κ (fun r => n - (q r : ℕ)) ∧
  ∀ β : ∀ r, formsOn P₁ (Set.range G.seam₁) (q r : ℕ),
    IsConfigurationIntegrable P.orientation G.seamOrientation
        (kernelIntegrand G (fun y => List.ofFn fun r =>
          seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (β r).1) r y) κ) ∧
    (PowerSeries.coeff K (f (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a))).coeff e =
      configurationIntegral P.orientation G.seamOrientation
        (kernelIntegrand G (fun y => List.ofFn fun r =>
          seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (β r).1) r y) κ)

/-- The complex form `κ` gives the coefficient of `λ ^ K ħ ^ e` of `f` on `𝔸`-fields `α` of the
components `i` and degrees `d - 1 - q` on the seam followed by the variables `a`: it is the
integral of `π₁*α₁ ∧ ⋯ ∧ π_k*α_k ∧ κ`.
As for `BVBFV.IsSeamKernelB`; the degrees are complementary to those of the `𝔹`-fields with which
these are paired. -/
def IsSeamKernelA (f : List (c₂.gaugeData.variables ι).Point → StateRing)
    (a : List (c₂.gaugeData.variables ι).Point) {k : ℕ} (i : Fin k → ι)
    (q : Fin k → Fin (n + 1)) (K : ℕ) (e : ℤ) (κ : SeamKernel G k) : Prop :=
  IsBlockHomogeneous G κ (fun r => (q r : ℕ)) ∧
  ∀ α : ∀ r, formsOn P₂ (Set.range G.seam₂) (n - (q r : ℕ)),
    IsConfigurationIntegrable P.orientation G.seamOrientation
        (kernelIntegrand G (fun y => List.ofFn fun r =>
          seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (α r).1) r y) κ) ∧
    (PowerSeries.coeff K (f (List.ofFn (fun r => seamVariableA G (i r) (α r)) ++ a))).coeff e =
      configurationIntegral P.orientation G.seamOrientation
        (kernelIntegrand G (fun y => List.ofFn fun r =>
          seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (α r).1) r y) κ)

/-- The sign `(-1) ^ (∑_{i<j} (d - 1 - qᵢ) qⱼ)` between a product of integrals `∫ βᵢ ∧ Jᵢ` and the
integral of the product `β₁ ⋯ β_k J₁ ⋯ J_k`. -/
def interleavingSign (n : ℕ) {k : ℕ} (q : Fin k → Fin (n + 1)) : ℂ :=
  ((((∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    ((n : ℤ) - (q i : ℕ)) * (q j : ℕ))).negOnePow : ℤˣ) : ℤ)

/-- The products of the kernels for all degrees of the seam fields, added with the signs of Wick's
rule for outer variables of total degree `d` in the first piece. -/
def signedKernelSum {k : ℕ} (d : ℤ) (κ κ' : (Fin k → Fin (n + 1)) → SeamKernel G k) :
    (Fin 0 → P.M) → (Fin k → G.S) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ := fun x y v =>
  ∑ q, contractionSign n q d * interleavingSign n q * kernelProduct G (κ q) (κ' q) x y v

variable [Fintype ι]

/-- The series `w` is the **contraction along the seam** of the principal parts of `f₁` and `f₂` on
the outer variables `a` of the first and `c` of the second piece: the Gaussian average over the
fields `𝔹` of the first and `𝔸` of the second piece on the seam.  For every order `K` in the
vertices some bound `m` exists such that up to that order `f₁` vanishes on more than `m` seam fields
before `a`, kernels `κ₁`, `κ₂` give both dependences on seam fields, and the coefficient of
`λ ^ K ħ ^ e` of `w` is the sum over `k ≤ m`, the components and the divisions of `K` and `e` of
`ν ^ k / k!`, `ν = i ħ (-1)^d`, times the integral of the sum over the degrees of the sign of Wick's
rule times `κ₁ ∧ κ₂`.  Only this sum is asked to converge absolutely, not its terms.

See more: cmr-perturbative-quantum-gauge p.42
See more: cmr-perturbative-quantum-gauge p.51
Convention: principal parts only: `𝔸`, `𝔹` of the seam integrated (p. 43), no composite fields there, unseen by gluing (pp. 51, 53); an average, one on constants; seam oriented as boundary of its `𝔹`-piece; residual fields integrated later; Wick's sign as in the abelian case; kernels free on null sets. In full: principal parts are paired: the fields `𝔸` and `𝔹` of the seam are integrated over, as in the formula of p. 43, and no composite ones, which gluing does not see (p. 51, 53); an average, so one on constants; the seam is oriented as boundary of the piece that has it in its `B`-part; residual fields are integrated later; the sign is that of Wick's rule in the abelian case, written for kernels; a kernel may be changed on a null set without effect, so the value is determined. -/
def IsCompositeSeamContraction (f₁ : List (c₁.gaugeData.variables ι).Point → StateRing)
    (f₂ : List (c₂.gaugeData.variables ι).Point → StateRing)
    (a : List (c₁.gaugeData.variables ι).Point) (c : List (c₂.gaugeData.variables ι).Point)
    (w : StateRing) : Prop :=
  ∀ K : ℕ, ∃ (m : ℕ)
    (κ₁ : ∀ k, (Fin k → ι) → (Fin k → Fin (n + 1)) → ℕ → ℤ → SeamKernel G k)
    (κ₂ : ∀ k, (Fin k → ι) → (Fin k → Fin (n + 1)) → ℕ → ℤ → SeamKernel G k),
    (∀ k, m < k → ∀ K' ≤ K, ∀ (i : Fin k → ι) (q : Fin k → Fin (n + 1))
      (β : ∀ r, formsOn P₁ (Set.range G.seam₁) (q r : ℕ)),
      PowerSeries.coeff K' (f₁ (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a)) = 0) ∧
    (∀ k ≤ m, ∀ i q, ∀ K' ≤ K, ∀ e, IsSeamKernelB G f₁ a i q K' e (κ₁ k i q K' e) ∧
      IsSeamKernelA G f₂ c i q K' e (κ₂ k i q K' e)) ∧
    (∀ k ≤ m, ∀ i, ∀ K' ≤ K, ∀ e e', IsConfigurationIntegrable P.orientation G.seamOrientation
      (signedKernelSum G ((c₁.gaugeData.variables ι).listDegree a) (fun q => κ₁ k i q K' e)
        fun q => κ₂ k i q (K - K') e')) ∧
    ∀ e : ℤ, (PowerSeries.coeff K w).coeff e =
      ∑ k ∈ Finset.range (m + 1), (Complex.I * (-1) ^ (n + 1)) ^ k / (k.factorial : ℂ) *
        ∑ i : Fin k → ι, ∑ K' ∈ Finset.range (K + 1), ∑ᶠ e₁ : ℤ,
          configurationIntegral P.orientation G.seamOrientation
            (signedKernelSum G ((c₁.gaugeData.variables ι).listDegree a)
              (fun q => κ₁ k i q K' e₁) fun q => κ₂ k i q (K - K') (e - e₁ - k))

variable (c₁ c₂) in
/-- The space of variables of a glued state before reduction, for fields `A` of degree one: the
residual coordinates of both pieces and the composite boundary fields of the glued manifold.

See more: cmr-perturbative-quantum-gauge p.43
Convention: the case `k = 1` of the source, `BF` theory in the narrow sense (p. 33); one copy for each of the components `ι` of the fields; the boundary fields come with their composites (p. 52), on which full states depend. -/
abbrev gluedVariables (_G : BoundaryGluing P₁ P₂ P) (ι : Type) : GradedSpace :=
  compositeSpace n P.N ι (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) P.aPart
    (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg)

/-- The variables `x₁` and `x₂` are what the variable `x` of the glued state is on the two
pieces: a residual coordinate lives on one of them, a composite field on both, as forms vanishing
on the seam whose union is the field. -/
def IsVariableRestriction (x : (gluedVariables c₁ c₂ G ι).Point)
    (x₁ : Option (c₁.gaugeData.variables ι).Point)
    (x₂ : Option (c₂.gaugeData.variables ι).Point) : Prop :=
  match x with
  | ⟨Sum.inl (inA, i, Sum.inl r), v⟩ => x₁ = some ⟨Sum.inl (inA, i, r), v⟩ ∧ x₂ = none
  | ⟨Sum.inl (inA, i, Sum.inr r), v⟩ => x₁ = none ∧ x₂ = some ⟨Sum.inl (inA, i, r), v⟩
  | ⟨Sum.inr (inA, I, q), α⟩ =>
      ∃ (α₁ : sideForms n P₁.N (bif inA then P₁.aPart else P₁.aPartᶜ) q)
        (α₂ : sideForms n P₂.N (bif inA then P₂.aPart else P₂.aPartᶜ) q),
        x₁ = some ⟨Sum.inr (inA, I, q), α₁⟩ ∧ x₂ = some ⟨Sum.inr (inA, I, q), α₂⟩ ∧
        (∀ s, α₁.1 (G.seam₁ s) = 0 ∧ α₂.1 (G.seam₂ s) = 0) ∧
        (show sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q from α).1 =
          Manifold.pullback (𝓡 n) (𝓡 n) G.outer (sumForm α₁.1 α₂.1)

/-- The functional `f` is the **pairing along the seam** of the principal parts of `f₁` and `f₂`: on
a list, the sum over the ways of sending the variables to the two pieces of the Koszul sign times
the contraction along the seam.

See more: cmr-perturbative-quantum-gauge p.42
See more: cmr-perturbative-quantum-gauge p.51
Convention: principal parts are paired: the fields `𝔸` and `𝔹` of the seam are integrated over, as in the formula of p. 43, and no composite ones, which gluing does not see (p. 51, 53); outer variables keep their composite fields. -/
def IsCompositeSeamPairing (f₁ : List (c₁.gaugeData.variables ι).Point → StateRing)
    (f₂ : List (c₂.gaugeData.variables ι).Point → StateRing)
    (f : List (gluedVariables c₁ c₂ G ι).Point → StateRing) : Prop :=
  f ∈ formalFunctions (gluedVariables c₁ c₂ G ι) StateRing ∧
    ∃ (r₁ : (gluedVariables c₁ c₂ G ι).Point → Option (c₁.gaugeData.variables ι).Point)
      (r₂ : (gluedVariables c₁ c₂ G ι).Point → Option (c₂.gaugeData.variables ι).Point),
      (∀ x, IsVariableRestriction G x (r₁ x) (r₂ x)) ∧
      ∀ l, ∃ w : List (gluedVariables c₁ c₂ G ι).Point →
          List (gluedVariables c₁ c₂ G ι).Point → StateRing,
        (∀ s ∈ splits StateRing l,
          ((∀ x ∈ s.1, (r₁ x).isSome) ∧ ∀ x ∈ s.2.1, (r₂ x).isSome) →
            IsCompositeSeamContraction G f₁ f₂ (s.1.filterMap r₁) (s.2.1.filterMap r₂)
              (w s.1 s.2.1)) ∧
        (∀ s ∈ splits StateRing l,
          ¬ ((∀ x ∈ s.1, (r₁ x).isSome) ∧ ∀ x ∈ s.2.1, (r₂ x).isSome) → w s.1 s.2.1 = 0) ∧
        f l = ((splits StateRing l).map fun s => s.2.2 * w s.1 s.2.1).sum

end BVBFV
