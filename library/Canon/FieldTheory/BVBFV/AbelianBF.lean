/-
Boundary fields, the boundary operator and the effective action of abelian BF theory.
-/
import Canon.FieldTheory.BVBFV.GaugeFixing
import Canon.FieldTheory.BVBFV.GradedLinearMap
import Canon.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The effective action of abelian BF theory

On a polarised manifold `M` of dimension `d = n + 1` the boundary fields are `𝔸 ∈ Ω(∂₁M)[1]` and
`𝔹 ∈ Ω(∂₂M)[d - 2]`.  The boundary operator `Ω` quantises `∫ 𝔹 d𝔸`; it is `iħ (-1) ^ d` times
the derivation `∫ d𝔹 δ/δ𝔹 + ∫ d𝔸 δ/δ𝔸`.  The Gaussian integral over the fluctuations gives the
effective action

`σ ∫_{∂₂M} 𝔹 a - σ ∫_{∂₁M} b 𝔸 + (-1) ^ d ∫_{∂₂M × ∂₁M} π₁*𝔹 η π₂*𝔸`,  `σ = (-1) ^ (d - 1)`,

in the algebra of forms graded by the total degree, with the coefficients moved to the left.

## Main definitions

* `BVBFV.boundaryFields P`: the boundary fields.
* `BVBFV.abelianBoundaryOperator P ħ`: the operator `Ω`.
* `BVBFV.effectiveAction G`: the effective action.
* `BVBFV.quantumOperator b ħ`: the operator `ħ²Δ + Ω`.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ}

/-- The smooth forms of degree `q` on the boundary that vanish outside a set `s`. -/
def formsOn (P : PolarisedManifold n) (s : Set P.N) (q : ℕ) :
    Submodule ℝ ((x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) where
  carrier := {η | Manifold.IsSmoothForm (𝓡 n) η ∧ ∀ y ∉ s, η y = 0}
  add_mem' := fun h₁ h₂ => ⟨h₁.1.add h₂.1, fun y hy => by
    rw [Pi.add_apply, h₁.2 y hy, h₂.2 y hy, add_zero]⟩
  zero_mem' := ⟨Manifold.isSmoothForm_zero, fun _ _ => rfl⟩
  smul_mem' := fun c _ h => ⟨h.1.const_smul c, fun y hy => by
    rw [Pi.smul_apply, h.2 y hy, smul_zero]⟩

/-- The exterior derivative of the forms supported in an open and closed part. -/
def formsOnDeriv (P : PolarisedManifold n) (s : Set P.N) (hs : IsClopen s) (q : ℕ) :
    formsOn P s q →ₗ[ℝ] formsOn P s (q + 1) where
  toFun η := ⟨Manifold.extDeriv (𝓡 n) η.1, η.2.1.extDeriv, fun _ hy => by
    rw [Manifold.extDeriv_congr_of_eqOn (η' := 0) hs.1.isOpen_compl (fun z hz => η.2.2 z hz) hy]
    exact congrFun ((Manifold.extDerivLinear (𝓡 n) P.N q).map_zero) _⟩
  map_add' η₁ η₂ := Subtype.ext (Manifold.extDeriv_add η₁.2.1 η₂.2.1)
  map_smul' c η := Subtype.ext (Manifold.extDeriv_smul c η.1)

/-- The space `Ω(∂₁M)[1] ⊕ Ω(∂₂M)[d - 2]` of boundary fields: in the index, `Sum.inl q` stands
for the forms of degree `q` on `∂₁M`, whose coordinate has degree `1 - q`, and `Sum.inr q` for
those on `∂₂M`, with degree `d - 2 - q`; here `d = n + 1`.

See more: cmr-perturbative-quantum-gauge p.34
Convention: the case `k = 1`; a form on a part is a form on the whole boundary supported in it; all smooth forms, with no topology. -/
def boundaryFields (P : PolarisedManifold n) : GradedSpace.{0} where
  Index := ℕ ⊕ ℕ
  space
    | Sum.inl q => formsOn P P.aPart q
    | Sum.inr q => formsOn P P.bPart q
  addCommGroup
    | Sum.inl q => inferInstanceAs (AddCommGroup (formsOn P P.aPart q))
    | Sum.inr q => inferInstanceAs (AddCommGroup (formsOn P P.bPart q))
  module
    | Sum.inl q => inferInstanceAs (Module ℝ (formsOn P P.aPart q))
    | Sum.inr q => inferInstanceAs (Module ℝ (formsOn P P.bPart q))
  degree
    | Sum.inl q => 1 - q
    | Sum.inr q => (n : ℤ) - 1 - q

/-- The fields on which a state depends: residual fields and boundary fields.

See more: cmr-perturbative-quantum-gauge p.35
Convention: the product `V_M × B` of the residual and the boundary fields. -/
abbrev stateFields (P : PolarisedManifold n) : GradedSpace.{0} :=
  (GradedSpace.ofDegrees (ResidualFields P)).prod (boundaryFields P)

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-- The linear vector field `t β ↦ (-1) ^ |t| t dβ` on the fields, zero on residual fields `V`. -/
def boundaryVectorField (P : PolarisedManifold n) :
    GradedLinearMap ((GradedSpace.ofDegrees V).prod (boundaryFields P))
      ((GradedSpace.ofDegrees V).prod (boundaryFields P)) (-1) where
  toFun
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl q) => toDegreePart (Sum.inr (Sum.inl (q + 1)))
        (show (1 : ℤ) - (q + 1 : ℕ) = 1 - q + -1 by push_cast; ring)
        (((((1 : ℤ) - q).negOnePow : ℤˣ) : ℤ) • formsOnDeriv P P.aPart P.isClopen_aPart q)
    | Sum.inr (Sum.inr q) => toDegreePart (Sum.inr (Sum.inr (q + 1)))
        (show (n : ℤ) - 1 - (q + 1 : ℕ) = n - 1 - q + -1 by push_cast; ring)
        (((((n : ℤ) - 1 - q).negOnePow : ℤˣ) : ℤ) •
          formsOnDeriv P P.bPart P.isClopen_aPart.compl q)

/-- The BFV operator `Ω = iħ (-1) ^ d (∫_{∂₂M} d𝔹 δ/δ𝔹 + ∫_{∂₁M} d𝔸 δ/δ𝔸)` on formal functions
of the boundary fields and residual fields `V`.

See more: cmr-perturbative-quantum-gauge p.41
Convention: the exterior derivative is odd and passes the coefficient of a field with the sign of its degree; residual fields, whatever their space, are constants for it. -/
def abelianBoundaryOperator (P : PolarisedManifold n) (ħ : ℝ)
    (f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) :
    List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ :=
  (Complex.I * ħ * (-1) ^ (n + 1)) • (boundaryVectorField P).derivation f

variable {P : PolarisedManifold n}

/-- The integral `∫ β ∧ α` over the boundary. -/
def boundaryWedgeIntegral {p q : ℕ} (β : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ)
    (α : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) : ℝ :=
  Manifold.integral (𝓡 n) P.boundaryOrientation (Manifold.wedgeForms β α)

/-- The integral `∫ π₁*β ∧ η ∧ π₂*α` over the pairs of boundary points. -/
def boundaryKernelIntegral (η : P.PairForm n) {p q : ℕ}
    (β : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ)
    (α : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) : ℝ :=
  Manifold.integral ((𝓡 n).prod (𝓡 n)) (P.boundaryOrientation.prod P.boundaryOrientation)
    (Manifold.wedgeForms (Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst β)
      (Manifold.wedgeForms
        (Manifold.pullback ((𝓡 n).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (Prod.map P.incl P.incl) η)
        (Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd α)))

/-- The coefficient of the effective action on two fields in the order in which its terms are
written: `(𝔹, a)`, `(b, 𝔸)`, `(𝔹, 𝔸)`. -/
def orderedAction (G : GaugeFixing P) (x y : (stateFields P).Point) : ℝ :=
  match x, y with
  | ⟨Sum.inr (Sum.inr q), β⟩, ⟨Sum.inl ⟨_⟩, v⟩ =>
      ∑ᶠ k, (-1) ^ n * (-1) ^ (q * (1 + k.1)) *
        boundaryWedgeIntegral β.1 (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl
          (G.repA k.1 (v.1 k)).1.1)
  | ⟨Sum.inl ⟨_⟩, v⟩, ⟨Sum.inr (Sum.inl q), α⟩ =>
      ∑ᶠ k, (-1) ^ (n + 1) * (-1) ^ (k.1 * (1 + q)) *
        boundaryWedgeIntegral (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl
          (G.repB k.1 (v.2 k)).1.1) α.1
  | ⟨Sum.inr (Sum.inr p), β⟩, ⟨Sum.inr (Sum.inl q), α⟩ =>
      (-1) ^ (n + 1) * (-1) ^ ((p + n) * (1 + q)) *
        boundaryKernelIntegral G.propagator β.1 α.1
  | _, _ => 0

/-- The effective action of abelian BF theory for a gauge fixing, as a formal function of residual
and boundary fields; it is homogeneous quadratic.  With `σ = (-1) ^ (d - 1)` its terms are
`σ ∫_{∂₂M} 𝔹 a`, `-σ ∫_{∂₁M} b 𝔸` and `(-1) ^ d ∫_{∂₂M × ∂₁M} π₁*𝔹 η π₂*𝔸`.

See more: cmr-perturbative-quantum-gauge p.41
See more: cmr-perturbative-quantum-gauge p.11
Convention: case `k = 1`; integrals over `∂₂M × ∂₁M` use the product orientation, `(-1) ^ (d - 1)` times the source's iterated `∫_{∂₂M} ∫_{∂₁M}`, so its `-(-1) ^ (d + k d)` becomes `(-1) ^ d` (then the master equation holds, as is proved); coefficients on the left with the sign of total degree. -/
def effectiveAction (G : GaugeFixing P) : List (stateFields P).Point → ℝ
  | [x, y] => orderedAction G x y +
      koszulSign ℝ ((stateFields P).degree x.1) ((stateFields P).degree y.1) * orderedAction G y x
  | _ => 0

/-- The exponential `exp (i S / ħ)` of the effective action. -/
def actionExponential (G : GaugeFixing P) (ħ : ℝ) : List (stateFields P).Point → ℂ :=
  exponential (fun l => Complex.I / ħ * effectiveAction G l) (by simp [effectiveAction])

/-- The operator `ħ²Δ + Ω` of the modified quantum master equation of abelian BF theory.

See more: cmr-perturbative-quantum-gauge p.41
See more: cmr-perturbative-quantum-gauge p.18
Convention: `b` is meant odd symplectic, the BV structure of the residual fields, any other `b` is outside the source. `Δ` is the Laplacian of the residual fields, of `M` or of pieces that it is cut into, for the given pairing, constant on boundary fields; states are coefficient functions in linear coordinates. -/
def quantumOperator (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (ħ : ℝ)
    (f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) :
    List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ :=
  (ħ ^ 2 : ℝ) • laplacian b f + abelianBoundaryOperator P ħ f

end BVBFV
