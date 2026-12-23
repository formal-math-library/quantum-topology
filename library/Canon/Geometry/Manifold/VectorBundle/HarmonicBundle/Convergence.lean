import Canon.Geometry.Manifold.VectorBundle.HarmonicBundle
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Seminorm

open Filter Topology

namespace HarmonicBundle

namespace FormComplex

variable (R : Type*) [Ring R] [Algebra ℂ R]
variable {A B C : Type*} [AddCommGroup A] [Module ℂ A] [Module R A] [IsScalarTower ℂ R A]
  [AddCommGroup B] [Module ℂ B] [Module R B] [IsScalarTower ℂ R B]
  [AddCommGroup C] [Module ℂ C] [Module R C] [IsScalarTower ℂ R C]

/-- A metric-preserving `C^∞` isomorphism of harmonic bundles `V₁ ≅ V₂` over a common base `X`,
acting on forms by `1 ⊗ φ`: an isomorphism `A^•(V₁) ≃ A^•(V₂)` of the forms, linear over the
algebra `R = A^•(X)` of scalar forms (so induced by a map of bundles), which carries
`A^{p,q}(V₁)` onto `A^{p,q}(V₂)`, commutes with `Λ` and preserves the `L²` products (the metrics
being preserved). The operators `D`, `D''` are not required to be preserved: comparing them is
the point of convergence.
See more: Simpson, Higgs bundles and local systems, §2 (A compactness property), prose before
Lemma 2.8.
Catalogue: rt-def-convergence-sequence-harmonic-bundles. -/
structure MetricEquiv (E : FormComplex A) (F : FormComplex B) where
  /-- The isomorphism `1 ⊗ φ` on forms, linear over the scalar forms `R = A^•(X)`. -/
  equiv : A ≃ₗ[R] B
  /-- `φ` carries the forms of type `(p, q)` onto the forms of type `(p, q)`. -/
  map_type : ∀ i : ℕ × ℕ, (E.type i).map (equiv.restrictScalars ℂ : A →ₗ[ℂ] B) = F.type i
  /-- `φ` preserves the metrics, hence the `L²` products. -/
  inner_map : ∀ x y : A, F.inner (equiv x) (equiv y) = E.inner x y
  /-- `φ` commutes with `Λ`, which acts on the form factor only. -/
  map_lambda : ∀ x : A, equiv (E.lambda x) = F.lambda (equiv x)

namespace MetricEquiv

variable {R}

/-- The identity of a harmonic bundle, as a metric-preserving isomorphism.
See more: Simpson, Higgs bundles and local systems, §2 (A compactness property), prose before
Lemma 2.8.
Catalogue: rt-def-convergence-sequence-harmonic-bundles. -/
def refl (E : FormComplex A) : MetricEquiv R E E where
  equiv := LinearEquiv.refl R A
  map_type i := Submodule.map_id (E.type i)
  inner_map _ _ := rfl
  map_lambda _ := rfl

/-- The inverse `φ⁻¹ : V₂ ≅ V₁` of a metric-preserving isomorphism `φ : V₁ ≅ V₂`.
See more: Simpson, Higgs bundles and local systems, §2 (A compactness property), prose before
Lemma 2.8.
Catalogue: rt-def-convergence-sequence-harmonic-bundles. -/
def symm {E : FormComplex A} {F : FormComplex B} (φ : MetricEquiv R E F) : MetricEquiv R F E where
  equiv := φ.equiv.symm
  map_type i := (Submodule.map_symm_eq_iff (φ.equiv.restrictScalars ℂ)).2 (φ.map_type i)
  inner_map x y := by
    rw [← φ.inner_map, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  map_lambda x := φ.equiv.injective <| by
    rw [LinearEquiv.apply_symm_apply, φ.map_lambda, LinearEquiv.apply_symm_apply]

/-- The composite `ψ ∘ φ : V₁ ≅ V₃` of metric-preserving isomorphisms `φ : V₁ ≅ V₂` and
`ψ : V₂ ≅ V₃`.
See more: Simpson, Higgs bundles and local systems, §2 (A compactness property), prose before
Lemma 2.8.
Catalogue: rt-def-convergence-sequence-harmonic-bundles. -/
def trans {E : FormComplex A} {F : FormComplex B} {G : FormComplex C} (φ : MetricEquiv R E F)
    (ψ : MetricEquiv R F G) : MetricEquiv R E G where
  equiv := φ.equiv.trans ψ.equiv
  map_type i := by
    rw [← ψ.map_type i, ← φ.map_type i, ← Submodule.map_comp]
    rfl
  inner_map x y := (ψ.inner_map _ _).trans (φ.inner_map x y)
  map_lambda x := by
    change ψ.equiv (φ.equiv _) = _
    rw [φ.map_lambda, ψ.map_lambda]
    rfl

end MetricEquiv

end FormComplex

/-- A sequence of harmonic bundles `V_i` (form complexes `E i`) over a common base `X` converges
to the harmonic bundle `V` (form complex `F`) over `X` with respect to the norm `ν` if there are
metric-preserving `C^∞` isomorphisms of bundles `φ_i : V_i ≅ V` (linear over the algebra
`R = A^•(X)` of scalar forms) such that `ν(φ_i(D_i) - D) → 0` and `ν(φ_i(D''_i) - D'') → 0`,
where `φ_i(T) = φ_i ∘ T ∘ φ_i⁻¹`.
See more: Simpson, Higgs bundles and local systems, §2 (A compactness property), prose before
Lemma 2.8.
Catalogue: rt-def-convergence-sequence-harmonic-bundles. -/
def ConvergesTo (R : Type*) [Ring R] [Algebra ℂ R] {A : ℕ → Type*} [∀ i, AddCommGroup (A i)]
    [∀ i, Module ℂ (A i)] [∀ i, Module R (A i)] [∀ i, IsScalarTower ℂ R (A i)]
    (E : ∀ i, FormComplex (A i)) {B : Type*} [AddCommGroup B] [Module ℂ B] [Module R B]
    [IsScalarTower ℂ R B] (F : FormComplex B) (ν : Seminorm ℂ (Module.End ℂ B)) : Prop :=
  ∃ φ : ∀ i, FormComplex.MetricEquiv R (E i) F,
    Tendsto (fun i => ν (((φ i).equiv.restrictScalars ℂ).conj (E i).d - F.d)) atTop (𝓝 0) ∧
      Tendsto (fun i => ν (((φ i).equiv.restrictScalars ℂ).conj (E i).dDoublePrime -
        F.dDoublePrime)) atTop (𝓝 0)

end HarmonicBundle
