import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The universal construction

A matrix `z : B → A → ℂ` pairs the free vector spaces on `B` and on `A`; each of them is divided
by its kernel, and maps of generators which are adjoint for two such matrices descend to the
quotients.

## Main definitions

* `UniversalConstruction.inducedPairing z`: the pairing of the two quotients.
* `UniversalConstruction.map`: the map induced by adjoint maps of generators.
-/

noncomputable section

namespace UniversalConstruction

variable {A B A' B' : Type*}

def pairing (z : B → A → ℂ) : (B →₀ ℂ) →ₗ[ℂ] (A →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ fun b => Finsupp.linearCombination ℂ (z b)

abbrev space (z : B → A → ℂ) : Type _ := (A →₀ ℂ) ⧸ LinearMap.ker (pairing z).flip

abbrev coSpace (z : B → A → ℂ) : Type _ := (B →₀ ℂ) ⧸ LinearMap.ker (pairing z)

def inducedPairing (z : B → A → ℂ) : coSpace z →ₗ[ℂ] space z →ₗ[ℂ] ℂ :=
  (pairing z).liftQ₂ _ _ le_rfl le_rfl

def map {z : B → A → ℂ} {z' : B' → A' → ℂ} (f : A → A' →₀ ℂ) (g : B' → B →₀ ℂ)
    (h : ∀ a b', pairing z' (Finsupp.single b' 1) (f a) = pairing z (g b') (Finsupp.single a 1)) :
    space z →ₗ[ℂ] space z' :=
  have key : ∀ b' (v : A →₀ ℂ),
      pairing z' (Finsupp.single b' 1) (Finsupp.linearCombination ℂ f v) =
        pairing z (g b') v := fun b' v => by
    induction v using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add v w hv hw => rw [map_add, map_add, map_add, hv, hw]
    | single a c =>
      rw [← Finsupp.smul_single_one a c]
      simp only [map_smul, Finsupp.linearCombination_single, one_smul, h]
  Submodule.mapQ _ _ (Finsupp.linearCombination ℂ f) fun v hv => by
    refine LinearMap.mem_ker.2 (Finsupp.lhom_ext fun b' c => ?_)
    have hv' := LinearMap.congr_fun (LinearMap.mem_ker.1 hv) (g b')
    simp only [LinearMap.flip_apply, LinearMap.zero_apply] at hv' ⊢
    rw [← Finsupp.smul_single_one b' c, map_smul, LinearMap.smul_apply, key, hv', smul_zero]

end UniversalConstruction
