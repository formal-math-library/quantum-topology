/-
Cycles representing the top class of two families of circles that are equivalent by isotopies
and handleslides.
-/
import Canon.HeegaardFloer.Holomorphic.Flavour

/-!
# The top generator

Two families of circles related by isotopies and handleslides make, with the basepoint, a diagram
of a connected sum of copies of `S¹ × S²`.  The highest non-zero degree of its group `HF^{≤0}` in
the torsion `Spin^c` structure has one non-zero class `Θ`.

## Main definitions

* `FloerAnalysis.IsTorsionGenerator`, `FloerAnalysis.IsTorsionDegree`: torsion generators and a
  lift of their relative grading.
* `FloerAnalysis.AreInOneSpinClass`: two generators are joined by a class of Whitney disks.
* `FloerAnalysis.IsTopGenerator a b z J θ`: the chain `θ` represents `Θ`.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (a b : Fin d → Set S) (z : S)

/-- The generator `y` belongs to a torsion `Spin^c` structure: every class from `y` to itself
has Maslov index twice its multiplicity at `z`.

See more: ozsvath-szabo-holomorphic-disks p.80 ; ozsvath-szabo-holomorphic-disks p.37
Convention: torsion is read, equivalently by OS Theorem 4.9, from `⟨c₁(s), H(P)⟩ = μ(φ) - 2 n_z(φ) = 0` on classes from the generator to itself, so no three-manifold is needed; meant for transverse circles with `z` off them, where classes have one index and one multiplicity; else vacuous (a default). -/
def IsTorsionGenerator (y : ↥(torus a ∩ torus b)) : Prop :=
  ∀ (φ : WhitneyClass (torus a) (torus b) (y : SymmetricProductSpace S d) y) (μ n : ℤ),
    IsMaslovIndex a b φ μ →
      HasClassMultiplicity SymmetricProductSpace.mk a b z φ n → μ = 2 * n

/-- The generators `y` and `y'` are *in one* `Spin^c` *structure*: some class of Whitney disks
leads from `y` to `y'`, with a Maslov index and a multiplicity at `z`.  For transverse circles
with `z` off them every class has both, so this asks that `π₂(y, y')` be not empty. -/
def AreInOneSpinClass (y y' : ↥(torus a ∩ torus b)) : Prop :=
  ∃ (φ : WhitneyClass (torus a) (torus b) (y : SymmetricProductSpace S d) y') (μ n : ℤ),
    IsMaslovIndex a b φ μ ∧ HasClassMultiplicity SymmetricProductSpace.mk a b z φ n

/-- The function `M` is a lift of the relative grading of the torsion generators: along every
class `φ` from one of them, `y`, to another, `y'`, it drops by `μ(φ) - 2 n_z(φ)`. -/
def IsTorsionDegree (M : ↥(torus a ∩ torus b) → ℤ) : Prop :=
  ∀ y y', IsTorsionGenerator a b z y → IsTorsionGenerator a b z y' →
    ∀ (φ : WhitneyClass (torus a) (torus b) (y : SymmetricProductSpace S d) y') (μ n : ℤ),
      IsMaslovIndex a b φ μ →
        HasClassMultiplicity SymmetricProductSpace.mk a b z φ n → M y - M y' = μ - 2 * n

/-- The chain `v` in the levels `i ≤ 0` is supported on pairs `[y, i]` with `y` a torsion
generator and of degree `M y + 2 i` equal to `e`. -/
def IsHomogeneousTorsion (M : ↥(torus a ∩ torus b) → ℤ) (e : ℤ)
    (v : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2) : Prop :=
  ∀ p ∈ v.support, IsTorsionGenerator a b z p.1 ∧ M p.1 + 2 * (p.2 : ℤ) = e

/-- The differential of the complex `CF^{≤0}(a, b)` on the pairs `[y, i]` with `i ≤ 0`. -/
noncomputable def nonPositiveDifferential
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    (↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2) :=
  levelDifferential (fun x y : ↥(torus a ∩ torus b) =>
    levelCount SymmetricProductSpace.mk a b z J (x : SymmetricProductSpace S d) y) (Set.Iic 0)

/-- The chain `θ` of `CF^{≤0}(a, b)`, on the pairs `[y, i]` with `i ≤ 0`, *represents the top
generator* `Θ` in the torsion structure `s₀`: all torsion generators are in one `Spin^c`
structure, so that their relative grading `M` is fixed up to one constant; `θ` is a cycle of
torsion generators of one degree `e` that is not a boundary; every other such cycle of degree `e`
is homologous to `0` or to `θ`; and every such cycle of higher degree is a boundary.

See more: jtz-naturality-mapping-class p.99 ; ozsvath-szabo-holomorphic-disks p.84
Convention: levels i ≤ 0, one down HF⁻; F₂ as JTZ p.99; over ℤ it is `FarFloer.ContactIndependence.IsIntegralTopGenerator`; meant for generic J and admissible pairs related by isotopies and handleslides, else bad counts zero; holds of nothing without s₀ (c₁ = 0) and top group F₂; existence is a theorem. -/
def IsTopGenerator
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (θ : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2) : Prop :=
  (∀ y y', IsTorsionGenerator a b z y → IsTorsionGenerator a b z y' →
    AreInOneSpinClass a b z y y') ∧
  ∃ (M : ↥(torus a ∩ torus b) → ℤ) (e : ℤ),
    IsTorsionDegree a b z M ∧ IsHomogeneousTorsion a b z M e θ ∧
    nonPositiveDifferential a b z J θ = 0 ∧
    θ ∉ LinearMap.range (nonPositiveDifferential a b z J) ∧
    (∀ θ' : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2,
      IsHomogeneousTorsion a b z M e θ' → nonPositiveDifferential a b z J θ' = 0 →
        θ' ∈ LinearMap.range (nonPositiveDifferential a b z J) ∨
          θ' - θ ∈ LinearMap.range (nonPositiveDifferential a b z J)) ∧
    ∀ (e' : ℤ) (θ' : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2),
      e < e' → IsHomogeneousTorsion a b z M e' θ' → nonPositiveDifferential a b z J θ' = 0 →
        θ' ∈ LinearMap.range (nonPositiveDifferential a b z J)

end FloerAnalysis
