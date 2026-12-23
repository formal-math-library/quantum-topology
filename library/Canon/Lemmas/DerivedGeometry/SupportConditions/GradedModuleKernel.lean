import Canon.Lemmas.DerivedGeometry.EtaleLift.KoszulRegular
import Canon.Lemmas.DerivedGeometry.SupportConditions.TwistedKernel
import Mathlib.RingTheory.Flat.Basic

/-!
# The kernel of a module over the symmetric algebra

A module `E` over `S` with Koszul operators and elements `x` is a dg module over the exterior
algebra: the differential is `∑ xᵢ cᵢ` and the generators act by the `cᵢ`. Twisting by it is
linear in `E` over `S`, so what kills `E` kills the twist, and it is exact in `E` on flat
modules, so it carries short exact sequences of graded modules to triangles.
-/

open scoped TensorProduct

namespace DerivedGeometry

namespace SupportConditions

variable {B S E : Type*} [CommRing B] [CommRing S] [Algebra B S] [AddCommGroup E] [Module S E]
  [Module B E] [IsScalarTower B S E] {n : ℕ}

/-- The kernel of a module over `S` with Koszul operators and a parity anticommuting with the
contractions. -/
noncomputable def KoszulModule.ofOperators (K : KoszulOperators E n (1 : S)) (x : Fin n → S)
    (τ : E →ₗ[S] E) (hτ : ∀ v, τ (τ v) = v) (hτc : ∀ i v, τ (K.c i v) + K.c i (τ v) = 0) :
    KoszulModule (0 : Fin n → B) E where
  d := (K.d x n).restrictScalars B
  e i := (K.c i).restrictScalars B
  τ := τ.restrictScalars B
  d_d := K.d_d x n
  e_e := K.c_c
  e_self := K.c_self
  d_e i v := by simp [K.c_d]
  τ_τ := hτ
  τ_d v := by
    simp only [LinearMap.restrictScalars_apply, KoszulOperators.d_apply, map_sum, map_smul,
      ← Finset.sum_add_distrib, ← smul_add, hτc, smul_zero, Finset.sum_const_zero]
  τ_e := hτc

variable {f : Fin n → B} {C : Type*} [AddCommGroup C] [Module B C]

/-- What kills the module kills its twist: scalars of `S` act on the twist by maps of modules. -/
theorem KoszulModule.twist_ofOperators_smul (M : KoszulModule f C)
    (K : KoszulOperators E n (1 : S)) (x : Fin n → S) (τ : E →ₗ[S] E) (hτ : ∀ v, τ (τ v) = v)
    (hτc : ∀ i v, τ (K.c i v) + K.c i (τ v) = 0) (s : S) :
    let L := KoszulModule.ofOperators (B := B) K x τ hτ hτc
    let φ := ((s • LinearMap.id : E →ₗ[S] E).restrictScalars B).lTensor C
    (∀ z, φ ((M.twist L).d z) = (M.twist L).d (φ z)) ∧
      (∀ i z, φ ((M.twist L).e i z) = (M.twist L).e i (φ z)) ∧
      (s ∈ Module.annihilator S E → φ = 0) := by
  intro L φ
  obtain ⟨hd, he⟩ := M.twist_map_kernel L L ((s • LinearMap.id : E →ₗ[S] E).restrictScalars B)
    (fun q => by simp [L, ofOperators]) (fun i q => by simp [L, ofOperators])
  refine ⟨hd, he, fun hs => ?_⟩
  have : (s • LinearMap.id : E →ₗ[S] E).restrictScalars B = 0 :=
    LinearMap.ext fun v => Module.mem_annihilator.mp hs v
  simp only [φ, this, LinearMap.lTensor_zero]

/-- Twisting a flat module is exact in the kernel: short exact sequences of kernels give short
exact sequences of twists. -/
theorem KoszulModule.twist_shortExact [Module.Flat B C] {E₁ E₂ E₃ : Type*} [AddCommGroup E₁]
    [Module B E₁] [AddCommGroup E₂] [Module B E₂] [AddCommGroup E₃] [Module B E₃]
    (α : E₁ →ₗ[B] E₂) (β : E₂ →ₗ[B] E₃) (hα : Function.Injective α)
    (hαβ : Function.Exact α β) (hβ : Function.Surjective β) :
    Function.Injective (α.lTensor C) ∧ Function.Exact (α.lTensor C) (β.lTensor C) ∧
      Function.Surjective (β.lTensor C) :=
  ⟨Module.Flat.lTensor_preserves_injective_linearMap α hα, lTensor_exact C hαβ hβ,
    LinearMap.lTensor_surjective C hβ⟩

end SupportConditions

end DerivedGeometry
