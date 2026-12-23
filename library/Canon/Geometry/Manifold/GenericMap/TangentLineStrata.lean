import Canon.Geometry.Manifold.GenericMap.DoubleFoldLines
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# The tangent-line stratification of the double-fold stratum

A point of the multijet space `J^{(2,2)}(M, N)` is a pair of `2`-jets `σ₁`, `σ₂` at two distinct
points `x₁`, `x₂` of `M`. For a `2`-jet `σ` at `x`, with `K = ker dσ` and `L = coker dσ`, the map
(1.6) of the source is `T_x M → Hom(K, L)`, `v ↦ (u ↦ [D²σ(v, u)])` (`JetSpace.normalMap`); its
kernel is `C` (`JetSpace.tangentLine`), and `S₁^{(2),0}` is the set of `2`-jets of corank one at
which it is onto.

## Main definitions

* `Manifold.MultijetSpace.doubleFoldLineLocus`: the double-fold stratum
  `S₁,₀×₁,₀ = [(S₁^{(2),0} ∩ S₁,₀) × (S₁^{(2),0} ∩ S₁,₀)] ∩ β⁻¹(Δ_N)`.
* `Manifold.MultijetSpace.tangentLineStratification`: its two parts, where the image lines
  `dσ₁(C₁)` and `dσ₂(C₂)` coincide and where they differ.

## Main statements

* `Manifold.JetSpace.surjective_normalMap_of_mem_boardmanStratum`: for models of equal dimension
  the map (1.6) is onto at every fold jet, `S₁,₀ ⊆ S₁^{(2),0}`.
* `Manifold.JetSpace.map_tangentLine_eq_range`: at such a jet `C` is a complement of `K` of
  codimension one and `dσ(C) = im dσ`.
-/

open Set

noncomputable section
namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') (M : Type*)
  [TopologicalSpace M] [ChartedSpace H M] (N : Type*) [TopologicalSpace N] [ChartedSpace H' N]

namespace MultijetSpace

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- The double-fold stratum `S₁,₀×₁,₀ = [(S₁^{(2),0} ∩ S₁,₀) × (S₁^{(2),0} ∩ S₁,₀)] ∩ β⁻¹(Δ_N)` of
`J^{(2,2)}(M, N)`: the pairs of `2`-jets at distinct source points with a common target point,
each a fold jet (in the Thom–Boardman stratum `S₁,₀`) at which the map (1.6),
`T_x M → Hom(K, L)`, is onto. -/
def doubleFoldLineLocus : Set (MultijetSpace I I' M N fun _ : Fin 2 => 2) :=
  {p | (∀ i, Function.Surjective (JetSpace.normalMap (p.1 i)) ∧
      p.1 i ∈ JetSpace.boardmanStratum 1 0) ∧
    p ∈ coincidenceLocus I I' M N _}

/-- The **tangent-line stratification** of the double-fold stratum `S₁,₀×₁,₀ ⊆ J^{(2,2)}(M, N)`:
its two parts. A point `p` of `S₁,₀×₁,₀` is a pair of `2`-jets `σ₁`, `σ₂` at distinct source
points with a common target point `y`, each in `S₁^{(2),0} ∩ S₁,₀`. The kernel `Cᵢ` of the map
(1.6) of `σᵢ`, `T_{xᵢ} M → Hom(Kᵢ, Lᵢ)` with `Kᵢ = ker dσᵢ` and `Lᵢ = coker dσᵢ`, is the tangent
line of the fold curve at `xᵢ`, and `dσ₁(C₁)`, `dσ₂(C₂)` are two lines in `T_y N`. The part
`tangentLineStratification I I' M N true` consists of the `p` with `dσ₁(C₁) = dσ₂(C₂)` and the
part `tangentLineStratification I I' M N false` of those with `dσ₁(C₁) ≠ dσ₂(C₂)`: the preimages
of the two strata of the pairs of lines under `p ↦ (dσ₁(C₁), dσ₂(C₂))`.

See more: schommer-pries-thesis-2d-extended-tqft p.77
See more: schommer-pries-thesis-2d-extended-tqft p.40; schommer-pries-thesis-2d-extended-tqft p.77
Convention: two subsets of the multijet space, indexed by `Bool` (`true`: the lines coincide), defined without its smooth structure: the submersion to pairs of lines and the codimensions 4, 5 are not part of the definition. Models of any dimension are allowed; the source has `finrank = 2`. -/
def tangentLineStratification (coincide : Bool) :
    Set (MultijetSpace I I' M N fun _ : Fin 2 => 2) :=
  {p | p ∈ doubleFoldLineLocus I I' M N ∧
    ((JetSpace.tangentLine (p.1 0)).map (JetSpace.differential one_le_two (p.1 0) : E →ₗ[ℝ] E') =
      (JetSpace.tangentLine (p.1 1)).map (JetSpace.differential one_le_two (p.1 1) : E →ₗ[ℝ] E') ↔
      coincide = true)}

end MultijetSpace

namespace JetSpace

variable {I I' M N}

/-- The differential of a `2`-jet is the differential of its `1`-jet. -/
theorem differential_truncate_two (σ : JetSpace I I' M N 2) :
    differential le_rfl (truncate one_le_two σ) = differential one_le_two σ :=
  Quotient.inductionOn σ fun _ => rfl

/-- On `K = ker dσ` the map (1.6) is the intrinsic second derivative `K → Hom(K, L)`. -/
theorem normalMap_apply_of_mem_kernel (σ : JetSpace I I' M N 2) {v : E}
    (hv : v ∈ kernel one_le_two σ) :
    normalMap σ v = intrinsicSecondDerivative le_rfl σ ⟨v, hv⟩ :=
  rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- For models of equal dimension, the kernel and the cokernel of the differential of a fold jet
(in `S₁,₀`) are lines. -/
theorem finrank_kernel_cokernel_of_mem_boardmanStratum
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E') {σ : JetSpace I I' M N 2}
    (hσ : σ ∈ boardmanStratum 1 0) :
    Module.finrank ℝ (kernel one_le_two σ) = 1 ∧ Module.finrank ℝ (Cokernel one_le_two σ) = 1 := by
  have h0 : Module.finrank ℝ (LinearMap.range
      (differential le_rfl (truncate one_le_two σ) : E →ₗ[ℝ] E')) + 1 =
      min (Module.finrank ℝ E) (Module.finrank ℝ E') := hσ.1
  rw [differential_truncate_two, ← hdim, min_self] at h0
  have h2 := LinearMap.finrank_range_add_finrank_ker (differential one_le_two σ : E →ₗ[ℝ] E')
  have h3 := Submodule.finrank_quotient_add_finrank
    (LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] E'))
  refine ⟨?_, ?_⟩
  · change Module.finrank ℝ (LinearMap.ker (differential one_le_two σ : E →ₗ[ℝ] E')) = 1
    omega
  · change Module.finrank ℝ (E' ⧸ LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] E')) = 1
    omega

/-- For models of equal dimension, the intrinsic second derivative `K → Hom(K, L)` of a fold jet
(in `S₁,₀`) is injective. -/
theorem injective_intrinsicSecondDerivative (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
    {σ : JetSpace I I' M N 2} (hσ : σ ∈ boardmanStratum 1 0) :
    Function.Injective (intrinsicSecondDerivative le_rfl σ) := by
  obtain ⟨hK, hL⟩ := finrank_kernel_cokernel_of_mem_boardmanStratum hdim hσ
  have hH := Module.finrank_linearMap ℝ ℝ (kernel one_le_two σ) (Cokernel one_le_two σ)
  have h0 : Module.finrank ℝ (LinearMap.range (intrinsicSecondDerivative le_rfl σ)) + 0 =
      min (Module.finrank ℝ (kernel one_le_two σ))
        (Module.finrank ℝ (kernel one_le_two σ →ₗ[ℝ] Cokernel one_le_two σ)) := hσ.2
  rw [hH, hK, hL] at h0
  have h2 := LinearMap.finrank_range_add_finrank_ker (intrinsicSecondDerivative le_rfl σ)
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have h4 : Module.finrank ℝ (kernel (one_le_two.trans le_rfl) σ) = 1 := hK
  omega

/-- For models of equal dimension the map (1.6), `T_x M → Hom(K, L)`, is onto at every fold jet:
`S₁,₀ ⊆ S₁^{(2),0}`. -/
theorem surjective_normalMap_of_mem_boardmanStratum
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E') {σ : JetSpace I I' M N 2}
    (hσ : σ ∈ boardmanStratum 1 0) : Function.Surjective (normalMap σ) := by
  obtain ⟨hK, hL⟩ := finrank_kernel_cokernel_of_mem_boardmanStratum hdim hσ
  have hinj := injective_intrinsicSecondDerivative hdim hσ
  obtain ⟨k, hk⟩ : ∃ k : kernel one_le_two σ, k ≠ 0 :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := kernel one_le_two σ)).1 (by omega)
  have hne : normalMap σ (k : E) ≠ 0 := by
    rw [normalMap_apply_of_mem_kernel σ k.2]
    intro h
    exact hk (hinj (h.trans (map_zero _).symm))
  have hH := Module.finrank_linearMap ℝ ℝ (kernel one_le_two σ) (Cokernel one_le_two σ)
  rw [hK, hL] at hH
  have h1 : LinearMap.range (normalMap σ) ≠ ⊥ := fun h => hne (by
    have hm : normalMap σ (k : E) ∈ LinearMap.range (normalMap σ) := LinearMap.mem_range_self _ _
    rw [h] at hm
    exact (Submodule.mem_bot ℝ).1 hm)
  have h2 := Submodule.one_le_finrank_iff.2 h1
  have h3 := Submodule.finrank_le (LinearMap.range (normalMap σ))
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  omega

/-- For models of equal dimension and a fold jet `σ` at which the map (1.6) is onto, its kernel
`C` has codimension one, meets `K = ker dσ` in `0`, and `dσ(C)` is the whole image of `dσ`. -/
theorem map_tangentLine_eq_range (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
    {σ : JetSpace I I' M N 2}
    (hσ : Function.Surjective (normalMap σ) ∧ σ ∈ boardmanStratum 1 0) :
    Module.finrank ℝ (tangentLine σ) + 1 = Module.finrank ℝ E ∧
      (∀ v ∈ tangentLine σ, differential one_le_two σ v = 0 → v = 0) ∧
      (tangentLine σ).map (differential one_le_two σ : E →ₗ[ℝ] E') =
        LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] E') := by
  obtain ⟨hsurj, hb⟩ := hσ
  obtain ⟨hK, hL⟩ := finrank_kernel_cokernel_of_mem_boardmanStratum hdim hb
  have hinj := injective_intrinsicSecondDerivative hdim hb
  have hH := Module.finrank_linearMap ℝ ℝ (kernel one_le_two σ) (Cokernel one_le_two σ)
  rw [hK, hL] at hH
  have hC : Module.finrank ℝ (tangentLine σ) + 1 = Module.finrank ℝ E := by
    have h := LinearMap.finrank_range_add_finrank_ker (normalMap σ)
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, hH] at h
    change Module.finrank ℝ (LinearMap.ker (normalMap σ)) + 1 = _
    omega
  have hCK : ∀ v ∈ tangentLine σ, differential one_le_two σ v = 0 → v = 0 := by
    intro v hv hAv
    have hvK : v ∈ kernel one_le_two σ := hAv
    have h0 : intrinsicSecondDerivative le_rfl σ ⟨v, hvK⟩ = 0 := by
      rw [← normalMap_apply_of_mem_kernel σ hvK]
      exact hv
    exact congrArg Subtype.val (hinj (h0.trans (map_zero _).symm))
  refine ⟨hC, hCK, ?_⟩
  have hrange : Module.finrank ℝ (LinearMap.range
      (differential one_le_two σ : E →ₗ[ℝ] E')) + 1 = Module.finrank ℝ E := by
    have h2 := LinearMap.finrank_range_add_finrank_ker (differential one_le_two σ : E →ₗ[ℝ] E')
    have h4 : Module.finrank ℝ (LinearMap.ker (differential one_le_two σ : E →ₗ[ℝ] E')) = 1 := hK
    omega
  have hmap : Module.finrank ℝ ((tangentLine σ).map (differential one_le_two σ : E →ₗ[ℝ] E')) =
      Module.finrank ℝ (tangentLine σ) := by
    rw [← LinearMap.range_domRestrict]
    apply LinearMap.finrank_range_of_inj
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (hCK x x.2 hx)
  apply Submodule.eq_of_le_of_finrank_eq LinearMap.map_le_range
  omega

end JetSpace

end Manifold
