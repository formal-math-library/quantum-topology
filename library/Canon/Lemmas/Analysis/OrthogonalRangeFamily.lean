/-
The orthogonal complements of the ranges of a continuous family of injective linear maps.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Orthogonal complements of the ranges of a continuous family of linear maps

Let `A x : E →L[ℝ] V` be a family of linear maps between finite-dimensional inner product
spaces, continuous in `x` on an open set, and let `N x` be the orthogonal complement of the range
of `A x`.  Near a point `x₀` at which `A x₀` is injective the spaces `N x` form a trivial family:
every vector `w` of `N x₀` has exactly one translate `Ψ x w` by a vector of the range of `A x₀`
that lies in `N x`, and `Ψ x` is linear and continuous in `x`.

## Main result

* `ContinuousLinearMap.exists_continuousOn_orthogonal_range`: the family `Ψ`.
-/

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X] {E V : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The Gram operator `A† A` of an injective linear map `A` between finite-dimensional inner
product spaces is invertible. -/
theorem isUnit_adjoint_comp_self {A : E →L[ℝ] V} (hA : Function.Injective A) :
    IsUnit (adjoint A ∘L A) := by
  rw [isUnit_iff_bijective]
  have hinj : Function.Injective (adjoint A ∘L A) := by
    refine (injective_iff_map_eq_zero _).2 fun s hs ↦ ?_
    have h1 : ⟪A s, A s⟫_ℝ = 0 := by
      rw [← adjoint_inner_left A s (A s)]
      exact (congrArg (fun t : E ↦ ⟪t, s⟫_ℝ) hs).trans (inner_zero_left s)
    exact hA ((inner_self_eq_zero.1 h1).trans (map_zero A).symm)
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := ((adjoint A ∘L A : E →L[ℝ] E) :
    E →ₗ[ℝ] E))).1 hinj⟩

/-- Let `A x : E →L[ℝ] V` be linear maps between finite-dimensional inner product spaces,
continuous in `x` on an open set `s`, with `A x₀` injective at a point `x₀` of `s`.  On an open
neighbourhood `u` of `x₀` there are linear maps `Ψ x : V →L[ℝ] V`, continuous in `x`, such that
for every `w` orthogonal to the range of `A x₀` the vector `Ψ x w` is orthogonal to the range of
`A x` and differs from `w` by a vector of the range of `A x₀`, and is the only such vector. -/
theorem exists_continuousOn_orthogonal_range {A : X → E →L[ℝ] V} {s : Set X} (hs : IsOpen s)
    (hA : ContinuousOn A s) {x₀ : X} (hx₀ : x₀ ∈ s) (h₀ : Function.Injective (A x₀)) :
    ∃ u : Set X, IsOpen u ∧ x₀ ∈ u ∧ u ⊆ s ∧ ∃ Ψ : X → V →L[ℝ] V, ContinuousOn Ψ u ∧
      (∀ x ∈ u, ∀ w : V, Ψ x w ∈ (LinearMap.range (A x : E →ₗ[ℝ] V))ᗮ ∧
        w - Ψ x w ∈ LinearMap.range (A x₀ : E →ₗ[ℝ] V)) ∧
      ∀ x ∈ u, ∀ v ∈ (LinearMap.range (A x : E →ₗ[ℝ] V))ᗮ, ∀ w : V,
        v - w ∈ LinearMap.range (A x₀ : E →ₗ[ℝ] V) → Ψ x w = v := by
  have hT : ContinuousOn (fun x ↦ adjoint (A x) ∘L A x₀) s :=
    ((adjoint (𝕜 := ℝ) (E := E) (F := V)).continuous.comp_continuousOn hA).clm_comp
      continuousOn_const
  refine ⟨s ∩ (fun x ↦ adjoint (A x) ∘L A x₀) ⁻¹' {T | IsUnit T},
    hT.isOpen_inter_preimage hs Units.isOpen, ⟨hx₀, isUnit_adjoint_comp_self h₀⟩,
    Set.inter_subset_left,
    fun x ↦ ContinuousLinearMap.id ℝ V -
      A x₀ ∘L Ring.inverse (adjoint (A x) ∘L A x₀) ∘L adjoint (A x), ?_, ?_, ?_⟩
  · refine continuousOn_const.sub (continuousOn_const.clm_comp (ContinuousOn.clm_comp ?_
      ((adjoint (𝕜 := ℝ) (E := E) (F := V)).continuous.comp_continuousOn
        (hA.mono Set.inter_subset_left))))
    intro x hx
    obtain ⟨U, hU⟩ := hx.2
    have hU' : (U : E →L[ℝ] E) = adjoint (A x) ∘L A x₀ := hU
    have h1 : ContinuousAt Ring.inverse (adjoint (A x) ∘L A x₀) := by
      rw [← hU']
      exact NormedRing.inverse_continuousAt U
    exact ContinuousAt.comp_continuousWithinAt (f := fun x ↦ adjoint (A x) ∘L A x₀)
      (g := Ring.inverse) h1 ((hT x hx.1).mono Set.inter_subset_left)
  · intro x hx w
    have h1 : (adjoint (A x) ∘L A x₀) * Ring.inverse (adjoint (A x) ∘L A x₀) = 1 :=
      Ring.mul_inverse_cancel _ hx.2
    have h2 : adjoint (A x) (A x₀ (Ring.inverse (adjoint (A x) ∘L A x₀) (adjoint (A x) w))) =
        adjoint (A x) w := congrArg (fun T : E →L[ℝ] E ↦ T (adjoint (A x) w)) h1
    refine ⟨?_, Ring.inverse (adjoint (A x) ∘L A x₀) (adjoint (A x) w),
      (sub_sub_cancel w _).symm⟩
    rw [orthogonal_range, LinearMap.mem_ker]
    show adjoint (A x)
      (w - A x₀ (Ring.inverse (adjoint (A x) ∘L A x₀) (adjoint (A x) w))) = 0
    rw [map_sub, h2, sub_self]
  · rintro x hx v hv w ⟨t, ht⟩
    rw [orthogonal_range, LinearMap.mem_ker] at hv
    have hv' : adjoint (A x) v = 0 := hv
    have h1 : Ring.inverse (adjoint (A x) ∘L A x₀) * (adjoint (A x) ∘L A x₀) = 1 :=
      Ring.inverse_mul_cancel _ hx.2
    have h2 : Ring.inverse (adjoint (A x) ∘L A x₀) (adjoint (A x) (A x₀ t)) = t :=
      congrArg (fun T : E →L[ℝ] E ↦ T t) h1
    have ht' : A x₀ t = v - w := ht
    have h3 : adjoint (A x) (A x₀ t) = -adjoint (A x) w := by
      rw [ht', map_sub, hv', zero_sub]
    rw [h3, map_neg] at h2
    show w - A x₀ (Ring.inverse (adjoint (A x) ∘L A x₀) (adjoint (A x) w)) = v
    rw [← neg_eq_iff_eq_neg.2 h2.symm, map_neg, ht']
    abel

end ContinuousLinearMap
