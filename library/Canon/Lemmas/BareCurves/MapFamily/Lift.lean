/-
Fields along the maps near a given one, as functions.
-/
import Canon.Lemmas.BareCurves.MapFamily.Equation

/-!
# Fields along the maps near a given one

The maps near a given map `u` are given by small functions, with values in a trivial bundle in which
the tangent spaces along `u` are a summand.  The fields along these maps are given by the functions
with values in the summand.

## Main results

* `BareCurves.IsAddition.contMDiffAt_fibreDeriv_apply`,
  `BareCurves.IsAddition.contMDiffAt_liftAlong`: smooth functions correspond to smooth fields.
* `BareCurves.IsAddition.curveDeriv_of_familyTerm`, `BareCurves.IsAddition.familyTerm_eq_zero`:
  holomorphic maps correspond to solutions of the equation of functions.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {n : ℕ} {L : Set X} {u : S → X} {I : S → E →L[ℝ] E}
  {R : S → Set E} {a : S → E →L[ℝ] (Fin n → ℂ)} {b : S → (Fin n → ℂ) →L[ℝ] E}
  {F : S → (Fin n → ℂ) → X} {ρ : ℝ} (hF : IsAddition L u a b F ρ)

section Fields

variable {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
  {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N] {x₀ : N} {p : N → S}
  {z ζ : N → Fin n → ℂ} {ξ : N → E} (hp : ContMDiffAt K (𝓡∂ 2) ∞ p x₀)
  (hz : ContMDiffAt K 𝓘(ℝ, Fin n → ℂ) ∞ z x₀) (hzρ : z x₀ ∈ ball 0 ρ)
include hF hp hz hzρ

/-- Smooth functions give smooth fields. -/
theorem IsAddition.contMDiffAt_fibreDeriv_apply [IsManifold (𝓡∂ 2) ∞ S]
    (hζ : ContMDiffAt K 𝓘(ℝ, Fin n → ℂ) ∞ ζ x₀) :
    ContMDiffAt K 𝓘(ℝ, E).tangent ∞ (fun x => (⟨F (p x) (z x),
      (fibreDeriv F (p x) (z x) (ζ x) : E)⟩ : TangentBundle 𝓘(ℝ, E) X)) x₀ := by
  have h1 : ContMDiffAt K ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ).tangent) ∞
      (fun x => (p x, (⟨z x, ζ x⟩ : TangentBundle 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ)))) x₀ :=
    hp.prodMk (contMDiffAt_field_iff.2 ⟨hz, hζ.congr_of_eventuallyEq (.of_forall fun x =>
      congrArg (fun L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) => L (ζ x))
        (TangentBundle.coordChange_model_space _ _ _))⟩)
  exact (contMDiffAt_familyDeriv (f := F) (v := (p x₀, ⟨z x₀, ζ x₀⟩))
    (hF.contMDiffAt hzρ)).comp x₀ h1

/-- Smooth fields are given by smooth functions with values in the summand. -/
theorem IsAddition.contMDiffAt_liftAlong [IsManifold (𝓡∂ 2) ∞ S] [FiniteDimensional ℝ E]
    (h : IsTangentSummand u I R a b) (hξ : ContMDiffAt K 𝓘(ℝ, E).tangent ∞
      (fun x => (⟨F (p x) (z x), ξ x⟩ : TangentBundle 𝓘(ℝ, E) X)) x₀) :
    ContMDiffAt K 𝓘(ℝ, Fin n → ℂ) ∞
      (fun x => liftAlong (a (p x)) (fibreDeriv F (p x) (z x)) (ξ x)) x₀ := by
  refine contMDiffAt_of_field_apply (g := fun x => F (p x) (z x))
    (M := fun x => fibreDeriv F (p x) (z x)) (π := fun x => .id ℝ _ - (a (p x)).comp (b (p x)))
    (fun c => hF.contMDiffAt_fibreDeriv_apply hp hz hzρ contMDiffAt_const)
    (fun c => contMDiffAt_const.sub ((h.contMDiff_comp.contMDiffAt.comp x₀ hp).clm_apply
      contMDiffAt_const))
    (fun v hv hv' => eq_zero_of_apply (hF.eq_zero _ _ hzρ) hv (sub_eq_zero.1 hv').symm) ?_ ?_
  · refine hξ.congr_of_eventuallyEq ?_
    filter_upwards [hz.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hzρ)] with x hx
    exact congrArg (fun v : E => (⟨F (p x) (z x), v⟩ : TangentBundle 𝓘(ℝ, E) X))
      (apply_liftAlong (hF.eq_zero _ _ hx) (ξ x))
  · exact (contMDiffAt_const (c := (0 : Fin n → ℂ))).congr_of_eventuallyEq (.of_forall fun x =>
      sub_eq_zero.2 (proj_liftAlong (h.apply_apply (p x)) (ξ x)).symm)

end Fields

section Holomorphic

variable {Q : Type} {J' : Q → S → EndoField E X}
  {j : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {τ : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)} {q : Q} {z : S → Fin n → ℂ}
  [FiniteDimensional ℝ E] (h : IsTangentSummand u I R a b)
  (hz : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) z) (hzρ : ∀ p, z p ∈ ball 0 ρ)
  (hj : ∀ p v, j q p (j q p v) = -v)
include hF h hz hzρ hj

/-- The solutions of the equation of functions give holomorphic maps. -/
theorem IsAddition.curveDeriv_of_familyTerm (h0 : ∀ p v,
      familyTerm (j q) (mapStructure J' a b F q) (mapForm J' j a b F τ q) z p v = 0)
    (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
    curveDeriv (E := E) (fun p => F p (z p)) p (j q p v) =
      structureAt (J' q p) (F p (z p)) (curveDeriv (fun p => F p (z p)) p v) := by
  have h1 := hF.apply_familyTerm h (J' := J') (j := j) (τ := τ) (q := q) (hzρ p) (hz p) (j q p v)
  rw [h0, map_zero, hj, map_neg, map_neg, ← sub_eq_add_neg] at h1
  exact sub_eq_zero.1 h1.symm

/-- Functions with values in the summand that give holomorphic maps solve the equation. -/
theorem IsAddition.familyTerm_eq_zero (hab : ∀ p, a p (b p (z p)) = z p) (hτ : τ q = 0)
    (hh : ∀ p v, curveDeriv (E := E) (fun p => F p (z p)) p (j q p v) =
      structureAt (J' q p) (F p (z p)) (curveDeriv (fun p => F p (z p)) p v))
    (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
    familyTerm (j q) (mapStructure J' a b F q) (mapForm J' j a b F τ q) z p v = 0 := by
  refine eq_zero_of_apply (b := b p) (hF.eq_zero p _ (hzρ p)) ?_
    (h.proj_familyTerm (.of_forall hab) (hz p) (congrFun hτ p) v)
  rw [hF.apply_familyTerm h (hzρ p) (hz p), ← hh, hj, map_neg, add_neg_cancel]

end Holomorphic

end BareCurves
