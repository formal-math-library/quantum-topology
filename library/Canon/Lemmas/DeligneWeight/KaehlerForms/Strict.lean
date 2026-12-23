/-
The Hodge filtration of the complex valued forms on a closed Kähler manifold.
-/
import Canon.Lemmas.DeligneWeight.KaehlerForms.Algebra
import Canon.Lemmas.DeligneWeight.KaehlerForms.Decomposition

/-!
# The Hodge filtration of a closed Kähler manifold

On a closed Kähler manifold the exterior derivative of complex valued forms is strict for the Hodge
filtration, and on the cohomology of degree `q` the Hodge filtration and its conjugate are opposed.

## Main results

* `FurtherNotions.DeligneWeight.isHodgeProjection`: the projections for the types.
* `FurtherNotions.DeligneWeight.isDdc_delForm`: the lemma of `d` and `∂`.
* `FurtherNotions.DeligneWeight.exists_complexFormDeriv_eq`: the exterior derivative is strict.
* `FurtherNotions.DeligneWeight.exists_sub_conjForms_mem` and
  `FurtherNotions.DeligneWeight.mem_coboundaries_of_sub_conjForms_mem`: the filtrations are opposed.
-/

open ComplexConjugate Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

open FurtherNotions.WeightFiltration
open FilteredCohomology (coboundaries)

universe u

variable {n : ℕ} {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {q : ℕ}

/-- The projections for the types of the smooth complex valued forms. -/
theorem isHodgeProjection (hM : CommutesWithCharts J M) (hJ : ∀ v, J (J v) = -v) :
    IsHodgeProjection (complexFormDeriv (𝓡 n) M) (delForm hM) (hodgeProjection hM) where
  apply_apply a b q η := ext_formAt fun x => by
    simp only [formAt_hodgeProjection, hodgePart_hodgePart hJ]
  zero_apply q η := ext_formAt fun x => by rw [formAt_hodgeProjection, hodgePart_zero]
  apply_c a q := map_eq_of_isType hM hJ (f := hodgeProjection hM (a + 1) (q + 1) ∘ₗ delForm hM q)
    (g := delForm hM q ∘ₗ hodgeProjection hM a q) fun b hb η hη => by
      have h1 : hodgeProjection hM a q η = if a ≤ b then η else 0 := ext_formAt fun x => by
        rw [formAt_hodgeProjection, hodgePart_eq_of_isType hb (hη x)]
        split_ifs <;> simp
      refine ext_formAt fun x => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, formAt_hodgeProjection, h1,
        hodgePart_eq_of_isType (Nat.succ_le_succ hb) (isType_delForm hM hJ hb hη x)]
      split_ifs <;> first | omega | simp
  apply_d_sub_c a q := map_eq_of_isType hM hJ
    (f := hodgeProjection hM a (q + 1) ∘ₗ (complexFormDeriv (𝓡 n) M q - delForm hM q))
    (g := (complexFormDeriv (𝓡 n) M q - delForm hM q) ∘ₗ hodgeProjection hM a q)
    fun b hb η hη => by
      have h1 : hodgeProjection hM a q η = if a ≤ b then η else 0 := ext_formAt fun x => by
        rw [formAt_hodgeProjection, hodgePart_eq_of_isType hb (hη x)]
        split_ifs <;> simp
      refine ext_formAt fun x => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply, formAt_hodgeProjection,
        h1, hodgePart_eq_of_isType (by omega) (isType_sub_delForm hM hJ hb hη x)]
      split_ifs <;> simp

/-- The conjugates of the forms in the Hodge filtration. -/
theorem hodgeProjection_conjForms (hM : CommutesWithCharts J M) (hJ : ∀ v, J (J v) = -v) {a : ℕ}
    (ha : a ≤ q + 1) (η : complexForms (𝓡 n) M q) : hodgeProjection hM a q (conjForms M q η) =
      conjForms M q (η - hodgeProjection hM (q + 1 - a) q η) := ext_formAt fun x => by
  rw [formAt_hodgeProjection]
  refine (hodgePart_conjForm hJ ha (formAt x η)).trans ?_
  rw [← formAt_hodgeProjection hM, ← map_sub]
  rfl

section Kaehler

variable [T2Space M] [CompactSpace M] {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞
  (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)} (h : IsKahler J g)

include h

/-- **The lemma of `d` and `∂`** on the complex valued forms of a closed Kähler manifold. -/
theorem isDdc_delForm : IsDdc (complexFormDeriv (𝓡 n) M) (delForm h.commutes) :=
  isDdc_of_equiv (complexFormsEquiv (𝓡 n) M) (fun _ => complexFormsEquiv_complexFormDeriv)
    (fun _ => complexFormsEquiv_delForm h.commutes)
    (h.isDdc.del fun _ η => Subtype.ext (extDeriv_extDeriv η.2))

/-- **The exterior derivative is strict** for the Hodge filtration. -/
theorem exists_complexFormDeriv_eq {a : ℕ} {η : complexForms (𝓡 n) M q}
    (hη : hodgeProjection h.commutes a (q + 1) (complexFormDeriv (𝓡 n) M q η) =
      complexFormDeriv (𝓡 n) M q η) :
    ∃ θ, hodgeProjection h.commutes a q θ = θ ∧
      complexFormDeriv (𝓡 n) M q θ = complexFormDeriv (𝓡 n) M q η :=
  (isHodgeProjection h.commutes h.apply_apply).exists_d_eq (isDdc_delForm h)
    (fun _ η => Subtype.ext (extDeriv_extDeriv η.2)) hη

/-- Each class of degree `q` is the sum of a class of `F a` and of the conjugate of a class of
`F b`, for `a + b = q + 1`. -/
theorem exists_sub_conjForms_mem {a b : ℕ} (hab : a + b = q + 1) {η : complexForms (𝓡 n) M q}
    (hη : complexFormDeriv (𝓡 n) M q η = 0) :
    ∃ θ ζ, complexFormDeriv (𝓡 n) M q θ = 0 ∧ complexFormDeriv (𝓡 n) M q ζ = 0 ∧
      hodgeProjection h.commutes a q θ = θ ∧ hodgeProjection h.commutes b q ζ = ζ ∧
        η - θ - conjForms M q ζ ∈ coboundaries (complexFormDeriv (𝓡 n) M) q := by
  obtain ⟨θ, ζ, hθ, hζ, hθa, hζa, h1⟩ := (isHodgeProjection h.commutes h.apply_apply).exists_sub_mem
    (isDdc_delForm h) (fun _ η => Subtype.ext (extDeriv_extDeriv η.2)) a hη
  refine ⟨θ, conjForms M q ζ, hθ, ?_, hθa, ?_, ?_⟩
  · rw [complexFormDeriv_conjForms, hζ, map_zero]
  · rw [hodgeProjection_conjForms h.commutes h.apply_apply (by omega),
      show q + 1 - b = a by omega, hζa, sub_zero]
  · rwa [conjForms_conjForms, sub_sub]

/-- A class of degree `q` that is in `F a` and whose conjugate is in `F b` vanishes, for
`a + b = q + 1`. -/
theorem mem_coboundaries_of_sub_conjForms_mem {a b : ℕ} (hab : a + b = q + 1)
    {η ζ : complexForms (𝓡 n) M q} (hη : complexFormDeriv (𝓡 n) M q η = 0)
    (hηa : hodgeProjection h.commutes a q η = η) (hζb : hodgeProjection h.commutes b q ζ = ζ)
    (hηζ : η - conjForms M q ζ ∈ coboundaries (complexFormDeriv (𝓡 n) M) q) :
    η ∈ coboundaries (complexFormDeriv (𝓡 n) M) q :=
  (isHodgeProjection h.commutes h.apply_apply).mem_coboundaries (isDdc_delForm h)
    (fun _ η => Subtype.ext (extDeriv_extDeriv η.2)) hη hηa (by
      rw [hodgeProjection_conjForms h.commutes h.apply_apply (by omega),
        show q + 1 - a = b by omega, hζb, sub_self, map_zero]) hηζ

end Kaehler

end FurtherNotions.DeligneWeight
