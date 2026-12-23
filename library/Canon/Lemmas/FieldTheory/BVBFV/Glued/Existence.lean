/-
The glued state exists, is unique and is Gaussian.
-/
import Canon.FieldTheory.BVBFV.AbelianBFState
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Exponential
import Canon.Lemmas.FieldTheory.BVBFV.Glued.ProductBasis
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Restriction
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Seam

/-!
# The glued state of abelian BF theory

Pairing the perturbative states of two pieces along the seam gives, in every basis of the residual
fields of the pieces, a multiple of the exponential of one quadratic functional: the two
exponents restricted to the pieces and their joining term through the seam.

## Main definitions and results

* `BVBFV.BoundaryGluing.gluedExponent`: the quadratic functional.
* `BVBFV.BoundaryGluing.isSeamPairing_iff`: the pairing along the seam.
* `BVBFV.BoundaryGluing.existsUnique_isGluedState`: the glued state exists and is unique.
* `BVBFV.BoundaryGluing.exists_gluedState_eq_exp`: it is Gaussian.
-/

open scoped Manifold ContDiff
open Module Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) {ħ : ℝ} (hħ : ħ ≠ 0)

/-- The exponent of the glued state: the glued quadratic functional on restricted fields. -/
def gluedExponent : List (gluedFields G).Point → ℂ :=
  comap G.restrictionMap (G.seamData G₁ G₂ ħ hħ).glued

/-- The exponent is quadratic. -/
theorem isQuadratic_gluedExponent :
    IsQuadratic (gluedFields G) ℂ (G.gluedExponent G₁ G₂ hħ) := by
  have h := (G.seamData G₁ G₂ ħ hħ).isQuadratic_glued
  refine ⟨comap_mem _ h.1, fun b => ?_, fun l hl => comap_of_length_ne _ h.2.2 l hl⟩
  rw [gluedExponent, ← comap_twist, h.2.1]

/-- The exponential of the exponent, through the divisions of a list between the pieces. -/
theorem exp_gluedExponent (l : List (gluedFields G).Point) :
    exp (G.gluedExponent G₁ G₂ hħ) l = ((splits ℂ l).map fun s => s.2.2 *
      (G.seamData G₁ G₂ ħ hħ).wick (s.1.map G.leftRestriction)
        (s.2.1.map G.rightRestriction)).sum := by
  have h := (G.seamData G₁ G₂ ħ hħ).isQuadratic_glued
  rw [gluedExponent, ← comap_exp G.restrictionMap h.2.1,
    comap_eq_sum_splits G.restrictionMap _ _ G.restrictionMap_apply
      (fun x => G.degree_leftRestriction x) (fun x => G.degree_rightRestriction x) (exp_mem h.1)]
  refine congrArg List.sum (List.map_congr_left fun s _ => congrArg _ ?_)
  rw [(G.seamData G₁ G₂ ħ hħ).wick_eq_gluedValue _ rfl, SeamData.gluedValue, List.map_map,
    List.map_map]
  rfl

include hħ in
/-- **The pairing along the seam of multiples of the two exponentials** is the multiple of the
exponential of the glued exponent. -/
theorem isSeamPairing_iff (c₁ c₂ : ℂ) (f : List (gluedFields G).Point → ℂ) :
    IsSeamPairing G ħ (c₁ • actionExponential G₁ ħ) (c₂ • actionExponential G₂ ħ) f ↔
      f = (c₁ * c₂) • exp (G.gluedExponent G₁ G₂ hħ) := by
  constructor
  · rintro ⟨-, r₁, r₂, hr, hf⟩
    have h₁ : r₁ = G.leftRestriction := funext fun x =>
      (G.isFieldRestriction_unique x _ _ (hr x)).1
    have h₂ : r₂ = G.rightRestriction := funext fun x =>
      (G.isFieldRestriction_unique x _ _ (hr x)).2
    funext l
    obtain ⟨z, hz, hl⟩ := hf l
    rw [hl, Pi.smul_apply, smul_eq_mul, exp_gluedExponent, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
    rw [(G.isSeamContraction_iff G₁ G₂ hħ c₁ c₂ _ _ _).1 (hz s hs), h₁, h₂]
    ring
  · rintro rfl
    refine ⟨(formalFunctionals (gluedFields G) ℂ).smul_mem _
      (exp_mem (G.isQuadratic_gluedExponent G₁ G₂ hħ).1), G.leftRestriction, G.rightRestriction,
      G.isFieldRestriction_left_right, fun l => ⟨fun a c => c₁ * c₂ *
        (G.seamData G₁ G₂ ħ hħ).wick (a.map G.leftRestriction) (c.map G.rightRestriction),
        fun s _ => (G.isSeamContraction_iff G₁ G₂ hħ c₁ c₂ _ _ _).2 rfl, ?_⟩⟩
    rw [Pi.smul_apply, smul_eq_mul, exp_gluedExponent, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun s _ => mul_left_comm _ _ _)

omit hħ in
/-- The residual fields of the pieces together vanish outside finitely many degrees. -/
theorem finite_setOf_nontrivial_pairResidual :
    {g | Nontrivial (PairResidual P₁ P₂ g)}.Finite := by
  refine ((finite_setOf_nontrivial_residualFields P₁).union
    (finite_setOf_nontrivial_residualFields P₂)).subset fun g hg => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_nontrivial_iff_subsingleton] at h
  obtain ⟨h₁, h₂⟩ := h
  exact not_nontrivial (ResidualFields P₁ g × ResidualFields P₂ g) hg

include hħ in
/-- **The glued state exists and is unique.** -/
theorem existsUnique_isGluedState {T₁ : GradedBasis (ResidualFields P₁) → ℂ}
    {T₂ : GradedBasis (ResidualFields P₂) → ℂ} (hT₁ : IsHalfDensity T₁) (hT₂ : IsHalfDensity T₂) :
    ∃! Ψ, IsGluedState G ħ (perturbativeState G₁ ħ T₁) (perturbativeState G₂ ħ T₂) Ψ := by
  have := fun g => finiteDimensional_residualFields P₁ g
  have := fun g => finiteDimensional_residualFields P₂ g
  have hf₁ := finite_setOf_nontrivial_residualFields P₁
  have hf₂ := finite_setOf_nontrivial_residualFields P₂
  have hfin := finite_setOf_nontrivial_pairResidual (P₁ := P₁) (P₂ := P₂)
  set u₁ : GradedBasis (ResidualFields P₁) := fun g => finBasis ℝ _
  set u₂ : GradedBasis (ResidualFields P₂) := fun g => finBasis ℝ _
  obtain ⟨u, hu⟩ := exists_productBasis u₁ u₂
  refine ⟨fun e => |berezinian u e| ^ (1 / 2 : ℝ) •
      ((T₁ u₁ * T₂ u₂) • exp (G.gluedExponent G₁ G₂ hħ)),
    ⟨isHalfDensity_extend hfin u _, fun e₁ e₂ e he => ?_⟩, fun Ψ hΨ => ?_⟩
  · refine (G.isSeamPairing_iff G₁ G₂ hħ (T₁ e₁) (T₂ e₂) _).2 ?_
    show |berezinian u e| ^ (1 / 2 : ℝ) •
      ((T₁ u₁ * T₂ u₂) • exp (G.gluedExponent G₁ G₂ hħ)) = _
    rw [← smul_assoc, abs_berezinian_of_productBasis hf₁ hf₂ hu he,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    refine congrArg (fun c : ℂ => c • exp (G.gluedExponent G₁ G₂ hħ)) ?_
    rw [hT₁ u₁ e₁, hT₂ u₂ e₂, smul_mul_smul_comm]
  · refine hΨ.1.eq_of_apply_eq (isHalfDensity_extend hfin u _) (e := u) ?_
    rw [(G.isSeamPairing_iff G₁ G₂ hħ (T₁ u₁) (T₂ u₂) _).1 (hΨ.2 u₁ u₂ u hu),
      berezinian_self hfin, abs_one, Real.one_rpow, one_smul]

include hħ in
/-- **The glued state is Gaussian**: in every basis a multiple of one exponential. -/
theorem exists_gluedState_eq_exp {T₁ : GradedBasis (ResidualFields P₁) → ℂ}
    {T₂ : GradedBasis (ResidualFields P₂) → ℂ}
    {Ψ : GradedBasis (PairResidual P₁ P₂) → List (gluedFields G).Point → ℂ}
    (hΨ : IsGluedState G ħ (perturbativeState G₁ ħ T₁) (perturbativeState G₂ ħ T₂) Ψ) :
    ∃ c : GradedBasis (PairResidual P₁ P₂) → ℂ,
      ∀ e, Ψ e = c e • exp (G.gluedExponent G₁ G₂ hħ) := by
  have := fun g => finiteDimensional_residualFields P₁ g
  have := fun g => finiteDimensional_residualFields P₂ g
  set u₁ : GradedBasis (ResidualFields P₁) := fun g => finBasis ℝ _
  set u₂ : GradedBasis (ResidualFields P₂) := fun g => finBasis ℝ _
  obtain ⟨u, hu⟩ := exists_productBasis u₁ u₂
  refine ⟨fun e => |berezinian u e| ^ (1 / 2 : ℝ) • (T₁ u₁ * T₂ u₂), fun e => ?_⟩
  rw [hΨ.1 u e, (G.isSeamPairing_iff G₁ G₂ hħ (T₁ u₁) (T₂ u₂) _).1 (hΨ.2 u₁ u₂ u hu), smul_assoc]

end BVBFV.BoundaryGluing
