/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.Cases.HyperellipticCurve
import Canon.Lemmas.KTheory.ConformalBlocks
import Canon.Lemmas.KTheory.SpecialUnitaryFactor
import Canon.Lemmas.FurtherNotions.VacuumVerlinde.RankOne
import Canon.Lemmas.QuantisationTheory.ConformalBlocks.Labels
import Canon.Lemmas.FurtherProofs.PushPull.Factor
import Canon.Lemmas.FurtherProofs.PushPull.Normalised
import Canon.Lemmas.FurtherProofs.VerlindeGroup.LineBundle
import Canon.Lemmas.Verlinde.KacPeterson
import Canon.Lemmas.Verlinde.SineSums
import Canon.Lie.CompactForm.Sanity

/-!
# Tests for the dimension of the space of conformal blocks

* The sections of `O(h)` have one dimension, whichever complexification of the group and whichever
  basic line bundle are taken.  It does not depend on the complex structure of the surface.
* It is the Verlinde number.  At level zero and on the sphere it is one.
* For `SU(2)` it is given by Verlinde's formula.
* On a torus the bundles of `SU(n + 1)` have the moduli space `ℙⁿ`, and the conformal blocks are as
  many as the monomials of degree `h` in `n + 1` variables.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands LieAlgebra.IsKilling Module QuantumGroup
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace KTheory.ConjugationTwisting.ConformalBlocksSanity

variable {n L : Type} [Fintype n] [DecidableEq n] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsSimple ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom] {g : ℕ}
  (hG : IsSimplyConnectedCompactForm (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ)

/-- Every such group has a simple Cartan datum whose Verlinde numbers are the dimensions. -/
theorem exists_conformalBlockDim_eq_number : ∃ (N : ℕ) (C : CartanDatum (Fin N)), C.IsSimple ∧
    ∀ (X : Over (Spec (CommRingCat.of ℂ))) [IsSmoothProjectiveCurve X.hom] (g h : ℕ),
      Surface.IsOfType (analyticPoints X) g 0 0 →
        (conformalBlockDim hG X h : ℂ) = Verlinde.number C h g ∧
          ∀ m, HasConformalBlocks G X h m ↔ m = conformalBlockDim hG X h := by
  have := hG.compactSpace
  have : FiniteDimensional ℂ L := Module.Finite.of_injective φ hG.injective
  obtain ⟨H, _, _, b, N, C, e, he, hint⟩ :=
    FurtherProofs.VerlindeRow.exists_isFactorDecomposition_unit G L φ hG
  obtain ⟨C', m, hm, hC⟩ :=
    CartanDatum.exists_isMultiple_isSimple (he.isFiniteType ()) (he.isIndecomposable ())
  refine ⟨N, C', hC, fun X _ g h hX => ?_⟩
  have h1 := conformalBlockDim_eq_number hG he hint hX h
  refine ⟨h1.trans (hm.number_eq h g).symm, fun m => ?_⟩
  rw [hasConformalBlocks_iff hG he hint hX, ← h1]
  exact Nat.cast_inj

/-- The points of a curve are a closed surface of some genus. -/
theorem exists_isOfType (X : Over (Spec (CommRingCat.of ℂ))) [IsSmoothProjectiveCurve X.hom] :
    ∃ g, Surface.IsOfType (analyticPoints X) g 0 0 := by
  obtain ⟨g, hg⟩ := StableMappingClass.Moduli.exists_isOfType
    (CurveField.Complex.Surface (StackVerlinde.Bridge.RationalFunctions X))
  exact ⟨g, hg.of_homeomorph (StackVerlinde.Bridge.surfaceHomeo X)⟩

/-- **No choice matters:** for every such group and every curve the sections of `O(h)` have one
dimension. -/
theorem hasConformalBlocks_iff_eq_conformalBlockDim (h m : ℕ) :
    HasConformalBlocks G X h m ↔ m = conformalBlockDim hG X h := by
  obtain ⟨g, hX⟩ := exists_isOfType X
  obtain ⟨N, C, -, hC⟩ := exists_conformalBlockDim_eq_number hG
  exact (hC X g h hX).2 m

/-- **The conformal blocks are the sections of `O(h)`**, whichever complexification of `G` and
whichever basic line bundle are taken. -/
theorem conformalBlockDim_eq_finrank {A : Type} [CommRing A] [HopfAlgebra ℂ A]
    {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} (hι : HopfAlgebra.IsComplexification ι)
    {β : LinearMap.BilinForm ℂ (HopfAlgebra.PointDerivation ℂ A)} {ℒ : StackModule
      (Bun.toBase (C := X) (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))))}
    (hℒ : Bun.IsBasicLineBundle X β ℒ) (h : ℕ) :
    conformalBlockDim hG X h = finrank Γ(Spec (CommRingCat.of ℂ), ⊤) (ℒ.tensorPow h).sections := by
  have := hG.compactSpace
  have : FiniteDimensional ℂ L := Module.Finite.of_injective φ hG.injective
  obtain ⟨g, hX⟩ := exists_isOfType X
  obtain ⟨H, _, _, b, N, C, e, he, hint⟩ :=
    FurtherProofs.VerlindeRow.exists_isFactorDecomposition_unit G L φ hG
  exact Nat.cast_injective ((conformalBlockDim_eq_number hG he hint hX h).trans
    ((FurtherProofs.VerlindeRow.finrank_sections_of_isBasicLineBundle hG he hint hX X
      ⟨Homeomorph.refl _⟩ hι).2 β ℒ hℒ h).2.symm)

/-- **The complex structure does not matter**, only the genus of the surface. -/
theorem conformalBlockDim_eq_of_homeomorph {Y : Over (Spec (CommRingCat.of ℂ))}
    [IsSmoothProjectiveCurve Y.hom] (e : analyticPoints X ≃ₜ analyticPoints Y) (h : ℕ) :
    conformalBlockDim hG X h = conformalBlockDim hG Y h := by
  obtain ⟨g, hX⟩ := exists_isOfType X
  obtain ⟨N, C, -, hC⟩ := exists_conformalBlockDim_eq_number hG
  exact Nat.cast_injective ((hC X g h hX).1.trans (hC Y g h (hX.of_homeomorph e)).1.symm)

/-- On the sphere there is one conformal block. -/
theorem conformalBlockDim_sphere (hX : Surface.IsOfType (analyticPoints X) 0 0 0) (h : ℕ) :
    conformalBlockDim hG X h = 1 := by
  obtain ⟨N, C, hC, hn⟩ := exists_conformalBlockDim_eq_number hG
  refine Nat.cast_injective (R := ℂ) ((hn X 0 h hX).1.trans ?_)
  rw [Verlinde.LevelWeights.number_eq_sum, Nat.cast_one]
  simp only [pow_zero, mul_one]
  rw [Finset.sum_coe_sort (Verlinde.levelWeights C h) fun σ => (Verlinde.projectorTrace C h σ : ℂ)]
  exact_mod_cast Verlinde.sum_projectorTrace hC h

/-- At level zero the sections are the functions on the stack, which are constant. -/
theorem conformalBlockDim_zero : conformalBlockDim hG X 0 = 1 := by
  obtain ⟨g, hX⟩ := exists_isOfType X
  obtain ⟨N, C, hC, hn⟩ := exists_conformalBlockDim_eq_number hG
  refine Nat.cast_injective (R := ℂ) ((hn X g 0 hX).1.trans ?_)
  have h1 := Verlinde.sum_projectorTrace hC 0
  have h0 : Verlinde.levelWeights C 0 = {0} := by
    refine (Finset.Nonempty.subset_singleton_iff (Finset.nonempty_of_sum_ne_zero
      (h1.trans_ne one_ne_zero))).1 fun x hx => Finset.mem_singleton.2 (funext fun i => ?_)
    rw [← Finset.mem_coe, Verlinde.LevelWeights.coe_eq, CartanDatum.mem_levelWeights_iff,
      C.corootPairing_highestRoot_eq_sum_comark] at hx
    have hp : ∀ j ∈ Finset.univ, 0 ≤ (C.comark j : ℤ) * x j := fun j _ =>
      mul_nonneg (Int.natCast_nonneg _) (hx.2.2.1 j)
    refine (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hp).1
      (le_antisymm (by simpa using hx.2.2.2) (Finset.sum_nonneg hp)) i
        (Finset.mem_univ i))).resolve_left ?_
    exact_mod_cast (C.comark_pos (hC.1.exists_isGreatest_roots hC.2.1) i).ne'
  rw [h0, Finset.sum_singleton] at h1
  rw [Verlinde.LevelWeights.number_eq_sum, Finset.sum_coe_sort (Verlinde.levelWeights C 0) fun σ =>
    (Verlinde.projectorTrace C 0 σ : ℂ) * (Verlinde.projectorTrace C 0 σ : ℂ)⁻¹ ^ g, h0,
    Finset.sum_singleton, h1]
  simp

section SU

open SpecialUnitary

/-- `SU(n)` is simply connected and compact. -/
theorem isSimplyConnectedCompactForm_su (n : ℕ) : IsSimplyConnectedCompactForm
    ((su n).toSubmonoid.map (Matrix.unitaryGroup (Fin n) ℂ).subtype) (incl n) := by
  rw [map_subtype_su]
  exact CompactFormSanity.isSimplyConnectedCompactForm_specialUnitaryGroup n

/-- For `SU(n + 2)` the dimension is the Verlinde number of type `A`. -/
theorem conformalBlockDim_su_eq_number (n : ℕ) (hX : Surface.IsOfType (analyticPoints X) g 0 0)
    (h : ℕ) :
    (conformalBlockDim (isSimplyConnectedCompactForm_su (n + 2)) X h : ℂ) =
      Verlinde.number (CartanDatum.typeA (n + 1)) h g := by
  obtain ⟨H, _, _, b, e, he, hint⟩ := SpecialUnitary.exists_isFactorDecomposition n
  exact conformalBlockDim_eq_number _ he hint hX h

/-- **Verlinde's formula** for `SU(2)` on a curve of genus `g`. -/
theorem conformalBlockDim_su_two (hX : Surface.IsOfType (analyticPoints X) g 0 0) (h : ℕ) :
    (conformalBlockDim (isSimplyConnectedCompactForm_su 2) X h : ℝ) = (2 * h + 4) ^ ((g : ℤ) - 1) *
      ∑ k ∈ Finset.Icc 1 (h + 1), (2 * Real.sin (k * Real.pi / (h + 2))) ^ (2 - 2 * (g : ℤ)) := by
  have h1 := (conformalBlockDim_su_eq_number 0 hX h).trans (FurtherNotions.number_typeA_one h g)
  replace h1 : (conformalBlockDim (isSimplyConnectedCompactForm_su 2) X h : ℝ) =
      ∑ n ∈ Finset.range (h + 1), 2 / (h + 2) * Real.sin (Real.pi * (n + 1) / (h + 2)) ^ 2 *
        (2 / (h + 2) * Real.sin (Real.pi * (n + 1) / (h + 2)) ^ 2)⁻¹ ^ g := by
    exact_mod_cast h1
  rw [h1, Finset.mul_sum, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hs := Verlinde.sin_pi_mul_div_pos (n + 1) (h + 2) n.succ_pos
    (by have : n < h + 1 := by simpa using hn
        omega)
  push_cast at hs
  rw [← Verlinde.mul_inv_pow_eq_zpow _ _ (by positivity) (by
    have : Real.pi * (n + 1) = (1 + n) * Real.pi := by ring
    push_cast
    rw [← this]
    positivity)]
  have : 2 / ((h : ℝ) + 2) * Real.sin (Real.pi * (n + 1) / (h + 2)) ^ 2 =
      (2 * Real.sin (((1 + n : ℕ) : ℝ) * Real.pi / (h + 2))) ^ 2 / (2 * h + 4) := by
    rw [show ((1 + n : ℕ) : ℝ) * Real.pi = Real.pi * (n + 1) by push_cast; ring]
    field_simp
    ring
  rw [this]

/-- At level one `SU(2)` has as many sections as there are theta functions of second order. -/
theorem conformalBlockDim_su_two_one (hX : Surface.IsOfType (analyticPoints X) g 0 0) :
    conformalBlockDim (isSimplyConnectedCompactForm_su 2) X 1 = 2 ^ g := by
  have h := (conformalBlockDim_su_eq_number 0 hX 1).trans (FurtherNotions.number_typeA_one_level_one g)
  exact_mod_cast h

/-- On a torus the bundles of `SU(n + 2)` have the moduli space `ℙⁿ⁺¹`, and the sections of `O(h)`
are the homogeneous polynomials of degree `h`. -/
theorem conformalBlockDim_su_torus (n : ℕ) (hX : Surface.IsOfType (analyticPoints X) 1 0 0)
    (h : ℕ) :
    conformalBlockDim (isSimplyConnectedCompactForm_su (n + 2)) X h = (n + 1 + h).choose h := by
  refine Nat.cast_injective (R := ℂ) ((conformalBlockDim_su_eq_number n hX h).trans ?_)
  rw [Verlinde.LevelWeights.number_eq_sum,
    ← QuantisationTheory.LevelLabels.natCard_levelWeights_typeA n.succ_pos h,
    ← Verlinde.LevelWeights.coe_eq]
  simp only [pow_one]
  rw [Finset.sum_congr rfl fun σ _ => mul_inv_cancel₀ (Complex.ofReal_ne_zero.2
    (Verlinde.LevelWeights.projectorTrace_pos _ h σ.2).ne')]
  simp

/-- Every genus occurs: on some curve of genus `g` the group `SU(2)` has one section at level zero
and `2 ^ g` independent ones at level one. -/
theorem exists_conformalBlockDim_su_two (g : ℕ) : ∃ (X : Over (Spec (CommRingCat.of ℂ)))
    (_ : IsSmoothProjectiveCurve X.hom) (hG : IsSimplyConnectedCompactForm
      ((su 2).toSubmonoid.map (Matrix.unitaryGroup (Fin 2) ℂ).subtype) (incl 2)),
    Surface.IsOfType (analyticPoints X) g 0 0 ∧ conformalBlockDim hG X 0 = 1 ∧
      conformalBlockDim hG X 1 = 2 ^ g := by
  have hg := FloerAnalysis.Diag.Hyperelliptic.isOfType g
  obtain ⟨X, hX, ⟨e⟩⟩ := Checks.HyperellipticCurve.exists_isSmoothProjectiveCurve hg
  have hX' := hg.of_homeomorph e.symm
  exact ⟨X, hX, isSimplyConnectedCompactForm_su 2, hX', conformalBlockDim_zero _,
    conformalBlockDim_su_two_one hX'⟩

/-- The dimension depends on the group: on some elliptic curve `O(1)` has two independent sections
for `SU(2)` and three for `SU(3)`. -/
theorem exists_conformalBlockDim_su_two_three : ∃ (X : Over (Spec (CommRingCat.of ℂ)))
    (_ : IsSmoothProjectiveCurve X.hom) (h2 : IsSimplyConnectedCompactForm
      ((su 2).toSubmonoid.map (Matrix.unitaryGroup (Fin 2) ℂ).subtype) (incl 2))
    (h3 : IsSimplyConnectedCompactForm
      ((su 3).toSubmonoid.map (Matrix.unitaryGroup (Fin 3) ℂ).subtype) (incl 3)),
    conformalBlockDim h2 X 1 = 2 ∧ conformalBlockDim h3 X 1 = 3 := by
  obtain ⟨X, _, h2, hX, -, -⟩ := exists_conformalBlockDim_su_two 1
  exact ⟨X, _, h2, isSimplyConnectedCompactForm_su 3, conformalBlockDim_su_torus 0 hX 1,
    conformalBlockDim_su_torus 1 hX 1⟩

end SU

end KTheory.ConjugationTwisting.ConformalBlocksSanity

end
