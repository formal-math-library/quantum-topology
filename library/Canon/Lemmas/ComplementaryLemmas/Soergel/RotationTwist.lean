import Canon.Lemmas.ComplementaryLemmas.Soergel.TwistedSimple

/-!
# A rotation of commuting reflections

In type `A₁⁵` the diagram automorphism that permutes four of the simple reflections cyclically has
order four and fixes the fifth, `s`. There are four isomorphisms `B_s^♯ ≅ B_s` in the twisted
category, one for each fourth root of unity.
-/

namespace ComplementaryLemmas.TwistedBimodule

open CategoryTheory Module
open scoped GradedBimodule

/-- The Coxeter matrix of five commuting reflections. -/
def commutingMatrix : CoxeterMatrix (Option (Fin 4)) where
  M := Matrix.of fun i j ↦ if i = j then 1 else 2
  isSymm := Matrix.IsSymm.ext fun i j ↦ by simp [eq_comm]
  diagonal i := by simp
  off_diagonal i j h := by simp [h]

/-- The realization of type `A₁⁵` on `ℂ⁵`. -/
noncomputable def commutingRealization :
    commutingMatrix.Realization ℂ (Option (Fin 4) → ℂ) where
  coroot i := Pi.single i 1
  root i := 2 • LinearMap.proj i
  root_coroot i := by simp
  isLiftable i j := by
    refine LinearMap.ext fun v ↦ funext fun l ↦ ?_
    by_cases hij : i = j
    · subst hij
      by_cases hl : l = i
      · subst hl
        simp [commutingMatrix, preReflection_apply]
        ring
      · simp [commutingMatrix, preReflection_apply, hl]
    · by_cases hl : l = i
      · subst hl
        simp [commutingMatrix, preReflection_apply, pow_two, hij]
        ring
      · by_cases hl' : l = j
        · subst hl'
          simp [commutingMatrix, preReflection_apply, pow_two, hij, hl]
          ring
        · simp [commutingMatrix, preReflection_apply, pow_two, hij, hl, hl']
  twoColorQuantum_eq_zero i j hij _ := by
    have : commutingMatrix i j = 2 := by simp [commutingMatrix, hij]
    simp [CoxeterMatrix.Realization.twoColorQuantum, hij, hij.symm, this]

/-- The cyclic permutation of four of the five reflections. -/
def rotation : Equiv.Perm (Option (Fin 4)) := (finRotate 4).optionCongr

theorem funLeft_single (i : Option (Fin 4)) : LinearMap.funLeft ℂ ℂ rotation
    (Pi.single i 1) = Pi.single (rotation.symm i) 1 := by
  funext j
  rw [LinearMap.funLeft_apply, Pi.single_apply, Pi.single_apply]
  simp only [Equiv.eq_symm_apply]

/-- The diagram automorphism of order four. -/
noncomputable def rotationDatum : commutingRealization.TwistDatum where
  dualAut := (LinearEquiv.funCongrLeft ℂ ℂ rotation).dualMap
  perm := rotation
  perm_matrix i j := by simp [commutingMatrix]
  dualAut_root i := by
    ext v
    simp [commutingRealization]
  dualAut_reflection i ξ := by
    ext v
    obtain ⟨v, rfl⟩ := rotation.surjective v
    by_cases hv : i = v
    · simp [commutingRealization, preReflection_apply, funLeft_single, hv]
    · simp [commutingRealization, preReflection_apply, funLeft_single, hv]
  order := 4
  order_pos := by norm_num
  dualAut_pow := by
    ext v i
    have h : rotation.symm (rotation.symm (rotation.symm (rotation.symm i))) = i := by
      revert i
      decide
    simp [pow_succ, funLeft_single, h]

/-- The bimodule `B_s` of the fifth reflection. -/
noncomputable abbrev fifth :
    GradedBimodule (SymmetricAlgebra.evenGrading ℂ (Dual ℂ (Option (Fin 4) → ℂ))) :=
  gradedBottSamelson commutingRealization commutingMatrix.toCoxeterSystem [none]

/-- The 1-tensor of `B_s`. -/
noncomputable abbrev fifthOne : fifth.bimod :=
  one commutingRealization commutingMatrix.toCoxeterSystem none

/-- For each fourth root of unity `c` the multiple `c φ_s` lies in the twisted category. -/
theorem exists_multiple {c : ℂ} (hc : c ^ 4 = 1) (i : ℤ) (hi : i = 1) :
    ∃ (φ : (sharp rotationDatum).functor.obj fifth ⟶ fifth)
      (hφ : (sharp rotationDatum).IsTwisted ⟨fifth, φ⟩),
      standardTrace rotationDatum (fixed_simple (cs := commutingMatrix.toCoxeterSystem) (s := none)
        rotationDatum rfl) i ⟨⟨fifth, φ⟩, hφ⟩ = c⁻¹ ∧
      ∀ d : ℂ, (d • φ).hom.hom fifthOne = fifthOne → d * c = 1 := by
  obtain ⟨φ, hφ, h1⟩ := exists_twisted (cs := commutingMatrix.toCoxeterSystem) (s := none)
    rotationDatum rfl
  have h0 : c ≠ 0 := fun h0 ↦ by norm_num [h0] at hc
  refine ⟨c • φ, TwistedTrace.isTwisted_smul _ hφ hc, ?_, fun d hd ↦ ?_⟩
  · refine (TwistedTrace.twistedTrace_smul (standard rotationDatum _ i) hφ h0 _ _
      (positivePart_le rotationDatum _ i ⟨⟨fifth, φ⟩, hφ⟩) _).trans ?_
    refine (congrArg (c⁻¹ * ·) (trace_simple rotationDatum _ hi hφ h1)).trans (mul_one _)
  · obtain ⟨f, hf⟩ := exists_toStandard (P := commutingRealization)
      (cs := commutingMatrix.toCoxeterSystem) none
    have h2 := smul_apply_eq (d * c) (f := φ ≫ f) ((congrArg f.hom.hom h1).trans hf)
    have h3 : ((d * c) • (φ ≫ f)).hom.hom fifthOne = (1 : SymPol ℂ (Option (Fin 4) → ℂ)) := by
      rw [mul_smul, ← Linear.smul_comp, ← Linear.smul_comp]
      exact (congrArg f.hom.hom hd).trans hf
    refine FaithfulSMul.algebraMap_injective ℂ (SymPol ℂ (Option (Fin 4) → ℂ)) ?_
    exact ((mul_one _).symm.trans (h2.symm.trans h3)).trans (map_one _).symm

end ComplementaryLemmas.TwistedBimodule
