import Canon.AGS.Monodromy
import Canon.TensorCat.Modular
import Canon.Lemmas.TensorCat.ModularRep
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.CharacterModular
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.Lemmas.TensorCat.VecG.Semion
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Monodromies with the characters of one class

In a modular category the characters `b ↦ s_{x b} / d(x)` of the classes `x` are orthogonal for
the S-matrix with a dual.  On the unit object they are the characters of scalar matrices.

## Main results

* `DefectTQFT.smul_smul_finsum_sPairing_dual`: the orthogonality, applied to a vector.
* `DefectTQFT.closure_classMonodromy`: the closed scalar matrices of a class are its characters.
* `DefectTQFT.isModular_cube`: the modular category of `ℤ/3` of a cube root of unity.
* `DefectTQFT.isModular_signedSemion`: the semion with the twist `-i`, where the semion has
  dimension `-1`.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat AGS groupCohomology

namespace DefectTQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}

section Orthogonality

variable [IsAlgClosed k] [Fintype (TensorCat.SimpleClass C)]

/-- The orthogonality of the S-matrix with a dual at one class. -/
theorem sum_sPairing_dual_mul_sMatrix [DecidableEq (TensorCat.SimpleClass C)] (h : IsModular k θ)
    (a x : TensorCat.SimpleClass C) :
    ∑ b : TensorCat.SimpleClass C,
        endScalar k (sPairing θ a.out ((b.out)ᘁ : C)) * sMatrix k θ x b =
      if a = x then premodularDim k θ else 0 := by
  have := h.1.1
  have hl : ∀ b : TensorCat.SimpleClass C,
      endScalar k (sPairing θ a.out ((b.out)ᘁ : C)) = dualSMatrix k θ a b := fun b => by
    rw [h.1.2.dualSMatrix_symm k, dualSMatrix_apply, sPairing_symm]
  have hr : ∀ b : TensorCat.SimpleClass C,
      sMatrix k θ x b = dualSMatrix k θ b (SimpleClass.dual k x) := fun b => by
    rw [h.1.2.dualSMatrix_apply_eq_sMatrix_dual_right k, SimpleClass.dual_dual k x, sMatrix_symm]
  simp only [hl, hr]
  rw [← Matrix.mul_apply, ← pow_two, h.dualSMatrix_sq k, Matrix.smul_apply,
    ModularData.dualMatrix_apply, smul_eq_mul]
  have hd := SimpleClass.dual_involutive (C := C) k
  by_cases ha : a = x
  · subst ha
    rw [if_pos (hd a).symm, if_pos rfl, mul_one]
  · rw [if_neg (fun e => ha (e.trans (hd x))), if_neg ha, mul_zero]

/-- The combination of the characters of the class `x` that the projection at `a` takes is `u`
for `a = x` and `0` otherwise. -/
theorem smul_smul_finsum_sPairing_dual {A : C} [DecidableEq (TensorCat.SimpleClass C)]
    (h : IsModular k θ) (a x : TensorCat.SimpleClass C) (u : 𝟙_ C ⟶ A) :
    (premodularDim k θ)⁻¹ • ribbonScalarDim k θ a.out •
        ∑ᶠ b : TensorCat.SimpleClass C, endScalar k (sPairing θ a.out ((b.out)ᘁ : C)) •
          (sMatrix k θ x b / ribbonScalarDim k θ x.out) • u =
      if a = x then u else 0 := by
  have := h.1.1
  have hD : premodularDim k θ ≠ 0 := (h.isUnit_premodularDim k).ne_zero
  have hd := ribbonScalarDim_ne_zero k θ x.out
  rw [finsum_eq_sum_of_fintype]
  simp only [smul_smul, ← Finset.sum_smul, mul_div, ← Finset.sum_div,
    sum_sPairing_dual_mul_sMatrix h a x]
  by_cases ha : a = x
  · subst ha
    rw [if_pos rfl, if_pos rfl]
    convert one_smul k u using 2
    field_simp
  · simp [if_neg ha]

end Orthogonality


/-- The matrices on the unit object that are the scalars `s_{x V} / (d(x) d(V))` times the unit
matrix. -/
noncomputable def classMonodromy (θ : 𝟭 C ≅ 𝟭 C) (x : TensorCat.SimpleClass C) :
    Monodromy (𝟙_ C) :=
  show ∀ V : C, (Vᘁ : C) ⊗ V ⟶ 𝟙_ C from fun V =>
    (endScalar k (sPairing θ x.out V) /
      (ribbonScalarDim k θ x.out * ribbonScalarDim k θ V)) • ε_ V (Vᘁ : C)

/-- Closed with the cup of the twist they give the characters of the class `x`. -/
theorem closure_classMonodromy [IsAlgClosed k] [IsFusion k C]
    (x b : TensorCat.SimpleClass C) :
    (η_ b.out ((b.out)ᘁ : C) ≫ θ.hom.app b.out ▷ ((b.out)ᘁ : C) ≫
        (β_ b.out ((b.out)ᘁ : C)).hom) ≫ classMonodromy (k := k) θ x b.out =
      (sMatrix k θ x b / ribbonScalarDim k θ x.out) • 𝟙 (𝟙_ C) := by
  have hd := ribbonScalarDim_ne_zero k θ b.out
  have hdim : η_ b.out ((b.out)ᘁ : C) ≫ θ.hom.app b.out ▷ ((b.out)ᘁ : C) ≫
      (β_ b.out ((b.out)ᘁ : C)).hom ≫ ε_ b.out ((b.out)ᘁ : C) =
        ribbonScalarDim k θ b.out • 𝟙 (𝟙_ C) := by
    rw [ribbonScalarDim, endScalar_smul_id_eq IsFusion.unit_end, ribbonDim,
      ribbonTrace_eq_braiding_comp_evaluation, Category.id_comp]
  show (_ ≫ _ ≫ _) ≫ (_ • ε_ b.out ((b.out)ᘁ : C)) = _
  rw [Linear.comp_smul]
  simp only [Category.assoc]
  refine (congrArg (_ • ·) hdim).trans ?_
  rw [smul_smul]
  congr 1
  change endScalar k (sPairing θ x.out b.out) / _ * _ = _
  rw [sMatrix]
  field_simp


/-- A primitive cube root of unity in `ℂ`. -/
noncomputable def cubeRoot : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 3)) (Complex.exp_ne_zero _)

/-- It has order three. -/
theorem orderOf_cubeRoot : orderOf cubeRoot = 3 := by
  have h : IsPrimitiveRoot (cubeRoot : ℂ) 3 := by
    simpa [cubeRoot] using Complex.isPrimitiveRoot_exp 3 (by norm_num)
  rw [← orderOf_units, h.eq_orderOf]

/-- The cocycle of `ℤ/3` with the braiding `c(a, b) = ω ^ (a b)`. -/
noncomputable def cubeCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 3)) ℂˣ :=
  mulAbelianCocycles₃.cyclic cubeRoot
    (by rw [pow_mul', ← orderOf_cubeRoot, pow_orderOf_eq_one, one_pow])
    (by rw [pow_mul, ← orderOf_cubeRoot, pow_orderOf_eq_one, one_pow])

/-- The category of `ℤ/3` of that cocycle is modular. -/
theorem isModular_cube : IsModular ℂ (VecG.twist cubeCocycle) := by
  refine ⟨⟨inferInstance, VecG.isRibbon_twist _⟩, inferInstance,
    (VecG.nondegenerate_endScalar_sPairing_twist_iff _).2 ?_⟩
  refine (cyclicBraid_radical_trivial_iff cubeRoot
    (by rw [pow_mul', ← orderOf_cubeRoot, pow_orderOf_eq_one, one_pow])).2 ?_
  rw [orderOf_pow' _ two_ne_zero, orderOf_cubeRoot]
  rfl

/-- The class of `1` in the category of `ℤ/3`. -/
noncomputable abbrev cubeClass :
    TensorCat.SimpleClass (VecG ℂ (mulAbelianCocycles₃.toCocycle cubeCocycle)) :=
  VecG.simpleClassEquiv ℂ _ (Multiplicative.ofAdd 1)

/-- The character of the group with two elements with value `-1` on the generator. -/
def signTwo : Multiplicative (ZMod 2) →* ℂˣ where
  toFun a := if a = VecG.genTwo then -1 else 1
  map_one' := if_neg VecG.one_ne_genTwo
  map_mul' a b := by
    rcases VecG.eq_one_or_eq_genTwo a with rfl | rfl <;>
      rcases VecG.eq_one_or_eq_genTwo b with rfl | rfl <;>
      simp [VecG.genTwo_mul_genTwo, VecG.one_ne_genTwo]

/-- The twist of the semion for which the semion has dimension `-1`. -/
noncomputable abbrev signedTwist :
    𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) ≅
      𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) :=
  VecG.twist VecG.semion ≪≫ VecG.charAut _ signTwo

/-- The semion with this twist is modular. -/
theorem isModular_signedSemion : IsModular ℂ signedTwist := by
  refine (VecG.isModular_twist_trans_charAut_iff _ _ fun g => ?_).2 fun g hg => ?_
  · rcases VecG.eq_one_or_eq_genTwo g with rfl | rfl <;> simp [signTwo]
  · rcases VecG.eq_one_or_eq_genTwo g with rfl | rfl
    · rfl
    · exfalso
      have h := congrArg Units.val (hg VecG.genTwo)
      rw [VecG.semion_braid, if_pos ⟨rfl, rfl⟩] at h
      simp [VecG.imagUnit] at h
      norm_num at h

/-- In it the semion has dimension `-1`. -/
theorem ribbonScalarDim_signedSemion :
    ribbonScalarDim ℂ signedTwist (VecG.semionClass VecG.genTwo).out = -1 := by
  rw [VecG.semionClass, VecG.ribbonScalarDim_twist_trans_charAut_out]
  simp [signTwo]

end DefectTQFT
