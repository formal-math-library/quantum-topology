import Canon.Bridge.Proofs.SpinModular.DegreeVanishing
import Canon.Bridge.Proofs.SpinModular.Link.StatementValue
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.FurtherTheory.SpinRefinable.Refinable
import Canon.Other.Proofs.Lemmas.Category.Rigidity.SimpleDuals

/-!
# Gradings of the statements as degrees

A grading by a group written multiplicatively gives additive degrees, an object realising a
character gives a braiding class, and conversely a braiding class realises its character.

## Main results

* `Canon.SpinModular.isDegree_additiveDegree`
* `Canon.SpinModular.exists_braidingClass_of_isSpinRefinable`
* `Canon.SpinModular.exists_realisesCharacter`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.SpinModular

universe v u g

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] [Finite (SimpleClass C)] [TensorCat.IsFusion ℂ C]
  {G : Type g} [CommGroup G]

omit [BraidedCategory C] [RibbonCategory C] [Finite (SimpleClass C)] in
/-- A grading gives additive degrees. -/
theorem isDegree_additiveDegree (γ : TensorCat.FusionGrading ℂ G C) :
    IsDegree ℂ (additiveDegree γ.deg) := by
  intro s t u hu
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := C)
  rw [multiplicity_eq_finrank_hom] at hu
  obtain ⟨f, hf⟩ : ∃ f : u.rep ⟶ s.rep ⊗ t.rep, f ≠ 0 := by
    by_contra! h0
    have : Subsingleton (u.rep ⟶ s.rep ⊗ t.rep) := ⟨fun x y => (h0 x).trans (h0 y).symm⟩
    exact hu Module.finrank_zero_of_subsingleton
  have h := γ.deg_eq_mul s.rep t.rep u.rep (SimpleDuals.nonempty_retract_of_ne_zero hf)
  have hmk : ∀ x : SimpleClass C,
      TensorCat.SimpleClass.mk x.rep = TensorCat.otherSimpleClassEquiv x :=
    fun x => Quotient.out_eq (TensorCat.otherSimpleClassEquiv x)
  rw [hmk, hmk, hmk] at h
  exact congrArg Additive.ofMul h

/-- The unit valued character of an additive character. -/
def unitCharacter (χ : AddChar (Additive G) ℂ) : G →* ℂˣ :=
  MonoidHom.toHomUnits
    { toFun := fun a => χ (Additive.ofMul a)
      map_one' := χ.map_zero_eq_one
      map_mul' := fun _ _ => χ.map_add_eq_mul _ _ }

/-- The value of the unit valued character. -/
@[simp] theorem coe_unitCharacter (χ : AddChar (Additive G) ℂ) (a : G) :
    ((unitCharacter χ a : ℂˣ) : ℂ) = χ (Additive.ofMul a) := rfl

/-- The additive character of a unit valued character. -/
def additiveCharacter (φ : G →* ℂˣ) : AddChar (Additive G) ℂ where
  toFun a := (φ a.toMul : ℂ)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by simp

omit [Finite (SimpleClass C)] in
/-- An object realising a character is a braiding class of it. -/
theorem isBraidingClass_of_realisesCharacter (γ : TensorCat.FusionGrading ℂ G C)
    {χ : AddChar (Additive G) ℂ} {a : TensorCat.SimpleClass C}
    (ha : ReshetikhinTuraev.RealisesCharacter ℂ γ (unitCharacter χ) a) :
    IsBraidingClass (additiveDegree γ.deg) χ (TensorCat.otherSimpleClassEquiv.symm a) := by
  intro s
  show hopfLinkScalar ℂ a.out s.rep = _
  have h : (β_ a.out s.rep).hom ≫ (β_ s.rep a.out).hom =
      χ (additiveDegree γ.deg s) • 𝟙 (a.out ⊗ s.rep) := ha.2 (TensorCat.otherSimpleClassEquiv s)
  rw [hopfLinkScalar, h, catTrace_smul, endScalar_smul, catTrace_id]
  show _ * qdim ℂ (a.out ⊗ s.rep) = qdim ℂ a.out * _
  rw [qdim_tensor]
  ring

omit [Finite (SimpleClass C)] [TensorCat.IsFusion ℂ C] in
/-- The twist scalar of a class is the same in the two parts of the library. -/
theorem twistScalar_otherTwist (a : TensorCat.SimpleClass C) :
    twistScalar ℂ (TensorCat.otherSimpleClassEquiv.symm a).rep =
      TensorCat.twistScalar ℂ (TensorCat.otherTwist C) a.out :=
  TensorCat.otherTwistScalar_eq ℂ (TensorCat.isRibbon_otherTwist C)
    (TensorCat.otherSimpleClassEquiv.symm a).rep

omit [Finite (SimpleClass C)] in
/-- **Refinable gradings give braiding classes of degree zero with twist `χ c`.** -/
theorem exists_braidingClass_of_isSpinRefinable (γ : TensorCat.FusionGrading ℂ G C) {c : G}
    (hγ : ReshetikhinTuraev.IsSpinRefinable ℂ (TensorCat.otherTwist C) γ c) :
    ∃ J : AddChar (Additive G) ℂ → SimpleClass C,
      (∀ χ, IsBraidingClass (additiveDegree γ.deg) χ (J χ)) ∧
      (∀ χ, additiveDegree γ.deg (J χ) = 0) ∧
      ∀ χ, twistScalar ℂ (J χ).rep = χ (Additive.ofMul c) := by
  choose a ha hd hθ using hγ.2.2
  refine ⟨fun χ => TensorCat.otherSimpleClassEquiv.symm (a (unitCharacter χ)),
    fun χ => isBraidingClass_of_realisesCharacter γ (ha _), fun χ => ?_, fun χ => ?_⟩
  · exact congrArg Additive.ofMul
      ((congrArg γ.deg (Equiv.apply_symm_apply _ _)).trans (hd (unitCharacter χ)))
  · rw [twistScalar_otherTwist, hθ, coe_unitCharacter]

/-- In a modular category every character of the grading group is realised. -/
theorem exists_realisesCharacter [Finite G] (hS : IsUnit (sMatrix ℂ C))
    (γ : TensorCat.FusionGrading ℂ G C) (φ : G →* ℂˣ) :
    ∃ a, ReshetikhinTuraev.RealisesCharacter ℂ γ φ a := by
  have h := isDegree_additiveDegree γ
  obtain ⟨j, hj, -⟩ := existsUnique_isBraidingClass hS h (additiveCharacter φ)
  refine ⟨TensorCat.otherSimpleClassEquiv j,
    (exists_exactPairing_isIso_iff j.rep).2 (hj.isInvertibleObject hS h), fun b => ?_⟩
  exact hj.braiding_comp_braiding hS h (TensorCat.otherSimpleClassEquiv.symm b)

/-- In the cohomological case the braiding classes have degree zero and twist one. -/
theorem exists_braidingClass_of_twist_one [Finite G] (hS : IsUnit (sMatrix ℂ C))
    (γ : TensorCat.FusionGrading ℂ G C)
    (hγ : ∀ (φ : G →* ℂˣ) (a : TensorCat.SimpleClass C),
      ReshetikhinTuraev.RealisesCharacter ℂ γ φ a →
        TensorCat.twistScalar ℂ (TensorCat.otherTwist C) a.out = 1) :
    ∃ J : AddChar (Additive G) ℂ → SimpleClass C,
      (∀ χ, IsBraidingClass (additiveDegree γ.deg) χ (J χ)) ∧
      (∀ χ, additiveDegree γ.deg (J χ) = 0) ∧
      ∀ χ, twistScalar ℂ (J χ).rep = 1 := by
  choose a ha using fun φ : G →* ℂˣ => exists_realisesCharacter hS γ φ
  let J : AddChar (Additive G) ℂ → SimpleClass C := fun χ =>
    TensorCat.otherSimpleClassEquiv.symm (a (unitCharacter χ))
  have hJ : ∀ χ, IsBraidingClass (additiveDegree γ.deg) χ (J χ) := fun χ =>
    isBraidingClass_of_realisesCharacter γ (ha _)
  have hθ : ∀ χ, twistScalar ℂ (J χ).rep = 1 := fun χ =>
    (twistScalar_otherTwist _).trans (hγ _ _ (ha _))
  exact ⟨J, hJ, fun χ => deg_eq_zero_of_forall_twistScalar_eq_one hS
    (isDegree_additiveDegree γ) J hJ hθ χ, hθ⟩

end Canon.SpinModular

end
