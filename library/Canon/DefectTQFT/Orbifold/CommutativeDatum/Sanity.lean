/-
Tests for the orbifold datum of a commutative Frobenius algebra.
-/
import Canon.DefectTQFT.Orbifold.CommutativeDatum
import Canon.Lemmas.Checks.TensorCat.LagrangianLocalModules
import Canon.Lemmas.DefectTQFT.RTDefect.EtaleFrobenius
import Canon.Lemmas.DefectTQFT.Walls.PhaseAlgebraDimension
import Canon.Lemmas.DefectTQFT.Walls.ToricLocal
import Canon.Lemmas.FurtherNotions.CommutativeDatum.LocalEquivalence
import Canon.Lemmas.TensorCat.SphericalFusionCenter

/-!
# Tests for the orbifold datum of a commutative Frobenius algebra

* Every ribbon category is covered, with the endomorphisms of its unit object as scalars, and the
  twist on the labels is trivial.
* The bimodules with crossings of the datum of `A`, which are the objects of its orbifold, are the
  local modules over `A`.  For `A = 𝟙` they are the objects of the category itself, and for an
  algebra of every Drinfeld centre with positive dimensions, as for the charge algebra of the toric
  code, they are the vector spaces.
* The square root of the dimension is divided by `dim A`, and the datum of a haploid algebra is
  simple.
* No part of a foam has a weight, and two points of the foam that meet along a disc cancel.
-/

noncomputable section

namespace DefectTQFT.CommutativeDatumSanity

universe w v u

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat

section General

variable {k : Type w} {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E] {θ : 𝟭 E ≅ 𝟭 E}

/-- **All ribbon categories.**  With the endomorphisms of the unit object as scalars, every
commutative Δ-separable symmetric Frobenius algebra of a ribbon category has an orbifold datum. -/
theorem exists_of_isRibbon (hθ : IsRibbon θ) (A : E) [FrobeniusObj A] [IsCommMonObj A]
    (hA : letI := twistPivotal θ hθ.1; IsDeltaSeparableSymmetric A) :
    ∃ hE : (∃ e : End (𝟙_ E) ≃* End (𝟙_ E), ∀ c, e c = c • 1) ∧ IsRibbon θ,
      (commutativeDatum hE A hA).T = A :=
  ⟨⟨⟨MulEquiv.refl _, fun c => (_root_.mul_one c).symm⟩, hθ⟩, rfl⟩

section Algebra

variable [Monoid k] [SMul k (End (𝟙_ E))]
  (hE : (∃ e : k ≃* End (𝟙_ E), ∀ c, e c = c • 1) ∧ IsRibbon θ) (A : E) [FrobeniusObj A]
  [IsCommMonObj A] (hA : letI := twistPivotal θ hE.2.1; IsDeltaSeparableSymmetric A)

/-- The discs and the regions of a foam have no weights. -/
theorem weights :
    (commutativeDatum hE A hA).phi = 1 ∧ (commutativeDatum hE A hA).psi.hom = 𝟙 A :=
  ⟨rfl, rfl⟩

/-- Two points that meet along a disc cancel, up to the projector onto the product over `A`. -/
theorem alpha_alphaBar : (commutativeDatum hE A hA).alpha ≫ (commutativeDatum hE A hA).alphaBar =
    contraction (A := A) μ[A] μ[A] := by
  have h : Δ[A] ≫ μ[A] = 𝟙 A := letI := twistPivotal θ hE.2.1; hA.comul_mul
  change (μ[A] ≫ Δ[A]) ≫ μ[A] ≫ Δ[A] = _
  rw [FurtherNotions.CommutativeDatum.contraction_mul, Category.assoc, reassoc_of% h]

/-- The twist on the label of surfaces and lines is trivial. -/
theorem twist_app : θ.hom.app (commutativeDatum hE A hA).T = 𝟙 _ :=
  Walls.twist_app_eq_id hE.2 A (commutativeDatum hE A hA).symmetric

end Algebra

section Linear

variable [Field k] [Preadditive E] [Linear k E]
  (hE : (∃ e : k ≃* End (𝟙_ E), ∀ c, e c = c • 1) ∧ IsRibbon θ) (A : E) [FrobeniusObj A]
  [IsCommMonObj A] (hA : letI := twistPivotal θ hE.2.1; IsDeltaSeparableSymmetric A)

/-- The square root of the dimension is divided by the dimension of `A`. -/
theorem sqrtDim (r : k) : (commutativeDatum hE A hA).sqrtDim r = r / ribbonScalarDim k θ A := by
  have h : ∀ t : A ⟶ A, t = 𝟙 A → r / (((1 : kˣ) ^ 4 : kˣ) * endScalar k (ribbonTrace θ t)) =
      r / ribbonScalarDim k θ A := by
    rintro _ rfl
    rw [one_pow, Units.val_one, _root_.one_mul]
    rfl
  exact h (𝟙 A ≫ 𝟙 A ≫ 𝟙 A ≫ 𝟙 A) (by simp)

/-- **The objects of the orbifold are the local modules.** -/
theorem nonempty_crossingObject_equivalence [MonoidalPreadditive E] [MonoidalLinear k E] :
    Nonempty ((commutativeDatum hE A hA).CrossingObject ≌ LocalMod A) :=
  ⟨(FurtherNotions.CommutativeDatum.localFunctor hE.1 hE.2
    (Walls.isSymmetricAlgebra_of_isDeltaSeparableSymmetric hE.2 hA)
    (letI := twistPivotal θ hE.2.1; hA.comul_mul)).asEquivalence⟩

/-- The datum of a haploid algebra is simple. -/
theorem isSimple [MonoidalPreadditive E] [MonoidalLinear k E]
    (h : Module.finrank k (𝟙_ E ⟶ A) = 1) : (commutativeDatum hE A hA).IsSimple := by
  have h0 := Walls.one_ne_zero_of_haploid (k := k) h
  refine ⟨fun hz => h0 (hz.eq_of_tgt _ _), fun f hf _ _ => ?_⟩
  change A ⟶ A at f
  replace hf : μ[A] ≫ f = A ◁ f ≫ μ[A] := hf
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h0).1 h (η[A] ≫ f)
  have h : A ◁ η[A] ≫ μ[A] ≫ f = c • (ρ_ A).hom := by
    rw [hf, ← MonoidalCategory.whiskerLeft_comp_assoc, ← hc, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, MonObj.mul_one]
  rw [MonObj.mul_one_assoc] at h
  refine ⟨c, ?_⟩
  change f = c • 𝟙 A
  rw [← cancel_epi (ρ_ A).hom, h, Linear.comp_smul, Category.comp_id]

end Linear

attribute [local instance] FrobeniusObj.instTensorUnit

omit [RightRigidCategory E] in
/-- The unit object acts on its local modules as a unit object. -/
theorem act_unit (M : LocalMod (𝟙_ E)) : M.act = (ρ_ M.X).hom := by
  have h := M.act_one
  rwa [show η[𝟙_ E] = 𝟙 (𝟙_ E) from rfl, MonoidalCategory.whiskerLeft_id, Category.id_comp] at h

omit [RightRigidCategory E] in
/-- The local modules over the unit object are the objects of the category. -/
theorem isEquivalence_forget_unit : (LocalMod.forget (𝟙_ E)).IsEquivalence where
  faithful := ⟨fun h => Subtype.ext h⟩
  full := ⟨fun {M N} f => ⟨⟨f, by rw [act_unit, act_unit]; exact (rightUnitor_naturality f).symm⟩,
    rfl⟩⟩
  essSurj := ⟨fun X => ⟨⟨X, (ρ_ X).hom, by simp [MonObj.one_def],
    by rw [MonObj.mul_def, ← triangle_assoc_comp_right, Category.assoc], by simp⟩, ⟨Iso.refl X⟩⟩⟩

/-- **The orbifold of the unit object** is the given theory: its objects are those of the
category. -/
theorem nonempty_crossingObject_unit_equivalence [Field k] [Preadditive E] [Linear k E]
    [MonoidalPreadditive E] [MonoidalLinear k E]
    (hE : (∃ e : k ≃* End (𝟙_ E), ∀ c, e c = c • 1) ∧ IsRibbon θ)
    (h : letI := twistPivotal θ hE.2.1; IsDeltaSeparableSymmetric (𝟙_ E)) :
    Nonempty ((commutativeDatum hE (𝟙_ E) h).CrossingObject ≌ E) :=
  have := isEquivalence_forget_unit (E := E)
  (nonempty_crossingObject_equivalence hE _ h).map fun e =>
    e.trans (LocalMod.forget (𝟙_ E)).asEquivalence

end General

/-- **Drinfeld centres.**  Let `E` be the Drinfeld centre of a fusion category, with a ribbon
structure of positive dimensions.  Then `E` has an algebra whose orbifold is trivial: its objects
are the vector spaces. -/
theorem exists_of_isFusionCenter {E : Type u} [Category.{0} E] [Preadditive E] [Linear ℂ E]
    [MonoidalCategory E] [BraidedCategory E] [RightRigidCategory E] {θ : 𝟭 E ≅ 𝟭 E}
    (hθ : IsPositiveTwist (RingHom.id ℂ) θ) (hE : IsFusionCenter ℂ E) :
    ∃ (A : E) (_ : FrobeniusObj A) (_ : IsCommMonObj A)
      (hA : letI := twistPivotal θ hθ.1.2.1; IsDeltaSeparableSymmetric A),
      Nonempty ((commutativeDatum (k := ℂ) hθ.1 A hA).CrossingObject ≌ FGModuleCat.{0} ℂ) := by
  have : IsFusion ℂ E := hθ.1.1
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := E)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := E)
  obtain ⟨D, _, _, _, _, _, _, hD, h⟩ := hE
  obtain ⟨A, i, hA, hd⟩ := exists_condensable_FPdim_sq_eq_of_center ℂ h
  obtain ⟨F, rfl, hs, -⟩ :=
    exists_deltaSeparableSymmetric_of_isCondensable hθ.1.2 hA (hθ.twist_app_eq_id hA)
  have := hA.1
  let _ := IsLocallyFinite.toAbelian ℂ E
  let _ : RigidCategory E := IsMultitensor.rigidCategory ℂ E
  have : ∀ X : E, Limits.PreservesColimitsOfSize.{0, 0} (tensorLeft X) := fun X =>
    (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits
  have : ∀ X : E, Limits.PreservesColimitsOfSize.{0, 0} (tensorRight X) := fun X =>
    (tensorRightAdjunction X Xᘁ).leftAdjoint_preservesColimits
  let _ : RigidCategory D := IsMultitensor.rigidCategory ℂ D
  have hM : HasTrivialMugerCenter E :=
    h.hasTrivialMugerCenter_iff.2 (DrinfeldCenter.hasTrivialMugerCenter_of_isFusion ℂ inferInstance)
  obtain ⟨G, _, -, hG⟩ := (Checks.isLagrangianAlgebra_iff_isBraidedEquivalent ℂ hM hA).1 ⟨hA, hd⟩
  exact ⟨A, F, hA.1, hs,
    (nonempty_crossingObject_equivalence (k := ℂ) hθ.1 A hs).map fun e => e.trans G.asEquivalence⟩

open VecG in
/-- **The toric code.**  The orbifold of its theory by the charge algebra is trivial: its objects
are the vector spaces. -/
theorem exists_toric : ∃ (hE : IsPremodular ℂ (twist (toricCocycle ℂ))) (A : Walls.ToricVec)
    (_ : FrobeniusObj A) (_ : IsCommMonObj A)
    (hA : letI := twistPivotal _ hE.2.1; IsDeltaSeparableSymmetric A),
    Nonempty ((commutativeDatum (k := ℂ) hE A hA).CrossingObject ≌ Walls.TrivialVec) := by
  have : IsFusion ℂ Walls.ToricVec := VecG.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := Walls.ToricVec)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := Walls.ToricVec)
  have hE : IsModular ℂ (twist (toricCocycle ℂ)) := isModular_twist_toric two_ne_zero
  obtain ⟨A, F, c, r, θA, hA, -, -, -, -, G, -, -, hG, -⟩ :=
    Walls.exists_lagrangian_localModules (Multiplicative.ofAdd (1, 0)) (by decide) (by decide)
      (by decide)
  exact ⟨hE.1, A, F, c, hA.2,
    (nonempty_crossingObject_equivalence (k := ℂ) hE.1 A hA.2).map fun e =>
      e.trans G.asEquivalence.symm⟩

end DefectTQFT.CommutativeDatumSanity

end
