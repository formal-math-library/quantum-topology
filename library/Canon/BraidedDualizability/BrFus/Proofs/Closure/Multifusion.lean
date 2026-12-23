/-
A multifusion category in the presentable setting is the ind-completion of a multifusion
category.
-/
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Basic
import Canon.Bridge.Proofs.PrTensor.Cells
import Canon.Lemmas.PrTensor.CompactProjectiveAbelian
import Canon.Lemmas.PrTensor.GeneratorDuals
import Canon.Lemmas.TensorCat.CoproductFinite
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.DualsOfRetracts
import Canon.PrTensor.Fusion

/-!
# Multifusion categories in the presentable setting as ind-completions

Let `C` be cp-rigid, with every object a direct sum of simple objects, finitely many simple
objects up to isomorphism and finite-dimensional endomorphisms of the unit object. Then `C` is
abelian, each simple object is a direct summand of a compact projective generator, hence compact
and with both duals, and the spaces of morphisms between simple objects are finite-dimensional:
by duality they embed in spaces of morphisms out of the unit object, which is a finite direct
sum of simple objects.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace BraidedDualizability.Closure

attribute [local instance] Cardinal.fact_isRegular_aleph0

section SimpleSums

variable {k : Type u} [Field k] {M : Type (u + 1)} [Category.{u} M] [Abelian M] [Linear k M]

/-- Morphisms from an object with finite-dimensional endomorphisms that is a finite coproduct of
simple objects to a simple object form a finite-dimensional space. -/
theorem finite_hom_simple_of_finite_end {ι : Type u} {f : ι → M} {c : Cofan f} (hc : IsColimit c)
    (hf : ∀ i, Simple (f i)) [Module.Finite k (c.pt ⟶ c.pt)] (T : M) [Simple T] :
    Module.Finite k (c.pt ⟶ T) := by
  by_cases h : ∀ a : c.pt ⟶ T, a = 0
  · have : Subsingleton (c.pt ⟶ T) := ⟨fun a b => by rw [h a, h b]⟩
    exact Module.Finite.of_finite
  push Not at h
  obtain ⟨a, ha⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, c.inj i ≫ a ≠ 0 := by
    by_contra h'
    push Not at h'
    exact ha (Cofan.IsColimit.hom_ext hc _ _ fun i => by rw [h', comp_zero])
  have := hf i
  have := isIso_of_hom_simple hi
  refine Module.Finite.of_injective
    (Linear.rightComp k c.pt (inv (c.inj i ≫ a) ≫ c.inj i)) fun x y hxy => ?_
  have hxy' : x ≫ inv (c.inj i ≫ a) ≫ c.inj i = y ≫ inv (c.inj i ≫ a) ≫ c.inj i := hxy
  have h' := hxy' =≫ Canon.cofanProj hc i
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Canon.inj_cofanProj_self,
    Category.comp_id] at h'
  exact (cancel_mono _).1 h'

end SimpleSums

section MonoidalSums

variable {k : Type u} [Field k] {M : Type (u + 1)} [Category.{u} M] [Abelian M] [Linear k M]
  [MonoidalCategory M] [HasColimitsOfSize.{u, u} M] (hL : ∀ X : M,
    PreservesColimitsOfSize.{u, u} (tensorLeft X)) [IsFinitelyPresentable.{u} (𝟙_ M)]

include hL

omit [Abelian M] [Linear k M] [HasColimitsOfSize.{u, u} M]
  [IsFinitelyPresentable.{u} (𝟙_ M)] in
/-- The tensor product of an object with a left dual and a compact object is compact. -/
theorem isFinitelyPresentable_tensor (X Y : M) [HasLeftDual X] [IsFinitelyPresentable.{u} Y] :
    IsFinitelyPresentable.{u} (X ⊗ Y) := by
  have := hL (ᘁX)
  have : (tensorLeft (ᘁX)).IsCardinalAccessible Cardinal.aleph0.{u} :=
    ⟨fun J _ _ => inferInstance⟩
  exact (tensorLeftAdjunction (ᘁX) X).isCardinalPresentable_leftAdjoint_obj _ Y

variable [MonoidalPreadditive M] [MonoidalLinear k M]
  (hsum : ∀ X : M, ∃ (ι : Type u) (f : ι → M) (c : Cofan f),
    (∀ i, Simple (f i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ X))
  (hunit : ∀ T : M, Simple T → Module.Finite k (𝟙_ M ⟶ T))

include hsum hunit

/-- Morphisms from a compact object with a right dual to a compact object with a left dual form
a finite-dimensional space. -/
theorem finite_hom_of_duals (S T : M) [HasRightDual S] [HasLeftDual T] :
    Module.Finite k (S ⟶ T) := by
  classical
  have : HasLeftDual (Sᘁ) := hasLeftDualRightDual
  have : IsFinitelyPresentable.{u} (Sᘁ ⊗ 𝟙_ M) := isFinitelyPresentable_tensor hL _ _
  have : IsFinitelyPresentable.{u} (Sᘁ) := isCardinalPresentable_of_iso (ρ_ (Sᘁ)) _
  have : IsFinitelyPresentable.{u} (T ⊗ Sᘁ) := isFinitelyPresentable_tensor hL _ _
  have : HasColimitsOfSize.{0, 0} M := hasColimitsOfSizeShrink.{0, 0, u, u} M
  obtain ⟨ι, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := hsum (T ⊗ Sᘁ)
  have : IsFinitelyPresentable.{u} c.pt := isCardinalPresentable_of_iso a.symm _
  have : Finite ι := Canon.finite_of_isFinitelyPresentable_cofan hc fun i =>
    have := hf i
    id_nonzero _
  have := fun i => hunit _ (hf i)
  have : Module.Finite k (𝟙_ M ⟶ c.pt) := Module.Finite.of_injective
    (LinearMap.pi fun i => Linear.rightComp k (𝟙_ M) (Canon.cofanProj hc i)) fun x y hxy => by
      refine sub_eq_zero.1 (Canon.eq_zero_of_comp_cofanProj hc _ fun i => ?_)
      rw [Preadditive.sub_comp]
      exact sub_eq_zero.2 (congrFun hxy i)
  have : Module.Finite k (𝟙_ M ⟶ T ⊗ Sᘁ) :=
    Module.Finite.equiv (Linear.homCongr k (Iso.refl (𝟙_ M)) a)
  let Φ : (S ⟶ T) →ₗ[k] (𝟙_ M ⟶ T ⊗ Sᘁ) :=
    { toFun := fun g => η_ S (Sᘁ) ≫ g ▷ Sᘁ
      map_add' := fun g g' => by simp [MonoidalPreadditive.add_whiskerRight]
      map_smul' := fun r g => by simp [MonoidalLinear.smul_whiskerRight] }
  refine Module.Finite.of_injective Φ fun g g' h => ?_
  have h' : (tensorRightHomEquiv (𝟙_ M) S (Sᘁ) T).symm (η_ S (Sᘁ) ≫ g ▷ Sᘁ) =
      (tensorRightHomEquiv (𝟙_ M) S (Sᘁ) T).symm (η_ S (Sᘁ) ≫ g' ▷ Sᘁ) := congrArg _ h
  rw [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight,
    tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight] at h'
  exact (cancel_epi _).1 h'

end MonoidalSums

/-- A multifusion category in the presentable setting is abelian and is, as a tensor category,
the ind-completion of a multifusion category. -/
theorem exists_isIndMultifusionCategory {k : Type u} [Field k] (C : PrTensor.TensCat k)
    (h : PrTensor.IsPrMultifusion k C.carrier) :
    IsIndMultifusionTensorCat (Canon.Bridge.PrTensorCells.tens C) := by
  classical
  obtain ⟨hrig, hsum, ⟨n, R, hR, hcl⟩, hend⟩ := h
  obtain ⟨hcol, ι, G, hGc, hgen⟩ := hrig.hasEnoughCompactProjectives
  have hG : PrTensorLemmas.CompactGenerators.IsGenerating k G := ⟨hGc, hgen⟩
  let A : Abelian C.carrier := PrTensorLemmas.CompactGenerators.abelian hG
  have hab : Canon.IsAbelianCategory C.carrier :=
    { toIsNormalMonoCategory := A.toIsNormalMonoCategory
      toIsNormalEpiCategory := A.toIsNormalEpiCategory
      hasFiniteProducts := A.has_finite_products
      hasKernels := A.has_kernels
      hasCokernels := A.has_cokernels }
  refine ⟨hab, ?_⟩
  let _ := hab.abelian
  have : MonoidalPreadditive C.carrier := C.isPrTensor.monoidalPreadditiveB
  have : MonoidalLinear k C.carrier := C.isPrTensor.monoidalLinear
  have : HasColimitsOfSize.{0, 0} C.carrier := hasColimitsOfSizeShrink.{0, 0, u, u} C.carrier
  have hsum' : ∀ X : C.carrier, ∃ (ι : Type u) (f : ι → C.carrier) (c : Cofan f),
      (∀ i, Simple (f i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ X) := fun X => by
    obtain ⟨ι, f, c, hf, hc, ⟨e⟩⟩ := hsum X
    exact ⟨ι, f, c, hf, hc, ⟨e.symm⟩⟩
  -- Each simple object is a direct summand of a member of the generating family.
  have hret : ∀ S : C.carrier, Simple S → ∃ i, Nonempty (Retract S (G i)) := fun S hS => by
    obtain ⟨i, g, hg⟩ : ∃ i, ∃ g : G i ⟶ S, g ≠ 0 := by
      by_contra h'
      push Not at h'
      exact id_nonzero S (PrTensorLemmas.CompactGenerators.hom_ext hG fun i g => by simp [h' i g])
    obtain ⟨κ, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := hsum' (G i)
    obtain ⟨j, hj⟩ : ∃ j, c.inj j ≫ a.hom ≫ g ≠ 0 := by
      by_contra h'
      push Not at h'
      refine hg ((cancel_epi a.hom).1 ?_)
      exact Cofan.IsColimit.hom_ext hc _ _ fun j => by rw [h', comp_zero, comp_zero]
    have := hf j
    have := isIso_of_hom_simple hj
    exact ⟨i, ⟨{ i := inv (c.inj j ≫ a.hom ≫ g) ≫ c.inj j ≫ a.hom
                 r := g
                 retract := by rw [Category.assoc, Category.assoc, IsIso.inv_hom_id] }⟩⟩
  have hcpt : ∀ S : C.carrier, Simple S → IsFinitelyPresentable.{u} S := fun S hS => by
    obtain ⟨i, ⟨r⟩⟩ := hret S hS
    have := PrTensorLemmas.isFinitelyPresentable_of_preservesColimits_linearCoyoneda k (G i)
      (hGc i)
    exact r.isCardinalPresentable Cardinal.aleph0.{u}
  -- The unit object is a finite direct sum of simple objects, hence compact.
  obtain ⟨κ, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := hsum' (𝟙_ C.carrier)
  have : Module.Finite k (𝟙_ C.carrier ⟶ 𝟙_ C.carrier) := hend
  have : Module.Finite k (c.pt ⟶ c.pt) := Module.Finite.equiv (Linear.homCongr k a.symm a.symm)
  have : Finite κ := TensorCat.finite_of_isColimit_cofan k hc fun i h =>
    have := hf i
    id_nonzero (f i) (h.eq_of_src _ _)
  have : IsFinitelyPresentable.{u} c.pt :=
    Canon.isFinitelyPresentable_of_cofan hc fun i => hcpt _ (hf i)
  have : IsFinitelyPresentable.{u} (𝟙_ C.carrier) := isCardinalPresentable_of_iso a _
  have hunit : ∀ T : C.carrier, Simple T → Module.Finite k (𝟙_ C.carrier ⟶ T) := fun T hT => by
    have := finite_hom_simple_of_finite_end (k := k) hc hf T
    exact Module.Finite.equiv (Linear.homCongr k a (Iso.refl T))
  have hdual : ∀ S : C.carrier, Simple S →
      Nonempty (HasLeftDual S) ∧ Nonempty (HasRightDual S) := fun S hS => by
    obtain ⟨i, ⟨r⟩⟩ := hret S hS
    obtain ⟨dr⟩ := hrig.hasRightDual_of_isCompactProjective _ (hGc i)
    obtain ⟨dl⟩ := hrig.hasLeftDual_of_isCompactProjective _ (hGc i)
    have : IsIdempotentComplete C.carrier :=
      PrTensorLemmas.isIdempotentComplete_of_hasColimits
    obtain ⟨Z, ⟨p⟩⟩ := Canon.exists_exactPairing_of_retract (B := (G i)ᘁ) r
    obtain ⟨W, ⟨q⟩⟩ := Canon.exists_exactPairing_of_retract' (B := ᘁ(G i)) r
    exact ⟨⟨{ leftDual := W, exact := q }⟩, ⟨{ rightDual := Z, exact := p }⟩⟩
  have hfs : Canon.IsIndFiniteSemisimple k C.carrier :=
    { hasCoproducts := fun J => inferInstance
      finite_simpleClass := by
        refine Finite.of_surjective (fun i => @Canon.SimpleClass.mk C.carrier _ _ (R i) (hR i)) ?_
        rintro ⟨⟨X, hX⟩⟩
        obtain ⟨i, ⟨e⟩⟩ := hcl X hX
        exact ⟨i, Quotient.sound ⟨e.symm⟩⟩
      finiteDimensional_hom := fun S T hS hT => by
        obtain ⟨-, ⟨dr⟩⟩ := hdual S hS
        obtain ⟨⟨dl⟩, -⟩ := hdual T hT
        exact finite_hom_of_duals C.isPrTensor.preservesColimits_tensorLeft hsum' hunit S T
      isFinitelyPresentable_simple := hcpt
      exists_simple_cofan := hsum' }
  exact
    { preservesColimits_tensorLeft := C.isPrTensor.preservesColimits_tensorLeft
      preservesColimits_tensorRight := C.isPrTensor.preservesColimits_tensorRight
      hasDuals_of_compact := Canon.IsIndFiniteSemisimple.hasDuals_of_retracts k fun S hS => by
        obtain ⟨i, hr⟩ := hret S hS
        exact ⟨G i, hr, hrig.hasLeftDual_of_isCompactProjective _ (hGc i),
          hrig.hasRightDual_of_isCompactProjective _ (hGc i)⟩ }

end BraidedDualizability.Closure
