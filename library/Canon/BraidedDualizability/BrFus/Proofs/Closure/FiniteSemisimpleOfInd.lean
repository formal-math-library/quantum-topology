import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Other.Proofs.Category.AbelianCategory
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Compact
import Canon.PrTensor.IndCompletion
import Mathlib.CategoryTheory.Limits.Constructions.Filtered

/-!
# Ind-completions of finite semisimple categories are finite semisimple

An abelian category with small coproducts in which each object is a coproduct of simple objects,
finitely many up to isomorphism, each compact and with finite-dimensional spaces of morphisms, is
the ind-completion of its subcategory of compact objects, and that subcategory is a finite
semisimple linear category: a coproduct is the filtered colimit of its finite subcoproducts.
-/

universe u

open CategoryTheory CategoryTheory.Limits

namespace BraidedDualizability.Closure

attribute [local instance] Cardinal.fact_isRegular_aleph0

section Compact

variable (k : Type u) [Field k] {M : Type (u + 1)} [Category.{u} M] [Abelian M] [Linear k M]
  [Canon.IsIndFiniteSemisimple k M]

include k in
/-- Every object is the colimit of a small filtered diagram of compact objects, namely of the
finite subcoproducts of a decomposition into simple objects. -/
theorem exists_filtered_isColimit_compact (Y : M) :
    ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J)
      (F : J ⥤ (isCardinalPresentable M Cardinal.aleph0.{u}).FullSubcategory)
      (c : Cocone (F ⋙ (isCardinalPresentable M Cardinal.aleph0.{u}).ι)),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ Y) := by
  classical
  have := Canon.IsIndFiniteSemisimple.hasColimits k (M := M)
  obtain ⟨ι, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ :=
    Canon.IsIndFiniteSemisimple.exists_simple_cofan (k := k) Y
  let G := CoproductsFromFiniteFiltered.liftToFinsetObj (Discrete.functor f)
  have hG : ∀ s, (isCardinalPresentable M Cardinal.aleph0.{u}) (G.obj s) := fun s =>
    Canon.isFinitelyPresentable_of_cofan (coproductIsCoproduct _)
      fun x => Canon.IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _ (hf x.1.as)
  exact ⟨Finset (Discrete ι), inferInstance, inferInstance, ObjectProperty.lift _ G hG,
    CoproductsFromFiniteFiltered.finiteSubcoproductsCocone f,
    ⟨CoproductsFromFiniteFiltered.isColimitFiniteSubproductsCocone f⟩,
    ⟨(coproductIsCoproduct f).coconePointUniqueUpToIso hc ≪≫ a⟩⟩

include k in
/-- The inclusion of the compact objects exhibits the ind-completion of a finite semisimple
category as the ind-completion of its compact objects. -/
theorem isIndCompletion_compact :
    PrTensor.IsIndCompletion (isCardinalPresentable M Cardinal.aleph0.{u}).ι where
  full := inferInstance
  faithful := inferInstance
  isFinitelyPresentable_obj X := X.property
  hasFilteredColimits :=
    have := Canon.IsIndFiniteSemisimple.hasColimits k (M := M)
    ⟨fun _ _ _ => inferInstance⟩
  exists_isColimit := exists_filtered_isColimit_compact k

/-- The compact objects of the ind-completion of a finite semisimple category form a finite
semisimple linear category. -/
theorem isFiniteAbelian_isSemisimple_compact :
    TensorCat.IsFiniteAbelian k (isCardinalPresentable M Cardinal.aleph0.{u}).FullSubcategory ∧
      TensorCat.IsSemisimple (isCardinalPresentable M Cardinal.aleph0.{u}).FullSubcategory := by
  let P := isCardinalPresentable M Cardinal.aleph0.{u}
  have := Canon.IsIndFiniteSemisimple.isClosedUnderSubobjects_compact k (M := M)
  have := Canon.IsIndFiniteSemisimple.isClosedUnderQuotients_compact k (M := M)
  have := Canon.IsIndFiniteSemisimple.containsZero_compact (M := M)
  have := Canon.IsIndFiniteSemisimple.isClosedUnderFiniteProducts_compact k (M := M)
  have := Canon.IsIndFiniteSemisimple.isSemisimpleCategory_compact k (M := M)
  have := Canon.IsIndFiniteSemisimple.finite_simpleClass_compact k (M := M)
  let a : Abelian P.FullSubcategory := inferInstance
  have := Abelian.hasFiniteBiproducts (C := P.FullSubcategory)
  have hss : ∀ X : P.FullSubcategory, TensorCat.IsSemisimpleObject X := fun X => by
    obtain ⟨n, f, hf, b, hb, he⟩ := Canon.IsSemisimpleCategory.isSemisimpleObject X
    exact ⟨n, f, b, hf, hb, he⟩
  have hproj : ∀ X : P.FullSubcategory, Projective X := fun X => ⟨fun {E Z} g e _ => by
    have := P.preservesEpimorphisms_ι_of_isNormalMonoCategory
    have := Canon.IsIndFiniteSemisimple.projective k X.obj
    have : Epi e.hom := inferInstanceAs (Epi (P.ι.map e))
    exact ⟨P.homMk (Projective.factorThru g.hom e.hom),
      ObjectProperty.hom_ext _ (Projective.factorThru_comp g.hom e.hom)⟩⟩
  refine ⟨{
    abelian := ⟨a, rfl⟩
    finite_hom := fun X Y => ?_
    hasFiniteLength := fun X => (hss X).hasFiniteLength
    enoughProjectives := ⟨fun X => ⟨{ p := X, f := 𝟙 X, projective := hproj X }⟩⟩
    finite_simples := ?_ }, ⟨hss⟩⟩
  · have : IsFinitelyPresentable.{u} X.obj := X.property
    have : IsFinitelyPresentable.{u} Y.obj := Y.property
    have := Canon.IsIndFiniteSemisimple.finite_hom k X.obj Y.obj
    exact Canon.finite_hom_fullSubcategory _ k X Y
  · let e := Finite.equivFin (Canon.SimpleClass P.FullSubcategory)
    refine ⟨_, fun i => (e.symm i).rep, fun i => inferInstance, fun X hX => ?_⟩
    refine ⟨e (Canon.SimpleClass.mk X), ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact (Quotient.mk_out (s := Canon.simpleObjectSetoid _) ⟨X, hX⟩ :
      Nonempty ((Canon.SimpleClass.mk X).rep ≅ X)).map Iso.symm

end Compact

variable {k : Type u} [Field k] {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]

/-- An abelian linear category that is the ind-completion of a finite semisimple category, in
the sense of simple objects and small coproducts, is finite semisimple in the presentable
setting: it is the ind-completion of its compact objects. -/
theorem isFiniteSemisimple_of_ind
    (h : ∃ h : Canon.IsAbelianCategory M, letI := h.abelian; Canon.IsIndFiniteSemisimple k M) :
    PrTensor.IsFiniteSemisimple k M := by
  obtain ⟨ha, hind⟩ := h
  let := ha.abelian
  obtain ⟨hfa, hs⟩ := isFiniteAbelian_isSemisimple_compact k (M := M)
  exact ⟨_, inferInstance, inferInstance, inferInstance,
    (isCardinalPresentable M Cardinal.aleph0.{u}).ι, inferInstance, hfa, hs,
    ⟨fun _ _ => rfl⟩, isIndCompletion_compact k⟩

end BraidedDualizability.Closure
