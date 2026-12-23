import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Canon.Lemmas.CategoryTheory.Functor.RightDeformation
import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-!
# Complexes that compute a right derived functor

Let `F` be an additive functor on a Grothendieck abelian category. Its right derived functor on
unbounded complexes, given by the universal property, has the value of `F` on every K-injective
complex.

## Main result

* `ComplementaryLemmas.isIso_rightDerived_app_of_isKInjective`
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] {B : Type u₂} [Category.{v₂} B] [Abelian B]
  (F : A ⥤ B) [F.Additive]

/-- An additive functor keeps quasi-isomorphisms between K-injective complexes. -/
theorem quasiIso_map_of_isKInjective {I J : CochainComplex A ℤ} [I.IsKInjective] [J.IsKInjective]
    (f : I ⟶ J) [QuasiIso f] : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  obtain ⟨e, rfl⟩ := (CochainComplex.IsKInjective.quasiIso_iff f).1 inferInstance
  exact (F.mapHomotopyEquiv e).quasiIso_hom

variable [IsGrothendieckAbelian.{w} A] [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B]
  {F} {RF : DerivedCategory A ⥤ DerivedCategory B}
  (α : F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ RF)
  [RF.IsRightDerivedFunctor α (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))]

/-- A right derived functor is computed by K-injective complexes. -/
theorem isIso_rightDerived_app_of_isKInjective (I : CochainComplex A ℤ) [I.IsKInjective] :
    IsIso (α.app I) := by
  obtain ⟨R, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{w} A
  let W := HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
  let G := F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := B)
  have hη K : W (η.app K) := (h K).2.1
  have hG {J J' : CochainComplex A ℤ} (f : J ⟶ J') (hJ : J.IsKInjective) (hJ' : J'.IsKInjective)
      (hf : QuasiIso f) : IsIso (G.map f) := by
    have := quasiIso_map_of_isKInjective F f
    exact inferInstanceAs (IsIso (DerivedCategory.Q.map _))
  have hinv : W.IsInvertedBy (R ⋙ G) := fun K L f (hf : QuasiIso f) ↦ by
    refine hG (R.map f) (h K).2.2.1 (h L).2.2.1 ?_
    have := (h K).2.1
    have := (h L).2.1
    have e : f ≫ η.app L = η.app K ≫ R.map f := η.naturality f
    have : QuasiIso (η.app K ≫ R.map f) := e ▸ inferInstance
    exact quasiIso_of_comp_left (η.app K) _
  let RF' := Localization.lift (R ⋙ G) hinv DerivedCategory.Q
  let β := Functor.resolutionUnit (L := DerivedCategory.Q) (F := G) W η RF'
  have hβ : ∀ K, IsIso (β.app (R.obj K)) := Functor.isIso_resolutionUnit_app W η RF' fun K ↦
    hG _ (h K).2.2.1 (h _).2.2.1 (hη _)
  have : RF'.IsRightDerivedFunctor β W := Functor.isRightDerivedFunctor_of_resolution η β hη hβ
  have : IsIso (β.app I) := by
    have := hG (η.app I) ‹I.IsKInjective› (h I).2.2.1 (hη I)
    rw [Functor.resolutionUnit_app]
    infer_instance
  rw [← Functor.rightDerived_fac_app RF' β W RF α]
  have : IsIso (Functor.rightDerivedDesc RF' β W RF α) :=
    (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc _ _ _ _ _).1 inferInstance
  infer_instance

end ComplementaryLemmas
