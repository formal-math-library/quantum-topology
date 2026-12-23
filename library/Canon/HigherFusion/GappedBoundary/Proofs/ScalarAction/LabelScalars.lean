/-
Functors between endomorphisms of bimodule categories read linearly through the labels.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.PresentationLinear
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.ScalarExistence
import Canon.Lemmas.TensorCat.KongZheng.EndMultifusion

/-!
# Scalars on labels

Between categories of endomorphisms of semisimple bimodule categories out of vector spaces, which
are finite semisimple, a functor of 2-morphisms that keeps the products with endomorphisms of the
unit is homogeneous when read on the bimodule functors.

* `HigherFusion.isMultifusion_endomorphisms`: the endomorphisms are multifusion.
* `HigherFusion.labelFunctor`: a functor of 2-morphisms on labels.
* `HigherFusion.labelFunctor_map_smul`: it is homogeneous.
-/

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open FusionFieldTheory (threeFunctor isEquivalence_threeFunctor)

noncomputable section

namespace HigherFusion

variable {D : FinTensorCat.{0, 0, 1} ℂ} (N : FinBimodCat ℂ (FinTensorCat.vect ℂ) D)

/-- The endomorphisms of a semisimple bimodule category out of vector spaces are multifusion. -/
theorem isMultifusion_endomorphisms [IsSemisimple D.carrier] [IsSemisimple N.carrier] :
    IsMultifusion ℂ N.oppositeEndCat := by
  have : IsSemisimple (FinTensorCat.vect ℂ).carrier := fgModuleCat_isSemisimple
  exact FinBimodCat.isMultifusion_oppositeEndCat_large N

/-- The endomorphisms of a semisimple bimodule category out of vector spaces are a finite
semisimple category. -/
theorem isSemisimple_endomorphisms [IsSemisimple D.carrier] [IsSemisimple N.carrier] :
    IsFiniteAbelian ℂ (N ⟶ N) ∧ IsSemisimple (N ⟶ N) ∧ Limits.HasBinaryBiproducts (N ⟶ N) := by
  have h := isMultifusion_endomorphisms N
  have hf : IsFiniteAbelian ℂ (N ⟶ N) := @IsMultifusion.toIsFiniteAbelian ℂ _
    N.oppositeEndCat _ _ _ _ h
  have hs : IsSemisimple (N ⟶ N) := @IsMultifusion.toIsSemisimple ℂ _
    N.oppositeEndCat _ _ _ _ h
  refine ⟨hf, hs, ?_⟩
  obtain ⟨a, -⟩ := hf.abelian
  exact Limits.HasBinaryBiproducts.of_hasBinaryProducts

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A) {N}
  {D' : FinTensorCat.{0, 0, 1} ℂ} {N' : FinBimodCat ℂ (FinTensorCat.vect ℂ) D'}

/-- A functor of 2-morphisms, read on bimodule functors. -/
def labelFunctor (F : hoCat (twoHom (A.obj (1 : ℕ)) (P.one N) (P.one N)) ⥤
    hoCat (twoHom (A.obj (1 : ℕ)) (P.one N') (P.one N'))) : (N ⟶ N) ⥤ (N' ⟶ N') :=
  haveI := isEquivalence_threeFunctor P N' N'
  threeFunctor P N N ⋙ F ⋙ (threeFunctor P N' N').inv

/-- A functor that keeps products is homogeneous on labels. -/
theorem labelFunctor_map_smul [Limits.HasBinaryBiproducts (N ⟶ N)]
    [Limits.HasBinaryBiproducts (N' ⟶ N')]
    (F : hoCat (twoHom (A.obj (1 : ℕ)) (P.one N) (P.one N)) ⥤
      hoCat (twoHom (A.obj (1 : ℕ)) (P.one N') (P.one N')))
    (hF : ∀ {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a) {g g'}
      (η θ : g ⟶ g'), IsUnitMultiple φ η θ → IsUnitMultiple φ (F.map η) (F.map θ))
    (z : ℂ) {f f' : N ⟶ N} (η : f ⟶ f') :
    (labelFunctor P F).map (z • η) = z • (labelFunctor P F).map η := by
  have := isEquivalence_threeFunctor P N' N'
  obtain ⟨c, φ, hφ⟩ := exists_isUnitMultiple_vectScalar P z
  obtain ⟨θ₀, h₀⟩ := exists_multiple_id P hφ N
  obtain rfl := eq_smul_id_of_vect P hφ N h₀
  obtain ⟨θ₀', h₀'⟩ := exists_multiple_id P hφ N'
  obtain rfl := eq_smul_id_of_vect P hφ N' h₀'
  have hη : IsUnitMultiple φ ((threeFunctor P N N).map η) ((threeFunctor P N N).map (z • η)) := by
    have := isEquivalence_threeFunctor P N N
    obtain ⟨-, -, -, -, i, -⟩ := id hφ
    obtain ⟨θ, hθ⟩ := exists_isUnitMultiple P.monoidal φ ((threeFunctor P N N).map η)
      ((hoCat.map (closedTwoUnit (A.map (SegalGamma.unitHom (1 : ℕ))))).mapIso
        (nonempty_iso_closedTwoZero (P.monoidal.2 (0 : ℕ)).1
          P.monoidal.1.isWeakEquivalence_toUnit_obj_zero _ _).some ≪≫ i)
    have key := inv_map_eq_smul_of_id P h₀ hθ
    suffices θ = (threeFunctor P N N).map (z • η) by rwa [← this]
    refine (threeFunctor P N N).inv.map_injective ?_
    rw [key]
    have e := (threeFunctor P N N).asEquivalence.inv_fun_map
    rw [show (threeFunctor P N N).inv.map ((threeFunctor P N N).map (z • η)) = _ from e _ _ _,
      show (threeFunctor P N N).inv.map ((threeFunctor P N N).map η) = _ from e _ _ _,
      Linear.smul_comp, Linear.comp_smul]
    rfl
  exact inv_map_eq_smul_of_id P h₀' (hF φ _ _ hη)

end HigherFusion

end
