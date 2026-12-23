import Canon.DefectTQFT.RTDefect.FoldedProduct
import Canon.Lemmas.ComplementaryLemmas.GentleTannakian.BraidedInverse
import Canon.Lemmas.DefectTQFT.RTDefect.DiagonalSwap
import Canon.Lemmas.DeligneProduct.FirstVariable
import Canon.Lemmas.DeligneProduct.VecUnit
import Canon.Lemmas.FurtherTheory.RTDefect.ReflectAlgebra
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.PrTensor.Central

/-!
# Labels of the surfaces at which a theory ends

Beside the theory of the vector spaces a surface defect of the theory of `C` is a boundary.  The
folded product is then equivalent to `C`, and its surface labels are the Δ-separable symmetric
Frobenius algebras of `C`, the labels of surfaces in the sources with one theory.

* `DefectTQFT.RTDefect.exists_braided_surfaceLabel_iff`
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped CategoryTheory.Obj

universe u

namespace DefectTQFT.RTDefect

attribute [local instance] FrobeniusObj.map Functor.obj.instComonObj PrTensor.sectLMonoidal

variable {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Labels beside the vector spaces.** A braided equivalence `G` from the folded product of `C`
and the vector spaces to `C`, inverse to `A ↦ A ⊠ 𝟙`, makes the surface labels the Δ-separable
symmetric Frobenius algebras of `C`: a Frobenius algebra `X` is a label exactly when `G X` is one of
these. -/
theorem exists_braided_surfaceLabel_iff [Limits.HasFiniteBiproducts C]
    (P : FoldedProduct k θ (Iso.refl (𝟭 (FGModuleCat.{u} k)))) :
    ∃ (G : P.carrier ⥤ C) (_ : G.Braided), G.IsEquivalence ∧
      Nonempty (Prod.sectL C (𝟙_ (FGModuleCat.{u} k)) ⋙ P.pairing ⋙ G ≅ 𝟭 C) ∧
        ∀ (X : P.carrier) [FrobeniusObj X],
          (∃ A : SurfaceLabel P, (⟨A.obj, A.frobenius⟩ : Σ X : P.carrier, FrobeniusObj X) =
              ⟨X, ‹_›⟩) ↔
            @IsDeltaSeparableSymmetric C _ _ _ (twistPivotal θ P.isTwist_left) (G.obj X) _ := by
  let T : C × RevBraided (FGModuleCat.{u} k) ⥤ P.carrier := P.pairing
  let _ : T.Monoidal := P.pairingMonoidal
  have hT : IsDeligneProduct k T := P.isDeligneProduct
  let F : C ⥤ P.carrier := Prod.sectL C (𝟙_ (RevBraided (FGModuleCat.{u} k))) ⋙ T
  let _ : F.Braided := { braided := PrTensorLemmas.braided_sectL P.isProdBraided }
  have hu := fgModuleCat_unit_end (k := k)
  have : F.IsEquivalence :=
    { faithful := hT.faithful_prod'_const_comp (𝟭 C) (𝟙_ (FGModuleCat.{u} k)) fun h =>
        zero_ne_one (α := k) (hu.1 (by rw [map_zero, map_one]; exact h.symm))
      full := hT.full_prod'_const_comp (𝟭 C) (𝟙_ (FGModuleCat.{u} k)) fun g =>
        (hu.2 g).imp fun _ ha => ha.symm.trans (Algebra.algebraMap_eq_smul_one _)
      essSurj := ⟨(isDeligneProduct_swap P.isDeligneProduct).exists_iso_map_unit_fgModuleCat⟩ }
  let e : C ≌ P.carrier := F.asEquivalence
  let _ : e.functor.Braided := ‹F.Braided›
  obtain ⟨_, hβ⟩ :=
    ComplementaryLemmas.GentleTannakian.exists_monoidal_of_comp e e.inverse e.unitIso.symm
  let _ : e.inverse.Braided := { braided := hβ }
  have hG : ∀ X, e.inverse.map (P.twist.hom.app X) = θ.hom.app (e.inverse.obj X) := fun X => by
    have hF : F.map (θ.hom.app (e.inverse.obj X)) = P.twist.hom.app (F.obj (e.inverse.obj X)) :=
      (P.isProdTwist (e.inverse.obj X) (𝟙_ (FGModuleCat.{u} k))).symm
    refine e.functor.map_injective ((cancel_mono (e.counit.app X)).1 ?_)
    exact (e.counit.naturality (P.twist.hom.app X)).trans
      ((P.twist.hom.naturality (e.counit.app X)).trans (congrArg (· ≫ _) hF.symm))
  refine ⟨e.inverse, ‹_›, inferInstance, ⟨e.unitIso.symm⟩, fun X _ => ?_⟩
  rw [FurtherTheory.RTDefect.isDeltaSeparableSymmetric_image_iff P.isTwist P.isTwist_left
    e.inverse hG]
  constructor
  · rintro ⟨⟨_, hB⟩, h⟩
    cases h
    exact hB
  · exact fun h => ⟨{ obj := X, isDeltaSeparableSymmetric := h }, rfl⟩

end DefectTQFT.RTDefect
