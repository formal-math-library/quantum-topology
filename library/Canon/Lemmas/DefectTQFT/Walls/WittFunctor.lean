/-
The dolphin functor restricted to a component exhibits a Deligne product.
-/
import Canon.Lemmas.DefectTQFT.Walls.DolphinBraided
import Canon.Lemmas.DefectTQFT.Walls.DolphinLinear
import Canon.Lemmas.DrinfeldCenter.FPdimCatSq
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.TensorCat.ComponentCenter
import Canon.Lemmas.TensorCat.DeligneNatIso
import Canon.Lemmas.TensorCat.ReverseMuger
import Canon.Lemmas.TensorCat.WittGroup.LocalDimension
import Canon.Lemmas.TensorCat.WittGroup.Products

/-!
# The centre of a component as the product of the local modules

* `DefectTQFT.Walls.wittFunctor`: the dolphin functor followed by the restriction to the
  component of a summand of the unit.
* `DefectTQFT.Walls.isDeligneProduct_wittFunctor`: when the dimension of the component is that of
  the ambient category divided by those of the algebras, it exhibits the centre of the component
  as `E_A^loc ⊠ (E_B^loc)^rev`.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits Module
open scoped MonObj ComonObj
open TensorCat

noncomputable section

namespace DefectTQFT.Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B) [HasCoequalizers E]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The dolphin functor followed by the restriction to a component. -/
abbrev wittFunctor {U : BimodulesOverPair hA hB}
    (R : Retract U (𝟙_ (BimodulesOverPair hA hB))) :
    LocalMod A × LocalMod B ⥤
      DrinfeldCenter (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
  dolFunctor hA hB ⋙ componentCenter R

/-- It is braided for the braiding over `A` and the inverse one over `B`. -/
theorem isProdBraided_wittFunctor {U : BimodulesOverPair hA hB}
    (R : Retract U (𝟙_ (BimodulesOverPair hA hB))) :
    letI := reverseBraiding (LocalMod B)
    IsProdBraided (wittFunctor hA hB R) :=
  letI := reverseBraiding (LocalMod B)
  comp_braided_braiding (dolFunctor hA hB) (componentCenter R) (isProdBraided_dolFunctor hA hB)

variable [Preadditive E] [MonoidalPreadditive E] (k : Type w) [Field k] [IsAlgClosed k]
  [CharZero k] [Linear k E] [MonoidalLinear k E] [IsFusion k E]

/-- **The centre of the component is the product of the local modules.** -/
theorem isDeligneProduct_wittFunctor (hM : HasTrivialMugerCenter E) (hcA : IsCondensable k A)
    (hcB : IsCondensable k B) {U : BimodulesOverPair hA hB}
    (R : Retract U (𝟙_ (BimodulesOverPair hA hB)))
    [IsFusion k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory]
    (hd : FPdimCat k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory *
      (FPdim A * FPdim B) = FPdimCat k E) :
    IsDeligneProduct k (wittFunctor hA hB R) := by
  have := LocalMod.isFusion_of_isNondegenerate k hM hcA
  have := LocalMod.isFusion_of_isNondegenerate k hM hcB
  have := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
    (C := (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
  have hB' := hasTrivialMugerCenter_reverseBraiding (LocalMod.hasTrivialMugerCenter k hM hcB)
  let F := wittFunctor hA hB R
  let _ : BraidedCategory (LocalMod B) := reverseBraiding (LocalMod B)
  have : Fact (IsProdBraided F) := ⟨isProdBraided_wittFunctor hA hB R⟩
  have : (fstFunctor F).Additive :=
    inferInstanceAs (fstFunctor (dolFunctor hA hB) ⋙ componentCenter R).Additive
  have : (fstFunctor F).Linear k :=
    inferInstanceAs ((fstFunctor (dolFunctor hA hB) ⋙ componentCenter R).Linear k)
  have : (sndFunctor F).Additive :=
    inferInstanceAs (sndFunctor (dolFunctor hA hB) ⋙ componentCenter R).Additive
  have : (sndFunctor F).Linear k :=
    inferInstanceAs ((sndFunctor (dolFunctor hA hB) ⋙ componentCenter R).Linear k)
  have hpos {Q : E} [MonObj Q] (hQ : IsCondensable k Q) : 0 < FPdim Q := by
    have hQ0 : ¬ IsZero Q := fun h0 => by
      have : Subsingleton (𝟙_ E ⟶ Q) := ⟨fun f g => h0.eq_of_tgt f g⟩
      exact zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k)).symm.trans hQ.2.2)
    exact lt_of_lt_of_le one_pos (FrobeniusPerron.one_le_FPdim k Q hQ0)
  have hdim : FPdimCat k (DrinfeldCenter
      (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) =
        FPdimCat k (LocalMod A) * FPdimCat k (LocalMod B) := by
    rw [DrinfeldCenter.FPdimCat_eq_sq k]
    refine mul_right_cancel₀ (pow_pos (mul_pos (hpos hcA) (hpos hcB)) 2).ne' ?_
    rw [← mul_pow, hd, mul_pow, mul_mul_mul_comm, LocalMod.FPdimCat_mul_FPdim_sq (k := k) hM hcA,
      LocalMod.FPdimCat_mul_FPdim_sq (k := k) hM hcB, sq]
  refine ((isDeligneProduct_of_FPdimCat_eq_mul k (fstFunctor F) (sndFunctor F)
    (LocalMod.hasTrivialMugerCenter k hM hcA)
    hB'
    (fun X Y => PrTensorLemmas.centralize_sectL_sectR (isProdBraided_wittFunctor hA hB R) X Y)
    hdim).1).of_natIso ?_
  refine NatIso.ofComponents (fun x => Functor.Monoidal.μIso F (x.1, 𝟙_ _) (𝟙_ _, x.2) ≪≫
    F.mapIso (Iso.prod (ρ_ x.1) (λ_ x.2))) fun {x y} f => ?_
  change (F.map (Prod.mkHom f.1 (𝟙 _)) ⊗ₘ F.map (Prod.mkHom (𝟙 _) f.2)) ≫
      Functor.LaxMonoidal.μ F (y.1, 𝟙_ _) (𝟙_ _, y.2) ≫ F.map (Prod.mkHom (ρ_ y.1).hom
          (λ_ y.2).hom) =
    (Functor.LaxMonoidal.μ F (x.1, 𝟙_ _) (𝟙_ _, x.2) ≫ F.map (Prod.mkHom (ρ_ x.1).hom
        (λ_ x.2).hom)) ≫ F.map f
  rw [Functor.LaxMonoidal.μ_natural_assoc, Category.assoc, ← F.map_comp, ← F.map_comp]
  congr 2
  exact Prod.hom_ext (by simp) (by simp)

end DefectTQFT.Walls
