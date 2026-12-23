/-
The dolphin functor respects the braidings.
-/
import Canon.Lemmas.DefectTQFT.Walls.DolphinMonoidal
import Canon.TensorCat.ProdBraided

/-!
# The dolphin functor is braided

* `DefectTQFT.Walls.braiding_tensorμ`: the braiding of two pairs is the pair of braidings when
  the crossed factors centralize.
* `DefectTQFT.Walls.isProdBraided_dolFunctor`: the dolphin functor is braided for the braiding
  of the local modules over `A` and the inverse one over `B`.
-/

universe v u

open CategoryTheory MonoidalCategory Limits BraidedCategory
open scoped MonObj ComonObj
open TensorCat

noncomputable section

namespace DefectTQFT.Walls

/-- The braiding of two pairs, after the middle exchange, is the pair of braidings when the
crossed factors centralize. -/
theorem braiding_tensorμ {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (N K N' K' : C) (h : (β_ N K').hom ≫ (β_ K' N).hom = 𝟙 _) :
    (β_ (N ⊗ K) (N' ⊗ K')).hom ≫ tensorμ N' K' N K =
      tensorμ N K N' K' ≫ ((β_ N N').hom ⊗ₘ (β_ K K').hom) := by
  dsimp only [tensorμ]
  simp only [braiding_tensor_left_hom, braiding_tensor_right_hom]
  calc
    _ = 𝟙 _ ⊗≫ N ◁ (β_ K N').hom ▷ K' ⊗≫ (β_ N N').hom ▷ (K ⊗ K') ⊗≫
        N' ◁ N ◁ (β_ K K').hom ⊗≫ N' ◁ ((β_ N K').hom ≫ (β_ K' N).hom) ▷ K ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [h, MonoidalCategory.tensorHom_def]
      monoidal

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B) [HasCoequalizers E]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

omit [IsIdempotentComplete E] [IsCommMonObj B] in
/-- The braiding of local modules in the centre, with the braiding. -/
theorem projPos_braiding (N N' : LocalMod A) :
    (β_ ((Center.ofBraided E).obj N.X) ((Center.ofBraided E).obj N'.X)).hom ≫ projPos N' N =
      projPos N N' ≫ (Center.ofBraided E).map (β_ N N').hom.1 := by
  apply Center.ext
  change (β_ N.X N'.X).hom ≫ (projPos N' N).f = (projPos N N').f ≫ (β_ N N').hom.1
  rw [projPos_f, projPos_f]
  exact (LocalMod.tensorπ_braiding N N').symm

omit [IsIdempotentComplete E] [IsCommMonObj A] in
/-- The inverse braiding of local modules in the centre, with the inverse braiding. -/
theorem projNeg_braiding (K K' : LocalMod B) :
    (β_ (revLift K.X) (revLift K'.X)).hom ≫ projNeg K' K =
      projNeg K K' ≫ revLiftMap (β_ K' K).inv.1 := by
  apply Center.ext
  change (β_ K'.X K.X).inv ≫ (projNeg K' K).f = (projNeg K K').f ≫ (β_ K' K).inv.1
  rw [projNeg_f, projNeg_f]
  have h : (β_ K'.X K.X).inv ≫ LocalMod.tensorπ K' K =
      LocalMod.tensorπ K K' ≫ (β_ K' K).inv.1 := by
    rw [Iso.inv_comp_eq]
    refine Eq.trans ?_ ((congrArg (· ≫ (β_ K' K).inv.1)
      (LocalMod.tensorπ_braiding K' K)).trans (Category.assoc _ _ _))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (LocalMod.tensorπ K' K ≫ ·)
      (congrArg Subtype.val (β_ K' K).hom_inv_id)).symm
    exact (Category.comp_id _).symm
  exact h

omit [IsIdempotentComplete E] in
/-- The braiding of two dolphins, followed by their product. -/
theorem dolMul_braiding (N N' : LocalMod A) (K K' : LocalMod B) :
    (β_ (dolObj N K) (dolObj N' K')).hom ≫ dolMul N' N K' K =
      dolMul N N' K K' ≫
        ((Center.ofBraided E).map (β_ N N').hom.1 ⊗ₘ revLiftMap (β_ K' K).inv.1) := by
  have hc : (β_ ((Center.ofBraided E).obj N.X) (revLift K'.X)).hom ≫
      (β_ (revLift K'.X) ((Center.ofBraided E).obj N.X)).hom = 𝟙 _ :=
    Center.ext _ _ (β_ N.X K'.X).hom_inv_id
  have e := braiding_tensorμ ((Center.ofBraided E).obj N.X) (revLift K.X)
    ((Center.ofBraided E).obj N'.X) (revLift K'.X) hc
  have h : ((β_ ((Center.ofBraided E).obj N.X) ((Center.ofBraided E).obj N'.X)).hom ⊗ₘ
        (β_ (revLift K.X) (revLift K'.X)).hom) ≫ (projPos N' N ⊗ₘ projNeg K' K) =
      (projPos N N' ⊗ₘ projNeg K K') ≫
        ((Center.ofBraided E).map (β_ N N').hom.1 ⊗ₘ revLiftMap (β_ K' K).inv.1) := by
    rw [tensorHom_comp_tensorHom, projPos_braiding, projNeg_braiding, tensorHom_comp_tensorHom]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  exact (Category.assoc _ _ _).symm

/-- **The dolphin functor is braided** for the braiding over `A` and the inverse one over `B`. -/
theorem isProdBraided_dolFunctor :
    letI := reverseBraiding (LocalMod B)
    IsProdBraided (dolFunctor hA hB) := by
  intro N N' K K'
  refine DrinfeldCenter.hom_ext ?_
  change preMul hA hB (N, K) (N', K') ≫
      preMap hA hB (p := (N, K) ⊗ (N', K')) (q := (N', K') ⊗ (N, K))
        ((β_ N N').hom, (β_ K' K).inv) =
    (isCentralLift_dol hA hB N K).braidHom (dolPre hA hB N' K') ≫ preMul hA hB (N', K') (N, K)
  refine hom_ext_tensor (X := dolPre hA hB N K) (Y := dolPre hA hB N' K') ?_
  rw [(under hA hB).map_comp, (under hA hB).map_comp]
  refine (proj_preMul_assoc hA hB (N, K) (N', K') _).trans (Eq.trans ?_
    (IsCentralAction.proj_braidHom_assoc (isCentralLift_dol hA hB N K)
      (dolPre hA hB N' K') _).symm)
  refine (congrArg Center.Hom.f (dolMul_braiding N N' K K')).symm.trans ?_
  exact congrArg (((dolHB N K).β (N'.X ⊗ K'.X)).hom ≫ ·)
    (proj_preMul hA hB (N', K') (N, K)).symm

end DefectTQFT.Walls
