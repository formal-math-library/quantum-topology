import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.GradedSurface
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.RegionProduct
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.Sides

/-!
# Two surfaces whose algebras braid non-trivially at a line

At a line where two sectors of one region meet along two positive walls, the group algebra paired
with the unit on the first wall and the unit paired with the group algebra on the second both land
in the first factor of the second sector, and their double braiding there is not trivial.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat
open scoped CategoryTheory.Obj

noncomputable section

namespace DefectTQFT.RTDefect.GradedAlgebra

open TensorCat.CyclicLift TensorCat.VecG

attribute [local instance] frobenius FrobeniusObj.instTensorUnit Functor.obj.instComonObj
  FrobeniusObj.map pairRightRigid TensorCat.matCompletionLinear pairBraided pairingBraided
  homDecEq

/-- The group algebra in the reversed category. -/
abbrev revFrobenius : FrobeniusObj (C := RevBraided Graded) all := frobenius

/-- The reversed pairing is symmetric for the inverse twist. -/
theorem rev_pairing_symm :
    (β_ all all).inv ≫ (VecG.twist cocycle).inv.app all ▷ all ≫ μ[all] ≫ ε[all] =
      μ[all] ≫ ε[all] := by
  have h : (VecG.twist cocycle).hom.app all ▷ all ≫ (β_ all all).hom ≫ μ[all] ≫ ε[all] =
      μ[all] ≫ ε[all] := by decide
  rw [Iso.inv_comp_eq, ← cancel_epi ((VecG.twist cocycle).hom.app all ▷ all),
    ← comp_whiskerRight_assoc, Iso.hom_inv_id_app, id_whiskerRight]
  exact (Category.id_comp _).trans h.symm

/-- The pair of the unit and the group algebra. -/
abbrev revPairObj : Graded × RevBraided Graded := (𝟙_ Graded, all)

/-- The Frobenius algebra on this pair. -/
abbrev revPairAlgebra : FrobeniusObj revPairObj :=
  @prodFrobenius _ _ _ _ _ _ (𝟙_ Graded) (all : RevBraided Graded) _ revFrobenius

attribute [local instance] revPairAlgebra

/-- The pairing of this pair is Δ-separable. -/
theorem revPair_comul_mul : Δ[revPairObj] ≫ μ[revPairObj] = 𝟙 revPairObj :=
  Prod.ext (λ_ (𝟙_ Graded)).inv_hom_id comul_mul

/-- Its pairing is symmetric. -/
theorem revPair_pairing_symm :
    (β_ revPairObj revPairObj).hom ≫ pairsTwist.hom.app revPairObj ▷ revPairObj ≫
      μ[revPairObj] ≫ ε[revPairObj] = μ[revPairObj] ≫ ε[revPairObj] := by
  refine Prod.ext ?_ rev_pairing_symm
  change (β_ (𝟙_ Graded) (𝟙_ Graded)).hom ≫ gradedTwist.hom.app (𝟙_ Graded) ▷ _ ≫
    (λ_ _).hom ≫ 𝟙 _ = (λ_ _).hom ≫ 𝟙 _
  exact unit_pairing_symm (VecG.isRibbon_twist cocycle)

/-- The group algebra of the second factor as a surface label. -/
def revSurface : SurfaceLabel gradedProduct :=
  letI := DeligneProduct.boxMonoidal (ZMod 7) Graded (RevBraided Graded)
  @SurfaceLabel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ gradedProduct
    ((DeligneProduct.box (ZMod 7) Graded (RevBraided Graded)).obj revPairObj)
    (FrobeniusObj.map (DeligneProduct.box (ZMod 7) Graded (RevBraided Graded)) revPairObj)
    (isDeltaSeparableSymmetric_image (DeligneProduct.box (ZMod 7) Graded (RevBraided Graded))
      pairsTwist
      (Mat_.isRibbon_twist (isRibbon_pairTwist (VecG.isRibbon_twist cocycle)
        (VecG.isRibbon_twist cocycle)))
      revPairObj (isProdTwist_pairTwist gradedTwist gradedTwist (𝟙_ Graded) all)
      revPair_comul_mul revPair_pairing_symm)

/-- The products of copies of the category. -/
abbrev gradedRegions {n : ℕ} (_ : Fin n → PUnit.{2}) :
    RegionProduct (ZMod 7) (C := fun _ : Fin n => Graded) fun _ => gradedTwist :=
  constructedRegionProduct (k := ZMod 7) (θ := fun _ => gradedTwist)
    (fun _ => VecG.isTwist_twist cocycle) fun _ => IsSplitSemisimple.vecG _

/-- The double braiding of the group algebra with itself is not trivial in a sector. -/
theorem slot_monodromy_ne (R : RegionProduct (ZMod 7) fun _ : Fin 2 => gradedTwist) :
    (β_ ((R.slot 1).obj all) ((R.slot 1).obj all)).hom ≫
      (β_ ((R.slot 1).obj all) ((R.slot 1).obj all)).hom ≠ 𝟙 _ := by
  intro h
  let m : all ⊗ all ⟶ all ⊗ all := (β_ all all).hom ≫ (β_ all all).hom
  have hm : (R.slot 1).map m = 𝟙 _ := by
    rw [← cancel_epi (Functor.LaxMonoidal.μ (R.slot 1) all all), Functor.map_comp,
      ← Category.assoc, Functor.LaxBraided.braided, Category.assoc, Functor.LaxBraided.braided,
      Category.comp_id, ← Category.assoc, h, Category.id_comp]
  let X : Fin 2 → Graded := fun _ => all ⊗ all
  obtain ⟨e, he⟩ := R.exists_homEquiv X X
  let f : ∀ i, X i ⟶ X i := Fin.cons (𝟙 _) (Fin.cons m finZeroElim)
  have h' : e (PiTensorProduct.tprod (ZMod 7) f) =
      e (PiTensorProduct.tprod (ZMod 7) fun i => 𝟙 (X i)) := by
    rw [he, he]
    refine congrArg orderedTensorHom (funext fun i => ?_)
    match i with
    | 0 => rfl
    | 1 => exact hm.trans (CategoryTheory.Functor.map_id _ _).symm
  have h₁ := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra (ZMod 7) (Fin 2) (ZMod 7)
      ).compLinearMap fun _ =>
    ({ toFun := fun g => mat g ((1 : ZMod 3), (1 : ZMod 3)) ((1 : ZMod 3), (1 : ZMod 3))
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } :
      ((all ⊗ all : Graded) ⟶ all ⊗ all) →ₗ[ZMod 7] ZMod 7))) (e.injective h')
  simp only [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two] at h₁
  revert h₁
  change mat (𝟙 (all ⊗ all)) ((1 : ZMod 3), (1 : ZMod 3)) ((1 : ZMod 3), (1 : ZMod 3)) *
    mat m ((1 : ZMod 3), (1 : ZMod 3)) ((1 : ZMod 3), (1 : ZMod 3)) =
    mat (𝟙 (all ⊗ all)) ((1 : ZMod 3), (1 : ZMod 3)) ((1 : ZMod 3), (1 : ZMod 3)) *
      mat (𝟙 (all ⊗ all)) ((1 : ZMod 3), (1 : ZMod 3)) ((1 : ZMod 3), (1 : ZMod 3)) → False
  decide

/-- Functors that agree with the sides on pairs do not centralise the two algebras. -/
theorem monodromy_ne (R : RegionProduct (ZMod 7) fun _ : Fin 2 => gradedTwist)
    (F G : gradedProduct.carrier ⥤ R.carrier) (e : gradedProduct.pairing ⋙ F ≅ R.sides 1 0)
    (e' : gradedProduct.pairing ⋙ G ≅ R.sides 0 1) :
    (β_ (F.obj surface.obj) (G.obj revSurface.obj)).hom ≫
      (β_ (G.obj revSurface.obj) (F.obj surface.obj)).hom ≠ 𝟙 _ := by
  intro h
  refine slot_monodromy_ne R ?_
  let a : F.obj surface.obj ≅ (R.slot 1).obj all :=
    e.app pairObj ≪≫ whiskerLeftIso _ (@Functor.Monoidal.εIso _ _ _ _ _ _ (R.slot 0)
      (R.slotBraided 0).toMonoidal).symm ≪≫ ρ_ _
  let b : G.obj revSurface.obj ≅ (R.slot 1).obj all :=
    e'.app revPairObj ≪≫ whiskerRightIso (@Functor.Monoidal.εIso _ _ _ _ _ _ (R.slot 0)
      (R.slotBraided 0).toMonoidal).symm _ ≪≫ λ_ _
  calc (β_ ((R.slot 1).obj all) ((R.slot 1).obj all)).hom ≫
        (β_ ((R.slot 1).obj all) ((R.slot 1).obj all)).hom
      = (a.inv ⊗ₘ b.inv) ≫ ((β_ (F.obj surface.obj) (G.obj revSurface.obj)).hom ≫
          (β_ (G.obj revSurface.obj) (F.obj surface.obj)).hom) ≫ (a.hom ⊗ₘ b.hom) := by
        rw [Category.assoc, ← BraidedCategory.braiding_naturality, ← Category.assoc (β_ _ _).hom,
          ← BraidedCategory.braiding_naturality, Category.assoc, ← Category.assoc (a.inv ⊗ₘ b.inv),
          tensorHom_comp_tensorHom, a.inv_hom_id, b.inv_hom_id, id_tensorHom_id, Category.id_comp]
    _ = 𝟙 _ := by
        rw [h, Category.id_comp, tensorHom_comp_tensorHom, a.inv_hom_id, b.inv_hom_id,
          id_tensorHom_id]

end DefectTQFT.RTDefect.GradedAlgebra

end
