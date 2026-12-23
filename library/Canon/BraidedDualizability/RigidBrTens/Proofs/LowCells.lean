/-
Closure of cp-rigid categories under the braiding reverse and the two opposites.
-/
import Canon.BraidedDualizability.Base.Proofs.AlgebraProduct
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Assembly
import Canon.Lemmas.PrTensor.EquivalenceEnoughProjectives
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MopExactPairing
import Canon.PrTensor.RigidBrTens

/-!
# Opposites in `RigidBrTens`

Reversing the braiding keeps a braided tensor category cp-rigid, and reversing the tensor product
keeps a tensor category cp-rigid, with left and right duals exchanged. So the braiding reverse and
the two opposites of cells of `RigidBrTens` lie in it.

* `BraidedDualizability.RigidCells.isCpRigid_mop`: the multiplication opposite is cp-rigid.
* `BraidedDualizability.RigidCells.obj_bop`: the braiding reverse of an object is one.
* `BraidedDualizability.RigidCells.one_mopAlg`, `one_mopInvAlg`: the opposites of a 1-morphism.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16, parts (1) and (2).
-/

universe u

open CategoryTheory MonoidalCategory MonoidalOpposite

namespace BraidedDualizability.RigidCells

open PrTensor Canon.Bridge.PrTensorCells

attribute [local instance] Canon.monoidalOppositePreadditive Canon.monoidalOppositeLinear

variable {k : Type u} [Field k]

/-- The multiplication opposite of a cp-rigid tensor category is cp-rigid: its compact
projective objects are those of the category, with left and right duals exchanged. -/
theorem isCpRigid_mop (Z : Canon.TensorCat.{u, u, u + 1} k) (hZ : IsCpRigid k Z.carrier) :
    IsCpRigid k Z.mop.carrier := by
  let e : Z.carrier ≌ Z.carrierᴹᵒᵖ := mopEquiv Z.carrier
  have : e.functor.IsEquivalence := e.isEquivalence_functor
  have : e.inverse.IsEquivalence := e.isEquivalence_inverse
  have : e.functor.Additive := ⟨rfl⟩
  have : e.functor.Linear k := { map_smul := fun _ _ ↦ rfl }
  have : e.inverse.Additive := ⟨rfl⟩
  have : e.inverse.Linear k := { map_smul := fun _ _ ↦ rfl }
  have hE : HasEnoughCompactProjectives k Z.carrierᴹᵒᵖ :=
    PrTensorLemmas.hasEnoughCompactProjectives_of_isEquivalence k e.functor
      hZ.hasEnoughCompactProjectives
  refine
    { toIsPrTensor := isPrTensor_carrier Z.mop
      hasEnoughCompactProjectives := hE
      hasRightDual_of_isCompactProjective := fun x hx => ?_
      hasLeftDual_of_isCompactProjective := fun x hx => ?_ }
  · have hx' := PrTensorLemmas.isCompactProjective_obj_of_isEquivalence k e.inverse hx
    obtain ⟨h⟩ : Nonempty (HasLeftDual x.unmop) := hZ.hasLeftDual_of_isCompactProjective _ hx'
    let _ : ExactPairing h.leftDual x.unmop := h.exact
    exact ⟨{ rightDual := MonoidalOpposite.mop h.leftDual
             exact := Canon.mopExactPairing h.leftDual x.unmop }⟩
  · have hx' := PrTensorLemmas.isCompactProjective_obj_of_isEquivalence k e.inverse hx
    obtain ⟨h⟩ : Nonempty (HasRightDual x.unmop) := hZ.hasRightDual_of_isCompactProjective _ hx'
    let _ : ExactPairing x.unmop h.rightDual := h.exact
    exact ⟨{ leftDual := MonoidalOpposite.mop h.rightDual
             exact := Canon.mopExactPairing x.unmop h.rightDual }⟩

variable {S : SubBrTens k} (hS : S.IsRigidBrTens)

include hS

/-- The tensor category of a 1-morphism of `RigidBrTens` is cp-rigid. -/
theorem isCpRigid_of_one {X Y : S.Obj} (C : S.One X Y) : IsCpRigid k C.1.carrier :=
  (hS.2.1 C.1).1 C.2

/-- `RigidBrTens` contains the braiding reverse of each of its objects: cp-rigidity says nothing
of the braiding. -/
theorem obj_bop {A : BrTensCat k} (hA : S.obj A) : S.obj A.bop :=
  (hS.1 A.bop).2 ((hS.1 A).1 hA)

/-- A central algebra between objects of `RigidBrTens` on the tensor category of an object of it
is a 1-morphism of it. -/
theorem one_of_toTensCat_eq {A X Y : BrTensCat k} (hA : S.obj A) (hX : S.obj X) (hY : S.obj Y)
    {C : CentralAlg X Y} (h : C.toTensCat = A.toTensCat) : S.one C := by
  refine (hS.2.1 (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) C).2 ?_
  obtain ⟨T, F, _, _⟩ := C
  subst h
  exact (hS.1 A).1 hA

/-- The opposite of a 1-morphism of `RigidBrTens` is one. -/
theorem one_mopAlg {X Y : S.Obj} (C : S.One X Y) : S.one (mopAlg C.1) :=
  (hS.2.1 (X := Y) (Y := X) _).2 (isCpRigid_mop (alg C.1).toTensorCat (isCpRigid_of_one hS C))

/-- The other opposite of a 1-morphism of `RigidBrTens` is one. -/
theorem one_mopInvAlg {X Y : S.Obj} (C : S.One X Y) : S.one (mopInvAlg C.1) :=
  (hS.2.1 (X := Y) (Y := X) _).2 (isCpRigid_mop (alg C.1).toTensorCat (isCpRigid_of_one hS C))

/-- A centered bimodule category between 1-morphisms of `RigidBrTens` is a 2-morphism of it when
its category is the underlying presentable category of some cp-rigid central algebra. -/
theorem two_of_eq {C' D' : BrTensCat k} {X Y : S.Obj} {C D : S.One X Y}
    (E : CentralAlg C' D') (hE : IsCpRigid k E.carrier) (M : CenteredBimod C.1 D.1)
    (h : (bimod M.toBimodCatB).toPresentableLinearCategory =
      (tens E.toTensCat).toPresentableLinearCategory) : S.two M := by
  refine (hS.2.2.1 M).2 ?_
  have key : ∀ P Q : Canon.PresentableLinearCategory.{u, u, u + 1} k, P = Q →
      HasEnoughCompactProjectives k Q.carrier → HasEnoughCompactProjectives k P.carrier := by
    rintro P Q rfl hP
    exact hP
  exact key _ _ h hE.hasEnoughCompactProjectives

end BraidedDualizability.RigidCells
