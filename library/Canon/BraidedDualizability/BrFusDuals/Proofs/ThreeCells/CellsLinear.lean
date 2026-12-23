/-
The linear structure on transformations of centered bimodule functors.
-/
import Canon.PrTensor.Centered
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Linear structure on transformations of centered bimodule functors

The actions of a bimodule category in the presentable setting are linear in morphisms, so sums and
scalar multiples of bimodule transformations are bimodule transformations. This makes the
categories of centered bimodule functors linear, with additive whiskerings.

* `BraidedDualizability.ThreeCells.homPreadditive`, `homLinear`: the structures.
* `BraidedDualizability.ThreeCells.appHom`: a component, as a linear map.
-/

namespace BraidedDualizability.ThreeCells

open CategoryTheory MonoidalCategory TensorCat PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}
  {M N P : CenteredBimod C D}

section

variable (N : CenteredBimod C D)

/-- The left action by an object is additive. -/
theorem additive_left (c : C.toTensCat.carrier) :
    (MonoidalLeftAction.actionLeft N.toBimodCatB.carrier c).Additive :=
  (N.toBimodCatB.leftAction_bilinear.1 c).1

/-- The left action by an object is linear. -/
theorem linear_left (c : C.toTensCat.carrier) :
    (MonoidalLeftAction.actionLeft N.toBimodCatB.carrier c).Linear k :=
  (N.toBimodCatB.leftAction_bilinear.1 c).2.1

/-- The right action by an object is additive. -/
theorem additive_right (d : D.toTensCat.carrier) :
    (MonoidalRightAction.actionRight N.toBimodCatB.carrier d).Additive :=
  (N.toBimodCatB.rightAction_bilinear.1 d).1

/-- The right action by an object is linear. -/
theorem linear_right (d : D.toTensCat.carrier) :
    (MonoidalRightAction.actionRight N.toBimodCatB.carrier d).Linear k :=
  (N.toBimodCatB.rightAction_bilinear.1 d).2.1

end

/-- The zero transformation is a bimodule transformation. -/
theorem isBimoduleTransformation_zero (F G : M ⟶ N) :
    IsBimoduleTransformation C.toTensCat.carrier D.toTensCat.carrier
      (0 : F.toHom.toBimoduleFunctor.toFunctor ⟶ G.toHom.toBimoduleFunctor.toFunctor) :=
  ⟨fun c _ => have := additive_left N c
    ((congrArg _ ((MonoidalLeftAction.actionLeft N.toBimodCatB.carrier c).map_zero _ _)).trans
      Limits.comp_zero).trans Limits.zero_comp.symm,
    fun _ d => have := additive_right N d
    ((congrArg _ ((MonoidalRightAction.actionRight N.toBimodCatB.carrier d).map_zero _ _)).trans
      Limits.comp_zero).trans Limits.zero_comp.symm⟩

/-- A sum of bimodule transformations is a bimodule transformation. -/
theorem isBimoduleTransformation_add {F G : M ⟶ N} (η θ : F ⟶ G) :
    IsBimoduleTransformation C.toTensCat.carrier D.toTensCat.carrier (η.1 + θ.1) :=
  ⟨fun c m => have := additive_left N c
    (((congrArg _ (MonoidalLeftAction.actionLeft N.toBimodCatB.carrier c).map_add).trans
      (Preadditive.comp_add ..)).trans
      (congrArg₂ (· + ·) (η.2.1 c m) (θ.2.1 c m))).trans (Preadditive.add_comp ..).symm,
    fun m d => have := additive_right N d
    (((congrArg _ (MonoidalRightAction.actionRight N.toBimodCatB.carrier d).map_add).trans
      (Preadditive.comp_add ..)).trans
      (congrArg₂ (· + ·) (η.2.2 m d) (θ.2.2 m d))).trans (Preadditive.add_comp ..).symm⟩

/-- The negative of a bimodule transformation is a bimodule transformation. -/
theorem isBimoduleTransformation_neg {F G : M ⟶ N} (η : F ⟶ G) :
    IsBimoduleTransformation C.toTensCat.carrier D.toTensCat.carrier (-η.1) :=
  ⟨fun c m => have := additive_left N c
    (((congrArg _ (MonoidalLeftAction.actionLeft N.toBimodCatB.carrier c).map_neg).trans
      (Preadditive.comp_neg ..)).trans
      (congrArg Neg.neg (η.2.1 c m))).trans (Preadditive.neg_comp ..).symm,
    fun m d => have := additive_right N d
    (((congrArg _ (MonoidalRightAction.actionRight N.toBimodCatB.carrier d).map_neg).trans
      (Preadditive.comp_neg ..)).trans
      (congrArg Neg.neg (η.2.2 m d))).trans (Preadditive.neg_comp ..).symm⟩

/-- A scalar multiple of a bimodule transformation is a bimodule transformation. -/
theorem isBimoduleTransformation_smul {F G : M ⟶ N} (r : k) (η : F ⟶ G) :
    IsBimoduleTransformation C.toTensCat.carrier D.toTensCat.carrier (r • η.1) :=
  ⟨fun c m => have := additive_left N c
    have := linear_left N c
    (((congrArg _ ((MonoidalLeftAction.actionLeft N.toBimodCatB.carrier c).map_smul r _)).trans
      (Linear.comp_smul ..)).trans
      (congrArg (r • ·) (η.2.1 c m))).trans (Linear.smul_comp ..).symm,
    fun m d => have := additive_right N d
    have := linear_right N d
    (((congrArg _ ((MonoidalRightAction.actionRight N.toBimodCatB.carrier d).map_smul r _)).trans
      (Linear.comp_smul ..)).trans
      (congrArg (r • ·) (η.2.2 m d))).trans (Linear.smul_comp ..).symm⟩

/-- Transformations of centered bimodule functors are added componentwise. -/
instance homPreadditive (M N : CenteredBimod C D) : Preadditive (M ⟶ N) where
  homGroup F G :=
    letI : Zero (F ⟶ G) := ⟨⟨0, isBimoduleTransformation_zero F G⟩⟩
    letI : Add (F ⟶ G) := ⟨fun η θ => ⟨_, isBimoduleTransformation_add η θ⟩⟩
    letI : Neg (F ⟶ G) := ⟨fun η => ⟨_, isBimoduleTransformation_neg η⟩⟩
    { add_assoc := fun _ _ _ => Subtype.ext (add_assoc _ _ _)
      zero_add := fun _ => Subtype.ext (zero_add _)
      add_zero := fun _ => Subtype.ext (add_zero _)
      nsmul := nsmulRec
      zsmul := zsmulRec
      neg_add_cancel := fun _ => Subtype.ext (neg_add_cancel _)
      add_comm := fun _ _ => Subtype.ext (add_comm _ _) }
  add_comp _ _ _ _ _ _ := Subtype.ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add ..)

/-- Transformations of centered bimodule functors are multiplied by scalars componentwise. -/
instance homLinear (M N : CenteredBimod C D) : Linear k (M ⟶ N) where
  homModule F G :=
    letI : SMul k (F ⟶ G) := ⟨fun r η => ⟨_, isBimoduleTransformation_smul r η⟩⟩
    { one_smul := fun _ => Subtype.ext (one_smul _ _)
      mul_smul := fun _ _ _ => Subtype.ext (mul_smul _ _ _)
      smul_zero := fun _ => Subtype.ext (smul_zero _)
      smul_add := fun _ _ _ => Subtype.ext (smul_add _ _ _)
      add_smul := fun _ _ _ => Subtype.ext (add_smul _ _ _)
      zero_smul := fun _ => Subtype.ext (zero_smul _ _) }
  smul_comp _ _ _ _ _ _ := Subtype.ext (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := Subtype.ext (Linear.comp_smul ..)

/-- The component of a transformation at an object, as a linear map. -/
def appHom (F G : M ⟶ N) (m : M.carrier) :
    (F ⟶ G) →ₗ[k] (F.toHom.toBimoduleFunctor.toFunctor.obj m ⟶
      G.toHom.toBimoduleFunctor.toFunctor.obj m) where
  toFun η := η.1.app m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Bicategory in
/-- Whiskering on the left by a centered bimodule functor is additive. -/
theorem whiskerLeft_add (F : M ⟶ N) {G H : N ⟶ P} (η θ : G ⟶ H) :
    F ◁ (η + θ) = F ◁ η + F ◁ θ :=
  Subtype.ext (NatTrans.ext rfl)

open Bicategory in
/-- Whiskering on the right by a centered bimodule functor is additive. -/
theorem add_whiskerRight {F G : M ⟶ N} (η θ : F ⟶ G) (H : N ⟶ P) :
    (η + θ) ▷ H = η ▷ H + θ ▷ H := by
  have := H.toHom.toBimoduleFunctor.isRightExactLinear.1
  refine Subtype.ext (NatTrans.ext (funext fun m => ?_))
  exact H.toHom.toBimoduleFunctor.toFunctor.map_add

end BraidedDualizability.ThreeCells
