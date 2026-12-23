/-
Categories of 2-morphisms out of an identity, along equivalences and lifts.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Lifted
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.LiftedTarget

/-!
# The 2-morphisms out of the identity of a unit

The endomorphisms of the unit in which truncations take values form the loops of a strict model, one
universe up. The categories of 1-morphisms out of their unit are still, up to equivalence, the
categories of 2-morphisms out of the identity of a unit of the small 3-category.

* `Supplements.SameArrows x y`: the categories of arrows out of `x` are those out of `y`.
* `Supplements.sameArrows_truncationTarget`: the case of a truncation.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open FusionFieldTheory HigherBord HigherFusion FurtherProofs.TVRT
open CobordismLurie (liftGamma)

noncomputable section

namespace Supplements

universe u v w

/-- The categories of arrows out of `x` are, up to equivalence, those of arrows out of `y`. -/
def SameArrows {X : NUpleSimplicialSpace.{u} 2} {Y : NUpleSimplicialSpace.{v} 2} (x : X.Obj)
    (y : Y.Obj) : Prop :=
  (∀ a, ∃ b, Nonempty (hoCat (X.homSpace x a) ≌ hoCat (Y.homSpace y b))) ∧
    ∀ b, ∃ a, Nonempty (hoCat (X.homSpace x a) ≌ hoCat (Y.homSpace y b))

namespace SameArrows

variable {X : NUpleSimplicialSpace.{u} 2} {Y : NUpleSimplicialSpace.{v} 2}
  {Z : NUpleSimplicialSpace.{w} 2} {x : X.Obj} {y : Y.Obj} {z : Z.Obj}

theorem symm (h : SameArrows x y) : SameArrows y x :=
  ⟨fun b => (h.2 b).imp fun _ ⟨e⟩ => ⟨e.symm⟩, fun a => (h.1 a).imp fun _ ⟨e⟩ => ⟨e.symm⟩⟩

theorem trans (h : SameArrows x y) (h' : SameArrows y z) : SameArrows x z := by
  refine ⟨fun a => ?_, fun c => ?_⟩
  · obtain ⟨b, ⟨e⟩⟩ := h.1 a
    obtain ⟨c, ⟨e'⟩⟩ := h'.1 b
    exact ⟨c, ⟨e.trans e'⟩⟩
  · obtain ⟨b, ⟨e'⟩⟩ := h'.2 c
    obtain ⟨a, ⟨e⟩⟩ := h.2 b
    exact ⟨a, ⟨e.trans e'⟩⟩

/-- A levelwise equivalence keeps the categories of arrows. -/
theorem of_levelwise {X Y : NUpleSimplicialSpace.{u} 2} (hX : IsCompleteNFoldSegal X)
    (hY : IsCompleteNFoldSegal Y) (f : X ⟶ Y) (hf : ∀ M, IsWeakEquivalence (f.app M)) {x : X.Obj}
    {y : Y.Obj} (h : objMap f x = y) : SameArrows x y := by
  have key : ∀ a, Nonempty (hoCat (X.homSpace x a) ≌ hoCat (Y.homSpace y (objMap f a))) :=
    fun a => have := Core.isEquivalence_map_homSpaceMapOfEq hX hY hf h (rfl : objMap f a = _)
      ⟨(hoCat.map (homSpaceMapOfEq f h (rfl : objMap f a = _))).asEquivalence⟩
  refine ⟨fun a => ⟨_, key a⟩, fun b => ?_⟩
  obtain ⟨a, ha⟩ := (Core.objMap_bijective_of_isWeakEquivalence hX hY f (hf _)).2 b
  obtain ⟨T, hT, -⟩ := exists_endsTransfer hY (IsEquivalentObj.refl _ y) ha
  exact ⟨a, (key a).map fun e => e.trans T.asEquivalence⟩

/-- Equivalent objects have the same categories of arrows. -/
theorem of_isEquivalentObj (hX : IsCompleteNFoldSegal X) {x' : X.Obj}
    (h : IsEquivalentObj X x x') : SameArrows x x' := by
  have key : ∀ a, Nonempty (hoCat (X.homSpace x a) ≌ hoCat (X.homSpace x' a)) := fun a => by
    obtain ⟨T, hT, -⟩ := exists_endsTransfer hX h (IsEquivalentObj.refl _ a)
    exact ⟨T.asEquivalence⟩
  exact ⟨fun a => ⟨a, key a⟩, fun a => ⟨a, key a⟩⟩

/-- The lift of a small fold Segal space has the same categories of arrows. -/
theorem of_lift {X : NUpleSimplicialSpace.{0} 2} (hX : IsCompleteNFoldSegal X)
    (hY : IsCompleteNFoldSegal Y) (φ : X ⋙ SSet.uliftFunctor.{v} ⟶ Y) [IsIso φ] (x : X.Obj) :
    SameArrows x (objMap φ (ULift.up x)) := by
  have key : ∀ a, Nonempty (hoCat (X.homSpace x a) ≌
      hoCat (Y.homSpace (objMap φ (ULift.up x)) (objMap φ (ULift.up a)))) := fun a =>
    have := isIso_homSpaceTo φ x a
    nonempty_hoCat_equivalence (homSpaceTo φ x a) (isCompleteNFoldSegal_homSpace hX x a)
      (isCompleteNFoldSegal_homSpace hY _ _)
  refine ⟨fun a => ⟨_, key a⟩, fun b => ?_⟩
  obtain ⟨⟨a⟩, rfl⟩ := ((isIso_iff_bijective ((φ.app (op (zeroIndex 2))).app (op ⦋0⦌))).1
    inferInstance).2 b
  exact ⟨a, key a⟩

/-- A levelwise equivalence of 3-categories keeps the categories of 2-morphisms out of
identities. -/
theorem idHom_of_levelwise {X Y : NUpleSimplicialSpace.{u} 3} (hX : IsCompleteNFoldSegal X)
    (hY : IsCompleteNFoldSegal Y) (f : X ⟶ Y) (hf : ∀ M, IsWeakEquivalence (f.app M)) {x : X.Obj}
    {y : Y.Obj} (h : objMap f x = y) : SameArrows (X.idHom x) (Y.idHom y) :=
  of_levelwise (isCompleteNFoldSegal_homSpace hX x x) (isCompleteNFoldSegal_homSpace hY y y)
    (homSpaceMapOfEq f h h) (isWeakEquivalence_homSpaceMapOfEq_app f h h (fun M => hX.2.1 M.unop)
      (fun M => hY.2.1 M.unop) hf) (objMap_homSpaceMapOfEq_idHom f h)

/-- The categories of 2-morphisms out of the identities of equivalent objects are the same. -/
theorem idHom_of_isEquivalentObj {X : NUpleSimplicialSpace.{u} 3} (hX : IsCompleteNFoldSegal X)
    {x x' : X.Obj} (h : IsEquivalentObj X x x') : SameArrows (X.idHom x) (X.idHom x') := by
  obtain ⟨γ, h₀, h₁⟩ := Core.exists_pathUple_obj hX h
  have key := fun (i : Fin 2) {x : X.Obj} (hi : objMap (pathUple.ev X i) γ = x) =>
    idHom_of_levelwise (Core.isCompleteNFoldSegal_pathUple hX) hX (pathUple.ev X i)
      (fun M => isWeakEquivalence_pathSpace_ev (X.obj M) i) hi
  exact (key 0 h₀).symm.trans (key 1 h₁)

/-- The 2-morphisms out of an identity in a small 3-category are those in its lift. -/
theorem idHom_of_lift {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X) (x : X.Obj) :
    SameArrows (X.idHom x) ((liftedUple X).idHom (ULift.up x)) := by
  have := isIso_homSpaceTo (𝟙 (liftedUple X)) x x
  have h := of_lift (isCompleteNFoldSegal_homSpace hX x x) (isCompleteNFoldSegal_homSpace
    (CobordismLurie.AnyUniverse.isCompleteNFoldSegal_uliftFunctor.{1} hX) _ _)
    (homSpaceTo (𝟙 (liftedUple X)) x x) (X.idHom x)
  exact (objMap_homSpaceTo_idHom (𝟙 (liftedUple X)) x) ▸ h

end SameArrows

/-- The unit of the loops at a base point of a symmetric monoidal functor from `Γ`. -/
def loopUnit (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} (2 + 1)) (e : (D.obj (0 : ℕ)).Obj) :
    ((loopGamma 1 D e).obj (1 : ℕ)).Obj :=
  (D.obj (1 : ℕ)).idHom (gammaBase D e (1 : ℕ))

theorem isUnitObj_loopUnit {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} (2 + 1)}
    (hD : IsSymmetricMonoidal D) (e : (D.obj (0 : ℕ)).Obj) :
    TensorCat.IsUnitObj (loopGamma 1 D e) (loopUnit D e) := by
  refine ⟨hD.loopGamma (k := 1) e, (D.obj (0 : ℕ)).idHom (gammaBase D e (0 : ℕ)), ?_⟩
  have h := objMap_homSpaceMapOfEq_idHom (D.map (SegalGamma.unitHom (1 : ℕ)))
    (objMap_map_gammaBase D e (SegalGamma.unitHom (1 : ℕ)))
  exact h ▸ IsEquivalentObj.refl _ _

/-- The 1-morphisms out of the unit of loops are the 2-morphisms out of the identity of a unit of
a small 3-category with an equivalent lift. -/
theorem sameArrows_loopUnit {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{1} (2 + 1)} (hD : IsSymmetricMonoidal D)
    (hD' : IsCompleteNFoldSegal (D.obj (1 : ℕ))) (e : (D.obj (0 : ℕ)).Obj)
    (φ : liftedUple X ⟶ D.obj (1 : ℕ)) (hφ : ∀ k, IsWeakEquivalence (φ.app k)) {v : X.Obj}
    (hv : TensorCat.IsUnitObj D (objMap φ (ULift.up v))) :
    SameArrows (X.idHom v) (loopUnit D e) := by
  have hL := CobordismLurie.AnyUniverse.isCompleteNFoldSegal_uliftFunctor.{1} hX
  refine (SameArrows.idHom_of_lift hX v).trans
    ((SameArrows.idHom_of_levelwise hL hD' φ hφ rfl).trans
      (SameArrows.idHom_of_isEquivalentObj hD' ?_))
  exact ((BraidedDualizability.Invertible.isEquivalentObj_unit_iff hD hD' hv e _).2
    (IsEquivalentObj.refl _ _))

/-- The 1-morphisms out of the unit of the target of a truncation are the 2-morphisms out of the
identity of a unit of the target of the theory. -/
theorem sameArrows_truncationTarget {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidalComplete A) (Z : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj)
    (a : (A.obj (0 : ℕ)).Obj) :
    SameArrows ((A.obj (1 : ℕ)).idHom (gammaBase A a (1 : ℕ)))
      (loopUnit (symmMonoidalFun.resolution (liftGamma.{1} A))
        (objMap ((symmMonoidalFun.strictify (liftedTheory Z)).app (0 : ℕ)) emptyBordBase)) := by
  have hD : IsSymmetricMonoidal (symmMonoidalFun.resolution (liftGamma.{1} A)) :=
    isSymmetricMonoidal_resolution
      (CobordismLurie.AnyUniverse.isSymmetricMonoidal_liftGamma.{1} hA.1)
  refine sameArrows_loopUnit (hA.2 (1 : ℕ)) hD (isCompleteNFoldSegal_liftedTarget (hA.2 (1 : ℕ))) _
    ((symmMonoidalFun.resolutionUnit (liftGamma.{1} A)).app (1 : ℕ))
    (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app _ (1 : ℕ))
    ⟨hD, objMap ((symmMonoidalFun.resolutionUnit (liftGamma.{1} A)).app (0 : ℕ)) (ULift.up a), ?_⟩
  have h := congrArg (fun t => objMap t (ULift.up a))
    ((symmMonoidalFun.resolutionUnit (liftGamma.{1} A)).naturality (SegalGamma.unitHom (1 : ℕ)))
  exact h ▸ IsEquivalentObj.refl _ _

end Supplements

end
