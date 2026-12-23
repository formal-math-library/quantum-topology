/-
2-categories whose objects are semisimple linear categories.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.UnitTransfer

/-!
# 2-categories of semisimple linear categories

* `FurtherNotions.HasVectorObjects`: the objects of a 2-category are semisimple bimodule categories over
  vector spaces, with bimodule functors among them.
* `FurtherNotions.hasVectorObjects_iff`: the property passes along equivalences.
* `FurtherNotions.HasVectorLoops`: in a symmetric monoidal 3-category the endomorphisms of each unit
  have this property.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace TensorCat HigherFusion
open FusionFieldTheory FusionFieldTheory.Dualizable

noncomputable section

namespace FurtherNotions

/-- The objects of the 2-category `Y` are semisimple linear categories, the object `y` being the
vector spaces: the arrows among any objects are, with their composites, bimodule functors among
semisimple bimodule categories over vector spaces. -/
def HasVectorObjects {Y : NUpleSimplicialSpace.{0} 2} (hY : IsCompleteNFoldSegal Y) (y : Y.Obj) :
    Prop :=
  ∀ ⦃κ : Type⦄ (w : κ → Y.Obj),
    ∃ M : κ → FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ),
      (∀ i, TensorCat.IsSemisimple (M i).carrier) ∧
      (∀ i, w i = y → M i = FinBimodCat.regular (FinTensorCat.vect ℂ)) ∧
      Nonempty (HomTransfer M fun i => pt hY (w i))

/-- The 1-morphisms from each unit of `A` to itself are semisimple linear categories, the identity
being the vector spaces. -/
def HasVectorLoops {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidalComplete A) : Prop :=
  ∀ ⦃u : (A.obj (1 : ℕ)).Obj⦄, IsUnitObj A u →
    HasVectorObjects (isCompleteNFoldSegal_homSpace (hA.2 (1 : ℕ)) u u) ((A.obj (1 : ℕ)).idHom u)

/-- Semisimple linear categories as objects pass along an equivalence. -/
theorem hasVectorObjects_iff {Y Z : NUpleSimplicialSpace.{0} 2} (hY : IsCompleteNFoldSegal Y)
    (hZ : IsCompleteNFoldSegal Z) (f : Y ⟶ Z) (hf : ∀ K, IsWeakEquivalence (f.app K)) {y : Y.Obj}
    {z : Z.Obj} (e : IsEquivalentObj Z (objMap f y) z) :
    HasVectorObjects hY y ↔ HasVectorObjects hZ z := by
  have hi : ∀ a a', (hoCat.map (homSpaceMapOfEq (𝟙 Y) (x := a) (y := a') rfl rfl)).IsEquivalence :=
    fun a a' => Core.isEquivalence_map_homSpaceMapOfEq hY hY (fun M => isWeakEquivalence_id _) rfl
      rfl
  have hf' : ∀ a a', (hoCat.map (homSpaceMapOfEq f (x := a) (y := a') rfl rfl)).IsEquivalence :=
    fun a a' => Core.isEquivalence_map_homSpaceMapOfEq hY hZ hf rfl rfl
  refine ⟨fun h κ w => ?_, fun h κ w => ?_⟩
  · have key : ∀ c, ∃ v, IsEquivalentObj Z (objMap f v) c ∧ (c = z → v = y) := fun c => by
      by_cases hc : c = z
      · exact ⟨y, hc ▸ e, fun _ => rfl⟩
      · obtain ⟨v, hv⟩ := (Core.objMap_bijective_of_isWeakEquivalence hY hZ f (hf _)).2 c
        exact ⟨v, hv, fun h => absurd h hc⟩
    choose v hv hv' using key
    obtain ⟨M, hM, hM', t⟩ := h fun i => v (w i)
    exact ⟨M, hM, fun i hi => hM' i (hv' _ hi), nonempty_transfer_along hY hY hZ (𝟙 Y) f
      (fun i => v (w i)) (fun i => IsEquivalentObj.refl _ _) (fun i => hv _) t⟩
  · have key : ∀ c, ∃ v, IsEquivalentObj Z (objMap f c) v ∧ (c = y → v = z) := fun c => by
      by_cases hc : c = y
      · exact ⟨z, hc ▸ e, fun _ => rfl⟩
      · exact ⟨_, IsEquivalentObj.refl _ _, fun h => absurd h hc⟩
    choose v hv hv' using key
    obtain ⟨M, hM, hM', t⟩ := h fun i => v (w i)
    exact ⟨M, hM, fun i hi => hM' i (hv' _ hi), nonempty_transfer_along hY hZ hY f (𝟙 Y) w
      (fun i => hv _) (fun i => IsEquivalentObj.refl _ _) t⟩

/-- Semisimple linear categories as endomorphisms pass along a map that is an equivalence on the
endomorphisms. -/
theorem hasVectorObjects_homSpace_iff {X X' : NUpleSimplicialSpace.{0} 3}
    (hX : IsCompleteNFoldSegal X) (hX' : IsCompleteNFoldSegal X') (f : X ⟶ X') {x : X.Obj}
    {x' : X'.Obj} (h : objMap f x = x')
    (hf : ∀ K, IsWeakEquivalence ((homSpaceMapOfEq f h h).app K)) :
    HasVectorObjects (isCompleteNFoldSegal_homSpace hX x x) (X.idHom x) ↔
      HasVectorObjects (isCompleteNFoldSegal_homSpace hX' x' x') (X'.idHom x') :=
  hasVectorObjects_iff _ _ (homSpaceMapOfEq f h h) hf
    (objMap_homSpaceMapOfEq_idHom f h ▸ IsEquivalentObj.refl _ _)

/-- Equivalent objects have the same endomorphisms. -/
theorem HasVectorObjects.of_isEquivalentObj {X : NUpleSimplicialSpace.{0} 3}
    (hX : IsCompleteNFoldSegal X) {x x' : X.Obj}
    (h : HasVectorObjects (isCompleteNFoldSegal_homSpace hX x x) (X.idHom x))
    (e : IsEquivalentObj X x x') :
    HasVectorObjects (isCompleteNFoldSegal_homSpace hX x' x') (X.idHom x') := by
  obtain ⟨γ, γ₀, γ₁⟩ := Core.exists_pathUple_obj hX e
  have key (i) {x : X.Obj} (hi : objMap (pathUple.ev X i) γ = x) :=
    hasVectorObjects_homSpace_iff (Core.isCompleteNFoldSegal_pathUple hX) hX (pathUple.ev X i) hi
      (Core.isWeakEquivalence_homSpaceMapOfEq_ev hX i hi hi)
  exact (key 1 γ₁).1 ((key 0 γ₀).2 h)

end FurtherNotions
