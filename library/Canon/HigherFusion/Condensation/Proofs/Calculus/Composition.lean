import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.HomSpaceProduct

/-!
# Composition of arrows in n-fold Segal spaces on path components

In an (n+1)-fold Segal space the space of composition witnesses is weakly equivalent, level by
level, to the product of the two spaces of arrows that it composes. Hence a witness is determined
up to a path by its two short edges, and so is its composite.

## Main results

* `HigherFusion.Condensation.isWeakEquivalence_compEdges_app`
* `HigherFusion.Condensation.π₀_mk_compComposite_congr`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- In an (n+1)-fold Segal space the map from composition witnesses to composable pairs of arrows
is a levelwise weak homotopy equivalence. -/
theorem isWeakEquivalence_compEdges_app (hX : IsNFoldSegal X) (x y z : X.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((X.compEdges x y z).app K) := by
  let S := X.curry ⋙ (evaluation _ _).obj K
  have h : IsSegalSpace S := hX.1.isSegalSpace_curry_comp_evaluation K.unop
  let p : X.Obj → (S _⦋0⦌) _⦋0⦌ := fun o =>
    (X.map (toZero ((consFunctor n).obj (⦋0⦌, K.unop))).op).app (op ⦋0⦌) o
  have := h.1 0
  have := h.1 1
  have := h.1 2
  have key : IsWeakEquivalence (lift (compSpace.first S (p x) (p y) (p z))
      (compSpace.second S (p x) (p y) (p z))) :=
    isWeakEquivalence_lift_hoPullback_map_δ S h.isHomotopyPullback_δ.isWeakEquivalence_lift _ _ _ _
  exact key

/-- The levels of a product of two spaces of arrows are Kan complexes when those of the space
are. -/
theorem kanComplex_homSpace_tensor (hX : IsNFoldSegal X) (x y z : X.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((X.homSpace x y ⊗ X.homSpace y z).obj K) :=
  have := kanComplex_homSpace_obj hX.kanComplex_level x y K
  have := kanComplex_homSpace_obj hX.kanComplex_level y z K
  kanComplex_tensor _ _

/-- Two composition witnesses whose short edges lie in the same path components lie in one path
component. -/
theorem π₀_mk_compSpace_congr (hX : IsNFoldSegal X) {x y z : X.Obj}
    {t t' : (X.compSpace x y z).Obj}
    (h₁ : SSet.π₀.mk (objMap (X.compFirst x y z) t) =
      SSet.π₀.mk (objMap (X.compFirst x y z) t'))
    (h₂ : SSet.π₀.mk (objMap (X.compSecond x y z) t) =
      SSet.π₀.mk (objMap (X.compSecond x y z) t')) :
    SSet.π₀.mk t = SSet.π₀.mk t' := by
  refine (isWeakEquivalence_compEdges_app hX x y z (op (zeroIndex n))).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact π₀_mk_prod_eq h₁ h₂

/-- The composite of a composition witness depends, up to a path, only on the path components of
its two short edges. -/
theorem π₀_mk_compComposite_congr (hX : IsNFoldSegal X) {x y z : X.Obj}
    (t t' : (X.compSpace x y z).Obj)
    (h₁ : SSet.π₀.mk (objMap (X.compFirst x y z) t) =
      SSet.π₀.mk (objMap (X.compFirst x y z) t'))
    (h₂ : SSet.π₀.mk (objMap (X.compSecond x y z) t) =
      SSet.π₀.mk (objMap (X.compSecond x y z) t')) :
    SSet.π₀.mk (objMap (X.compComposite x y z) t) =
      SSet.π₀.mk (objMap (X.compComposite x y z) t') := by
  have h := congrArg (SSet.mapπ₀ ((X.compComposite x y z).app (op (zeroIndex n))))
    (π₀_mk_compSpace_congr hX h₁ h₂)
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h

/-- A levelwise weak homotopy equivalence meets every path component of the space of objects. -/
theorem exists_π₀_mk_objMap_eq {m : ℕ} {A B : NUpleSimplicialSpace.{u} m} (w : A ⟶ B)
    (hw : ∀ K, IsWeakEquivalence (w.app K)) (b : B.Obj) :
    ∃ a : A.Obj, SSet.π₀.mk (objMap w a) = SSet.π₀.mk b := by
  obtain ⟨q, hq⟩ := (hw (op (zeroIndex m))).bijective_mapπ₀.2 (SSet.π₀.mk b)
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective q
  exact ⟨a, (SSet.mapπ₀_mk _ a).symm.trans hq⟩

/-- A map carries objects in one path component to objects in one path component. -/
theorem π₀_mk_objMap_congr {m : ℕ} {A B : NUpleSimplicialSpace.{u} m} (w : A ⟶ B) {a a' : A.Obj}
    (h : SSet.π₀.mk a = SSet.π₀.mk a') : SSet.π₀.mk (objMap w a) = SSet.π₀.mk (objMap w a') := by
  have := congrArg (SSet.mapπ₀ (w.app (op (zeroIndex m)))) h
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this

end HigherFusion.Condensation
