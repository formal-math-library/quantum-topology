/-
Finite tensor categories and finite bimodule categories as cells of a model of the Morita
3-category.
-/
import Canon.Bridge.Proofs.HigherCat.Cells.Strict
import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.Bridge.Proofs.TensorCat.TC.Cells
import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Bridge.Proofs.TensorCat.TC.Universe.HigherCategory.TensorMorita.Model
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalGamma.Level
import Canon.TensorCat.TC.Presentation

/-!
# Objects and 1-morphisms of a model

In a model `T` of the Morita 3-category in the library `Canon`, a finite tensor category `C` of
`TensorCat` labels the object of `C.toOther` and a finite bimodule category `M` the arrow of
`M.toOther`. Equivalence of the labelled cells is equality of their path components in the model,
so the labels exhaust objects and arrows and reflect equivalences.

* `HigherCat.Bridge.isEquivalentObj_objMap_iff`: equivalence of images along a map that is a
  weak homotopy equivalence on objects;
* `Canon.TensorMoritaModel.mk_obj_ofOther`: the choice of duals does not move an object up to
  a path;
* `Canon.TensorMoritaModel.exists_isEquivalentObj_obj`, `isEquivalentObj_obj_iff`: objects;
* `Canon.TensorMoritaModel.exists_isEquivalentObj_bimodule`, `isEquivalentObj_bimodule_iff`:
  arrows;
* `Canon.TensorMoritaModel.isEquivalentObj_regular`, `isUnitObj_vect`: identities and the unit.
-/

universe w

noncomputable section

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open NUpleSimplicialSpace

variable {n : ℕ} {A B : NUpleSimplicialSpace.{u} n}

/-- Along a weak homotopy equivalence of spaces of objects into a complete space, objects have
equivalent images exactly when they lie in one path component. -/
theorem isEquivalentObj_objMap_iff (hB : IsCompleteNFoldSegal B) (φ : A ⟶ B)
    (hφ : IsWeakEquivalence (φ.app (op (zeroIndex n)))) (a b : A.Obj) :
    IsEquivalentObj B (objMap φ a) (objMap φ b) ↔ SSet.π₀.mk a = SSet.π₀.mk b :=
  (isEquivalentObj_iff_of_isCompleteNFoldSegal hB _ _).trans
    ⟨fun h => (HigherCat.IsWeakEquivalence.bijective_mapπ₀ hφ).1 h,
      fun h => congrArg (SSet.mapπ₀ (φ.app (op (zeroIndex n)))) h⟩

/-- Along a weak homotopy equivalence of spaces of objects into a complete space, a family that
meets every path component gives every object up to equivalence. -/
theorem exists_isEquivalentObj_objMap (hB : IsCompleteNFoldSegal B) (φ : A ⟶ B)
    (hφ : IsWeakEquivalence (φ.app (op (zeroIndex n)))) {ι : Sort*} {v : ι → A.Obj}
    (hv : Function.Surjective fun i => SSet.π₀.mk (v i)) (b : B.Obj) :
    ∃ i, IsEquivalentObj B (objMap φ (v i)) b := by
  obtain ⟨c, hc⟩ := (HigherCat.IsWeakEquivalence.bijective_mapπ₀ hφ).2 (SSet.π₀.mk b)
  obtain ⟨i, rfl⟩ := hv c
  exact ⟨i, (isEquivalentObj_iff_of_isCompleteNFoldSegal hB _ _).2 hc⟩

end HigherCat.Bridge

namespace Canon.TensorMoritaModel

open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open MultiSimplicialSpace (Hom identity)

variable {k : Type w} [Field k] (T : TensorMoritaModel k)

/-- The value at `⟨1⟩` of the functor from Segal's category is a complete 3-fold Segal space. -/
theorem isCompleteNFoldSegal_one :
    IsCompleteNFoldSegal ((ofGammaSpace T.category.space).obj (1 : ℕ)) :=
  (isSymmetricMonoidalComplete_ofGammaSpace T.category.symmetricMonoidal).2 _

/-- The value at `⟨1⟩` is injectively fibrant when the diagram is. -/
theorem isInjectivelyFibrant_one :
    IsInjectivelyFibrant ((ofGammaSpace T.category.space).obj (1 : ℕ)) :=
  T.exhaustive.1.gammaLevel (Canon.SegalGamma.mk 1)

/-- A finite tensor category and the same category with a chosen system of duals have objects in
one path component. -/
theorem mk_obj_ofOther (S : FiniteTensorCat.{w, w, w + 1} k) :
    SSet.π₀.mk (T.cells.obj (TensorCat.FinTensorCat.ofOther S).toOther) =
      SSet.π₀.mk (T.cells.obj S) := by
  obtain ⟨M, N, hMN, hNM⟩ := (T.exhaustive.2.2.1 S S).1 rfl
  exact (T.exhaustive.2.2.1 _ _).2 ⟨M, N, hMN, hNM⟩

/-- Every object is equivalent to that of a finite tensor category. -/
theorem exists_isEquivalentObj_obj (x : ((ofGammaSpace T.category.space).obj (1 : ℕ)).Obj) :
    ∃ C : TensorCat.FinTensorCat.{w, w, w + 1} k,
      IsEquivalentObj ((ofGammaSpace T.category.space).obj (1 : ℕ)) (T.cells.obj C.toOther) x := by
  obtain ⟨S, hS⟩ := T.exhaustive.2.1.1 (SSet.π₀.mk x)
  exact ⟨TensorCat.FinTensorCat.ofOther S,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal T.isCompleteNFoldSegal_one _ _).2
      ((T.mk_obj_ofOther S).trans hS)⟩

/-- Finite tensor categories have equivalent objects exactly when bimodule categories between
them compose both ways to the regular ones. -/
theorem isEquivalentObj_obj_iff (C D : TensorCat.FinTensorCat.{w, w, w + 1} k) :
    IsEquivalentObj ((ofGammaSpace T.category.space).obj (1 : ℕ)) (T.cells.obj C.toOther)
        (T.cells.obj D.toOther) ↔
      ∃ (M : TensorCat.FinBimodCat k C D) (N : TensorCat.FinBimodCat k D C),
        Nonempty (TensorCat.FinBimodCat.Composite M N (.regular C)) ∧
          Nonempty (TensorCat.FinBimodCat.Composite N M (.regular D)) := by
  refine (isEquivalentObj_iff_of_isCompleteNFoldSegal T.isCompleteNFoldSegal_one _ _).trans
    ((T.exhaustive.2.2.1 _ _).trans ⟨fun ⟨M, N, h, h'⟩ => ?_, fun ⟨M, N, h, h'⟩ => ?_⟩)
  · exact ⟨.ofOther M, .ofOther N, TensorCat.FinBimodCat.nonempty_composite_iff.1 h,
      TensorCat.FinBimodCat.nonempty_composite_iff.1 h'⟩
  · exact ⟨M.toOther, N.toOther, TensorCat.FinBimodCat.nonempty_composite_iff.2 h,
      TensorCat.FinBimodCat.nonempty_composite_iff.2 h'⟩

/-- Every arrow between labelled objects is equivalent to that of a finite bimodule category. -/
theorem exists_isEquivalentObj_bimodule {C D : TensorCat.FinTensorCat.{w, w, w + 1} k}
    (x : (TensorCat.oneHom ((ofGammaSpace T.category.space).obj (1 : ℕ)) (T.cells.obj C.toOther)
      (T.cells.obj D.toOther)).Obj) :
    ∃ M : TensorCat.FinBimodCat k C D,
      IsEquivalentObj (TensorCat.oneHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
          (T.cells.obj C.toOther) (T.cells.obj D.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther)) x := by
  obtain ⟨M, hM⟩ := exists_isEquivalentObj_objMap
    (isCompleteNFoldSegal_homSpace T.isCompleteNFoldSegal_one _ _) _
    (isWeakEquivalence_homTo T.isInjectivelyFibrant_one _ _ _)
    (T.exhaustive.2.1.2.1 C.toOther D.toOther) x
  exact ⟨TensorCat.FinBimodCat.ofOther M, hM⟩

/-- Finite bimodule categories have equivalent arrows exactly when they are equivalent. -/
theorem isEquivalentObj_bimodule_iff {C D : TensorCat.FinTensorCat.{w, w, w + 1} k}
    (M N : TensorCat.FinBimodCat k C D) :
    IsEquivalentObj (TensorCat.oneHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
          (T.cells.obj C.toOther) (T.cells.obj D.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule N.toOther)) ↔
      Nonempty (Bicategory.Equivalence M N) :=
  (isEquivalentObj_objMap_iff (isCompleteNFoldSegal_homSpace T.isCompleteNFoldSegal_one _ _) _
      (isWeakEquivalence_homTo T.isInjectivelyFibrant_one _ _ _) _ _).trans
    ((T.exhaustive.2.2.2.1 M.toOther N.toOther).trans
      TensorCat.FinBimodCat.areBimoduleEquivalent_toOther_iff)

/-- The regular bimodule category labels an arrow equivalent to the identity arrow. -/
theorem isEquivalentObj_regular (C : TensorCat.FinTensorCat.{w, w, w + 1} k) :
    IsEquivalentObj (TensorCat.oneHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
          (T.cells.obj C.toOther) (T.cells.obj C.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule (TensorCat.FinBimodCat.regular C).toOther))
        (((ofGammaSpace T.category.space).obj (1 : ℕ)).idHom (T.cells.obj C.toOther)) := by
  have e := objMap_homTo_identity (X := (ofGammaSpace T.category.space).obj (1 : ℕ))
    (T.cells.obj C.toOther)
  exact (congrArg (IsEquivalentObj _ _) e).mp
    ((isEquivalentObj_objMap_iff (isCompleteNFoldSegal_homSpace T.isCompleteNFoldSegal_one _ _) _
      (isWeakEquivalence_homTo T.isInjectivelyFibrant_one _ _ _) _ _).2
      (T.bimoduleComposition.1 C.toOther).symm)

/-- The value at `⟨0⟩` has an object: it is equivalent to a point. -/
theorem nonempty_object_zero : Nonempty (T.category.space.level 0).Object := by
  have h := HigherCat.IsWeakEquivalence.bijective_mapπ₀ ((isWeakEquivalence_iff _).1
    (T.category.symmetricMonoidal.segal 0 (op (zeroIndex 3))))
  obtain ⟨c, -⟩ := h.2 (SSet.π₀.mk ((Limits.Pi.lift fun b : Fin 0 => b.elim0 :
    (Δ[0] : SSet.{w}) ⟶ _).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)))
  obtain ⟨u, -⟩ := SSet.π₀.mk_surjective c
  exact ⟨u⟩

/-- The category of finite-dimensional vector spaces labels a unit object. -/
theorem isUnitObj_vect :
    TensorCat.IsUnitObj (ofGammaSpace T.category.space)
      (T.cells.obj (TensorCat.FinTensorCat.vect k).toOther) := by
  obtain ⟨u⟩ := T.nonempty_object_zero
  refine ⟨(isSymmetricMonoidalComplete_ofGammaSpace T.category.symmetricMonoidal).1, u,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal T.isCompleteNFoldSegal_one _ _).2 ?_⟩
  refine Eq.trans ?_ ((T.monoidalProduct.1 u).trans (T.mk_obj_ofOther
      (FiniteTensorCat.vect k)).symm)
  refine congrArg (fun g => SSet.π₀.mk (objMap (T.category.space.levels.map g) u)) ?_
  exact SegalGamma.Hom.ext (funext fun i => i.elim0)

end Canon.TensorMoritaModel

end
