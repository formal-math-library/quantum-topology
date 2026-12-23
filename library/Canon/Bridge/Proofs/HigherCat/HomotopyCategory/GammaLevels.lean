import Canon.Bridge.Proofs.HigherCat.Completion.Comparison
import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.Comparison
import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidalHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomotopyInvariance

/-!
# The two homotopy categories of the levels of a Γ-space

For a symmetric monoidal Segal space of the library `Canon.GammaSpace`, the homotopy categories
of the values of the functor it gives on `Γ` are those of its levels.

## Main definitions and results

* `HigherCat.Bridge.toOtherSlice`: the levels `X_m` as the first direction.
* `HigherCat.Bridge.toOtherHo`: the equivalence of homotopy categories at each `m`.
* `HigherCat.Bridge.hoCat_map_comp_toOtherHo`.
-/

open CategoryTheory Simplicial Opposite
open Canon

namespace HigherCat.Bridge

/-- The simplicial space of levels of a 1-uple simplicial space, as its first direction. -/
def toFirstDirection (X : NUpleSimplicialSpace.{0} 1) :
    X.zeroSlice ⟶ MultiSimplicialSpace.direction X 0 fun _ => ⦋0⦌ :=
  eqToHom (slice_zero_zeroIndex X).symm

/-- Restrictions of a map along equal functors agree. -/
theorem whiskerLeft_comp_eqToHom {C D E : Type*} [Category C] [Category D] [Category E]
    {G G' : C ⥤ D} (e : G' = G) {P Q : D ⥤ E} (f : P ⟶ Q) (hP : G ⋙ P = G' ⋙ P)
    (hQ : G ⋙ Q = G' ⋙ Q) :
    Functor.whiskerLeft G f ≫ eqToHom hQ = eqToHom hP ≫ Functor.whiskerLeft G' f := by
  subst e
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The identification with the first direction is natural. -/
theorem zeroSliceMap_comp_toFirstDirection {X Y : NUpleSimplicialSpace.{0} 1} (f : X ⟶ Y) :
    zeroSliceMap f ≫ toFirstDirection Y = toFirstDirection X ≫ Functor.whiskerLeft _ f :=
  whiskerLeft_comp_eqToHom (G := (Prod.sectL SimplexCategory (zeroIndex 0) ⋙ consFunctor 0).op)
    (congrArg Functor.op (sliceFunctor_zero_zeroIndex (n := 0))) f _ _

/-- The levels of the `m`-th value, as the `m`-th simplicial space of a `Γ`-space. -/
def toOtherSlice (A : Canon.GammaSpace.{0} 1) (m : ℕ) :
    ((ofGammaSpace A).obj m).zeroSlice ⟶ A.segalSpaces.obj (Canon.SegalGamma.mk m) :=
  toFirstDirection _

/-- The identification of the levels has an inverse. -/
instance (A : Canon.GammaSpace.{0} 1) (m : ℕ) : IsIso (toOtherSlice A m) :=
  ⟨⟨eqToHom (show A.segalSpaces.obj (Canon.SegalGamma.mk m) =
    ((ofGammaSpace A).obj m).zeroSlice from slice_zero_zeroIndex ((ofGammaSpace A).obj m)),
    eqToHom_trans (slice_zero_zeroIndex ((ofGammaSpace A).obj m)).symm _,
    eqToHom_trans _ (slice_zero_zeroIndex ((ofGammaSpace A).obj m)).symm⟩⟩

variable {A : Canon.GammaSpace.{0} 1} (hA : A.IsSymmetricMonoidalNFoldSegalSpace)

include hA in
/-- The levels of a value of the induced functor on `Γ` form a Segal space. -/
theorem isSegalSpace_zeroSlice_ofGammaSpace (m : ℕ) :
    IsSegalSpace ((ofGammaSpace A).obj m).zeroSlice :=
  ((isSymmetricMonoidal_ofGammaSpace hA).1 m).isSegalSpace_zeroSlice

/-- The functor between the homotopy categories of a value of a symmetric monoidal Segal space. -/
noncomputable def toOtherHo (m : ℕ) :
    hoCat ((ofGammaSpace A).obj m) ⥤ SimplicialSpace.HomotopyCategory
      (A.segalSpaces.obj (Canon.SegalGamma.mk m)) (hA.isSegalSpace_segalSpaces _) :=
  toSegalHomotopy (isSegalSpace_zeroSlice_ofGammaSpace hA m) ⋙
    SimplicialSpace.HomotopyCategory.map (toOtherSlice A m)

/-- The homotopy categories of a value of a symmetric monoidal Segal space are equivalent. -/
instance toOtherHo_isEquivalence (m : ℕ) : (toOtherHo hA m).IsEquivalence := by
  have : (SimplicialSpace.HomotopyCategory.map
      (hX := canon_isSegalSpace (isSegalSpace_zeroSlice_ofGammaSpace hA m))
      (hY := hA.isSegalSpace_segalSpaces (Canon.SegalGamma.mk m))
      (toOtherSlice A m)).IsEquivalence :=
    SimplicialSpace.isEquivalence_map_of_levelwise _ _ _ fun a =>
      IsWeakEquivalence.of_isIso (((evaluation _ _).obj a).map (toOtherSlice A m))
  exact Functor.isEquivalence_trans _ _

/-- The functors commute with those induced by the maps of `Γ`. -/
theorem hoCat_map_comp_toOtherHo {m k : ℕ} (f : @Quiver.Hom HigherCat.SegalGamma _ m k) :
    hoCat.map ((ofGammaSpace A).map f) ⋙ toOtherHo hA k =
      toOtherHo hA m ⋙ SimplicialSpace.HomotopyCategory.map
        (A.segalSpaces.map (toCanonGamma.map f)) := by
  refine (congrArg (· ⋙ SimplicialSpace.HomotopyCategory.map (toOtherSlice A k))
    (hoCat_map_comp_toSegalHomotopy
    (isSegalSpace_zeroSlice_ofGammaSpace hA m) (isSegalSpace_zeroSlice_ofGammaSpace hA k)
    ((ofGammaSpace A).map f))).trans ?_
  refine (Functor.assoc _ _ _).trans ((congrArg (toSegalHomotopy _ ⋙ ·) ?_).trans
    (Functor.assoc _ _ _).symm)
  refine (SimplicialSpace.HomotopyCategory.map_comp _ _).symm.trans (Eq.trans ?_
    (SimplicialSpace.HomotopyCategory.map_comp _ _))
  exact congrArg (fun F => SimplicialSpace.HomotopyCategory.map F)
    (zeroSliceMap_comp_toFirstDirection ((ofGammaSpace A).map f))

end HigherCat.Bridge
