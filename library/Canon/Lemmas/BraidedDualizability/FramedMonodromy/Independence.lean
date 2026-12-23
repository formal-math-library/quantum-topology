/-
The state spaces of field theories do not depend on the choices made for them.
-/
import Canon.PrTensor.FramedFieldTheory.StateSpace

/-!
# Independence of the choices in state spaces

The endofunctor that is the value of a theory is taken by a fixed inverse of an equivalence. Any
other inverse gives an isomorphic functor, and for any endofunctor `g` whose loop is the value at
a closed manifold the vector space of the manifold is `g(k)`, with each monodromy the component
of a transformation of `g`.

## Main results

* `BraidedDualizability.FFT.exists_iso_comp_inv_obj`: an object with the image of a value is the
  value brought back, compatibly with endomorphisms.
* `BraidedDualizability.FFT.nonempty_natIso_valueEndofunctor_two`,
  `nonempty_natIso_valueEndofunctor_three`: another inverse.
* `BraidedDualizability.FFT.nonempty_iso_valueEndofunctor_iff_two`,
  `nonempty_iso_valueEndofunctor_iff_three`: the endofunctor is `g` exactly when the loop of `g`
  is the value.
* `BraidedDualizability.FFT.exists_linearEquiv_stateSpace_two`,
  `exists_linearEquiv_stateSpace_three`: the space is `g(k)` for any endofunctor `g` whose loop
  is the value.
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open HigherBord
open scoped Manifold

namespace BraidedDualizability.FFT

section Inverse

variable {B C D : Type*} [Category B] [Category C] [Category D] (Φ : B ⥤ D) (L : C ⥤ D)
  [L.IsEquivalence]

/-- An inverse of an equivalence on one side is isomorphic to the chosen one. -/
theorem nonempty_natIso_comp_inv (G : D ⥤ C) (η : L ⋙ G ≅ 𝟭 C) :
    Nonempty (Φ ⋙ L.inv ≅ Φ ⋙ G) :=
  ⟨Functor.isoWhiskerLeft Φ
    ((Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft L.inv η.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight L.asEquivalence.counitIso G ≪≫ G.leftUnitor)⟩

/-- An object whose image is isomorphic to a value is isomorphic to the value brought back,
compatibly with the endomorphisms that correspond. -/
theorem exists_iso_comp_inv_obj {b : B} {g : C} (θ : L.obj g ≅ Φ.obj b) :
    ∃ ι : g ≅ (Φ ⋙ L.inv).obj b, ∀ f : b ⟶ b,
      ∃ η : g ⟶ g, L.map η ≫ θ.hom = θ.hom ≫ Φ.map f ∧
        η ≫ ι.hom = ι.hom ≫ (Φ ⋙ L.inv).map f := by
  refine ⟨L.asEquivalence.unitIso.app g ≪≫ L.inv.mapIso θ, fun f => ?_⟩
  obtain ⟨η, hη⟩ := L.map_surjective (θ.hom ≫ Φ.map f ≫ θ.inv)
  have hη' : L.map η ≫ θ.hom = θ.hom ≫ Φ.map f := by
    rw [hη, Category.assoc, Category.assoc, θ.inv_hom_id, Category.comp_id]
  refine ⟨η, hη', ?_⟩
  have h : η ≫ L.asEquivalence.unit.app g =
      L.asEquivalence.unit.app g ≫ L.inv.map (L.map η) :=
    L.asEquivalence.unit.naturality η
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L.inv.map θ.hom) h).trans
    ((Category.assoc _ _ _).trans ((congrArg (L.asEquivalence.unit.app g ≫ ·)
      ((L.inv.map_comp _ _).symm.trans ((congrArg L.inv.map hη').trans
        (L.inv.map_comp _ _)))).trans (Category.assoc _ _ _).symm)))

/-- The value brought back is isomorphic to an object exactly when the image of the object is
isomorphic to the value. -/
theorem nonempty_iso_comp_inv_obj_iff (b : B) (g : C) :
    Nonempty ((Φ ⋙ L.inv).obj b ≅ g) ↔ Nonempty (L.obj g ≅ Φ.obj b) := by
  refine ⟨fun ⟨i⟩ => ⟨L.mapIso i.symm ≪≫ L.asEquivalence.counitIso.app (Φ.obj b)⟩, fun ⟨θ⟩ => ?_⟩
  obtain ⟨ι, -⟩ := exists_iso_comp_inv_obj Φ L θ
  exact ⟨ι.symm⟩

end Inverse

/-- The object map of a cast followed by a map is that of the map at the cast object. -/
theorem objMap_eqToHom_comp {n : ℕ} {X X' Y : NUpleSimplicialSpace.{v} (n + 1)} (H : X = X')
    (f : X' ⟶ Y) (x : X.Obj) : objMap (eqToHom H ≫ f) x = objMap f (objCast H x) := by
  subst H
  rw [eqToHom_refl, Category.id_comp]
  rfl

/-- The value of a theory at a closed cell is isomorphic to each loop that is its value there. -/
theorem exists_iso_of_isLoopValue (k : ℕ) {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + k)}
    {Z : (symmMonoidalFun F A).Obj} {p e ℓ} (h : symmMonoidalFun.IsLoopValue k (n := 1) Z p e ℓ) :
    ∃ hu, Nonempty (hoCat.mk (objMap (symmMonoidalFun.closedCellsValue (n := 1) k Z)
        (closedCells.ofCell k (n := 1) F (zeroIndex 1) p hu)) ≅
      hoCat.mk (objMap (symmMonoidalFun.loopComparison (n := 1) k A e) ℓ)) :=
  h.imp fun _ => hoCat.nonempty_iso_of_isEquivalentObj

variable {K : Type u} [Field K]

/-- A functor to modules carries an isomorphism that intertwines two endomorphisms to a linear
equivalence that intertwines their images. -/
theorem mapIso_toLinearEquiv_map {D : Type*} [Category D] (V : D ⥤ ModuleCat.{u} K) {x y : D}
    (ι : x ≅ y) {f : x ⟶ x} {f' : y ⟶ y} (h : f ≫ ι.hom = ι.hom ≫ f') (v : V.obj x) :
    (V.mapIso ι).toLinearEquiv ((V.map f).hom v) =
      (V.map f').hom ((V.mapIso ι).toLinearEquiv v) :=
  congrArg (fun η => η.hom v) ((V.map_comp _ _).symm.trans
    ((congrArg V.map h).trans (V.map_comp _ _)))

/-- Any inverse of the loops of the endofunctors gives an isomorphic endofunctor of values. -/
theorem nonempty_natIso_valueEndofunctor_two {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    {P : TensPresentation K A} {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e)
    (Z : (symmMonoidalFun F A).Obj)
    (G : hoCat (@closedCells 1 2 (symmMonoidalFun.resolution A)) ⥤
      (TensPresentation.unitBimod K ⟶ TensPresentation.unitBimod K))
    (η : TensPresentation.unitLoops hP ⋙ G ≅ 𝟭 _) :
    Nonempty (TensPresentation.valueEndofunctor hP Z ≅
      hoCat.map (@symmMonoidalFun.closedCellsValue 2 1 F A Z) ⋙ G) :=
  nonempty_natIso_comp_inv _ _ G η

/-- Any inverse of the loops of the endofunctors gives an isomorphic endofunctor of values. -/
theorem nonempty_natIso_valueEndofunctor_three {S : SubBrTens K}
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
    {e : (A.obj (0 : ℕ)).Obj} (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun F A).Obj)
    (G : hoCat (@closedCells 1 3 (symmMonoidalFun.resolution A)) ⥤
      BrTensPresentation.UnitEndofunctor S)
    (η : BrTensPresentation.unitLoops hP ⋙ G ≅ 𝟭 _) :
    Nonempty (BrTensPresentation.valueEndofunctor hP Z ≅
      hoCat.map (@symmMonoidalFun.closedCellsValue 3 1 F A Z) ⋙ G) :=
  nonempty_natIso_comp_inv _ _ G η

/-- The endofunctor of the value at a closed 2-morphism is `g` up to isomorphism exactly when
the loop of `g` is the value there up to isomorphism. -/
theorem nonempty_iso_valueEndofunctor_iff_two {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    {P : TensPresentation K A} {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e)
    (Z : (symmMonoidalFun F A).Obj) (c : hoCat (closedCells 2 (n := 1) F))
    (g : TensPresentation.unitBimod K ⟶ TensPresentation.unitBimod K) :
    Nonempty ((TensPresentation.valueEndofunctor hP Z).obj c ≅ g) ↔
      Nonempty ((TensPresentation.unitLoops hP).obj g ≅
        (hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z)).obj c) :=
  nonempty_iso_comp_inv_obj_iff _ _ c g

/-- The endofunctor of the value at a closed 3-morphism is `g` up to isomorphism exactly when
the loop of `g` is the value there up to isomorphism. -/
theorem nonempty_iso_valueEndofunctor_iff_three {S : SubBrTens K}
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
    {e : (A.obj (0 : ℕ)).Obj} (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun F A).Obj) (c : hoCat (closedCells 3 (n := 1) F))
    (g : BrTensPresentation.UnitEndofunctor S) :
    Nonempty ((BrTensPresentation.valueEndofunctor hP Z).obj c ≅ g) ↔
      Nonempty ((BrTensPresentation.unitLoops hP).obj g ≅
        (hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) Z)).obj c) :=
  nonempty_iso_comp_inv_obj_iff _ _ c g

/-- For any endofunctor whose loop is the value of a theory at a marked surface, the vector space
of the surface is its value at the field, and every mapping loop acts there by the component of
a transformation. -/
theorem exists_linearEquiv_stateSpace_two {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3}
    {P : TensPresentation K A} {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e)
    (Z : (symmMonoidalFun (framedBord.{u} 2) A).Obj) {X : Manifold.ClosedTangentFramed (𝓡∂ 2)}
    (m : FramedBordism.Marked X)
    (g : TensPresentation.unitBimod K ⟶ TensPresentation.unitBimod K)
    (hg : symmMonoidalFun.IsLoopValue 2 (n := 1) Z (ULift.up m.vertex) e
      (objCast (TensPresentation.IsStrictAtUnit.homSpace_eq_iteratedLooping hP) (P.two g))) :
    ∃ φ : TensPresentation.unitValue g ≃ₗ[K] TensPresentation.stateSpace hP Z m,
      ∀ (a : Manifold.FramedMCG X.isTangentFraming) (l : FramedBordism.SurfaceLoop.{u} m a),
        ∃ η : g ⟶ g, ∀ x, φ ((TensPresentation.unitEnd η).hom x) =
          TensPresentation.monodromy hP Z l (φ x) := by
  obtain ⟨hu, ⟨i⟩⟩ := exists_iso_of_isLoopValue 2 hg
  obtain ⟨ι, hι⟩ := exists_iso_comp_inv_obj
    (hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z)) (TensPresentation.unitLoops hP)
    (b := hoCat.mk (FramedBordism.surfaceCell.{u} m)) (g := g)
    (eqToIso ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk (objMap_eqToHom_comp
      (TensPresentation.unitSpace_eq hP) _ (P.two g)))) ≪≫ i.symm ≪≫
      eqToIso (hoCat.map_obj_mk _ _).symm)
  refine ⟨(TensPresentation.evalAtField.mapIso ι).toLinearEquiv, fun a l => ?_⟩
  obtain ⟨η, -, hη⟩ := hι (hoCat.homOfPath l.path l.source l.target)
  exact ⟨η, fun x => mapIso_toLinearEquiv_map TensPresentation.evalAtField ι hη x⟩

/-- For any endofunctor whose loop is the value of a theory at a marked 3-manifold, the vector
space of the manifold is its value at the field, and every mapping loop acts there by the
component of a transformation. -/
theorem exists_linearEquiv_stateSpace_three {S : SubBrTens K}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {P : BrTensPresentation S A}
    {e : (A.obj (0 : ℕ)).Obj} (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj) {X : Manifold.ClosedTangentFramed (𝓡∂ 3)}
    (m : FramedBordism.Marked X)
    (g : BrTensPresentation.UnitEndofunctor S)
    (hg : symmMonoidalFun.IsLoopValue 3 (n := 1) Z (ULift.up m.vertex) e
      (objCast (BrTensPresentation.IsStrictAtUnitTwo.homSpace_eq_iteratedLooping hP)
        (P.three g))) :
    ∃ φ : BrTensPresentation.unitValue g.1 ≃ₗ[K] BrTensPresentation.stateSpace hP Z m,
      ∀ (a : Manifold.FramedMCG X.isTangentFraming) (l : FramedBordism.ThreeManifoldLoop.{u} m a),
        ∃ η : g ⟶ g, ∀ x, φ ((BrTensPresentation.unitEnd η.hom).hom x) =
          BrTensPresentation.monodromy hP Z l (φ x) := by
  obtain ⟨hu, ⟨i⟩⟩ := exists_iso_of_isLoopValue 3 hg
  obtain ⟨ι, hι⟩ := exists_iso_comp_inv_obj
    (hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) Z)) (BrTensPresentation.unitLoops hP)
    (b := hoCat.mk (FramedBordism.threeManifoldCell.{u} m)) (g := g)
    (eqToIso ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk (objMap_eqToHom_comp
      (BrTensPresentation.unitSpace_eq hP) _ (P.three g)))) ≪≫ i.symm ≪≫
      eqToIso (hoCat.map_obj_mk _ _).symm)
  refine ⟨(BrTensPresentation.evalAtField.mapIso ι).toLinearEquiv, fun a l => ?_⟩
  obtain ⟨η, -, hη⟩ := hι (hoCat.homOfPath l.path l.source l.target)
  exact ⟨η, fun x => mapIso_toLinearEquiv_map BrTensPresentation.evalAtField ι hη x⟩

end BraidedDualizability.FFT
