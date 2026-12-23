import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeHom
import Canon.DerivedGeometry.DG.Algebra
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Algebra.Category.Grp.Basic

/-!
# Mapping spaces of semifree modules

For semifree modules `M`, `N` over a commutative dg algebra `R` a `d`-simplex of maps is a map of
dg modules over `R ⊗ Ω(Δᵈ)` between their base changes.  It is pulled back along a map of
simplices by restricting the values on the generators.  These are simplicial abelian groups, with
a biadditive composition compatible with the pullbacks.

## Main definitions

* `DerivedGeometry.DGModule.levelMod M d`: the base change to `R ⊗ Ω(Δᵈ)`.
* `DerivedGeometry.DGModule.restrictLevel f`: restriction along a map of simplices.
* `DerivedGeometry.DGModule.pullbackMap f g`: the pullback of a simplex of maps.
* `DerivedGeometry.DGModule.mapSpace M N`: the simplicial abelian group of maps.
* `DerivedGeometry.DGModule.levelHom f d`: the constant simplex at a map of modules.
-/

universe u

open CategoryTheory Opposite Simplicial

namespace DerivedGeometry.DGModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- The algebra `R ⊗ Ω(Δᵈ)`. -/
noncomputable abbrev levelAlg (R : CommDGAlgCat.{u} k) (d : SimplexCategoryᵒᵖ) :
    DGAlgCat.{u} k :=
  ((tensorForms R).obj d).obj

/-- The restriction `R ⊗ Ω(Δᵈ) ⟶ R ⊗ Ω(Δᵉ)` along a map of simplices. -/
noncomputable abbrev levelAlgMap (R : CommDGAlgCat.{u} k) {d e : SimplexCategoryᵒᵖ} (f : d ⟶ e) :
    levelAlg R d ⟶ levelAlg R e :=
  ((tensorForms R).map f).hom

/-- The base change of a module to `R ⊗ Ω(Δᵈ)`. -/
noncomputable abbrev levelMod (M : SemifreeModule R.obj) (d : SimplexCategoryᵒᵖ) :
    SemifreeModule (levelAlg R d) :=
  M.baseChange ((constIncl R).app d).hom

/-- A simplex of maps. -/
abbrev LevelHom (M N : SemifreeModule R.obj) (d : SimplexCategoryᵒᵖ) : Type u :=
  (levelMod M d).toDGModule ⟶ (levelMod N d).toDGModule

variable {M N P : SemifreeModule R.obj} {d e e' : SimplexCategoryᵒᵖ} (f : d ⟶ e)

/-- Restriction along a map of simplices. -/
noncomputable abbrev restrictLevel (M : SemifreeModule R.obj) :
    (levelMod M d).toDGModule.carrier →+ (levelMod M e).toDGModule.carrier :=
  M.baseChangeMap ((constIncl R).app d).hom ((constIncl R).app e).hom (levelAlgMap R f)

/-- The two inclusions of `R` are compatible with restriction. -/
theorem constIncl_levelAlgMap :
    ((constIncl R).app d).hom ≫ levelAlgMap R f = ((constIncl R).app e).hom := by
  refine DGAlgCat.Hom.ext (AlgHom.ext fun r => ?_)
  exact (congrArg (fun g : R ⟶ (tensorForms R).obj e => g.hom.toAlgHom r)
    ((constIncl R).naturality f)).symm

theorem restrictLevel_gen (i : M.basis) :
    restrictLevel f M ((levelMod M d).gen i).val = ((levelMod M e).gen i).val := by
  refine (Finsupp.mapRange.addMonoidHom_apply _ _).trans
    ((Finsupp.mapRange_single
      (hf := map_zero (levelAlgMap R f).toAlgHom.toRingHom.toAddMonoidHom)).trans ?_)
  exact congrArg _ (map_one (levelAlgMap R f).toAlgHom)

/-- The pullback of a simplex of maps along a map of simplices. -/
noncomputable def pullbackMap (g : LevelHom M N d) : LevelHom M N e :=
  (levelMod M e).lift (fun i => restrictLevel f N (g.toLinearMap ((levelMod M d).gen i).val))
    (fun i => N.baseChangeMap_mem _ (g.map_mem ((levelMod M d).gen_mem i)))
    (fun i => by
      refine (N.baseChangeMap_d _ (constIncl_levelAlgMap f) _).symm.trans
        ((congrArg (restrictLevel f N) ((levelMod M d).d_apply_gen g i)).trans
          (((levelMod M d).map_extend (levelAlgMap R f) (restrictLevel f N)
            (N.baseChangeMap_smul _) _ _).trans ?_))
      refine congrArg (Finsupp.linearCombination _ _) (Finsupp.ext fun j => ?_)
      exact congrArg (fun t : R.obj ⟶ levelAlg R e => t.toAlgHom (M.differential i j))
        (constIncl_levelAlgMap f))

theorem pullbackMap_gen (g : LevelHom M N d) (i : (levelMod M e).basis) :
    (pullbackMap f g).toLinearMap ((levelMod M e).gen i).val =
      restrictLevel f N (g.toLinearMap ((levelMod M d).gen i).val) :=
  (levelMod M e).lift_gen _ _ _ i

/-- A simplex and its pullback commute with restriction. -/
theorem pullbackMap_restrictLevel (g : LevelHom M N d)
    (x : (levelMod M d).toDGModule.carrier) :
    (pullbackMap f g).toLinearMap (restrictLevel f M x) =
      restrictLevel f N (g.toLinearMap x) := by
  rw [(levelMod M d).apply_eq_extend g x]
  refine ((levelMod M e).apply_eq_extend (pullbackMap f g) _).trans ?_
  refine Eq.trans ?_ ((levelMod M d).map_extend (levelAlgMap R f) (restrictLevel f N)
    (N.baseChangeMap_smul _) _ x).symm
  exact congrArg (fun w => Finsupp.linearCombination (levelAlg R e).carrier w
    (restrictLevel f M x)) (funext (pullbackMap_gen f g))

theorem pullbackMap_add (g g' : LevelHom M N d) :
    pullbackMap f (g + g') = pullbackMap f g + pullbackMap f g' := by
  refine (levelMod M e).hom_ext fun i => ?_
  rw [DGModule.add_apply, pullbackMap_gen, pullbackMap_gen, pullbackMap_gen, DGModule.add_apply]
  exact map_add (restrictLevel f N) _ _

theorem pullbackMap_zero : pullbackMap f (0 : LevelHom M N d) = 0 :=
  add_left_cancel ((pullbackMap_add f (0 : LevelHom M N d) 0).symm.trans
    ((congrArg (pullbackMap f) (add_zero (0 : LevelHom M N d))).trans (add_zero _).symm))

theorem pullbackMap_comp (g : LevelHom M N d) (h : LevelHom N P d) :
    pullbackMap f (g ≫ h) = pullbackMap f g ≫ pullbackMap f h := by
  refine (levelMod M e).hom_ext fun i => ?_
  rw [pullbackMap_gen, DGModule.comp_apply, DGModule.comp_apply, pullbackMap_gen]
  exact (pullbackMap_restrictLevel f h _).symm

theorem pullbackMap_id_hom : pullbackMap f (𝟙 (levelMod M d).toDGModule) = 𝟙 _ := by
  refine (levelMod M e).hom_ext fun i => ?_
  rw [pullbackMap_gen]
  exact restrictLevel_gen (M := M) f i

theorem pullbackMap_id (g : LevelHom M N d) : pullbackMap (𝟙 d) g = g := by
  refine (levelMod M d).hom_ext fun i => ?_
  rw [pullbackMap_gen]
  refine (congrArg (fun χ : (tensorForms R).obj d ⟶ (tensorForms R).obj d =>
    N.baseChangeMap ((constIncl R).app d).hom ((constIncl R).app d).hom χ.hom
      (g.toLinearMap ((levelMod M d).gen i).val)) ((tensorForms R).map_id d)).trans ?_
  exact N.baseChangeMap_id _

theorem pullbackMap_pullbackMap (f' : e ⟶ e') (g : LevelHom M N d) :
    pullbackMap f' (pullbackMap f g) = pullbackMap (f ≫ f') g := by
  refine (levelMod M e').hom_ext fun i => ?_
  refine (pullbackMap_gen f' (pullbackMap f g) i).trans
    ((congrArg (restrictLevel f' N) (pullbackMap_gen f g i)).trans
      (Eq.trans ?_ (pullbackMap_gen (f ≫ f') g i).symm))
  refine ((N.baseChangeMap_comp _ _ _ _).symm.trans ?_)
  exact (congrArg (fun χ : (tensorForms R).obj d ⟶ (tensorForms R).obj e' =>
    N.baseChangeMap ((constIncl R).app d).hom ((constIncl R).app e').hom χ.hom
      (g.toLinearMap ((levelMod M d).gen i).val)) ((tensorForms R).map_comp f f')).symm

variable (M N)

/-- The simplicial abelian group of maps. -/
noncomputable def mapSpace : SimplicialObject AddCommGrpCat.{u} where
  obj d := AddCommGrpCat.of (LevelHom M N d)
  map f := AddCommGrpCat.ofHom (AddMonoidHom.mk' (pullbackMap f) (pullbackMap_add f))
  map_id d := by
    ext g : 2
    exact pullbackMap_id g
  map_comp f f' := by
    ext g : 2
    exact (pullbackMap_pullbackMap f f' g).symm

theorem mapSpace_map_apply (g : LevelHom M N d) :
    (mapSpace M N).map f g = pullbackMap f g :=
  rfl

variable {M N}

/-- The constant simplex at a map of modules. -/
noncomputable def levelHom (g : M.toDGModule ⟶ N.toDGModule) (d : SimplexCategoryᵒᵖ) :
    LevelHom M N d :=
  SemifreeModule.baseChangeHom ((constIncl R).app d).hom g

theorem levelHom_gen (g : M.toDGModule ⟶ N.toDGModule) (i : M.basis) :
    (levelHom g d).toLinearMap ((levelMod M d).gen i).val =
      N.toBaseChange ((constIncl R).app d).hom (g.toLinearMap (M.gen i).val) :=
  SemifreeModule.baseChangeHom_gen _ g i

theorem restrictLevel_toBaseChange (x : N.basis →₀ R.obj.carrier) :
    restrictLevel f N (N.toBaseChange ((constIncl R).app d).hom x) =
      N.toBaseChange ((constIncl R).app e).hom x :=
  Finsupp.ext fun j => congrArg (fun t : R.obj ⟶ levelAlg R e => t.toAlgHom (x j))
    (constIncl_levelAlgMap f)

/-- Constant simplices are constant. -/
theorem pullbackMap_levelHom (g : M.toDGModule ⟶ N.toDGModule) :
    pullbackMap f (levelHom g d) = levelHom g e := by
  refine (levelMod M e).hom_ext fun i => ?_
  exact (pullbackMap_gen f (levelHom g d) i).trans
    ((congrArg (restrictLevel f N) (levelHom_gen (d := d) g i)).trans
      ((restrictLevel_toBaseChange f (g.toLinearMap (M.gen i).val)).trans
        (levelHom_gen (d := e) g i).symm))

theorem levelHom_comp (g : M.toDGModule ⟶ N.toDGModule) (h : N.toDGModule ⟶ P.toDGModule) :
    levelHom (g ≫ h) d = levelHom g d ≫ levelHom h d :=
  SemifreeModule.baseChangeHom_comp _ g h

theorem levelHom_id : levelHom (𝟙 M.toDGModule) d = 𝟙 _ :=
  SemifreeModule.baseChangeHom_id _

end DerivedGeometry.DGModule
