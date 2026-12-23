import Canon.DerivedGeometry.DG.ConstantForms
import Canon.Lemmas.DerivedGeometry.DGModule.LevelMapping

/-!
# Maps between base changes, pushed along maps of algebras under the ground

Let `M` and `N` be semifree modules over `R` and let `f : S ⟶ T` be a map of semifree algebras
under `R`.  A simplex of maps from the base change of `M` to `S` to that of `N` gives one between
the base changes to `T`: push the values at the generators along `f`.  This is additive, natural
in the simplex and functorial in the algebra.

## Main definitions

* `DerivedGeometry.StrictModels.levelPush`: pushing the combinations at one level.
* `DerivedGeometry.StrictModels.pushLevelHom`: pushing a simplex of maps.
* `DerivedGeometry.StrictModels.pushMapSpace`: pushing as a map of simplicial groups.
-/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace DerivedGeometry.StrictModels

open DGModule (LevelHom levelMod levelAlg levelAlgMap restrictLevel pullbackMap mapSpace)

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
  {S T U : {A : CommDGAlgCat.{u} k // IsSemifree A}}
  {φ : R ⟶ S.1} {ψ : R ⟶ T.1} {χ : R ⟶ U.1}

/-- The combinations at a level, pushed along a map of algebras under `R`. -/
def levelPush (M : SemifreeModule R.obj) (φ : R ⟶ S.1) (ψ : R ⟶ T.1) (f : S.1 ⟶ T.1)
    (d : SimplexCategoryᵒᵖ) :
    (levelMod (M.baseChange φ.hom) d).toDGModule.carrier →+
      (levelMod (M.baseChange ψ.hom) d).toDGModule.carrier :=
  (levelMod (M.baseChange φ.hom) d).toBaseChange (formsMap f d).hom

variable {M N P : SemifreeModule R.obj} (f : S.1 ⟶ T.1) {d e : SimplexCategoryᵒᵖ}

/-- The pushing is semilinear. -/
theorem levelPush_smul (a : (levelAlg S.1 d).carrier)
    (x : (levelMod (M.baseChange φ.hom) d).toDGModule.carrier) :
    levelPush M φ ψ f d (a • x) = (formsMap f d).hom.toAlgHom a • levelPush M φ ψ f d x :=
  (levelMod (M.baseChange φ.hom) d).toBaseChange_smul (formsMap f d).hom a x

/-- The pushing keeps degrees. -/
theorem levelPush_mem {n : ℤ} {x : (levelMod (M.baseChange φ.hom) d).toDGModule.carrier}
    (hx : x ∈ (levelMod (M.baseChange φ.hom) d).toDGModule.deg n) :
    levelPush M φ ψ f d x ∈ (levelMod (M.baseChange ψ.hom) d).toDGModule.deg n :=
  fun i => (levelMod (M.baseChange φ.hom) d).toBaseChange_mem (formsMap f d).hom hx i

/-- Generators go to generators. -/
theorem levelPush_gen (i : M.basis) :
    levelPush M φ ψ f d ((levelMod (M.baseChange φ.hom) d).gen i).val =
      ((levelMod (M.baseChange ψ.hom) d).gen i).val :=
  Finsupp.ext fun j => DFunLike.congr_fun (SemifreeModule.toBaseChange_gen
    (M := levelMod (M.baseChange φ.hom) d) (formsMap f d).hom i) j

variable (hf : φ ≫ f = ψ)

include hf

/-- The differentials at a level correspond. -/
theorem mapRange_differential (i : M.basis) :
    ((levelMod (M.baseChange φ.hom) d).differential i).mapRange (formsMap f d).hom.toAlgHom
        (map_zero _) = (levelMod (M.baseChange ψ.hom) d).differential i := by
  have key : (φ ≫ (constIncl S.1).app d) ≫ formsMap f d = ψ ≫ (constIncl T.1).app d := by
    rw [Category.assoc, constIncl_formsMap, ← hf, Category.assoc]
  refine Finsupp.ext fun j => ?_
  exact congrArg (fun g : R ⟶ (tensorForms T.1).obj d => g.hom.toAlgHom (M.differential i j)) key

/-- The pushing commutes with the differentials. -/
theorem levelPush_d (x : (levelMod (M.baseChange φ.hom) d).toDGModule.carrier) :
    levelPush M φ ψ f d ((levelMod (M.baseChange φ.hom) d).toDGModule.d x) =
      (levelMod (M.baseChange ψ.hom) d).toDGModule.d (levelPush M φ ψ f d x) :=
  ((levelMod (M.baseChange φ.hom) d).toBaseChange_d (formsMap f d).hom x).trans
    (congrArg (fun δ : M.basis → M.basis →₀ (levelAlg T.1 d).carrier =>
        SemifreeModule.extendD (levelAlg T.1 d) δ
          (show M.basis →₀ (levelAlg T.1 d).carrier from levelPush M φ ψ f d x))
      (funext fun i : M.basis => mapRange_differential (d := d) f hf i))

/-- A simplex of maps, pushed along a map of algebras under `R`. -/
def pushLevelHom (g : LevelHom (M.baseChange φ.hom) (N.baseChange φ.hom) d) :
    LevelHom (M.baseChange ψ.hom) (N.baseChange ψ.hom) d :=
  (levelMod (M.baseChange ψ.hom) d).lift
    (fun i => levelPush N φ ψ f d
      (g.toLinearMap ((levelMod (M.baseChange φ.hom) d).gen i).val))
    (fun i => levelPush_mem f (g.map_mem ((levelMod (M.baseChange φ.hom) d).gen_mem i)))
    (fun i => (levelPush_d f hf _).symm.trans
      ((congrArg (levelPush N φ ψ f d) ((levelMod (M.baseChange φ.hom) d).d_apply_gen g i)).trans
        (((levelMod (M.baseChange φ.hom) d).map_extend (formsMap f d).hom
          (levelPush N φ ψ f d) (levelPush_smul f) _ _).trans
          (congrArg (Finsupp.linearCombination _ _) (mapRange_differential f hf i)))))

/-- A pushed simplex has the pushed values. -/
theorem pushLevelHom_gen (g : LevelHom (M.baseChange φ.hom) (N.baseChange φ.hom) d) (i : M.basis) :
    (pushLevelHom f hf g).toLinearMap ((levelMod (M.baseChange ψ.hom) d).gen i).val =
      levelPush N φ ψ f d (g.toLinearMap ((levelMod (M.baseChange φ.hom) d).gen i).val) :=
  (levelMod (M.baseChange ψ.hom) d).lift_gen _ _ _ i

/-- A simplex and the pushed one commute with pushing elements. -/
theorem pushLevelHom_levelPush (g : LevelHom (M.baseChange φ.hom) (N.baseChange φ.hom) d)
    (x : (levelMod (M.baseChange φ.hom) d).toDGModule.carrier) :
    (pushLevelHom f hf g).toLinearMap (levelPush M φ ψ f d x) =
      levelPush N φ ψ f d (g.toLinearMap x) := by
  rw [(levelMod (M.baseChange φ.hom) d).apply_eq_extend g x]
  refine ((levelMod (M.baseChange ψ.hom) d).apply_eq_extend (pushLevelHom f hf g) _).trans ?_
  refine Eq.trans ?_ ((levelMod (M.baseChange φ.hom) d).map_extend (formsMap f d).hom
    (levelPush N φ ψ f d) (levelPush_smul f) _ x).symm
  exact congrArg (fun w => Finsupp.linearCombination (levelAlg T.1 d).carrier w
    (levelPush M φ ψ f d x)) (funext (pushLevelHom_gen f hf g))

/-- The pushing of simplices is additive. -/
theorem pushLevelHom_add (g g' : LevelHom (M.baseChange φ.hom) (N.baseChange φ.hom) d) :
    pushLevelHom f hf (g + g') = pushLevelHom f hf g + pushLevelHom f hf g' := by
  refine (levelMod (M.baseChange ψ.hom) d).hom_ext fun i => ?_
  refine (pushLevelHom_gen f hf (g + g') i).trans ?_
  refine (map_add (levelPush N φ ψ f d) _ _).trans ?_
  exact congrArg₂ (· + ·) (pushLevelHom_gen f hf g i).symm (pushLevelHom_gen f hf g' i).symm

/-- The pushing of simplices respects composition. -/
theorem pushLevelHom_comp_hom (g : LevelHom (M.baseChange φ.hom) (N.baseChange φ.hom) d)
    (h : LevelHom (N.baseChange φ.hom) (P.baseChange φ.hom) d) :
    pushLevelHom f hf (g ≫ h) = pushLevelHom f hf g ≫ pushLevelHom f hf h := by
  refine (levelMod (M.baseChange ψ.hom) d).hom_ext fun i => ?_
  refine (pushLevelHom_gen f hf (g ≫ h) i).trans ?_
  refine (pushLevelHom_levelPush f hf h _).symm.trans ?_
  exact congrArg (pushLevelHom f hf h).toLinearMap (pushLevelHom_gen f hf g i).symm

/-- The pushing of simplices commutes with restriction. -/
theorem pushLevelHom_pullbackMap (θ : d ⟶ e)
    (g : LevelHom (M.baseChange φ.hom) (N.baseChange φ.hom) d) :
    pushLevelHom f hf (pullbackMap θ g) = pullbackMap θ (pushLevelHom f hf g) := by
  refine (levelMod (M.baseChange ψ.hom) e).hom_ext fun i => ?_
  refine (pushLevelHom_gen f hf (pullbackMap θ g) i).trans ?_
  refine (congrArg (levelPush N φ ψ f e) (DGModule.pullbackMap_gen θ g i)).trans ?_
  refine Eq.trans ?_ (DGModule.pullbackMap_gen θ (pushLevelHom f hf g) i).symm
  refine Eq.trans ?_ (congrArg (restrictLevel θ (N.baseChange ψ.hom))
    (pushLevelHom_gen f hf g i).symm)
  exact Finsupp.ext fun j => congrArg (fun h : (tensorForms S.1).obj d ⟶ (tensorForms T.1).obj e =>
    h.hom.toAlgHom ((show N.basis →₀ _ from g.toLinearMap
      ((levelMod (M.baseChange φ.hom) d).gen i).val) j)) (formsMap_naturality f θ)

variable (M N)

/-- The pushing, as a map of simplicial groups of maps. -/
def pushMapSpace :
    mapSpace (M.baseChange φ.hom) (N.baseChange φ.hom) ⟶
      mapSpace (M.baseChange ψ.hom) (N.baseChange ψ.hom) where
  app _ := AddCommGrpCat.ofHom (AddMonoidHom.mk' (pushLevelHom f hf) (pushLevelHom_add f hf))
  naturality _ _ θ := by
    ext g : 2
    exact pushLevelHom_pullbackMap f hf θ g

omit hf
variable {M N}

/-- The pushing along the identity is the identity. -/
theorem pushLevelHom_id (g : LevelHom (M.baseChange φ.hom) (N.baseChange φ.hom) d) :
    pushLevelHom (𝟙 S.1) (Category.comp_id φ) g = g := by
  refine (levelMod (M.baseChange φ.hom) d).hom_ext fun i => ?_
  refine (pushLevelHom_gen _ _ g i).trans (Finsupp.ext fun j => ?_)
  exact congrArg (fun h : (tensorForms S.1).obj d ⟶ (tensorForms S.1).obj d =>
    h.hom.toAlgHom ((show N.basis →₀ _ from g.toLinearMap
      ((levelMod (M.baseChange φ.hom) d).gen i).val) j))
    (show formsMap (𝟙 S.1) d = 𝟙 _ from CommDGAlgCat.tensorMap_id)

/-- Pushing along a composite is pushing twice. -/
theorem pushLevelHom_comp (g' : T.1 ⟶ U.1) (hg' : ψ ≫ g' = χ) (hfg : φ ≫ f ≫ g' = χ)
    (hf : φ ≫ f = ψ) (g : LevelHom (M.baseChange φ.hom) (N.baseChange φ.hom) d) :
    pushLevelHom (f ≫ g') hfg g = pushLevelHom g' hg' (pushLevelHom f hf g) := by
  refine (levelMod (M.baseChange χ.hom) d).hom_ext fun i => ?_
  refine (pushLevelHom_gen _ _ g i).trans ?_
  refine Eq.trans ?_ ((congrArg (levelPush N ψ χ g' d) (pushLevelHom_gen f hf g i)).symm.trans
    (pushLevelHom_gen g' hg' (pushLevelHom f hf g) i).symm)
  exact Finsupp.ext fun j => congrArg
    (fun h : (tensorForms S.1).obj d ⟶ (tensorForms U.1).obj d =>
      h.hom.toAlgHom ((show N.basis →₀ _ from g.toLinearMap
        ((levelMod (M.baseChange φ.hom) d).gen i).val) j))
    (show formsMap (f ≫ g') d = formsMap f d ≫ formsMap g' d by
      show CommDGAlgCat.tensorMap (f ≫ g') (𝟙 _) =
        CommDGAlgCat.tensorMap f (𝟙 _) ≫ CommDGAlgCat.tensorMap g' (𝟙 _)
      rw [← CommDGAlgCat.tensorMap_comp, Category.comp_id])

end DerivedGeometry.StrictModels
