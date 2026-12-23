import Canon.Lemmas.DerivedGeometry.DGModule.StrictModelsPush
import Canon.Lemmas.DerivedGeometry.DGModule.ValueSpaces

/-!
# Maps out of free modules as families of values

For a semifree module with zero differential on generators of degree zero a simplex of maps out of
it is the family of its values at the generators.  The values are natural in the algebra, and the
value of a precomposite with a strict map is the combination of the values with the coefficients
of that map.

## Main definitions and results

* `DerivedGeometry.DGModule.generatorValue`: the value at a generator.
* `DerivedGeometry.DGModule.bijective_generatorValue`: the values determine the map.
* `DerivedGeometry.DGModule.generatorValue_levelHom_comp`: precomposition with a strict map.
* `DerivedGeometry.StrictModels.pushMapSpace_generatorValue`: naturality in the algebra.
-/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace DerivedGeometry

namespace DGModule

variable {k : Type u} [CommRing k] {S : CommDGAlgCat.{u} k} {X X' Y : SemifreeModule S.obj}
  (hX : ∀ i, X.differential i = 0) (i : X.basis) (hi : X.degree i = 0) {d e : SimplexCategoryᵒᵖ}

include hX in
/-- A zero differential on generators stays zero at every level. -/
theorem level_differential_eq_zero (l : (levelMod X d).basis) :
    (levelMod X d).differential l = 0 :=
  Finsupp.ext fun j => (congrArg ((constIncl S).app d).hom.toAlgHom
    (congrArg (fun t : X.basis →₀ S.obj.carrier => t j) (hX l))).trans (map_zero _)

include hX in
theorem d_apply_levelGen (g : LevelHom X Y d) :
    (levelMod Y d).toDGModule.d (g.toLinearMap ((levelMod X d).gen i).val) = 0 :=
  ((levelMod X d).d_apply_gen g i).trans
    ((congrArg _ (level_differential_eq_zero hX i)).trans (map_zero _))

include hi in
theorem apply_levelGen_mem (g : LevelHom X Y d) :
    g.toLinearMap ((levelMod X d).gen i).val ∈ (levelMod Y d).toDGModule.deg 0 :=
  hi ▸ g.map_mem ((levelMod X d).gen_mem i)

/-- The value of a simplex of maps at a generator. -/
def generatorValueHom (g : LevelHom X Y d) : LevelHom (SemifreeModule.unit S.obj) Y d :=
  homOfValue (g.toLinearMap ((levelMod X d).gen i).val) (apply_levelGen_mem i hi g)
    (d_apply_levelGen hX i g)

theorem valueOf_generatorValueHom (g : LevelHom X Y d) :
    valueOf (generatorValueHom hX i hi g) = g.toLinearMap ((levelMod X d).gen i).val :=
  valueOf_homOfValue _ _ _

theorem generatorValueHom_add (g g' : LevelHom X Y d) :
    generatorValueHom hX i hi (g + g') =
      generatorValueHom hX i hi g + generatorValueHom hX i hi g' :=
  ext_of_valueOf ((valueOf_generatorValueHom hX i hi _).trans
    (congrArg₂ (· + ·) (valueOf_generatorValueHom hX i hi g).symm
      (valueOf_generatorValueHom hX i hi g').symm))

theorem generatorValueHom_pullbackMap (θ : d ⟶ e) (g : LevelHom X Y d) :
    generatorValueHom hX i hi (pullbackMap θ g) = pullbackMap θ (generatorValueHom hX i hi g) :=
  ext_of_valueOf (((valueOf_generatorValueHom hX i hi _).trans (pullbackMap_gen θ g i)).trans
    ((valueOf_pullbackMap θ _).trans
      (congrArg _ (valueOf_generatorValueHom hX i hi g))).symm)

variable (Y) in
/-- **The values of maps at a generator.** -/
def generatorValue : mapSpace X Y ⟶ valueSpace Y where
  app _ := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (generatorValueHom hX i hi) (generatorValueHom_add hX i hi))
  naturality _ _ θ := by
    ext g : 2
    exact generatorValueHom_pullbackMap hX i hi θ g

/-- **The values at the generators determine a simplex of maps and are arbitrary.** -/
theorem bijective_generatorValue (hdeg : ∀ l, X.degree l = 0) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective fun (g : (mapSpace X Y).obj d) l =>
      (generatorValue Y hX l (hdeg l)).app d g := by
  refine ⟨fun g g' h => (levelMod X d).hom_ext fun l => ?_, fun v => ?_⟩
  · exact ((valueOf_generatorValueHom hX l (hdeg l) g).symm.trans
      (congrArg valueOf (congrFun h l))).trans (valueOf_generatorValueHom hX l (hdeg l) g')
  · refine ⟨(levelMod X d).lift (fun l => valueOf (v l))
      (fun l => (show X.degree l = 0 from hdeg l).symm ▸ valueOf_mem (v l))
      (fun l => (d_valueOf (v l)).trans
        ((congrArg _ (level_differential_eq_zero hX l)).trans (map_zero _)).symm),
      funext fun l => ext_of_valueOf ?_⟩
    exact (valueOf_generatorValueHom hX l (hdeg l) _).trans ((levelMod X d).lift_gen _ _ _ l)

variable (hX' : ∀ l, X'.differential l = 0) (i' : X'.basis) (hi' : X'.degree i' = 0)

/-- **The value of a precomposite with a strict map** sending the generator to a combination of
generators of degree zero with cycles of degree zero as coefficients. -/
theorem generatorValue_levelHom_comp {J : Type*} [Fintype J] (g₀ : X'.toDGModule ⟶ X.toDGModule)
    (σ : J → X.basis) (hσ : ∀ j, X.degree (σ j) = 0) (z : J → S.obj.carrier)
    (hz : ∀ j, z j ∈ S.obj.deg 0) (hdz : ∀ j, S.obj.d (z j) = 0)
    (h : g₀.toLinearMap (X'.gen i').val = ∑ j, Finsupp.single (σ j) (z j)) (g : LevelHom X Y d) :
    (generatorValue Y hX' i' hi').app d (levelHom g₀ d ≫ g) =
      ∑ j, (valueScalar Y (z j) (hz j) (hdz j)).app d
        ((generatorValue Y hX (σ j) (hσ j)).app d g) := by
  refine ext_of_valueOf ((valueOf_generatorValueHom hX' i' hi' _).trans ?_)
  refine Eq.trans ?_ (map_sum (AddMonoidHom.mk' (fun v : LevelHom (SemifreeModule.unit S.obj) Y d =>
    valueOf v) fun _ _ => rfl) _ _).symm
  refine (congrArg g.toLinearMap ((levelHom_gen g₀ i').trans
    ((congrArg (X.toBaseChange ((constIncl S).app d).hom) h).trans (map_sum _ _ _)))).trans ?_
  refine (map_sum g.toLinearMap _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  refine Eq.trans ?_ ((valueOf_valueScalar (z j) (hz j) (hdz j) _).trans
    (congrArg _ (valueOf_generatorValueHom hX (σ j) (hσ j) g))).symm
  refine (congrArg g.toLinearMap ?_).trans (g.toLinearMap.map_smul _ _)
  exact (Finsupp.mapRange_single (hf := map_zero _)).trans
    (((Finsupp.smul_single _ _ _).trans (congrArg (Finsupp.single (σ j)) (mul_one _))).symm)

end DGModule

namespace StrictModels

open DGModule (LevelHom levelMod generatorValue valueOf generatorValueHom)

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
  {S T : {A : CommDGAlgCat.{u} k // IsSemifree A}} {φ : R ⟶ S.1} {ψ : R ⟶ T.1}
  {M : SemifreeModule R.obj} (N : SemifreeModule R.obj) (i : M.basis)

/-- **Pushing maps is the change of their values at the generators.** -/
theorem pushMapSpace_generatorValue (f : S.1 ⟶ T.1) (hf : φ ≫ f = ψ)
    (hφ : ∀ l, (M.baseChange φ.hom).differential l = 0)
    (hψ : ∀ l, (M.baseChange ψ.hom).differential l = 0) (hi : M.degree i = 0) :
    pushMapSpace M N f hf ≫ generatorValue (N.baseChange ψ.hom) hψ i hi =
      generatorValue (N.baseChange φ.hom) hφ i hi ≫ DGModule.valueChange N f hf := by
  refine NatTrans.ext (funext fun d => ?_)
  ext g : 2
  refine DGModule.ext_of_valueOf ((DGModule.valueOf_generatorValueHom hψ i hi _).trans ?_)
  refine Eq.trans ?_ ((DGModule.valueOf_valueChange N f hf _).trans
    (congrArg (DGModule.changeLevel N f d) (DGModule.valueOf_generatorValueHom hφ i hi g))).symm
  exact pushLevelHom_gen f hf g i

end StrictModels

end DerivedGeometry

end
