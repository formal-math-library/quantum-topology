import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.Tuples
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Resolved
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.StandardModels
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.FibreTuples

/-!
# Semifree tuples between the resolved comparison and the fibres

At a classical point the resolved comparison of a complex of modules over the operators has the
resolution of the fibre of the semifree resolution of the complex, over the model of the algebra.
It maps to the fibre of the complex with scalars restricted to the model, naturally, so the semifree
replacement of the first maps to it and to the semifree replacement of the second.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.resolvedPairs`: the pairs of the resolved comparison;
* `DerivedGeometry.SmoothCrystals.toRestrictedFibre`: their natural map to the restricted fibres;
* `DerivedGeometry.SmoothCrystals.replacedPairs`, with `replacedToResolved`, `replacedToFibres`.
-/

universe u

noncomputable section

open CategoryTheory DirectSum InfinityCat DerivedGeometry.Koszul
open DerivedGeometry.ModuleTuple (restrictObj restrictAlong)

namespace DerivedGeometry.SmoothCrystals

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]

attribute [local instance] functionsModule

omit [CharZero k] in
/-- The map of fibres followed by that of a map of complexes. -/
theorem fibreComplexMap_fibreMap {z w : ClassicalPoint k R} (g : z ⟶ w)
    {L L' L'' : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} (u : L ⟶ L')
    (v : L' ⟶ L'') (n : ℤ) (x : (fibreComplex z L).X n) :
    fibreMap g (u ≫ v) n x = ((fibreComplexMap w v).f n).hom (fibreMap g u n x) := by
  refine Eq.trans ?_ (fibreMap_id_eq w v n _)
  refine Eq.trans ?_ (fibreHom_comp g (𝟙 w) (u.f n) (v.f n) x)
  exact congrArg (fun f : z ⟶ w => fibreHom f (u.f n ≫ v.f n) x) (Category.comp_id g).symm

omit [CharZero k] in
/-- The map of a map of complexes followed by that of fibres. -/
theorem fibreMap_fibreComplexMap {z w : ClassicalPoint k R} (g : z ⟶ w)
    {L L' L'' : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} (v : L ⟶ L')
    (u : L' ⟶ L'') (n : ℤ) (x : (fibreComplex z L).X n) :
    fibreMap g (v ≫ u) n x = fibreMap g u n (((fibreComplexMap z v).f n).hom x) := by
  refine Eq.trans ?_ (congrArg (fibreMap g u n) (fibreMap_id_eq z v n x))
  refine Eq.trans ?_ (fibreHom_comp (𝟙 z) g (v.f n) (u.f n) x)
  exact congrArg (fun f : z ⟶ w => fibreHom f (v.f n ≫ u.f n) x) (Category.id_comp g).symm

variable (k R) in
/-- The points with the semifree resolutions of the complexes. -/
abbrev resolvedComplexes :
    ClassicalPoint k R × CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ ⥤
      ClassicalPoint k R × CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ :=
  (𝟭 (ClassicalPoint k R)).prod
    (CochainComplex.SemifreeResolution.functor (differentialOperators k R))

variable (k R) in
/-- The pairs of the resolved comparison for the standard models. -/
def resolvedPairs :
    ClassicalPoint k R × CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ ⥤
      SemifreePair k :=
  (resolvedComplexes k R ⋙ (PointModels.standard k R).crystal) ⋙ DGModulePair.resolution k

variable (k R) in
/-- The same, as tuples of dg modules. -/
abbrev resolvedModules :
    ClassicalPoint k R × CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ ⥤
      ModuleTuple.{u} k :=
  resolvedPairs k R ⋙ SemifreePair.toTuples k ⋙ inducedFunctor SemifreeTuple.toModuleTuple

variable (p : ClassicalPoint k R × CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ)

/-- The augmentation of the resolution on fibres. -/
abbrev fibreAugmentation :
    fibreComplex p.1 ((CochainComplex.SemifreeResolution.functor
      (differentialOperators k R)).obj p.2) ⟶ fibreComplex p.1 p.2 :=
  fibreComplexMap p.1
    ((CochainComplex.SemifreeResolution.augmentation (differentialOperators k R)).app p.2)

/-- The map of dg modules over the model from the resolution to the fibre. -/
def toRestrictedFibreHom :
    ((resolvedPairs k R).obj p).module.toDGModule ⟶
      (DGModule.ofComplex k (fibreComplex p.1 p.2)).restrictScalars
        ((PointModels.standard k R).aug p.1) :=
  DGModule.Resolution.totalMap
      ((PointModels.standard k R).crystalObj ((resolvedComplexes k R).obj p)).module ≫
    DGModule.restrictHom ((PointModels.standard k R).aug p.1)
      (DGModule.ofComplexMap k (fibreAugmentation p))

variable {p} in
/-- It commutes with the maps along maps of points and complexes. -/
theorem toRestrictedFibreHom_naturality {q : ClassicalPoint k R ×
      CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} (g : p ⟶ q)
    (x : ((resolvedPairs k R).obj p).module.toDGModule.carrier) :
    (toRestrictedFibreHom q).toLinearMap
        (DGModuleOver.Hom.apply ((resolvedPairs k R).map g) x) =
      DGModule.sumMap g.1.toAlgHom (fibreMap g.1 g.2)
        ((toRestrictedFibreHom p).toLinearMap x) := by
  let ε := CochainComplex.SemifreeResolution.augmentation (differentialOperators k R)
  let S := CochainComplex.SemifreeResolution.functor (differentialOperators k R)
  refine (congrArg (DGModule.ofComplexMap k (fibreAugmentation q)).toLinearMap
    ((PointModels.standard k R).totalMap_resolvedMap ((resolvedComplexes k R).map g) x)).trans ?_
  let y := (DGModule.Resolution.totalMap
    ((PointModels.standard k R).crystalObj ((resolvedComplexes k R).obj p)).module).toLinearMap x
  refine ((DGModule.ofComplexMap_apply _ _).trans ?_).trans
    (congrArg (DGModule.sumMap g.1.toAlgHom (fibreMap g.1 g.2))
      (DGModule.ofComplexMap_apply (fibreAugmentation p) y).symm)
  refine (DGModule.sumMap_sumMap g.1.toAlgHom (fibreMap g.1 (S.map g.2))
    (AlgHom.id k q.1.alg) (fun n => ((fibreAugmentation q).f n).hom) g.1.toAlgHom
    (fibreMap g.1 (S.map g.2 ≫ ε.app q.2))
    (fun n z => fibreComplexMap_fibreMap g.1 (S.map g.2) (ε.app q.2) n z) y).symm.trans ?_
  refine DGModule.sumMap_sumMap (AlgHom.id k p.1.alg) (fun n => ((fibreAugmentation p).f n).hom)
    g.1.toAlgHom (fibreMap g.1 g.2) g.1.toAlgHom _ (fun n z => ?_) y
  rw [ε.naturality g.2]
  exact fibreMap_fibreComplexMap g.1 (ε.app p.2) g.2 n z

/-- The map of tuples from the resolution to the fibre, over the identity of the model. -/
def toRestrictedFibreApp :
    (resolvedModules k R).obj p ⟶ restrictObj (resolutionProjNat k) ((fibreTuple k R).obj p) where
  algHom := 𝟙 _
  indexHom := 𝟙 (FinPtd.of 1)
  maps a := MultilinearMap.ofSemilinear (𝟙 _) ((resolvedModules k R).obj p).obj a
    (ModuleTuple.fibre_id a) _ (toRestrictedFibreHom p).toLinearMap.toAddMonoidHom
    (fun h => (toRestrictedFibreHom p).map_mem h)
    (fun r x => (toRestrictedFibreHom p).toLinearMap.map_smul r x) (toRestrictedFibreHom p).map_d

variable (k R) in
/-- The natural map to the fibres over the models. -/
def toRestrictedFibre :
    resolvedModules k R ⟶ fibreTuple k R ⋙ restrictAlong (resolutionProjNat k) where
  app := toRestrictedFibreApp
  naturality p q g := by
    refine ModuleTuple.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm) rfl
      fun j x => ?_
    change ((crossing _ _ _).negOnePow : ℤ) • (toRestrictedFibreHom q).toLinearMap
        (DGModuleOver.Hom.apply ((resolvedPairs k R).map g) (x j).val) =
      ((crossing _ _ _).negOnePow : ℤ) • DGModule.sumMap g.1.toAlgHom (fibreMap g.1 g.2)
        ((toRestrictedFibreHom p).toLinearMap (x j).val)
    rw [crossing_eq_zero, crossing_eq_zero]
    · exact congrArg (fun v => ((0 : ℤ).negOnePow : ℤ) • v) (toRestrictedFibreHom_naturality g _)
    all_goals
      rintro b - c - ⟨hbc, -⟩
      exact absurd hbc (not_lt.2 (le_of_eq (Subsingleton.elim (α := Fin 1) c b)))

variable (k R) in
/-- The semifree replacements of the resolutions, over the models. -/
def replacedPairs :
    ClassicalPoint k R × CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ ⥤
      SemifreeTuples k where
  obj p :=
    { alg := ((resolvedPairs k R).obj p).alg
      index := FinPtd.of 1
      obj := ModuleTuple.replacementModule ((resolvedModules k R).obj p) }
  map g := InducedCategory.homMk ((ModuleTuple.semifreeReplacement k).map
    ((resolvedModules k R).map g))
  map_id p := InducedCategory.hom_ext
    ((resolvedModules k R ⋙ ModuleTuple.semifreeReplacement k).map_id p)
  map_comp f g := InducedCategory.hom_ext
    ((resolvedModules k R ⋙ ModuleTuple.semifreeReplacement k).map_comp f g)

variable (k R) in
/-- They map to the resolutions. -/
def replacedToResolved : replacedPairs k R ⟶ resolvedPairs k R ⋙ SemifreePair.toTuples k where
  app p := InducedCategory.homMk
    ((ModuleTuple.replacementMap k).app ((resolvedModules k R).obj p))
  naturality _ _ g := InducedCategory.hom_ext
    ((ModuleTuple.replacementMap k).naturality ((resolvedModules k R).map g))

variable (k R) in
/-- They map to the semifree replacements of the fibres. -/
def replacedToFibres : replacedPairs k R ⟶ fibreTuple k R ⋙ ModuleTuple.toSemifreeTuples k where
  app p := InducedCategory.homMk
    ((ModuleTuple.semifreeReplacement k).map ((toRestrictedFibre k R).app p))
  naturality _ _ g := InducedCategory.hom_ext
    ((Functor.whiskerRight (toRestrictedFibre k R)
      (ModuleTuple.semifreeReplacement k)).naturality g)

end DerivedGeometry.SmoothCrystals

end
