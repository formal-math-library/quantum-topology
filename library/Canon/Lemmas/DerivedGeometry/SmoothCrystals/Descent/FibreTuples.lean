import Canon.Lemmas.DerivedGeometry.DG.ResolvedAlgebras
import Canon.Lemmas.DerivedGeometry.DGModule.DegreeZero
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Complexes

/-!
# Complexes of modules over the operators at classical points, as tuples

A classical point with algebra `A` and a complex `L` of modules over the differential operators
of `R` give the tuple with the one module `A ⊗_R L` over `A` in degree zero, functorially by
transport.

## Main definitions

* `DerivedGeometry.SmoothCrystals.ClassicalPoint.forget`: the algebras of the points;
* `DerivedGeometry.SmoothCrystals.fibreTuple`, with `fibreTuple_toAlgebra`.
-/

noncomputable section

universe u

open CategoryTheory DirectSum InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry.SmoothCrystals

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R] in
/-- The algebras of the classical points, as a functor. -/
def ClassicalPoint.forget : ClassicalPoint k R ⥤ CommAlgCat.{u} k where
  obj z := z.alg
  map f := CommAlgCat.ofHom f.toAlgHom

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]

attribute [local instance] functionsModule

/-- The tuple with the one module `A ⊗_R L`. -/
abbrev fibreTupleObj
    (p : ClassicalPoint k R × CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) :
    ModuleTuple.{u} k :=
  ⟨(degreeZeroAlgebras k).obj p.1.alg, FinPtd.of 1,
    fun _ => DGModule.ofComplex k (fibreComplex p.1 p.2)⟩

/-- The map of tuples of a map of points and one of complexes. -/
def fibreTupleMap {p q : ClassicalPoint k R ×
      CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} (g : p ⟶ q) :
    fibreTupleObj p ⟶ fibreTupleObj q where
  algHom := (degreeZeroAlgebras k).map (CommAlgCat.ofHom g.1.toAlgHom)
  indexHom := 𝟙 (FinPtd.of 1)
  maps a := MultilinearMap.ofSemilinear
    ((degreeZeroAlgebras k).map (CommAlgCat.ofHom g.1.toAlgHom)).hom (fibreTupleObj p).obj a
    (ModuleTuple.fibre_id a) ((fibreTupleObj q).obj a)
    (DGModule.sumMap g.1.toAlgHom (fibreMap g.1 g.2)).toAddMonoidHom
    (fun {n u} hu => by
      obtain ⟨y, rfl⟩ := hu
      exact ⟨fibreMap g.1 g.2 (-n) y, (DGModule.sumMap_of _ _ n y).symm⟩)
    (fun r x => (DGModule.sumMap g.1.toAlgHom (fibreMap g.1 g.2)).map_smulₛₗ r x)
    (DGModule.sumMap_sumDifferential _ _ (fibreMap_d g.1 g.2))

theorem fibreTupleMap_toFun {p q : ClassicalPoint k R ×
      CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} (g : p ⟶ q) (a : Fin 1)
    (x : ∀ b, ((fibreTupleObj p).obj b).Homog) :
    ((fibreTupleMap g).maps a).toFun x =
      DGModule.sumMap g.1.toAlgHom (fibreMap g.1 g.2) (x a).val :=
  rfl

theorem fibreTupleMap_id
    (p : ClassicalPoint k R × CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) :
    fibreTupleMap (𝟙 p) = 𝟙 (fibreTupleObj p) := by
  refine ModuleTuple.Hom.ext ((degreeZeroAlgebras k).map_id p.1.alg) rfl fun a x => ?_
  rw [fibreTupleMap_toFun]
  exact DGModule.sumMap_eq_self _ _ (fun n y => fibreHom_id (p.2.X n) y) _

theorem fibreTupleMap_comp {p q r : ClassicalPoint k R ×
      CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} (g : p ⟶ q) (h : q ⟶ r) :
    fibreTupleMap (g ≫ h) = fibreTupleMap g ≫ fibreTupleMap h := by
  refine ModuleTuple.Hom.ext ((degreeZeroAlgebras k).map_comp (CommAlgCat.ofHom g.1.toAlgHom)
    (CommAlgCat.ofHom h.1.toAlgHom)) (Category.comp_id _).symm fun a x => ?_
  rw [fibreTupleMap_toFun]
  refine (DGModule.sumMap_sumMap g.1.toAlgHom (fibreMap g.1 g.2) h.1.toAlgHom (fibreMap h.1 h.2)
    _ _ (fun n y => fibreHom_comp g.1 h.1 (g.2.f n) (h.2.f n) y) _).trans ?_
  have hc : ((fibreTupleMap g ≫ fibreTupleMap h).maps a).toFun x =
      ((crossing (fibreTupleMap g).indexHom
        (fibre ((fibreTupleMap g).indexHom ≫ (fibreTupleMap h).indexHom) a)
        fun b => (x b).degree).negOnePow : ℤ) •
        ((fibreTupleMap h).maps a).toFun (MultilinearMap.values (fibreTupleMap g).maps x) := rfl
  refine Eq.trans ?_ hc.symm
  have hsign : ∀ {V : Type u} [AddCommGroup V] (m : ℤ), m = 0 → ∀ v : V,
      ((m.negOnePow : ℤˣ) : ℤ) • v = v := by
    rintro V _ m rfl v
    rw [Int.negOnePow_zero, Units.val_one, one_smul]
  refine Eq.trans ?_ (hsign _ (crossing_eq_zero _ ?_) _).symm
  · exact ((fibreTupleMap_toFun h a (MultilinearMap.values (fibreTupleMap g).maps x)).trans
      (congrArg (DGModule.sumMap h.1.toAlgHom (fibreMap h.1 h.2))
        (fibreTupleMap_toFun g a x))).symm
  rintro b - c - ⟨hbc, -⟩
  exact absurd hbc (not_lt.2 (le_of_eq (Subsingleton.elim (α := Fin 1) c b)))

variable (k R) in
/-- **Complexes of modules over the operators at classical points, as tuples.** -/
def fibreTuple :
    ClassicalPoint k R × CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ ⥤
      ModuleTuple.{u} k where
  obj := fibreTupleObj
  map := fibreTupleMap
  map_id := fibreTupleMap_id
  map_comp := fibreTupleMap_comp

/-- They lie over the algebras of the points. -/
theorem fibreTuple_toAlgebra :
    fibreTuple k R ⋙ ModuleTuple.toAlgebra =
      (CategoryTheory.Prod.fst _ _ ⋙ ClassicalPoint.forget k R) ⋙ degreeZeroAlgebras k :=
  rfl

end DerivedGeometry.SmoothCrystals
