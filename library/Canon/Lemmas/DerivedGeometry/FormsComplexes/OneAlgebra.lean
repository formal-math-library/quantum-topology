import Canon.DerivedGeometry.DG.Comparison
import Canon.Lemmas.DerivedGeometry.DGModule.PairEdges
import Canon.Lemmas.DerivedGeometry.FormsComplexes.Tuples

/-!
# Semifree modules over one algebra as simplicial modules

The forms with values in the semifree modules over one semifree algebra are complexes over one
simplicial algebra, that of the cycles of degree zero of the forms.  So the simplicial modules of
pairs restrict to a functor from the semifree modules over the algebra to the fibre over it.

## Main definitions and results

* `DerivedGeometry.ComplexOver.incl A`: the complexes over one simplicial algebra, among all.
* `DerivedGeometry.SemifreePair.ofModule R`: the semifree modules over one algebra, as pairs.
* `DerivedGeometry.SemifreePair.moduleForms R`, `DerivedGeometry.SemifreePair.simplicialModule R`:
  the forms and their resolution, with `moduleForms_comp` and `simplicialModule_comp`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat SimplicialDifferential

noncomputable section

namespace DerivedGeometry

open SimplicialModuleTuple

variable {k : Type u} [CommRing k]

namespace ComplexOver

variable {A : SimplicialObject (CommAlgCat.{u} k)} {K L : ModuleComplex (algebraRing A)}

variable (A) in
/-- The complexes over one algebra, among those over all. -/
def incl : ModuleComplex (algebraRing A) ⥤ ComplexOver k where
  obj K := ⟨A, K⟩
  map f := ⟨𝟙 A, f⟩
  map_id _ := rfl
  map_comp _ _ := hom_ext (Category.comp_id _).symm fun _ _ _ => rfl

instance : (incl (k := k) A).Faithful where
  map_injective h := by injection h

/-- A map over the identity is one of complexes over the algebra. -/
theorem exists_incl_map_eq (f : (incl A).obj K ⟶ (incl A).obj L) (h : Hom.algHom f = 𝟙 A) :
    ∃ g : K ⟶ L, (incl A).map g = f := by
  obtain ⟨φ, g⟩ := f
  obtain rfl : φ = 𝟙 A := h
  exact ⟨g, rfl⟩

section Lift

variable {C : Type*} [Category C] (F : C ⥤ ComplexOver k) (K : C → ModuleComplex (algebraRing A))
  (m : ∀ {c d : C}, (c ⟶ d) → (K c ⟶ K d)) (e : ∀ c, F.obj c = (incl A).obj (K c))
  (h : ∀ {c d : C} (f : c ⟶ d), HEq ((incl A).map (m f)) (F.map f))

include e h

theorem lift_map_id (c : C) : m (𝟙 c) = 𝟙 (K c) := by
  obtain ⟨obj, map, hid, hcomp⟩ := F
  obtain rfl : obj = fun c => (incl A).obj (K c) := funext e
  exact (incl A).map_injective ((eq_of_heq (h (𝟙 c))).trans
    ((hid c).trans ((incl A).map_id (K c)).symm))

theorem lift_map_comp {c d d' : C} (f : c ⟶ d) (g : d ⟶ d') : m (f ≫ g) = m f ≫ m g := by
  obtain ⟨obj, map, hid, hcomp⟩ := F
  obtain rfl : obj = fun c => (incl A).obj (K c) := funext e
  exact (incl A).map_injective ((eq_of_heq (h (f ≫ g))).trans ((hcomp f g).trans
    ((congrArg₂ (· ≫ ·) (eq_of_heq (h f)) (eq_of_heq (h g))).symm.trans
      ((incl A).map_comp (m f) (m g)).symm)))

/-- A functor to the complexes over all algebras that keeps one algebra, as a functor to the
complexes over it. -/
def lift : C ⥤ ModuleComplex (algebraRing A) where
  obj := K
  map := m
  map_id := lift_map_id F K m e h
  map_comp := lift_map_comp F K m e h

theorem lift_comp : lift F K m e h ⋙ incl A = F :=
  CategoryTheory.Functor.hext (fun c => (e c).symm) fun _ _ f => h f

end Lift

variable (A) in
/-- The resolutions of the complexes over one algebra. -/
theorem incl_toTuples : incl (k := k) A ⋙ toTuples k =
    fibreResolution A ⋙ Functor.Fiber.fiberInclusion :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ L f => heq_of_eq
    ((congrArg (((fibreResolution A).map f).1 ≫ ·) (resolvedScalars_id L)).trans
      (Category.comp_id _))

end ComplexOver

namespace SemifreePair

variable (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- Semifree modules over one algebra, as pairs. -/
def ofModule : SemifreeModuleCat R.1.obj ⥤ SemifreePair k where
  obj M := ⟨R, M⟩
  map f := ofHom f.hom
  map_id _ := DGModuleOver.hom_ext rfl fun _ => rfl
  map_comp _ _ := DGModuleOver.hom_ext (Category.comp_id _).symm fun _ => rfl

/-- The forms with values in modules over one algebra keep the algebra. -/
theorem algHom_toComplexes_ofModule_map {M N : SemifreeModuleCat R.1.obj} (f : M ⟶ N) :
    ComplexOver.Hom.algHom ((toComplexes k).map ((ofModule R).map f)) = 𝟙 (cycleAlgebra R.1) :=
  NatTrans.ext (funext fun n =>
    (congrArg CommDGAlgCat.degreeZeroCycles.map (formsMap_id R n)).trans
      (CommDGAlgCat.degreeZeroCycles.map_id _))

variable {R} in
theorem exists_incl_map_eq_toComplexes {M N : SemifreeModuleCat R.1.obj} (f : M ⟶ N) :
    ∃ g : ((toComplexes k).obj ((ofModule R).obj M)).complex ⟶
        ((toComplexes k).obj ((ofModule R).obj N)).complex,
      (ComplexOver.incl (cycleAlgebra R.1)).map g = (toComplexes k).map ((ofModule R).map f) :=
  ComplexOver.exists_incl_map_eq _ (algHom_toComplexes_ofModule_map R f)

/-- **The forms with values in modules over one algebra**, as complexes over the simplicial algebra
of cycles of degree zero. -/
def moduleForms : SemifreeModuleCat R.1.obj ⥤ ModuleComplex (algebraRing (cycleAlgebra R.1)) :=
  ComplexOver.lift (ofModule R ⋙ toComplexes k)
    (fun M => ((toComplexes k).obj ((ofModule R).obj M)).complex)
    (fun f => (exists_incl_map_eq_toComplexes f).choose) (fun _ => rfl)
    fun f => heq_of_eq (exists_incl_map_eq_toComplexes f).choose_spec

theorem moduleForms_comp :
    moduleForms R ⋙ ComplexOver.incl (cycleAlgebra R.1) = ofModule R ⋙ toComplexes k :=
  ComplexOver.lift_comp (ofModule R ⋙ toComplexes k) _ _ (fun _ => rfl)
    fun f => heq_of_eq (exists_incl_map_eq_toComplexes f).choose_spec

/-- The simplicial modules of the semifree modules over one algebra, in the fibre. -/
def simplicialModule :
    SemifreeModuleCat R.1.obj ⥤ (base k).Fiber (singleBase (cycleAlgebra R.1)) :=
  moduleForms R ⋙ fibreResolution (cycleAlgebra R.1)

theorem simplicialModule_comp :
    simplicialModule R ⋙ Functor.Fiber.fiberInclusion = ofModule R ⋙ toSimplicial k :=
  (congrArg (moduleForms R ⋙ ·) (ComplexOver.incl_toTuples _)).symm.trans
    (congrArg (· ⋙ ComplexOver.toTuples k) (moduleForms_comp R))

end SemifreePair

end DerivedGeometry

end
