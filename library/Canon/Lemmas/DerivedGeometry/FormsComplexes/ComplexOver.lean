import Canon.Lemmas.DerivedGeometry.SimplicialModules.SemilinearComplexes

/-!
# Complexes over varying simplicial algebras

A simplicial algebra with a complex of simplicial modules over it is an object of a category: a map
is one of algebras with one to the restricted complex.  The resolutions by tuples make a functor to
the category of tuples.

## Main definitions

* `DerivedGeometry.ComplexOver k`: the category.
* `DerivedGeometry.ComplexOver.toTuples k`: the functor to tuples with one position.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat SimplicialDifferential

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

open SimplicialModuleTuple

variable (k) in
/-- A simplicial algebra with a complex of modules over it. -/
structure ComplexOver where
  /-- The simplicial algebra. -/
  alg : SimplicialObject (CommAlgCat.{u} k)
  /-- The complex. -/
  complex : ModuleComplex (algebraRing alg)

namespace ComplexOver

/-- A map: one of algebras and one of complexes to the restricted complex. -/
structure Hom (X Y : ComplexOver k) where
  /-- The map of algebras. -/
  algHom : X.alg ⟶ Y.alg
  /-- The map of complexes. -/
  map : X.complex ⟶ (restrictComplex algHom).obj Y.complex

noncomputable instance : Category (ComplexOver k) where
  Hom := Hom
  id X := ⟨𝟙 X.alg, 𝟙 X.complex⟩
  comp f g := ⟨f.algHom ≫ g.algHom, f.map ≫ (restrictComplex f.algHom).map g.map⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {X Y Z : ComplexOver k}

/-- The values of a map. -/
noncomputable def Hom.value (f : X ⟶ Y) (m : ℤ) (n : SimplexCategoryᵒᵖ) :
    (X.complex.X m).obj n →+ (Y.complex.X m).obj n :=
  AddMonoidHom.mk' (fun x => (f.map.f m).app n x) (map_add ((f.map.f m).app n).hom)

/-- Maps with the same map of algebras and the same values are equal. -/
@[ext (iff := false)] theorem hom_ext {f g : X ⟶ Y} (h : f.algHom = g.algHom)
    (h' : ∀ m n x, Hom.value f m n x = Hom.value g m n x) : f = g := by
  obtain ⟨φ, f⟩ := f
  obtain ⟨ψ, g⟩ := g
  change φ = ψ at h
  subst h
  exact congrArg (Hom.mk φ) (HomologicalComplex.hom_ext _ _ fun m =>
    PresheafOfModules.hom_ext fun n => ModuleCat.hom_ext (LinearMap.ext (h' m n)))

end ComplexOver

namespace SimplicialModuleTuple

variable {A B C : SimplicialObject (CommAlgCat.{u} k)}

/-- The map of resolutions over the identity is the identity. -/
theorem resolvedScalars_id (b : ModuleComplex (algebraRing A)) :
    resolvedScalars (𝟙 A) b = 𝟙 ((fibreResolution A).obj b).1 := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun n => ?_))
  refine (congrArg (ModuleTuple.singleHom (R := dgAlgebras A n) (S := dgAlgebras A n)) ?_).trans
    (ModuleTuple.singleHom_id (R := dgAlgebras A n))
  refine (congrArg (DGModuleOver.resolution k).map ?_).trans ((DGModuleOver.resolution k).map_id _)
  exact DGModuleOver.hom_ext rfl fun _ => rfl

/-- The map of resolutions over a composite is the composite. -/
theorem resolvedScalars_comp (φ : A ⟶ B) (ψ : B ⟶ C) (b : ModuleComplex (algebraRing C)) :
    resolvedScalars (φ ≫ ψ) b =
      resolvedScalars φ ((restrictComplex ψ).obj b) ≫ resolvedScalars ψ b := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun n => ?_))
  refine Eq.trans (congrArg (ModuleTuple.singleHom (R := dgAlgebras A n) (S := dgAlgebras C n)) ?_)
    (ModuleTuple.singleHom_comp (R := dgAlgebras A n) (S := dgAlgebras B n)
      (T := dgAlgebras C n) _ _)
  refine Eq.trans (congrArg (DGModuleOver.resolution k).map ?_)
    ((DGModuleOver.resolution k).map_comp _ _)
  exact DGModuleOver.hom_ext rfl fun _ => rfl

end SimplicialModuleTuple

namespace ComplexOver

variable (k) in
/-- **The resolutions of complexes, over all algebras at once.** -/
noncomputable def toTuples : ComplexOver k ⥤ SimplicialModuleTuple k where
  obj X := ((fibreResolution X.alg).obj X.complex).1
  map {X Y} f := ((fibreResolution X.alg).map f.map).1 ≫ resolvedScalars f.algHom Y.complex
  map_id X := by
    refine (congrArg₂ (· ≫ ·) (congrArg Subtype.val ((fibreResolution X.alg).map_id X.complex))
      (resolvedScalars_id X.complex)).trans (Category.comp_id _)
  map_comp {X Y Z} f g := by
    have h := resolvedScalars_naturality f.algHom g.map
    refine (congrArg₂ (· ≫ ·) (congrArg Subtype.val
      ((fibreResolution X.alg).map_comp f.map ((restrictComplex f.algHom).map g.map)))
        (resolvedScalars_comp f.algHom g.algHom Z.complex)).trans ?_
    exact (Category.assoc (((fibreResolution X.alg).map f.map).1) _ _).trans
      ((congrArg (((fibreResolution X.alg).map f.map).1 ≫ ·)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ resolvedScalars g.algHom Z.complex)
          h).trans (Category.assoc _ _ _)))).trans (Category.assoc _ _ _).symm)

end ComplexOver

end DerivedGeometry
