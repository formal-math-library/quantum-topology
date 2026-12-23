import Canon.DerivedGeometry.DG.ModuleFamily.Total

/-!
# The family of symmetric monoidal infinity-categories of dg modules

The total space of the family of modules maps to the infinity-category of semifree algebras, by
the algebra of a tuple, and to the nerve of pointed finite sets, by its positions; its fibre over
an algebra is the infinity-category of all modules over it, with the derived tensor product.

## Main definitions

* `DerivedGeometry.moduleFamilyProj k`: the map to `DGAlgebra k` times `N(Fin_*)`;
* `DerivedGeometry.Mod R`: the fibre over an algebra, with `DerivedGeometry.modProj R`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The simplicial functor to semifree algebras. -/
noncomputable def moduleTuplesToAlgebras :
    EnrichedFunctor SSet.{u} (moduleTuples k).Obj (semifreeAlgebras k).Obj where
  obj X := X.alg
  map X Y := SSet.Subcomplex.lift ((tupleMaps X Y).ι ≫ algebraPart X Y) (by
    rintro d _ ⟨⟨F, hF⟩, rfl⟩
    exact hF)
  map_id X := rfl
  map_comp X Y Z := rfl

/-- The map to the infinity-category of semifree algebras that sends a tuple of modules to its
algebra.

See more: standard textbooks
See more: lurie-ha p.605
Convention: for the complexes over a ring `k` containing ℚ, whose connective commutative algebras are modelled by semifree dg algebras and their modules by semifree ones; over other rings a default value, nothing is claimed. -/
noncomputable def moduleFamilyToAlgebra : moduleFamily k ⟶ DGAlgebra k where
  app _ := ↾fun S => EnrichedFunctor.comp SSet S (moduleTuplesToAlgebras k)
  naturality _ _ _ := rfl

/-- The functor to pointed finite sets. -/
noncomputable def moduleTuplesToFinPtd : (moduleTuples k).Obj ⥤ FinPtd.{u + 1} where
  obj X := FinPtd.of (SemifreeTuple.index X).card
  map f := (f.1.app (op ⦋0⦌)).indexHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- All components of a simplex of maps have the same map of positions as their restrictions. -/
lemma indexHom_restrict {X Y : SemifreeTuple k} {d : SimplexCategoryᵒᵖ}
    (F : (SimplicialCategory.sHom X.forms Y.forms).obj d) {n n' : SimplexCategoryᵒᵖ} (θ : d ⟶ n)
    (f : n ⟶ n') : (F.app n' (θ ≫ f)).indexHom = (F.app n θ).indexHom := by
  have h := congrArg ModuleTuple.Hom.indexHom (F.naturality f θ)
  change 𝟙 X.index ≫ (F.app n' (θ ≫ f)).indexHom = (F.app n θ).indexHom ≫ 𝟙 Y.index at h
  exact (Category.id_comp _).symm.trans (h.trans (Category.comp_id _))

lemma isConstantOnEdges_moduleTuplesToFinPtd :
    CoherentNerve.IsConstantOnEdges (moduleTuplesToFinPtd k) := by
  intro X Y e
  have h : ∀ θ : op ⦋1⦌ ⟶ op ⦋0⦌,
      (e.1.app (op ⦋0⦌) θ).indexHom = (e.1.app (op ⦋1⦌) (𝟙 _)).indexHom := fun θ => by
    have := indexHom_restrict k e.1 (𝟙 (op ⦋1⦌)) θ
    rwa [Category.id_comp] at this
  exact (h _).trans (h _).symm

/-- The map to the nerve of pointed finite sets. -/
noncomputable def moduleFamilyToNFin : moduleFamily k ⟶ NFin.{u + 1} where
  app d := ↾fun S =>
    CoherentNerve.toNerveApp (isConstantOnEdges_moduleTuplesToFinPtd k) d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality _ g.unop S

/-- The family of symmetric monoidal infinity-categories of modules over semifree commutative dg
algebras: the map sending a tuple to its algebra and to its finite set of positions.  The source's
ground ring contains `ℚ`; over other rings the same map is a default value, nothing is claimed.

See more: standard textbooks
Convention: with the polynomial forms as the simplicial frame; it describes modules over animated algebras when the ground ring contains ℚ. -/
noncomputable def moduleFamilyProj : moduleFamily k ⟶ DGAlgebra k ⊗ NFin.{u + 1} :=
  lift (moduleFamilyToAlgebra k) (moduleFamilyToNFin k)

variable {k}

/-- The modules over an algebra `R`, with all finite tuples: the fibre of the family over `R`.  The
source's ground ring contains `ℚ`; over other rings the same fibre is a default value, nothing is
claimed.

See more: standard textbooks
Convention: all dg modules, unbounded in both directions, presented by semifree ones. -/
noncomputable def Mod (R : (DGAlgebra k) _⦋0⦌) : (moduleFamily k).Subcomplex :=
  fibre (moduleFamilyToAlgebra k) R

/-- The structure map of the modules over `R` to pointed finite sets; as with `Mod`, a default value
over ground rings that do not contain `ℚ`.

See more: standard textbooks -/
noncomputable def modProj (R : (DGAlgebra k) _⦋0⦌) : (Mod R : SSet.{u + 1}) ⟶ NFin.{u + 1} :=
  (Mod R).ι ≫ moduleFamilyToNFin k

end DerivedGeometry
