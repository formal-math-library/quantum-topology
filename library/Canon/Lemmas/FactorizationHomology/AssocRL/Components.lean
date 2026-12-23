/-
The components of families of disks of an interval.
-/
import Canon.Lemmas.FactorizationHomology.AssocRL.Decomposition
import Canon.Lemmas.FactorizationHomology.AssocRL.FullyFaithful

/-!
# The components of families of disks

The family of the components of the members of a family of disks is the best approximation of that
family by a family of basic intervals: the functor of components is right adjoint to the inclusion
of the families of basic intervals.  It can be chosen so that it is the identity on them.

## Main definitions and results

* `ComparisonTheorems.IntervalAlgebra.components`: the functor of components.
* `ComparisonTheorems.IntervalAlgebra.counit`: the inclusion of the components.
* `ComparisonTheorems.IntervalAlgebra.toFam_comp_components`
-/

universe u

open CategoryTheory Set InfinityCat
open FactorizationHomology FactorizationHomology.IntervalOp

noncomputable section

namespace ComparisonTheorems.IntervalAlgebra

variable {J : Set ℝ}

open IntervalFam (toFam)

/-- A family of basic intervals is given by its members. -/
theorem toFam_obj_injective : Function.Injective (toFam.{u} J).obj := by
  rintro ⟨k, I⟩ ⟨l, I'⟩ h
  obtain ⟨h₀, h⟩ := Sigma.mk.inj (ULift.up_injective h)
  obtain rfl : k = l := h₀
  refine congrArg (fun I : Fin k → {I : Set ℝ // IsBasic J I} => (ULift.up ⟨k, I⟩ :
    IntervalFam.{u} J)) (funext fun i => Subtype.ext ?_)
  exact congrArg (fun U : {U : Set ℝ // IsDiscLike J U} => U.1) (congrFun (eq_of_heq h) i)

/-- The components can be chosen so that the components of a family of basic intervals are its
members. -/
theorem exists_components (X : Fam.{u} J) :
    ∃ (R : IntervalFam.{u} J) (ε : (toFam J).obj R ⟶ X), IsDecomposition ε ∧
      ∀ (S : IntervalFam.{u} J) (_ : (toFam J).obj S = X),
        ∃ h' : (toFam J).obj R = X, R = S ∧ ε = eqToHom h' := by
  by_cases h : ∃ S : IntervalFam.{u} J, (toFam J).obj S = X
  · obtain ⟨S, rfl⟩ := h
    exact ⟨S, 𝟙 _, ⟨(isBasic_mem S), fun a => Option.some_ne_none a, fun i x hx => ⟨i, rfl, hx⟩⟩,
      fun S' h => ⟨rfl, (toFam_obj_injective h).symm, rfl⟩⟩
  · obtain ⟨R, ε, hε⟩ := exists_isDecomposition X
    exact ⟨.up ⟨R.card, fun i => ⟨R.mem i, hε.isBasic i⟩⟩, ε, hε, fun S hS => (h ⟨S, hS⟩).elim⟩

/-- The family of the components of the members of a family of disks. -/
def componentFam (X : Fam.{u} J) : IntervalFam.{u} J :=
  (exists_components X).choose

/-- The inclusion of the components. -/
def ofComponents (X : Fam.{u} J) : (toFam J).obj (componentFam X) ⟶ X :=
  (exists_components X).choose_spec.choose

/-- The chosen inclusion cuts every member of the family into its components. -/
theorem isDecomposition_ofComponents (X : Fam.{u} J) : IsDecomposition (ofComponents X) :=
  (exists_components X).choose_spec.choose_spec.1

/-- A family of basic intervals is its own family of components. -/
theorem componentFam_toFam (S : IntervalFam.{u} J) : componentFam ((toFam J).obj S) = S :=
  ((exists_components ((toFam J).obj S)).choose_spec.choose_spec.2 S rfl).choose_spec.1

/-- For a family of basic intervals the inclusion of the components is an identity. -/
theorem ofComponents_toFam (S : IntervalFam.{u} J) : ofComponents ((toFam J).obj S) =
    eqToHom (congrArg (toFam J).obj (componentFam_toFam S)) :=
  ((exists_components ((toFam J).obj S)).choose_spec.choose_spec.2 S rfl).choose_spec.2

/-- A morphism to the family of components is determined by the members in which it lies. -/
theorem hom_ext_ofComponents {S : IntervalFam.{u} J} {X : Fam.{u} J} {g g' : S ⟶ componentFam X}
    (h : (toFam J).map g ≫ ofComponents X = (toFam J).map g' ≫ ofComponents X) : g = g' :=
  (fullyFaithfulToFam J).map_injective
    (((isDecomposition_ofComponents X).existsUnique (isBasic_mem S) _).unique h rfl)

/-- A morphism of families of disks sends every component to the component that contains it. -/
theorem exists_componentsMap {X Y : Fam.{u} J} (f : X ⟶ Y) :
    ∃ g : componentFam X ⟶ componentFam Y,
      (toFam J).map g ≫ ofComponents Y = ofComponents X ≫ f := by
  obtain ⟨g, hg, -⟩ := (isDecomposition_ofComponents Y).existsUnique
    (isDecomposition_ofComponents X).isBasic (ofComponents X ≫ f)
  exact ⟨(fullyFaithfulToFam J).preimage g,
    (congrArg (· ≫ ofComponents Y) ((fullyFaithfulToFam J).map_preimage g)).trans hg⟩

/-- The map of components of a morphism of families of disks. -/
def mapComponents {X Y : Fam.{u} J} (f : X ⟶ Y) : componentFam X ⟶ componentFam Y :=
  (exists_componentsMap f).choose

/-- The map of components lies over the given morphism. -/
@[reassoc]
theorem map_mapComponents {X Y : Fam.{u} J} (f : X ⟶ Y) :
    (toFam J).map (mapComponents f) ≫ ofComponents Y = ofComponents X ≫ f :=
  (exists_componentsMap f).choose_spec

variable (J) in
/-- The functor that sends a family of disks to the family of the components of its members. -/
def components : Fam.{u} J ⥤ IntervalFam.{u} J where
  obj := componentFam
  map := mapComponents
  map_id X := hom_ext_ofComponents (by
    rw [map_mapComponents, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
  map_comp f g := hom_ext_ofComponents (by
    rw [map_mapComponents, CategoryTheory.Functor.map_comp, Category.assoc, map_mapComponents,
      map_mapComponents_assoc])

variable (J) in
/-- The inclusion of the components is natural. -/
def counit : components.{u} J ⋙ toFam J ⟶ 𝟭 (Fam.{u} J) where
  app := ofComponents
  naturality _ _ := map_mapComponents

/-- The map of components of a morphism of families of basic intervals is that morphism. -/
theorem mapComponents_toFam_map {S S' : IntervalFam.{u} J} (f : S ⟶ S') :
    mapComponents ((toFam J).map f) =
      eqToHom (componentFam_toFam S) ≫ f ≫ eqToHom (componentFam_toFam S').symm := by
  have h : ∀ S : IntervalFam.{u} J, ofComponents ((toFam J).obj S) =
      (toFam J).map (eqToHom (componentFam_toFam S)) := fun S =>
    (ofComponents_toFam S).trans (eqToHom_map (toFam J) _).symm
  refine hom_ext_ofComponents ((map_mapComponents _).trans ?_)
  rw [h, h, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, Category.assoc,
    Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

variable (J) in
/-- The components of a family of basic intervals are its members. -/
theorem toFam_comp_components : toFam.{u} J ⋙ components J = 𝟭 (IntervalFam.{u} J) :=
  CategoryTheory.Functor.ext componentFam_toFam fun _ _ => mapComponents_toFam_map

end ComparisonTheorems.IntervalAlgebra

end
