import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Mathlib.Algebra.Category.AlgCat.Basic

/-!
# Maps of semifree algebras up to their maps on homology

Two maps of semifree algebras are identified when they induce the same map of homology algebras.
Over a `ℚ`-algebra the two ends of an edge of a mapping space are identified, so every simplex of
the infinity-category of semifree algebras gives a chain of such classes, and an isomorphism of
classes is a map bijective on homology.  Flatness only depends on the class.

## Main definitions and results

* `DerivedGeometry.HomologyClasses k`: semifree algebras and classes of maps, with
  `DerivedGeometry.homologyClasses`, the functor to it, and `HomologyClasses.rep`.
* `DerivedGeometry.homologyNerve`: the map from `DGAlgebra k` to its nerve.
* `CommDGAlgCat.IsFlatMap.of_homologyMap_eq`: flatness only depends on the class.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory DirectSum DerivedGeometry

/-- Base change does not see which of two equal maps of rings a map is semilinear over. -/
theorem LinearMap.IsSemilinearBaseChange.congr {R S M N : Type*} [CommRing R] [CommRing S]
    {φ φ' : R →+* S} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {g : M →ₛₗ[φ] N} {g' : M →ₛₗ[φ'] N} (hg : g.IsSemilinearBaseChange) (hφ : φ = φ')
    (h : ∀ x, g x = g' x) : g'.IsSemilinearBaseChange := by
  subst hφ
  exact LinearMap.ext h ▸ hg

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B C : CommDGAlgCat.{u} k}

/-- The maps on homology algebras compose. -/
theorem homologyMap_comp (f : A ⟶ B) (g : B ⟶ C) : DGAlgCat.homologyMap (f ≫ g).hom =
    (DGAlgCat.homologyMap g.hom).comp (DGAlgCat.homologyMap f.hom) :=
  AlgHom.ext fun x => Quotient.inductionOn x fun _ => rfl

/-- The map on homology algebras of an identity. -/
theorem homologyMap_id : DGAlgCat.homologyMap (𝟙 A : A ⟶ A).hom = AlgHom.id k _ :=
  AlgHom.ext fun x => Quotient.inductionOn x fun _ => rfl

/-- Every differential lies among the boundaries. -/
theorem d_mem_boundaries (b : A.obj.carrier) : A.obj.d b ∈ A.obj.boundaries := by
  classical
  rw [← sum_support_decompose A.obj.deg b, map_sum]
  exact sum_mem fun i _ =>
    Submodule.mem_iSup_of_mem i ⟨_, (decompose A.obj.deg b i).2, rfl⟩

/-- Maps that move every cycle by a boundary agree on homology algebras. -/
theorem homologyMap_eq_of_forall_exists {f g : A ⟶ B}
    (h : ∀ t, A.obj.d t = 0 → ∃ b, B.obj.d b = g.hom.toAlgHom t - f.hom.toAlgHom t) :
    DGAlgCat.homologyMap f.hom = DGAlgCat.homologyMap g.hom := by
  refine AlgHom.ext fun x => Quotient.inductionOn x fun z => ?_
  obtain ⟨b, hb⟩ := h z.1 (Submodule.iSup_induction _ (motive := fun x => A.obj.d x = 0) z.2
    (fun _ _ hx => hx.2) (map_zero _) fun x y hx hy => by rw [map_add, hx, hy, add_zero])
  refine (RingCon.eq _).2 ?_
  show f.hom.toAlgHom z.1 - g.hom.toAlgHom z.1 ∈ B.obj.boundaries
  rw [← neg_sub, ← hb]
  exact neg_mem (d_mem_boundaries b)

/-- Maps equal on homology algebras are equal on `H₀`. -/
theorem homologyZeroMap_eq_of_homologyMap_eq {f g : A ⟶ B}
    (h : DGAlgCat.homologyMap f.hom = DGAlgCat.homologyMap g.hom) :
    homologyZeroMap f = homologyZeroMap g :=
  RingHom.ext fun x => Subtype.ext (DFunLike.congr_fun h x.1)

/-- Flatness only depends on the map on homology algebras. -/
theorem IsFlatMap.of_homologyMap_eq {f g : A ⟶ B} (hf : IsFlatMap f)
    (h : DGAlgCat.homologyMap f.hom = DGAlgCat.homologyMap g.hom) : IsFlatMap g :=
  ⟨homologyZeroMap_eq_of_homologyMap_eq h ▸ hf.1, fun n =>
    (hf.2 n).congr (homologyZeroMap_eq_of_homologyMap_eq h) fun x =>
      Subtype.ext (DFunLike.congr_fun h x.1)⟩

end CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The map of dg algebras of the morphism of a map is that map. -/
theorem underlyingAlgMap_homOfMap {X Y : (semifreeAlgebras k).Obj} (f : X.1 ⟶ Y.1) :
    underlyingAlgMap (homOfMap (X := X) (Y := Y) f) = f :=
  underlyingAlgMap_algebraMapHom f

/-- A morphism of semifree algebras is that of its map of dg algebras. -/
theorem homOfMap_underlyingAlgMap {X Y : (semifreeAlgebras k).Obj} (f : X ⟶ Y) :
    homOfMap (X := X) (Y := Y) (underlyingAlgMap f) = f :=
  Subtype.ext (app_eq_tensorFormsHom f).symm

/-- The maps of dg algebras of morphisms compose. -/
theorem underlyingAlgMap_comp {X Y Z : (semifreeAlgebras k).Obj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    underlyingAlgMap (f ≫ g) = underlyingAlgMap f ≫ underlyingAlgMap g := by
  conv_lhs => rw [← homOfMap_underlyingAlgMap f, ← homOfMap_underlyingAlgMap g, ← homOfMap_comp]
  exact underlyingAlgMap_homOfMap _

variable (k) in
/-- The homology algebras, as a functor on semifree algebras. -/
noncomputable def semifreeHomology : (semifreeAlgebras k).Obj ⥤ AlgCat.{u} k where
  obj X := AlgCat.of k X.1.obj.homology
  map f := AlgCat.ofHom (DGAlgCat.homologyMap (underlyingAlgMap f).hom)
  map_id X := by
    rw [← homOfMap_id, underlyingAlgMap_homOfMap, CommDGAlgCat.homologyMap_id]
    rfl
  map_comp f g := by
    rw [underlyingAlgMap_comp, CommDGAlgCat.homologyMap_comp]
    rfl

variable (k) in
/-- Semifree algebras, and maps up to their maps on homology. -/
abbrev HomologyClasses : Type (u + 1) :=
  AsSmall.{u + 1} (CategoryTheory.Quotient (semifreeHomology k).homRel)

variable (k) in
/-- The class of a map. -/
noncomputable abbrev homologyClasses : (semifreeAlgebras k).Obj ⥤ HomologyClasses k :=
  CategoryTheory.Quotient.functor _ ⋙ AsSmall.up

/-- Maps have the same class exactly when they agree on homology algebras. -/
theorem homologyClasses_map_eq_iff {X Y : (semifreeAlgebras k).Obj} (f g : X ⟶ Y) :
    (homologyClasses k).map f = (homologyClasses k).map g ↔
      DGAlgCat.homologyMap (underlyingAlgMap f).hom =
        DGAlgCat.homologyMap (underlyingAlgMap g).hom :=
  ⟨fun h => congrArg AlgCat.Hom.hom
      ((CategoryTheory.Quotient.functor_map_eq_iff _ f g).1 (congrArg ULift.down h)),
    fun h => congrArg ULift.up
      ((CategoryTheory.Quotient.functor_map_eq_iff _ f g).2 (congrArg AlgCat.ofHom h))⟩

/-- A map of dg algebras in the class of a morphism of classes. -/
theorem exists_class_eq {X Y : (semifreeAlgebras k).Obj}
    (c : (homologyClasses k).obj X ⟶ (homologyClasses k).obj Y) :
    ∃ f : X.1 ⟶ Y.1, (homologyClasses k).map (homOfMap (X := X) (Y := Y) f) = c := by
  obtain ⟨g, hg⟩ :=
    (CategoryTheory.Quotient.functor (semifreeHomology k).homRel).map_surjective c.down
  exact ⟨underlyingAlgMap g,
    (congrArg _ (homOfMap_underlyingAlgMap g)).trans (congrArg ULift.up hg)⟩

/-- A map whose class is invertible is bijective on homology. -/
theorem isHomologyBijective_of_isIso {X Y : (semifreeAlgebras k).Obj} (f : X.1 ⟶ Y.1)
    [IsIso ((homologyClasses k).map (homOfMap (X := X) (Y := Y) f))] :
    IsHomologyBijective f := by
  obtain ⟨g, hg⟩ := exists_class_eq (X := Y) (Y := X)
    (inv ((homologyClasses k).map (homOfMap (X := X) (Y := Y) f)))
  have h₁ := (homologyClasses_map_eq_iff (homOfMap f ≫ homOfMap g) (𝟙 X)).1 (by
    rw [Functor.map_comp, hg, IsIso.hom_inv_id, CategoryTheory.Functor.map_id])
  have h₂ := (homologyClasses_map_eq_iff (homOfMap g ≫ homOfMap f) (𝟙 Y)).1 (by
    rw [Functor.map_comp, hg, IsIso.inv_hom_id, CategoryTheory.Functor.map_id])
  rw [underlyingAlgMap_comp, underlyingAlgMap_homOfMap, underlyingAlgMap_homOfMap,
    ← homOfMap_id, underlyingAlgMap_homOfMap, CommDGAlgCat.homologyMap_comp,
    CommDGAlgCat.homologyMap_id] at h₁ h₂
  refine isHomologyBijective_of_bijective_homologyModuleMap f fun n =>
    ⟨fun x y h => Subtype.ext ?_, fun y => ⟨CommDGAlgCat.homologyModuleMap g n y, Subtype.ext ?_⟩⟩
  · refine (DFunLike.congr_fun h₁ x.1).symm.trans (Eq.trans ?_ (DFunLike.congr_fun h₁ y.1))
    exact congrArg (DGAlgCat.homologyMap g.hom) (congrArg Subtype.val h)
  · exact DFunLike.congr_fun h₂ y.1

/-- The two ends of an edge of a mapping space have the same class. -/
theorem isConstantOnEdges_homologyClasses [Algebra ℚ k] :
    CoherentNerve.IsConstantOnEdges (homologyClasses k) := by
  intro X Y e
  refine (homologyClasses_map_eq_iff _ _).2
    (CommDGAlgCat.homologyMap_eq_of_forall_exists fun t ht => ?_)
  refine exists_d_eq_sub_of_homotopy (mapsUnderFormsEquiv X.1 Y.1 (op ⦋1⦌) e) ?_ ?_ ht
  all_goals
    refine ((mapsUnderFormsEquiv_map _ _).symm.trans ?_).trans (mapsUnderFormsEquiv_homOfMap _)
    refine congrArg (mapsUnderFormsEquiv X.1 Y.1 (op ⦋0⦌)) ?_
    rw [homOfMap_underlyingAlgMap, Equiv.apply_symm_apply]
    rfl

variable (k) in
/-- The classes along the simplices of semifree algebras. -/
noncomputable def homologyNerve [Algebra ℚ k] : DGAlgebra k ⟶ nerve (HomologyClasses k) where
  app d := ↾fun S => CoherentNerve.toNerveApp isConstantOnEdges_homologyClasses d.unop.len S
  naturality d d' θ := by
    ext S
    exact CoherentNerve.toNerveApp_naturality isConstantOnEdges_homologyClasses θ.unop S

/-- The classes along the edge of a map. -/
theorem homologyNerve_app_algebraEdge [Algebra ℚ k] {X Y : (semifreeAlgebras k).Obj}
    (f : X.1 ⟶ Y.1) :
    (homologyNerve k).app (op ⦋1⦌) (algebraEdge f).edge =
      ComposableArrows.mk₁ ((homologyClasses k).map (homOfMap (X := X) (Y := Y) f)) :=
  (CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_homologyClasses 1
    (ComposableArrows.mk₁ (homOfMap (X := X) (Y := Y) f))).trans
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

end DerivedGeometry
