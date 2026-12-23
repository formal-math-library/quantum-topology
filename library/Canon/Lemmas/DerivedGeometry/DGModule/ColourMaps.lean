import Canon.Lemmas.DerivedGeometry.DGModule.ShiftClasses
import Canon.Lemmas.DerivedGeometry.DGModule.TensorColours

/-!
# Chain maps in the monoidal homotopy category of modules

Every object of the monoidal homotopy category of modules over a semifree algebra is that of a
semifree module up to equality, every map between two such is that of a chain map, and two chain
maps give one map exactly when they are homotopic.

## Main results

* `DerivedGeometry.map_moduleClass`: the comparison with classes of chain maps;
* `DerivedGeometry.chainColourHom_comp`, `DerivedGeometry.chainColourHom_id`: functoriality;
* `DerivedGeometry.exists_chainColourHom_eq`, `DerivedGeometry.chainColourHom_eq_iff`: the maps;
* `DerivedGeometry.exists_moduleColour_eq`: the objects.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat InfinityCat.Operators
open DerivedGeometry.DGModule (homClass homCycleOfHom)

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {M N P : SemifreeModule R.1.obj}

/-- The class of a chain map goes to the map of the chain map. -/
theorem map_moduleClass (g : M.toDGModule ⟶ N.toDGModule) :
    (underlyingToColours (modTensorCategory R)).map (moduleClass g) =
      eqToHom (colour_moduleObject M) ≫ chainColourHom g ≫
        eqToHom (colour_moduleObject N).symm := by
  have key : ∀ {X Y X' Y' : (Mod (algebraVertex R) : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge X Y)
      (e' : SSet.Edge X' Y') (hX : X = X') (hY : Y = Y'), e.edge = e'.edge →
      Truncated.HomotopyCategory.homMk e.toTruncated =
        eqToHom (congrArg Truncated.HomotopyCategory.mk hX) ≫
          Truncated.HomotopyCategory.homMk e'.toTruncated ≫
            eqToHom (congrArg Truncated.HomotopyCategory.mk hY).symm := by
    rintro X Y _ _ e e' rfl rfl h
    obtain rfl : e = e' := SSet.Edge.ext h
    exact (Category.comp_id _).symm.trans (Category.id_comp _).symm
  refine Subtype.ext ?_
  let e := (chainMapEdge (R := R) (homCycleOfHom g)).map
    (underlying (modTensorCategory R).proj).ι
  let e' := strictEdge R (chainMapHom (homCycleOfHom g))
  have he : e.edge = e'.edge := by
    have key : ∀ {X : SSet.{u + 1}} (A : X.Subcomplex) {x y : (A : SSet.{u + 1}) _⦋0⦌}
        (e : SSet.Edge x y), (e.map A.ι).edge = e.edge.1 := fun _ _ _ e => rfl
    have h₁ : (chainMapEdge (R := R) (homCycleOfHom g)).edge.1 =
        (constantForms R).app (Opposite.op ⦋1⦌)
          (ComposableArrows.mk₁ (chainMapHom (homCycleOfHom g))) := rfl
    have h₂ : (strictEdge R (chainMapHom (homCycleOfHom g))).edge =
        (constantForms R).app (Opposite.op ⦋1⦌)
          (ComposableArrows.mk₁ (chainMapHom (homCycleOfHom g))) := rfl
    exact (key (underlying (modTensorCategory R).proj) _).trans (h₁.trans h₂.symm)
  have hX : _ = _ := e.src_eq.symm.trans ((congrArg _ he).trans e'.src_eq)
  have hY : _ = _ := e.tgt_eq.symm.trans ((congrArg _ he).trans e'.tgt_eq)
  have hval : ∀ {A B A' B' : HomotopyMod R} (hA : A = A') (hB : B = B') (u : A' ⟶ B'),
      (eqToHom hA ≫ u ≫ eqToHom hB.symm).1 =
        eqToHom (congrArg Subtype.val hA) ≫ u.1 ≫ eqToHom (congrArg Subtype.val hB).symm := by
    rintro A B _ _ rfl rfl u
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  refine (key e e' hX hY he).trans (Eq.trans ?_
    (hval (colour_moduleObject M) (colour_moduleObject N) (chainColourHom g)).symm)
  rfl

/-- Chain maps are read off from their classes. -/
theorem chainColourHom_eq (g : M.toDGModule ⟶ N.toDGModule) :
    chainColourHom g = eqToHom (colour_moduleObject M).symm ≫
      (underlyingToColours (modTensorCategory R)).map (moduleClass g) ≫
        eqToHom (colour_moduleObject N) := by
  simp [map_moduleClass]

/-- The map of a composite is the composite of the maps. -/
theorem chainColourHom_comp (f : M.toDGModule ⟶ N.toDGModule)
    (g : N.toDGModule ⟶ P.toDGModule) :
    chainColourHom (f ≫ g) = chainColourHom f ≫ chainColourHom g := by
  rw [chainColourHom_eq, chainColourHom_eq f, chainColourHom_eq g, ← moduleClass_comp,
    Functor.map_comp]
  simp

variable (M) in
/-- The identity gives the identity. -/
theorem chainColourHom_id : chainColourHom (R := R) (𝟙 M.toDGModule) = 𝟙 (moduleColour R M) := by
  rw [chainColourHom_eq, show moduleClass (R := R) (𝟙 M.toDGModule) = 𝟙 _ from
    homMk_chainMapEdge_id, CategoryTheory.Functor.map_id]
  simp

/-- Every map of semifree modules in the homotopy category is that of a chain map. -/
theorem exists_chainColourHom_eq (u : moduleColour R M ⟶ moduleColour R N) :
    ∃ g : M.toDGModule ⟶ N.toDGModule, chainColourHom g = u := by
  have := isEquivalence_underlyingToColours (modTensorCategory R)
  obtain ⟨y, hy⟩ := (underlyingToColours (modTensorCategory R)).map_surjective
    (eqToHom (colour_moduleObject M) ≫ u ≫ eqToHom (colour_moduleObject N).symm)
  obtain ⟨g, rfl⟩ := exists_moduleClass_eq y
  exact ⟨g, by simp [chainColourHom_eq, hy]⟩

/-- Two chain maps give one map exactly when they are homotopic. -/
theorem chainColourHom_eq_iff (f g : M.toDGModule ⟶ N.toDGModule) :
    chainColourHom (R := R) f = chainColourHom g ↔
      homClass (homCycleOfHom f) = homClass (homCycleOfHom g) := by
  have := isEquivalence_underlyingToColours (modTensorCategory R)
  rw [← homMk_chainMapEdge_eq_iff (R := R)]
  refine ⟨fun h => (underlyingToColours (modTensorCategory R)).map_injective ?_, fun h => ?_⟩
  · rw [map_moduleClass, map_moduleClass, h]
  · rw [chainColourHom_eq, chainColourHom_eq g]
    exact congrArg (fun y => _ ≫ (underlyingToColours (modTensorCategory R)).map y ≫ _) h

/-- Every object is that of a semifree module. -/
theorem exists_moduleColour_eq (X : HomotopyMod R) :
    ∃ M : SemifreeModule R.1.obj, moduleColour R M = X := by
  obtain ⟨v, hv⟩ := exists_fibreObj_eq (modTensorCategory R) X.1 X.2
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject v
  exact ⟨M, Subtype.ext ((moduleObject_val M).symm.trans hv)⟩

end DerivedGeometry
