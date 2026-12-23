import Canon.Lemmas.DerivedGeometry.AnimatedDG.ConservativeEquivalence
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.AnimatedDG.TensorSemifree
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.CycleMaps
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.DerivedGeometry.DG.TensorMaps

/-!
# The homotopy category of semifree algebras

Every edge of dg algebras is the edge of a map, and two maps have the same class exactly when
they are joined by an edge of the mapping space.  Consequently the tensor product of two
semifree algebras is their coproduct in the homotopy category, naturally in maps of algebras.

## Main results

* `DerivedGeometry.exists_edgeOfHom_eq`: edges come from maps.
* `DerivedGeometry.homMk_edgeOfHom_eq_iff`: equality of classes.
* `DerivedGeometry.existsUnique_tensor_desc`: the tensor product is a coproduct.
* `DerivedGeometry.tensorInl_comp`, `DerivedGeometry.tensorInr_comp`: naturality.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory CommDGAlgCat

open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {X Y Z : (semifreeAlgebras k).Obj}

/-- Every map of semifree algebras is the map of a map of the underlying algebras. -/
theorem exists_homOfMap_eq (φ : X ⟶ Y) : ∃ f : X.1 ⟶ Y.1, homOfMap f = φ :=
  ⟨underlyingAlgMap φ, Subtype.ext (app_eq_tensorFormsHom φ).symm⟩

/-- The class of a map in the homotopy category of dg algebras. -/
abbrev classOfHom [Algebra ℚ k] (f : X ⟶ Y) :
    HomotopyCategory.mk (V := (SSet.truncation 2).obj (DGAlgebra k))
        (CoherentNerve.vertexOf X) ⟶
      HomotopyCategory.mk (CoherentNerve.vertexOf Y) :=
  HomotopyCategory.homMk (edgeOfHom X Y f).toTruncated

variable [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- Every vertex is that of a semifree algebra. -/
theorem exists_vertexOf_eq (v : (DGAlgebra k) _⦋0⦌) :
    ∃ X : (semifreeAlgebras k).Obj, CoherentNerve.vertexOf X = v :=
  ⟨_, (CoherentNerve.eq_vertexOf_obj (C := (semifreeAlgebras k).Obj) v).symm⟩

omit [Algebra ℚ k] in
/-- Every edge is the edge of a map. -/
theorem exists_edgeOfHom_eq (e : SSet.Edge (X := DGAlgebra k) (CoherentNerve.vertexOf X)
    (CoherentNerve.vertexOf Y)) : ∃ f : X ⟶ Y, edgeOfHom X Y f = e := by
  obtain ⟨e, h₀, h₁⟩ := e
  let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
    (semifreeAlgebras k).Obj := e
  have hX : S.obj ⟨⟨0⟩⟩ = X :=
    congrArg (fun v : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
      (semifreeAlgebras k).Obj => v.obj ⟨⟨0⟩⟩) h₀
  have hY : S.obj ⟨⟨1⟩⟩ = Y :=
    congrArg (fun v : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
      (semifreeAlgebras k).Obj => v.obj ⟨⟨0⟩⟩) h₁
  subst hX hY
  exact ⟨_, SSet.Edge.ext (CoherentNerve.eq_ofOrderFunctor_mk₁ S).symm⟩

/-- Every morphism of the homotopy category is the class of a map. -/
theorem exists_classOfHom_eq
    (f : HomotopyCategory.mk (V := (SSet.truncation 2).obj (DGAlgebra k))
        (CoherentNerve.vertexOf X) ⟶ HomotopyCategory.mk (CoherentNerve.vertexOf Y)) :
    ∃ φ : X ⟶ Y, classOfHom φ = f := by
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq (E := DGAlgebra k) f
  obtain ⟨φ, rfl⟩ := exists_edgeOfHom_eq e
  exact ⟨φ, rfl⟩

/-- The class of a composite is the composite of the classes. -/
theorem classOfHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    classOfHom f ≫ classOfHom g = classOfHom (f ≫ g) := by
  have r : SSet.Edge.CompStruct (edgeOfHom X Y f) (edgeOfHom Y Z g) (edgeOfHom X Z (f ≫ g)) := by
    let μ := CoherentNerve.ofNerve (semifreeAlgebras k).Obj
    refine SSet.Edge.CompStruct.mk (μ.app (op ⦋2⦌) (ComposableArrows.mk₂ f g)) ?_ ?_ ?_
    · exact (SSet.δ_naturality_apply μ 2 _).symm.trans
        (congrArg (μ.app (op ⦋1⦌)) (nerve.δ₂_mk₂_eq f g))
    · exact (SSet.δ_naturality_apply μ 0 _).symm.trans
        (congrArg (μ.app (op ⦋1⦌)) (nerve.δ₀_mk₂_eq f g))
    · exact (SSet.δ_naturality_apply μ 1 _).symm.trans
        (congrArg (μ.app (op ⦋1⦌)) (nerve.δ₁_mk₂_eq f g))
  exact HomotopyCategory.homMk_comp_homMk r.toTruncated

omit [Algebra ℚ k] in
/-- The edge of an identity is degenerate. -/
theorem edgeOfHom_id (X : (semifreeAlgebras k).Obj) :
    edgeOfHom X X (𝟙 X) = SSet.Edge.id (CoherentNerve.vertexOf X) :=
  SSet.Edge.ext ((congrArg _ (nerve.σ_zero_nerveEquiv_symm X)).symm.trans
    (SSet.σ_naturality_apply (CoherentNerve.ofNerve (semifreeAlgebras k).Obj) (0 : Fin 1)
      (nerveEquiv.symm X)))

/-- **Two maps have the same class exactly when they are homotopic.** -/
theorem homMk_edgeOfHom_eq_iff (f g : X ⟶ Y) :
    classOfHom g = classOfHom f ↔ ∃ r : (sHom X Y) _⦋1⦌,
      (sHom X Y).δ 1 r = homEquiv' X Y f ∧ (sHom X Y).δ 0 r = homEquiv' X Y g := by
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  refine Iff.trans ?_ (CoherentNerve.exists_two_simplex_iff f g)
  constructor
  · intro h
    obtain ⟨c⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff (edgeOfHom X Y g)
      (SSet.Edge.id (CoherentNerve.vertexOf Y)) (edgeOfHom X Y f)).2
      (((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).trans h)
    exact ⟨c.simplex, c.d₀.trans (congrArg SSet.Edge.edge (edgeOfHom_id Y)).symm, c.d₁, c.d₂⟩
  · rintro ⟨S, h₀, h₁, h₂⟩
    refine Eq.trans ?_ ((InfinityCat.TwoCells.nonempty_compStruct_iff (edgeOfHom X Y g)
      (SSet.Edge.id (CoherentNerve.vertexOf Y)) (edgeOfHom X Y f)).1
      ⟨SSet.Edge.CompStruct.mk S h₂ (h₀.trans (congrArg SSet.Edge.edge (edgeOfHom_id Y))) h₁⟩)
    exact ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).symm

/-- The tensor product of two semifree algebras. -/
abbrev tensorObj (X Y : (semifreeAlgebras k).Obj) : (semifreeAlgebras k).Obj :=
  ⟨CommDGAlgCat.tensor X.1 Y.1, isSemifree_tensor X.2 Y.2⟩

/-- The map out of the first factor. -/
abbrev tensorInl (X Y : (semifreeAlgebras k).Obj) : X ⟶ tensorObj X Y :=
  homOfMap (X := X) (Y := tensorObj X Y) (tensorLeft X.1 Y.1)

/-- The map out of the second factor. -/
abbrev tensorInr (X Y : (semifreeAlgebras k).Obj) : Y ⟶ tensorObj X Y :=
  homOfMap (X := Y) (Y := tensorObj X Y) (tensorRight X.1 Y.1)

/-- **The tensor product is a coproduct in the homotopy category.** -/
theorem existsUnique_tensor_desc (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∃! u : HomotopyCategory.mk (V := (SSet.truncation 2).obj (DGAlgebra k))
        (CoherentNerve.vertexOf (tensorObj X Y)) ⟶
          HomotopyCategory.mk (CoherentNerve.vertexOf Z),
      classOfHom (tensorInl X Y) ≫ u = classOfHom f ∧
        classOfHom (tensorInr X Y) ≫ u = classOfHom g := by
  obtain ⟨f₀, rfl⟩ : ∃ f₀ : X.1 ⟶ Z.1, homOfMap f₀ = f :=
    exists_homOfMap_eq f
  obtain ⟨g₀, rfl⟩ : ∃ g₀ : Y.1 ⟶ Z.1, homOfMap g₀ = g :=
    exists_homOfMap_eq g
  have comp : ∀ {W : (semifreeAlgebras k).Obj} (a : W.1 ⟶ (tensorObj X Y).1)
      (c : (tensorObj X Y).1 ⟶ Z.1),
      classOfHom (homOfMap (X := W) (Y := tensorObj X Y) a) ≫
          classOfHom (homOfMap (X := tensorObj X Y) (Y := Z) c) =
        classOfHom (homOfMap (X := W) (Y := Z) (a ≫ c)) := fun a c =>
    (classOfHom_comp _ _).trans (congrArg classOfHom (homOfMap_comp a c).symm)
  refine ⟨classOfHom (homOfMap (X := tensorObj X Y) (Y := Z) (tensorDesc f₀ g₀)), ⟨?_, ?_⟩, ?_⟩
  · rw [comp, tensorLeft_tensorDesc]
  · rw [comp, tensorRight_tensorDesc]
  rintro u ⟨hu₁, hu₂⟩
  obtain ⟨φ, rfl⟩ := exists_classOfHom_eq u
  obtain ⟨c, rfl⟩ : ∃ c : (tensorObj X Y).1 ⟶ Z.1, homOfMap c = φ :=
    exists_homOfMap_eq φ
  rw [comp] at hu₁ hu₂
  obtain ⟨r₁, hr₁, hr₁'⟩ := (homMk_edgeOfHom_eq_iff _ _).1 hu₁
  obtain ⟨r₂, hr₂, hr₂'⟩ := (homMk_edgeOfHom_eq_iff _ _).1 hu₂
  refine (homMk_edgeOfHom_eq_iff _ _).2 ?_
  let e (A : (semifreeAlgebras k).Obj) (d : SimplexCategoryᵒᵖ) := mapsUnderFormsEquiv A.1 Z.1 d
  let r : (sHom (tensorObj X Y) Z) _⦋1⦌ := (e (tensorObj X Y) _).symm
    (tensorDesc (e X _ r₁) (e Y _ r₂))
  have face : ∀ (i : Fin 2) (c : (tensorObj X Y).1 ⟶ Z.1),
      (sHom X Z).δ i r₁ = homEquiv' X Z (homOfMap (tensorLeft X.1 Y.1 ≫ c)) →
      (sHom Y Z).δ i r₂ = homEquiv' Y Z (homOfMap (tensorRight X.1 Y.1 ≫ c)) →
      (sHom (tensorObj X Y) Z).δ i r = homEquiv' (tensorObj X Y) Z (homOfMap c) := by
    intro i c h₁ h₂
    apply (e (tensorObj X Y) _).injective
    refine (mapsUnderFormsEquiv_map _ _).trans ?_
    simp only [e, r, Equiv.apply_symm_apply]
    refine tensor_hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).symm.trans ?_
      rw [tensorLeft_tensorDesc]
      refine ((mapsUnderFormsEquiv_map (SimplexCategory.δ i).op r₁).symm.trans
        ((congrArg (e X _) h₁).trans (mapsUnderFormsEquiv_homOfMap _))).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (mapsUnderFormsEquiv_homOfMap (X := tensorObj X Y) (Y := Z) c).symm)
    · refine (Category.assoc _ _ _).symm.trans ?_
      rw [tensorRight_tensorDesc]
      refine ((mapsUnderFormsEquiv_map (SimplexCategory.δ i).op r₂).symm.trans
        ((congrArg (e Y _) h₂).trans (mapsUnderFormsEquiv_homOfMap _))).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (mapsUnderFormsEquiv_homOfMap (X := tensorObj X Y) (Y := Z) c).symm)
  refine ⟨r, face 1 _ ?_ ?_, face 0 _ hr₁' hr₂'⟩
  · rw [hr₁, tensorLeft_tensorDesc]
  · rw [hr₂, tensorRight_tensorDesc]

/-- A tensor product of maps commutes with the maps out of the first factors. -/
theorem tensorInl_comp {X' : (semifreeAlgebras k).Obj} (φ : X.1 ⟶ X'.1) :
    classOfHom (tensorInl X Y) ≫
        classOfHom (homOfMap (X := tensorObj X Y) (Y := tensorObj X' Y) (tensorMap φ (𝟙 Y.1))) =
      classOfHom (homOfMap φ) ≫ classOfHom (tensorInl X' Y) := by
  rw [classOfHom_comp, classOfHom_comp]
  refine congrArg classOfHom ((homOfMap_comp _ _).symm.trans ((congrArg homOfMap ?_).trans
    (homOfMap_comp _ _)))
  exact tensorLeft_tensorMap φ (𝟙 Y.1)

/-- A tensor product with an identity commutes with the maps out of the second factor. -/
theorem tensorInr_comp {X' : (semifreeAlgebras k).Obj} (φ : X.1 ⟶ X'.1) :
    classOfHom (tensorInr X Y) ≫
        classOfHom (homOfMap (X := tensorObj X Y) (Y := tensorObj X' Y) (tensorMap φ (𝟙 Y.1))) =
      classOfHom (tensorInr X' Y) := by
  rw [classOfHom_comp]
  refine congrArg classOfHom ((homOfMap_comp _ _).symm.trans (congrArg homOfMap ?_))
  exact (tensorRight_tensorMap φ (𝟙 Y.1)).trans (Category.id_comp _)

end DerivedGeometry

end
