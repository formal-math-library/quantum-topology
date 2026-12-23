import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLane.Chains

/-!
# The space of a complex represents cohomology

The homotopy classes of maps from a simplicial set `X` to the simplicial set of a complex `I` are
the morphisms from the chains of `X` to `I` in the derived category of abelian groups.  So a
morphism of the derived category between two complexes gives a map between their simplicial sets,
which is unique up to homotopy.

## Main definitions and results

* `ComplementaryLemmas.EilenbergMacLane.toDerived`: the morphism of a map of simplicial sets, with
  `toDerived_surjective` and `toDerived_eq_iff`.
* `ComplementaryLemmas.EilenbergMacLane.spaceMap`: the map of a morphism.
-/

universe w

open CategoryTheory Limits Simplicial

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

variable [HasDerivedCategory.{w} AddCommGrpCat.{0}]

section Projective

variable {K L : CochainComplex AddCommGrpCat.{0} ℤ} [K.IsKProjective]

/-- Morphisms in the derived category out of a K-projective complex come from maps of
complexes. -/
theorem Q_map_surjective (φ : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) :
    ∃ f : K ⟶ L, DerivedCategory.Q.map f = φ := by
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K
    ((HomotopyCategory.quotient _ _).obj L)).surjective
      ((DerivedCategory.quotientCompQhIso _).hom.app K ≫ φ ≫
        (DerivedCategory.quotientCompQhIso _).inv.app L)
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  refine ⟨f, ?_⟩
  rw [← cancel_mono ((DerivedCategory.quotientCompQhIso AddCommGrpCat.{0}).inv.app L),
    DerivedCategory.quotientCompQhIso_inv_naturality, hg, Iso.inv_hom_id_app_assoc]

/-- Maps of complexes out of a K-projective complex that are equal in the derived category are
homotopic. -/
theorem Q_map_eq_iff (f g : K ⟶ L) :
    DerivedCategory.Q.map f = DerivedCategory.Q.map g ↔ Nonempty (Homotopy f g) := by
  refine ⟨fun h => ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩, fun ⟨h⟩ => ?_⟩
  · refine (CochainComplex.IsKProjective.Qh_map_bijective K _).injective ?_
    rw [← cancel_epi ((DerivedCategory.quotientCompQhIso AddCommGrpCat.{0}).inv.app K),
      ← DerivedCategory.quotientCompQhIso_inv_naturality,
      ← DerivedCategory.quotientCompQhIso_inv_naturality, h]
  · rw [← cancel_mono ((DerivedCategory.quotientCompQhIso AddCommGrpCat.{0}).inv.app L),
      DerivedCategory.quotientCompQhIso_inv_naturality,
      DerivedCategory.quotientCompQhIso_inv_naturality, HomotopyCategory.eq_of_homotopy _ _ h]

end Projective

/-! ### Maps to the simplicial set of a complex -/

section ToDerived

variable {X Y : SSet.{0}} {I J : CochainComplex AddCommGrpCat.{0} ℤ}

/-- The morphism from the chains of `X` to `I` of a map from `X` to the simplicial set of `I`. -/
def toDerived (f : X ⟶ space.obj I) :
    DerivedCategory.Q.obj (chains.obj X) ⟶ DerivedCategory.Q.obj I :=
  DerivedCategory.Q.map ((adj.homEquiv X I).symm f)

/-- Every morphism from the chains of `X` to `I` is that of a map to the simplicial set of `I`. -/
theorem toDerived_surjective (φ : DerivedCategory.Q.obj (chains.obj X) ⟶ DerivedCategory.Q.obj I) :
    ∃ f : X ⟶ space.obj I, toDerived f = φ := by
  obtain ⟨f, hf⟩ := Q_map_surjective φ
  exact ⟨adj.homEquiv X I f, by rw [toDerived, Equiv.symm_apply_apply, hf]⟩

/-- Maps to the simplicial set of `I` are homotopic exactly when their morphisms are equal. -/
theorem toDerived_eq_iff (f g : X ⟶ space.obj I) :
    toDerived f = toDerived g ↔ Nonempty (SSet.Homotopy f g) := by
  rw [toDerived, toDerived, Q_map_eq_iff, ← nonempty_homotopy_iff, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- The morphism of a composite with a map of simplicial sets. -/
theorem toDerived_comp (h : X ⟶ Y) (f : Y ⟶ space.obj I) :
    toDerived (h ≫ f) = DerivedCategory.Q.map (chains.map h) ≫ toDerived f :=
  (congrArg DerivedCategory.Q.map (adj.homEquiv_naturality_left_symm h f)).trans
    (DerivedCategory.Q.map_comp _ _)

/-- The morphism of a composite with the map of a map of complexes. -/
theorem toDerived_comp_space_map (f : X ⟶ space.obj I) (g : I ⟶ J) :
    toDerived (f ≫ space.map g) = toDerived f ≫ DerivedCategory.Q.map g :=
  (congrArg DerivedCategory.Q.map (adj.homEquiv_naturality_right_symm f g)).trans
    (DerivedCategory.Q.map_comp _ _)

/-- The map between the simplicial sets of two complexes of a morphism of the derived category. -/
def spaceMap (φ : DerivedCategory.Q.obj I ⟶ DerivedCategory.Q.obj J) :
    space.obj I ⟶ space.obj J :=
  (toDerived_surjective (toDerived (𝟙 (space.obj I)) ≫ φ)).choose

/-- Composition with the map of a morphism is composition with the morphism. -/
theorem toDerived_comp_spaceMap (f : X ⟶ space.obj I)
    (φ : DerivedCategory.Q.obj I ⟶ DerivedCategory.Q.obj J) :
    toDerived (f ≫ spaceMap φ) = toDerived f ≫ φ := by
  have h : toDerived (spaceMap φ) = toDerived (𝟙 (space.obj I)) ≫ φ :=
    (toDerived_surjective (toDerived (𝟙 (space.obj I)) ≫ φ)).choose_spec
  rw [toDerived_comp, h, ← Category.assoc, ← toDerived_comp, Category.comp_id]

end ToDerived

end ComplementaryLemmas.EilenbergMacLane
