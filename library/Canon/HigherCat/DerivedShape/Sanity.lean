import Canon.HigherCat.CechLocal.Sanity
import Canon.HigherCat.DerivedShape
import Canon.HigherCat.HomotopyColimit.Sanity
import Canon.Lemmas.HigherCat.CechLocalShape
import Canon.Lemmas.HigherCat.EquivariantHomotopyCategory
import Canon.Lemmas.HigherCat.LeftDerivedShape

/-!
# Tests of the left derived shape functor

The left derived shape functor is computed by the Borel homotopy colimit over cartesian spaces.
It takes constant presheaves to their values, naturally, and the presheaves represented by
cartesian spaces and the Čech nerves of their good open covers to the point. A map to the point
in the homotopy category comes from a weakly contractible space, so the presheaf of functions
with values in the circle does not go to the point, although its shape does: the derived functor
is not the shape functor on the homotopy category.
-/

namespace CartesianSpace.DerivedShapeSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherCat HigherCat.BorelHomotopyColimitSanity

noncomputable section

/-- The image of a presheaf in the Čech-local homotopy category. -/
abbrev toHoPresheaf (d : ℕ) :
    (CartesianSpaceᵒᵖ ⥤ Mod SSet.{0} (singGL d)) ⥤
      (cechWeakEquivalences (singGL d)).Localization :=
  (cechWeakEquivalences (singGL d)).Q

/-- The maps of simplicial sets with an action that are weak equivalences. -/
abbrev hoSpaceWeakEquivalences (d : ℕ) : MorphismProperty (Mod SSet.{0} (singGL d)) :=
  MorphismProperty.inverseImage (fun _ _ f => IsWeakEquivalence f) (Mod.forget (singGL d))

/-- The image of a simplicial set with an action in the homotopy category. -/
abbrev toHoSpace (d : ℕ) :
    Mod SSet.{0} (singGL d) ⥤ (hoSpaceWeakEquivalences d).Localization :=
  (hoSpaceWeakEquivalences d).Q

/-- The point with the trivial action, in the homotopy category. -/
abbrev hoPoint (d : ℕ) : (hoSpaceWeakEquivalences d).Localization :=
  (toHoSpace d).obj (trivialMod (singGL d) (𝟙_ SSet.{0}))

/-- The left derived shape of a presheaf is its Borel homotopy colimit. -/
theorem nonempty_iso_borel (d : ℕ) (F : CartesianSpaceᵒᵖ ⥤ Mod SSet.{0} (singGL d)) :
    Nonempty ((leftDerivedShape d).obj ((toHoPresheaf d).obj F) ≅
      (toHoSpace d).obj ((borelHomotopyColimit CartesianSpaceᵒᵖ (singGL d)).obj F)) :=
  (nonempty_Q_comp_leftDerivedShape_iso d).map fun e => e.app F

/-- A weakly contractible simplicial set with an action is the point in the homotopy category. -/
theorem nonempty_iso_hoPoint {d : ℕ} (X : Mod SSet.{0} (singGL d))
    (h : IsWeakEquivalence (toUnit X.X)) : Nonempty ((toHoSpace d).obj X ≅ hoPoint d) := by
  let f : X ⟶ trivialMod (singGL d) (𝟙_ SSet.{0}) :=
    Mod.Hom.mk' (M := X) (N := trivialMod (singGL d) (𝟙_ SSet.{0})) (toUnit X.X)
      (toUnit_unique _ _)
  have : IsIso ((toHoSpace d).map f) :=
    Localization.inverts (toHoSpace d) (hoSpaceWeakEquivalences d) f h
  exact ⟨asIso ((toHoSpace d).map f)⟩

/-! ### Values -/

/-- On the constant presheaves the left derived shape is the value, naturally in the value. -/
theorem nonempty_const_iso (d : ℕ) :
    Nonempty ((Functor.const CartesianSpaceᵒᵖ ⋙ toHoPresheaf d) ⋙ leftDerivedShape d ≅
      toHoSpace d) := by
  obtain ⟨e⟩ := nonempty_Q_comp_leftDerivedShape_iso d
  have : ∀ K, IsIso ((toHoSpace d).map (shapeToConst d K)) := fun K =>
    Localization.inverts (toHoSpace d) (hoSpaceWeakEquivalences d) _
      (isWeakEquivalence_shapeToConst d K)
  refine ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e ≪≫
    NatIso.ofComponents (fun K => asIso ((toHoSpace d).map (shapeToConst d K))) ?_⟩
  intro K K' f
  refine ((toHoSpace d).map_comp _ _).symm.trans ?_
  exact (congrArg (toHoSpace d).map (map_const_shapeToConst d f)).trans ((toHoSpace d).map_comp _ _)

/-- The left derived shape of the general linear group, as a constant presheaf, is the group acting
on itself. -/
theorem nonempty_iso_regular (d : ℕ) :
    Nonempty ((leftDerivedShape d).obj ((toHoPresheaf d).obj
      ((Functor.const CartesianSpaceᵒᵖ).obj (Mod.regular (singGL d)))) ≅
        (toHoSpace d).obj (Mod.regular (singGL d))) :=
  (nonempty_const_iso d).map fun e => e.app _

/-- The left derived shape of a cartesian space is the point. -/
theorem nonempty_iso_yoneda (d : ℕ) (U : CartesianSpace) :
    Nonempty ((leftDerivedShape d).obj ((toHoPresheaf d).obj
      (yoneda.obj U ⋙ Functor.const SimplexCategoryᵒᵖ ⋙ trivialModFunctor (singGL d))) ≅
        hoPoint d) := by
  obtain ⟨e⟩ := nonempty_iso_borel d
    (yoneda.obj U ⋙ Functor.const SimplexCategoryᵒᵖ ⋙ trivialModFunctor (singGL d))
  exact (nonempty_iso_hoPoint _ (borel_yoneda d U)).map fun e' => e ≪≫ e'

/-- The left derived shape of a cell, a cartesian space times a simplicial set with an action, is
this simplicial set. -/
theorem nonempty_iso_cell (d : ℕ) (U : CartesianSpace) (K : Mod SSet.{0} (singGL d)) :
    Nonempty ((leftDerivedShape d).obj ((toHoPresheaf d).obj (cell (singGL d) U K)) ≅
      (toHoSpace d).obj K) := by
  obtain ⟨e⟩ := nonempty_iso_borel d (cell (singGL d) U K)
  let f : (borelHomotopyColimit CartesianSpaceᵒᵖ (singGL d)).obj (cell (singGL d) U K) ⟶ K :=
    Mod.Hom.mk' (cellToValue (singGL d) U K) (cellToValue_spec (singGL d) U K).1.smul_hom
  have : IsIso ((toHoSpace d).map f) :=
    Localization.inverts (toHoSpace d) (hoSpaceWeakEquivalences d) _
      (cellToValue_spec (singGL d) U K).2
  exact ⟨e ≪≫ asIso ((toHoSpace d).map f)⟩

/-- The left derived shape of the Čech nerve of a good open cover is the point. -/
theorem nonempty_iso_cechNerve (d : ℕ) {V : CartesianSpace} {R : Presieve V}
    (hR : R ∈ goodOpenCover.coverings V) :
    Nonempty ((leftDerivedShape d).obj ((toHoPresheaf d).obj
      (Presheaf.cechNerve (fun i : R.uncurry => i.1.2) ⋙ trivialModFunctor (singGL d))) ≅
        hoPoint d) := by
  have : IsIso ((toHoPresheaf d).map (Functor.whiskerRight
      (Presheaf.cechNerveAugmentation fun i : R.uncurry => i.1.2)
        (trivialModFunctor (singGL d)))) :=
    Localization.inverts (toHoPresheaf d) (cechWeakEquivalences (singGL d)) _
      (CechLocalSanity.cechWeakEquivalences_augmentation (singGL d) hR)
  exact (nonempty_iso_yoneda d V).map fun e =>
    (leftDerivedShape d).mapIso (asIso ((toHoPresheaf d).map (Functor.whiskerRight
      (Presheaf.cechNerveAugmentation fun i : R.uncurry => i.1.2)
        (trivialModFunctor (singGL d))))) ≪≫ e

/-! ### The derived functor and the functor -/

/-- The left derived shape functor is a left derived functor of the shape functor. -/
theorem exists_isLeftDerivedFunctor (d : ℕ)
    {B : (CartesianSpaceᵒᵖ ⥤ Mod SSet.{0} (singGL d)) ⥤ Mod SSet.{0} (singGL d)}
    (adj : B ⊣ Functor.const CartesianSpaceᵒᵖ) :
    ∃ α : toHoPresheaf d ⋙ leftDerivedShape d ⟶ B ⋙ toHoSpace d,
      (leftDerivedShape d).IsLeftDerivedFunctor α (cechWeakEquivalences (singGL d)) := by
  have := borelHomotopyColimit.isRightAdjoint_const (J := CartesianSpaceᵒᵖ) (singGL d)
  have := hasLeftDerivedFunctor_shape (singGL d)
  let B₀ := (Functor.const CartesianSpaceᵒᵖ : Mod SSet.{0} (singGL d) ⥤ _).leftAdjoint
  let u : B₀ ≅ B := (Adjunction.ofIsRightAdjoint _).leftAdjointUniq adj
  have : (B₀ ⋙ toHoSpace d).HasLeftDerivedFunctor (cechWeakEquivalences (singGL d)) :=
    hasLeftDerivedFunctor_shape (singGL d)
  let α₀ : toHoPresheaf d ⋙ leftDerivedShape d ⟶ B₀ ⋙ toHoSpace d :=
    (B₀ ⋙ toHoSpace d).totalLeftDerivedCounit (toHoPresheaf d) (cechWeakEquivalences (singGL d))
  refine ⟨α₀ ≫ Functor.whiskerRight u.hom (toHoSpace d), ?_⟩
  have : (leftDerivedShape d).IsLeftDerivedFunctor α₀ (cechWeakEquivalences (singGL d)) :=
    inferInstanceAs (((B₀ ⋙ toHoSpace d).totalLeftDerived (toHoPresheaf d)
      (cechWeakEquivalences (singGL d))).IsLeftDerivedFunctor α₀ (cechWeakEquivalences (singGL d)))
  refine (Functor.isLeftDerivedFunctor_iff_isRightKanExtension _ _ _).2 ?_
  replace this := (Functor.isLeftDerivedFunctor_iff_isRightKanExtension _ _ _).1 this
  exact (Functor.isRightKanExtension_iff_of_iso₂ α₀ (α₀ ≫ Functor.whiskerRight u.hom (toHoSpace d))
    (Functor.isoWhiskerRight u (toHoSpace d)) (Iso.refl _) (by simp)).1 this

/-- The left derived shape of the circle is not the point, although its shape is. -/
theorem circle_spec (d : ℕ) :
    IsEmpty ((leftDerivedShape d).obj ((toHoPresheaf d).obj
      (circle ⋙ Functor.const SimplexCategoryᵒᵖ ⋙ trivialModFunctor (singGL d))) ≅ hoPoint d) ∧
      IsWeakEquivalence (toUnit (colimit
        ((circle ⋙ Functor.const SimplexCategoryᵒᵖ ⋙ trivialModFunctor (singGL d)) ⋙
          Mod.forget (singGL d)))) := by
  refine ⟨⟨fun i => (borel_circle d).1 ?_⟩, (borel_circle d).2⟩
  obtain ⟨e⟩ := nonempty_iso_borel d
    (circle ⋙ Functor.const SimplexCategoryᵒᵖ ⋙ trivialModFunctor (singGL d))
  have j := e.symm ≪≫ i
  exact isWeakEquivalence_toUnit_of_localization_iso _ _ j

/-- The left derived shape functor is not the shape functor followed by the localisation. -/
theorem isEmpty_iso_shape (d : ℕ)
    {B : (CartesianSpaceᵒᵖ ⥤ Mod SSet.{0} (singGL d)) ⥤ Mod SSet.{0} (singGL d)}
    (adj : B ⊣ Functor.const CartesianSpaceᵒᵖ) :
    IsEmpty (toHoPresheaf d ⋙ leftDerivedShape d ≅ B ⋙ toHoSpace d) := by
  refine ⟨fun u => ?_⟩
  let F := circle ⋙ Functor.const SimplexCategoryᵒᵖ ⋙ trivialModFunctor (singGL d)
  let C := borelHomotopyColimit.colimitMod (singGL d) F
  let a := borelHomotopyColimit.colimitModHomEquiv (singGL d) F
  let f : C ⟶ B.obj F := (a _).symm (adj.unit.app F)
  let g : B.obj F ⟶ C := (adj.homEquiv F C).symm ((a C) (𝟙 C))
  have hgf : g ≫ f = 𝟙 _ := (adj.homEquiv F _).injective <| by
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, adj.homEquiv_id]
    refine Eq.trans ?_ ((a _).apply_symm_apply (adj.unit.app F))
    ext j : 2
    exact congrArg (· ≫ f) (Category.comp_id (borelHomotopyColimit.ιMod (singGL d) F j))
  have hfg : f ≫ g = 𝟙 _ := (a C).injective <| by
    have h : a C (f ≫ g) = a _ f ≫ (Functor.const CartesianSpaceᵒᵖ).map g := by
      ext j : 2
      exact (Category.assoc _ _ _).symm
    rw [h, Equiv.apply_symm_apply]
    exact (adj.homEquiv_unit F C g).symm.trans ((adj.homEquiv F C).apply_symm_apply _)
  obtain ⟨e⟩ := nonempty_iso_hoPoint C (borel_circle d).2
  exact (circle_spec d).1.false (u.app F ≪≫ (toHoSpace d).mapIso ⟨g, f, hgf, hfg⟩ ≪≫ e)

end

end CartesianSpace.DerivedShapeSanity
