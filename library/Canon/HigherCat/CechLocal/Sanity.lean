import Canon.HigherCat.HomotopyColimit.Sanity
import Canon.AlgebraicTopology.SimplicialSet.Smooth.Sanity
import Canon.AlgebraicTopology.TQFT.Local.MadsenTillmann
import Canon.Lemmas.HigherCat.CechLocalShape
import Canon.Lemmas.HigherCat.CartesianPointSheaf
import Canon.Lemmas.Manifold.CartesianBoxCover

/-!
# Tests of the Čech-local weak equivalences

The objectwise weak equivalences are Čech-local weak equivalences, and so is the augmentation of
the Čech nerve of every good open cover, with the trivial action; for a cover by small boxes this
augmentation is no objectwise weak equivalence. The map from the presheaf of functions with
values in the circle to the point is not one: the homotopy colimit of the circle is not
contractible. The map from the line to the point is not one either, though both have the same
shape. An injectively fibrant ∞-sheaf is a local object, and the localisers are those of the
Čech-local structure of presheaves with values in connective spectra.
-/

namespace CartesianSpace.CechLocalSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherCat HigherCat.BorelHomotopyColimitSanity

/-- A map that is a weak equivalence at every cartesian space is a Čech-local weak
equivalence. -/
theorem cechWeakEquivalences_of_app (G : SSet.{0}) [MonObj G]
    {F F' : CartesianSpaceᵒᵖ ⥤ Mod SSet.{0} G} (φ : F ⟶ F')
    (h : ∀ U, IsEquivariantWeakEquivalence (φ.app U)) : cechWeakEquivalences G φ :=
  cechWeakEquivalences_of_objectwise φ h

/-- Detection on the underlying presheaves: with the trivial action, a Čech-local weak equivalence
is a map of simplicial presheaves that is one. -/
theorem of_localWeakEquivalences (G : SSet.{0}) [GrpObj G]
    {A B : CartesianSpaceᵒᵖ ⥤ SSet.{0}} (α : A ⟶ B)
    (h : ∀ Z, SimplicialPresheaf.IsLocal (MorphismProperty.ofHoms
      fun p : Σ V : CartesianSpace, {S // S ∈ goodOpenCover.coverings V} =>
        Presheaf.cechNerveAugmentation fun i : p.2.1.uncurry => i.1.2) Z →
      SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp α Z)) :
    cechWeakEquivalences G (Functor.whiskerRight α (trivialModFunctor G)) :=
  h

/-- The augmentation of the Čech nerve of a good open cover, with the trivial action, is a
Čech-local weak equivalence. -/
theorem cechWeakEquivalences_augmentation (G : SSet.{0}) [GrpObj G] {V : CartesianSpace}
    {R : Presieve V} (hR : R ∈ goodOpenCover.coverings V) :
    cechWeakEquivalences G (Functor.whiskerRight
      (Presheaf.cechNerveAugmentation fun i : R.uncurry => i.1.2) (trivialModFunctor G)) :=
  of_localWeakEquivalences G (Presheaf.cechNerveAugmentation fun i : R.uncurry => i.1.2)
    fun _ hZ => hZ.2 _ (MorphismProperty.ofHoms.mk
      (⟨V, R, hR⟩ : Σ V : CartesianSpace, {S // S ∈ goodOpenCover.coverings V}))

/-- The augmentation of the Čech nerve of a good open cover is a Čech-local weak equivalence with
every action given functorially on simplicial sets. -/
theorem cechWeakEquivalences_augmentation_of_functor (G : SSet.{0}) [MonObj G]
    (T : SSet.{0} ⥤ Mod SSet.{0} G) (hT : T ⋙ Mod.forget G = 𝟭 SSet.{0}) {V : CartesianSpace}
    {R : Presieve V} (hR : R ∈ goodOpenCover.coverings V) :
    cechWeakEquivalences G (Functor.whiskerRight
      (Presheaf.cechNerveAugmentation fun i : R.uncurry => i.1.2) T) := by
  let α := Presheaf.cechNerveAugmentation fun i : R.uncurry => i.1.2
  intro Z hZ
  have h : SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp α Z) :=
    hZ.2 _ (MorphismProperty.ofHoms.mk
      (⟨V, R, hR⟩ : Σ V : CartesianSpace, {S // S ∈ goodOpenCover.coverings V}))
  have key : ∀ S : SSet.{0} ⥤ SSet.{0}, S = 𝟭 SSet.{0} →
      SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp
        (Functor.whiskerRight α S) Z) := by
    rintro S rfl
    exact h
  exact key (T ⋙ Mod.forget G) hT

/-- The Čech nerve of the cover of the line by small boxes has no simplex over the identity, so
its augmentation, a Čech-local weak equivalence, is not an objectwise one. -/
theorem exists_not_objectwise (G : SSet.{0}) [GrpObj G] :
    ∃ (F F' : CartesianSpaceᵒᵖ ⥤ Mod SSet.{0} G) (φ : F ⟶ F'),
      cechWeakEquivalences G φ ∧ ∃ U, ¬ IsEquivariantWeakEquivalence (φ.app U) := by
  obtain ⟨V, R, hR, hid⟩ := BoxCover.exists_mem_goodOpenCover_not_id
  refine ⟨_, _, _, cechWeakEquivalences_augmentation G hR, op V, fun h => ?_⟩
  let a : (Presheaf.cechNerve fun i : R.uncurry => i.1.2).obj (op V) ⟶
      discrete.obj (V ⟶ V) :=
    (Presheaf.cechNerveAugmentation fun i : R.uncurry => i.1.2).app (op V)
  have h' : IsWeakEquivalence a := h
  have hK : SSet.KanComplex (discrete.obj Bool) := inferInstance
  let c : discrete.obj (V ⟶ V) ⟶ discrete.obj Bool :=
    discrete.map (↾fun _ => true)
  classical
  let d : discrete.obj (V ⟶ V) ⟶ discrete.obj Bool :=
    discrete.map (↾fun g => decide (g ≠ 𝟙 V))
  have e : a ≫ c = a ≫ d := by
    ext k x
    obtain ⟨p, rfl⟩ := (Presheaf.CechSanity.simplex_bijective _ V k.unop.len).2 x
    change true = decide (a.app k _ ≠ 𝟙 V)
    refine (decide_eq_true ?_).symm
    intro heq
    have := (Presheaf.CechSanity.cechNerveAugmentation_simplex
      (fun i : R.uncurry => i.1.2) p 0).symm.trans heq
    exact hid ⟨_, (p.1 0).2, _, (p.1 0).1.2, this⟩
  have := (h' (discrete.obj Bool)).1 (a₁ := HomotopyClass.mk c) (a₂ := HomotopyClass.mk d)
    (congrArg HomotopyClass.mk e)
  have hv := congrArg (fun f : discrete.obj (V ⟶ V) ⟶ discrete.obj Bool => f.app (op ⦋0⦌) (𝟙 V))
    (eq_of_homotopyClass_mk_eq_discrete this)
  simp [c, d] at hv

/-- The map from the presheaf of smooth functions with values in the circle to the point is not a
Čech-local weak equivalence. -/
theorem not_cechWeakEquivalences_circle (d : ℕ)
    (φ : circle ⋙ Functor.const SimplexCategoryᵒᵖ ⋙ trivialModFunctor (singGL d) ⟶
      (Functor.const CartesianSpaceᵒᵖ).obj (trivialMod (singGL d) (𝟙_ SSet.{0}))) :
    ¬ cechWeakEquivalences (singGL d) φ := fun h => by
  refine (borel_circle d).1 ?_
  have hw : IsWeakEquivalence _ := isWeakEquivalence_borelHomotopyColimit_map_of_cech h
  rw [toUnit_unique (toUnit _)
    (((borelHomotopyColimit CartesianSpaceᵒᵖ (singGL d)).map φ).hom ≫ toUnit _)]
  refine hw.comp ?_
  rw [toUnit_unique (toUnit _) (borelToConst (singGL d) (trivialMod (singGL d) (𝟙_ SSet.{0})) ≫
    toUnit _)]
  refine (borel_const d _).2.comp ?_
  exact (congrArg IsWeakEquivalence (toUnit_unique (toUnit (𝟙_ SSet.{0})) (𝟙 _))).mpr
    (isWeakEquivalence_id _)

/-- Some map is no Čech-local weak equivalence. -/
theorem exists_not_cechWeakEquivalences (d : ℕ) :
    ∃ (F F' : CartesianSpaceᵒᵖ ⥤ Mod SSet.{0} (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.GeneralLinearGroup (Fin d) ℝ))) (φ : F ⟶ F'),
      ¬ cechWeakEquivalences (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.GeneralLinearGroup (Fin d) ℝ)) φ := by
  refine ⟨circle ⋙ Functor.const SimplexCategoryᵒᵖ ⋙ trivialModFunctor (singGL d),
    (Functor.const CartesianSpaceᵒᵖ).obj (trivialMod (singGL d) (𝟙_ SSet.{0})),
    { app := fun U => Mod.Hom.mk' (M := (circle ⋙ Functor.const SimplexCategoryᵒᵖ ⋙
          trivialModFunctor (singGL d)).obj U)
        (N := trivialMod (singGL d) (𝟙_ SSet.{0})) (toUnit _) (toUnit_unique _ _)
      naturality := fun U U' f => Mod.hom_ext _ _ (toUnit_unique _ _) }, ?_⟩
  exact not_cechWeakEquivalences_circle d _

/-- The map from the line to the point is no Čech-local weak equivalence, with any action given
functorially on simplicial sets: the functions on the points with two values are a sheaf that
separates them. -/
theorem not_cechWeakEquivalences_lineToPoint (G : SSet.{0}) [MonObj G]
    (T : SSet.{0} ⥤ Mod SSet.{0} G) (hT : T ⋙ Mod.forget G = 𝟭 SSet.{0}) :
    ¬ cechWeakEquivalences G (Functor.whiskerRight (Functor.whiskerRight
      (yoneda.map (X := euclideanSpace 1) (Y := euclideanSpace 0)
        ⟨fun _ => ⟨0, trivial⟩, contMDiff_const⟩)
      (Functor.const SimplexCategoryᵒᵖ)) T) := fun h => by
  have key : ∀ S : SSet.{0} ⥤ SSet.{0}, S = 𝟭 SSet.{0} → ∀ {A B : CartesianSpaceᵒᵖ ⥤ SSet.{0}}
      (α : A ⟶ B) (Z : CartesianSpaceᵒᵖ ⥤ SSet.{0}),
      SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp (Functor.whiskerRight α S) Z) →
        SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp α Z) := by
    rintro S rfl A B α Z hα
    exact hα
  exact not_localWeakEquivalences_toPoint _ le_rfl fun Z hZ =>
    key (T ⋙ Mod.forget G) hT _ Z (h Z hZ)

/-- The map from the line to the point is inverted by the Borel homotopy colimit and is no
Čech-local weak equivalence: these are fewer than the equivalences of shapes. -/
theorem exists_borel_inverted_not_cechWeakEquivalences (d : ℕ) :
    ∃ (F F' : CartesianSpaceᵒᵖ ⥤ Mod SSet.{0} (singGL d)) (φ : F ⟶ F'),
      IsEquivariantWeakEquivalence
          ((borelHomotopyColimit CartesianSpaceᵒᵖ (singGL d)).map φ) ∧
        ¬ cechWeakEquivalences (singGL d) φ := by
  let φ := Functor.whiskerRight (Functor.whiskerRight
    (yoneda.map (X := euclideanSpace 1) (Y := euclideanSpace 0)
        ⟨fun _ => ⟨0, trivial⟩, contMDiff_const⟩)
    (Functor.const SimplexCategoryᵒᵖ)) (trivialModFunctor (singGL d))
  refine ⟨_, _, φ, ?_,
    not_cechWeakEquivalences_lineToPoint (singGL d) (trivialModFunctor (singGL d)) rfl⟩
  have h : IsWeakEquivalence (((borelHomotopyColimit CartesianSpaceᵒᵖ (singGL d)).map φ).hom ≫
      toUnit _) := by
    rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]
    exact borel_yoneda d (euclideanSpace 1)
  exact IsWeakEquivalence.of_comp_right (borel_yoneda d (euclideanSpace 0)) h

/-- A presheaf that is injectively fibrant and an ∞-sheaf for good open covers is a local object
for the Čech-local weak equivalences. -/
theorem cechWeakEquivalences_precomp_of_isInfinitySheaf {G : SSet.{0}} [MonObj G]
    {F F' : CartesianSpaceᵒᵖ ⥤ Mod SSet.{0} G} {φ : F ⟶ F'} (hφ : cechWeakEquivalences G φ)
    {Z : CartesianSpaceᵒᵖ ⥤ SSet.{0}}
    (hZ : SimplicialPresheaf.injectiveFibrations _ (terminal.from Z))
    (h : SimplicialPresheaf.IsInfinitySheaf goodOpenCover Z) :
    SSet.weakEquivalences
      (SimplicialPresheaf.mappingSpacePrecomp (Functor.whiskerRight φ (Mod.forget G)) Z) :=
  hφ Z ⟨hZ, fun _ _ _ ⟨p⟩ => h Z (𝟙 Z)
    (fun j => (SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence _).2
      (isWeakEquivalence_id (Z.obj j))) hZ p.1 p.2.1 p.2.2⟩

/-- The Čech-local weak equivalences are detected by the localisers of the Čech-local structure
of presheaves with values in connective spectra. -/
theorem cechWeakEquivalences_iff_cartCechLocalizers {G : SSet.{0}} [MonObj G]
    {F F' : CartesianSpaceᵒᵖ ⥤ Mod SSet.{0} G} (φ : F ⟶ F') :
    cechWeakEquivalences G φ ↔
      SimplicialPresheaf.localWeakEquivalences SSet.SymmetricSpectrum.cartCechLocalizers
        (Functor.whiskerRight φ (Mod.forget G)) :=
  Iff.rfl

end CartesianSpace.CechLocalSanity
