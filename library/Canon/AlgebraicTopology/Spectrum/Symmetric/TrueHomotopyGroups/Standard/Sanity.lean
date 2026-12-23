import Canon.AlgebraicTopology.Spectrum.Symmetric.TrueHomotopyGroups.Standard
import Mathlib.Algebra.Homology.ShortComplex.Ab

open CategoryTheory

universe u

namespace SymmetricSpectrum.Sanity.Standard

/-- The trivial group in `AddCommGrpCat.{u}`. -/
abbrev pt : AddCommGrpCat.{u} := AddCommGrpCat.of PUnit

/-- Two maps into the trivial group agree. -/
theorem hom_pt_ext {A : AddCommGrpCat.{u}} (f g : A ⟶ pt.{u}) : f = g :=
  AddCommGrpCat.ext fun _ => Subsingleton.elim _ _

/-- Two maps between trivial groups form an exact sequence. -/
theorem exact₂_pt (a b : pt.{u} ⟶ pt.{u}) : (ComposableArrows.mk₂ a b).Exact :=
  ComposableArrows.exact₂_mk _ (hom_pt_ext _ _)
    ((ShortComplex.ab_exact_iff _).2 fun _ _ => ⟨0, Subsingleton.elim (α := PUnit) _ _⟩)

/-- Four maps between trivial groups form an exact sequence. -/
theorem exact₄_pt (a b c d : pt.{u} ⟶ pt.{u}) : (ComposableArrows.mk₄ a b c d).Exact :=
  ComposableArrows.exact_of_δ₀ (exact₂_pt a b)
    (ComposableArrows.exact_of_δ₀ (exact₂_pt b c) (exact₂_pt c d))

/-- The unique morphism `X → ∗` to the trivial spectrum (levelwise the map to the point). -/
def toTrivial (X : SSet.SymmetricSpectrum.{u}) : X ⟶ SSet.SymmetricSpectrum.trivial.{u} where
  app _ := CartesianMonoidalCategory.toUnit _
  base _ := CartesianMonoidalCategory.toUnit_unique _ _
  act _ _ := CartesianMonoidalCategory.toUnit_unique _ _
  σ _ := CartesianMonoidalCategory.toUnit_unique _ _

/-- Two morphisms into the trivial spectrum agree. -/
theorem toTrivial_unique {X : SSet.SymmetricSpectrum.{u}}
    (f g : X ⟶ SSet.SymmetricSpectrum.trivial.{u}) : f = g :=
  SSet.SymmetricSpectrum.Hom.ext (funext fun _ => CartesianMonoidalCategory.toUnit_unique _ _)

/-- Two morphisms out of the trivial spectrum agree: each is the basepoint at every level. -/
theorem fromTrivial_unique {X : SSet.SymmetricSpectrum.{u}}
    (f g : SSet.SymmetricSpectrum.trivial.{u} ⟶ X) : f = g :=
  SSet.SymmetricSpectrum.Hom.ext (funext fun n =>
    ((Category.id_comp _).symm.trans (SSet.SymmetricSpectrum.Hom.base f n)).trans
      ((Category.id_comp _).symm.trans (SSet.SymmetricSpectrum.Hom.base g n)).symm)

/-- The degenerate setting on symmetric spectra of simplicial sets: the naive groups are the
trivial group, every map is a stable equivalence, every spectrum an Ω-spectrum,
`Q = S¹ ∧ − = Ω = 𝟭`, and the free spectra, the sphere, fibres and cones are the trivial
spectrum. -/
def degenerateSetting :
    SymmetricSpectrum.HomotopySetting.{u} SSet.SymmetricSpectrum.{u} where
  naive _ := (Functor.const _).obj pt
  stableEquivalence := fun _ _ _ => True
  IsOmegaSpectrum _ := True
  hasTwoOutOfThreeProperty := inferInstanceAs (⊤ : MorphismProperty _).HasTwoOutOfThreeProperty
  stableEquivalence_of_isIso_naive _ _ := trivial
  Q := 𝟭 _
  η := 𝟙 _
  isOmegaSpectrum_Q _ := trivial
  stableEquivalence_η _ := trivial
  stableEquivalence_Q _ _ := trivial
  isIso_naive _ _ _ _ _ _ _ := inferInstanceAs (IsIso (𝟙 pt))
  susp := 𝟭 _
  loop := 𝟭 _
  adj := Adjunction.id
  stableEquivalence_susp _ _ := trivial
  stableEquivalence_loop _ _ := trivial
  stableEquivalence_unit _ := trivial
  isOmegaSpectrum_loop _ := trivial
  naiveSusp _ := 𝟙 _
  naiveLoop _ := Iso.refl _
  naiveSusp_comp_naiveLoop_inv_app _ _ := hom_pt_ext _ _
  free _ _ := SSet.SymmetricSpectrum.trivial
  freeClass _ _ _ _ := 0
  freeClass_comp _ _ _ _ _ _ := Subsingleton.elim (α := PUnit) _ _
  freeClass_surjective _ _ X _ _ :=
    ⟨SSet.SymmetricSpectrum.fromTrivial X, Subsingleton.elim (α := PUnit) _ _⟩
  sphere := SSet.SymmetricSpectrum.trivial
  sphereIso := Iso.refl _
  fiber := (Functor.const _).obj SSet.SymmetricSpectrum.trivial
  fiberIncl := { app := fun _ => toTrivial _, naturality := fun _ _ _ => toTrivial_unique _ _ }
  fiberProj := { app := fun _ => SSet.SymmetricSpectrum.fromTrivial _,
                 naturality := fun _ _ _ => fromTrivial_unique _ _ }
  exact_naive_fiber _ _ _ _ := exact₄_pt _ _ _ _
  stableEquivalence_fiber_map _ _ _ := trivial
  isOmegaSpectrum_fiber _ _ := trivial
  cone := (Functor.const _).obj SSet.SymmetricSpectrum.trivial
  coneIncl := { app := fun _ => toTrivial _, naturality := fun _ _ _ => toTrivial_unique _ _ }
  coneProj := { app := fun _ => SSet.SymmetricSpectrum.fromTrivial _,
                naturality := fun _ _ _ => fromTrivial_unique _ _ }
  exact_naive_cone _ _ _ _ := exact₄_pt _ _ _ _
  stableEquivalence_cone_map _ _ _ := trivial
  fiberToLoopCone := { app := fun _ => 𝟙 _ }
  stableEquivalence_fiberToLoopCone _ := trivial
  map_fiberIncl_comp_fiberToLoopCone _ _ := hom_pt_ext _ _
  map_fiberToLoopCone_comp_loop_map_coneProj _ _ := hom_pt_ext _ _

/-- The degenerate setting is not standard: its `π̂_0` of the sphere is the trivial group, which
no additive equivalence maps onto `ℤ` with the generator clause.
Catalogue: ht-def-true-homotopy-groups-of-a-symmetric-spectrum. -/
theorem degenerateSetting_not_isStandard : ¬ degenerateSetting.{u}.IsStandard := by
  rintro ⟨-, -, -, -, e, he⟩
  have h0 : e (degenerateSetting.{u}.freeClass 0 0 _ degenerateSetting.{u}.sphereIso.hom) = 0 :=
    e.map_zero
  exact one_ne_zero (he.symm.trans h0)

/-- A standard setting has a nontrivial `π̂_0 𝕊`: the generator clause makes the class of the
adjoint of `F_0 S⁰ ≅ 𝕊` nonzero.
Catalogue: ht-def-true-homotopy-groups-of-a-symmetric-spectrum. -/
theorem nontrivial_naive_zero_sphere_of_isStandard :
    ∀ S : SymmetricSpectrum.HomotopySetting.{u} SSet.SymmetricSpectrum.{u}, S.IsStandard →
      Nontrivial ((S.naive 0).obj S.sphere) := by
  intro S hS
  obtain ⟨e, he⟩ := hS.sphereZero
  refine ⟨⟨S.freeClass 0 0 S.sphere S.sphereIso.hom, 0, fun h => ?_⟩⟩
  have h1 := he
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The schema alone does not give a nontrivial `π̂_0 𝕊`: the degenerate setting on symmetric
spectra of simplicial sets is a `HomotopySetting` whose `π̂_0` of the sphere is trivial.
Catalogue: ht-def-true-homotopy-groups-of-a-symmetric-spectrum. -/
theorem not_forall_nontrivial_naive_zero_sphere :
    ¬ ∀ S : SymmetricSpectrum.HomotopySetting.{u} SSet.SymmetricSpectrum.{u},
      Nontrivial ((S.naive 0).obj S.sphere) := fun h => by
  obtain ⟨x, y, hxy⟩ := (h degenerateSetting).exists_pair_ne
  exact hxy (Subsingleton.elim (α := PUnit) x y)

/-- In the degenerate setting every true homotopy group is trivial.
Catalogue: ht-def-true-homotopy-groups-of-a-symmetric-spectrum. -/
theorem degenerateSetting_trueHomotopy_subsingleton (k : ℤ) (X : SSet.SymmetricSpectrum.{u}) :
    Subsingleton ((degenerateSetting.{u}.trueHomotopy k).obj X) :=
  inferInstanceAs (Subsingleton PUnit)

end SymmetricSpectrum.Sanity.Standard
