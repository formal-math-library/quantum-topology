import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.KProjective
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.UniversalModels
import Canon.Lemmas.InfinityCat.PrLDuality.RightFamilies
import Canon.Lemmas.InfinityCat.ReplacementAdjunction
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction

/-!
# Restriction to functions preserves colimits after localising

The operators are projective over functions, so coextension of scalars to them is exact.  Thus
the restriction of complexes of modules over the operators to `H₀` of the model of `R` has a right
adjoint which, like itself, preserves quasi-isomorphisms, and the functor it induces on
localisations is a left adjoint.

## Main results

* `InfinityCat.exists_preservesSmallColimits_of_adjunction`;
* `DerivedGeometry.SmoothCrystals.PointModels.exists_preservesSmallColimits_restrictedComplex`.
-/

noncomputable section

universe w v u

open CategoryTheory SSet Simplicial InfinityCat

namespace InfinityCat

variable {A B : Type u} [Category.{v} A] [Category.{v} B]

/-- A left adjoint that, like its right adjoint, respects the classes induces a functor of
localisations that preserves small colimits. -/
theorem exists_preservesSmallColimits_of_adjunction {W : MorphismProperty A}
    {W' : MorphismProperty B} [W.ContainsIdentities] [W'.ContainsIdentities]
    {LA LB : SSet.{max u v}} [Quasicategory LA] [Quasicategory LB] {i : nerve A ⟶ LA}
    {j : nerve B ⟶ LB} (hi : IsLocalizationAt (nerveEdges W) i)
    (hj : IsLocalizationAt (nerveEdges W') j) {l : A ⥤ B} {r : B ⥤ A} (adj : l ⊣ r)
    (hl : ∀ ⦃x y : A⦄ (f : x ⟶ y), W f → W' (l.map f))
    (hr : ∀ ⦃x y : B⦄ (f : x ⟶ y), W' f → W (r.map f)) :
    ∃ L : LA ⟶ LB, AreNaturallyEquivalent (i ≫ L) (nerveMap l ≫ j) ∧
      SSet.PreservesSmallColimits.{w} L := by
  let CA : SSet.QCat.{max u v} := ⟨LA, inferInstance⟩
  let CB : SSet.QCat.{max u v} := ⟨LB, inferInstance⟩
  obtain ⟨L, R, hL, -, ⟨a⟩⟩ := exists_adjunction_of_replacements (LA := CA) (LB := CB)
    (i := ObjectProperty.homMk i) (j := ObjectProperty.homMk j) hi hj adj
    (R := 𝟭 A) (M := 𝟭 A) (𝟙 _) (𝟙 _) (C := 𝟭 B) (𝟙 _) (fun _ => W.id_mem _)
    (fun _ => W.id_mem _) (fun _ => W'.id_mem _) hl hr
    (fun _ => by simpa using W'.id_mem _) (fun _ => by simpa using W'.id_mem _)
    (fun _ => by simpa using W.id_mem _)
  exact ⟨L.hom, hL, preservesSmallColimits_of_adjunction a⟩

end InfinityCat

namespace ModuleCat

variable {A T : Type u} [CommRing A] [Ring T] {H : Type u} [CommRing H]

/-- Restriction of complexes to a ring over which the target is projective, up to an isomorphism
of rings, and reindexing have a right adjoint that preserves quasi-isomorphisms. -/
theorem exists_rightAdjoint_restrictScalars_chainComplex (j : A →+* T) (ε : H ≃+* A)
    [Module.Projective A ((restrictScalars j).obj (of T T))] :
    ∃ (r : ChainComplex (ModuleCat.{u} H) ℤ ⥤ CochainComplex (ModuleCat.{u} T) ℤ)
      (_ : (restrictScalars.{u} (j.comp ε.toRingHom)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (ChainComplex.cochainComplexEquivalence (ModuleCat.{u} H)).inverse ⊣ r),
      ∀ ⦃K K' : ChainComplex (ModuleCat.{u} H) ℤ⦄ (φ : K ⟶ K'), QuasiIso φ →
        QuasiIso (r.map φ) := by
  have := preservesFiniteColimits_coextendScalars j
  have : (coextendScalars.{u, u, u} j).IsRightAdjoint :=
    (restrictCoextendScalarsAdj.{u, u, u} j).isRightAdjoint
  have : (coextendScalars.{u, u, u} j).Additive := Functor.additive_of_preserves_binary_products _
  let E := restrictScalarsEquivalenceOfRingEquiv.{u} ε
  have : E.inverse.Additive :=
    inferInstanceAs (restrictScalars.{u} ε.symm.toRingHom).Additive
  let adj₀ : restrictScalars.{u} (j.comp ε.toRingHom) ⊣
      E.inverse ⋙ coextendScalars.{u, u, u} j :=
    ((restrictCoextendScalarsAdj.{u, u, u} j).comp E.toAdjunction).ofNatIsoLeft
      (restrictScalarsComp' ε.toRingHom j (j.comp ε.toRingHom) rfl).symm
  let e := ChainComplex.cochainComplexEquivalence (ModuleCat.{u} H)
  refine ⟨_, adj₀.mapComplexes.comp e.symm.toAdjunction, fun K K' φ _ => ?_⟩
  have : QuasiIso (e.functor.map φ) :=
    (quasiIso_cochainComplexEquivalence_functor_map_iff φ).2 inferInstance
  have := quasiIso_mapHomologicalComplex_restrictScalars ε.symm.toRingHom (e.functor.map φ)
  exact inferInstanceAs (QuasiIso (((coextendScalars.{u, u, u} j).mapHomologicalComplex
    (ComplexShape.up ℤ)).map (((restrictScalars.{u} ε.symm.toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (e.functor.map φ))))

end ModuleCat

namespace DerivedGeometry.SmoothCrystals.PointModels

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {Q : PointModels k R}
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- A localisation of complexes of modules over the operators maps to one of complexes over `H₀`
of the model of `R` by restriction, preserving small colimits. -/
theorem exists_preservesSmallColimits_restrictedComplex (hQ : Q.IsResolved)
    {LA LB : SSet.{u + 1}} [Quasicategory LA] [Quasicategory LB]
    {i : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) ⟶ LA}
    {j : nerve (ChainComplex (ModuleCat.{u} (CommDGAlgCat.zeroHomology Q.universalAlg.1)) ℤ) ⟶ LB}
    (hi : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
      (ModuleCat.{u} (differentialOperators k R)) (ComplexShape.up ℤ))) i)
    (hj : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
      (ModuleCat.{u} (CommDGAlgCat.zeroHomology Q.universalAlg.1)) (ComplexShape.down ℤ))) j) :
    ∃ L : LA ⟶ LB, AreNaturallyEquivalent (i ≫ L) (nerveMap Q.restrictedComplex ≫ j) ∧
      SSet.PreservesSmallColimits.{u} L := by
  have : Module.Projective R ((ModuleCat.restrictScalars (functionsHom k R)).obj
      (ModuleCat.of (differentialOperators k R) (differentialOperators k R))) :=
    Module.Projective.of_equiv (operatorsEquiv k R)
  obtain ⟨r, adj, hr⟩ := ModuleCat.exists_rightAdjoint_restrictScalars_chainComplex
    (A := R) (T := differentialOperators k R) (functionsHom k R) (zeroHomologyEquiv hQ)
  refine exists_preservesSmallColimits_of_adjunction hi hj (l := Q.restrictedComplex) adj
    (fun K K' φ hφ => ?_) hr
  have : QuasiIso φ := hφ
  exact Q.quasiIso_restrictedComplex_map φ

end DerivedGeometry.SmoothCrystals.PointModels

end
