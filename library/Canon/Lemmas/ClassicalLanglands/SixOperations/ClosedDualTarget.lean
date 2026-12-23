import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDualHomology
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDualLinear
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDualSetting
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Comparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.RestrictedIsoSupported
import Canon.Lemmas.ClassicalLanglands.SixOperations.SupportDualitySheaf

/-!
# The cohomology of homomorphisms into the inverse image of the duality resolution

For a closed immersion `g : X ⟶ Y`, on the part where `X` has dimension `m` and `Y` dimension `n`
the complex `Hom(D_{Y←X}, g⁻¹I_Y)` has its cohomology in degree `-m`, and this is
`D_{X→Y} ⊗ (D_Y ⊗ ω⁻¹)` with both actions.

## Main results

* `ClassicalLanglands.isZero_sectionsSupportedIn_homology_embeddingDualityResolution`
* `ClassicalLanglands.nonempty_iso_sectionsSupportedIn_homology_embeddingDualityResolution`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  LanglandsStatement

namespace ClassicalLanglands

open RelativeBimodule SixOperations SixOperations.SheafRightQuotient

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left] (p : ℕ × ℕ)

/-- `Hom(D_{Y←X}, g⁻¹-)` with the second action carried along lifts `Hom(D_{Y←X}, g⁻¹-)`. -/
def transferBiRestrictionIso :
    transferBiRestriction g ⋙ SheafOfModules.restrictScalars
        (pairFirst (operatorConstants X) ((operatorConstants Y).pullback g.left.base)) ≅
      SheafOfModules.restrictScalars (firstFactor Y) ⋙
        (transferBimoduleLeft g).embeddingRestriction :=
  biRestrictionIso (hasConstants_transferBimoduleLeft g) (isTensorPair_biOperators Y) rfl rfl

omit [IsAlgClosed k] [IsClosedImmersion g.left] in
/-- It takes the second action to the action carried along. -/
theorem transferBiRestrictionIso_smul (N : SheafOfModules.{u} (biOperatorSheaf Y))
    {U : Opens X.left} {V : Opens Y.left} (hU : U ≤ (Opens.map g.left.base).obj V)
    (r : (differentialOperatorSheaf Y).obj.obj (op V))
    (x : ((transferBiRestriction g).obj N).val.obj (op U)) :
    ((transferBiRestrictionIso g).hom.app N).val.app (op U)
        ((pairSecond (operatorConstants X) ((operatorConstants Y).pullback g.left.base)).hom.app
          (op U) (toGerms hU r) • x) =
      ((isTensorPair_biOperators Y).moduleAction (φ := firstFactor Y) (π := secondFactor Y)
        (toE := toBiOperatorSheaf Y) rfl rfl N).mapEnd
          (isLocalAlong_embeddingRestriction (transferBimoduleLeft g)) hU r
          (((transferBiRestrictionIso g).hom.app N).val.app (op U) x) :=
  biRestrictionIso_smul (hasConstants_transferBimoduleLeft g) (isTensorPair_biOperators Y) rfl rfl
    N hU r x

/-- `D_{X→Y} ⊗ -` with the second action carried along lifts `D_{X→Y} ⊗ -`. -/
def transferFirstTensorIso :
    transferFirstTensor g ⋙ SheafOfModules.restrictScalars
        (pairFirst (operatorConstants X) ((operatorConstants Y).pullback g.left.base)) ≅
      SheafOfModules.restrictScalars (firstFactor Y) ⋙ (transferBimodule g).sheafTensorOnSheaves :=
  (transferBimodule g).liftTensorIso (hasConstants_transferBimodule g) (φ := secondFactor Y)
    (ψ := firstFactor Y) (toE := toBiOperatorSheaf Y) (isTensorPair_biOperators Y).symm rfl rfl

omit [IsAlgClosed k] [IsClosedImmersion g.left] in
/-- It takes the second action to the action carried along. -/
theorem transferFirstTensorIso_smul (W : SheafOfModules.{u} (biOperatorSheaf Y))
    {U : Opens X.left} {V : Opens Y.left} (hU : U ≤ (Opens.map g.left.base).obj V)
    (r : (differentialOperatorSheaf Y).obj.obj (op V))
    (x : ((transferFirstTensor g).obj W).val.obj (op U)) :
    ((transferFirstTensorIso g).hom.app W).val.app (op U)
        ((pairSecond (operatorConstants X) ((operatorConstants Y).pullback g.left.base)).hom.app
          (op U) (toGerms hU r) • x) =
      ((isTensorPair_biOperators Y).moduleAction (φ := firstFactor Y) (π := secondFactor Y)
        (toE := toBiOperatorSheaf Y) rfl rfl W).mapEnd
          (transferBimodule g).isLocalAlong_sheafTensorOnSheaves_along hU r
          (((transferFirstTensorIso g).hom.app W).val.app (op U) x) := by
  let γ := operatorConstants X
  let α := operatorConstants Y
  let T' := transferBimodule g
  refine ((isTensorPair_pairPresheaf γ (α.pullback g.left.base)).liftModule_smul_right
    (((isTensorPair_biOperators Y).moduleAction rfl rfl W).pullback
      T'.isLocalAlong_sheafTensorOnSheaves_along)
    (((isTensorPair_biOperators Y).hasConstants_moduleAction rfl rfl W).pullback
      T'.isLocalAlong_sheafTensorOnSheaves_along
      (T'.preserved_sheafTensorOnSheaves (hasConstants_transferBimodule g)))
    (toE := toPairSheaf γ (α.pullback g.left.base))
    (π := pairSecond γ (α.pullback g.left.base)) rfl U (toGerms hU r) x).trans ?_
  exact ((isTensorPair_biOperators Y).moduleAction rfl rfl W).pullback_act_toGerms
    T'.isLocalAlong_sheafTensorOnSheaves_along hU r x

section Aux

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf Y))).IsLeftAdjoint]

omit [IsAlgClosed k] in
/-- The map of the term of degree minus the dimension of `Y` into the resolution is invertible in
cohomology on the part. -/
theorem isIso_map_singleToFirst_dualityResolutionι
    (hj₀ : ∀ b, -(p.2 : ℤ) + 1 = b →
      (dualityResolutionι Y).f (-(p.2 : ℤ)) ≫ (dualityResolution Y).d _ b = 0) (j : ℤ) :
    IsIso ((restrictModules (dimensionPairLocus g p) (differentialOperatorSheaf X)).map
      ((DerivedCategory.homologyFunctor _ j).map
        ((DerivedCategory.kInjectiveDerived (transferBimoduleLeft g).embeddingRestriction).map
          (DerivedCategory.Q.map (IsTensorPair.singleToFirst (firstFactor Y) (dualityResolution Y)
            ((dualityResolutionι Y).f (-(p.2 : ℤ))) hj₀))))) := by
  have := preservesHomology_restrictScalars (firstFactor Y)
  let ρη := ((SheafOfModules.restrictScalars (firstFactor Y)).mapHomologicalComplex
    (ComplexShape.up ℤ)).map (dualityResolutionι Y)
  have hs : IsTensorPair.singleToFirst (firstFactor Y) (dualityResolution Y)
      ((dualityResolutionι Y).f (-(p.2 : ℤ))) hj₀ = firstDualityComplexι p.2 ≫ ρη :=
    HomologicalComplex.from_single_hom_ext (by
      refine (HomologicalComplex.mkHomFromSingle_f _ _).trans ?_
      refine Eq.trans ?_ (eq_whisker (HomologicalComplex.mkHomFromSingle_f _ _) _).symm
      exact (eq_whisker (Category.comp_id _) _).symm)
  let Φ := DerivedCategory.Q ⋙
    DerivedCategory.kInjectiveDerived (transferBimoduleLeft g).embeddingRestriction ⋙
      DerivedCategory.homologyFunctor _ j ⋙
        restrictModules (dimensionPairLocus g p) (differentialOperatorSheaf X)
  have e := (congrArg Φ.map hs).trans (Φ.map_comp (firstDualityComplexι p.2) ρη)
  have h₁ : IsIso (Φ.map (firstDualityComplexι p.2)) :=
    isIso_map_homology_firstDualityComplex g (isPresentedByPullbacks_transferBimoduleLeft g p) j
  have h₂ : IsIso (DerivedCategory.Q.map ρη) := inferInstance
  have h₃ : IsIso (Φ.map ρη) :=
    Functor.map_isIso (DerivedCategory.kInjectiveDerived
      (transferBimoduleLeft g).embeddingRestriction ⋙ DerivedCategory.homologyFunctor _ j ⋙
        restrictModules (dimensionPairLocus g p) (differentialOperatorSheaf X))
      (DerivedCategory.Q.map ρη)
  change IsIso (Φ.map _)
  exact e ▸ IsIso.comp_isIso' h₁ h₃

/-- The vanishing, computed in given derived categories. -/
theorem isZero_sectionsSupportedIn_homology_embeddingDualityResolution_aux {j : ℤ}
    (hj : j ≠ -(p.1 : ℤ)) :
    IsZero (sectionsSupportedIn ((embeddingDualityResolution g).homology j)
      (dimensionPairLocus g p)) := by
  let D := dimensionPairLocus g p
  let A := differentialOperatorSheaf X
  have := isKInjective_firstFactor Y (dualityResolution Y)
  let Θ := (transferBimoduleLeft g).embeddingRestriction
  let ρ := SheafOfModules.restrictScalars.{u} (firstFactor Y)
  have := preservesHomology_restrictScalars (firstFactor Y)
  let ρI := (ρ.mapHomologicalComplex (ComplexShape.up ℤ)).obj (dualityResolution Y)
  have h₀ := SixOperations.isZero_homology_firstDualityComplex g
    (isPresentedByPullbacks_transferBimoduleLeft g p) (functionSetting_isSheaf g)
    (fun η _ hI => nonempty_isoOn_topBimodule_of_isClosedImmersion g p η hI) hj
  have hζ : IsIso ((IsTensorPair.homologyToDerived Θ j).app ρI) :=
    IsTensorPair.isIso_homologyToDerived_app ρI j
  let F := DerivedCategory.kInjectiveDerived Θ ⋙ DerivedCategory.homologyFunctor _ j ⋙
    restrictModules D A
  let e₁ : (restrictModules D A).obj ((SheafOfModules.restrictScalars _).obj
      ((embeddingDualityResolution g).homology j)) ≅ F.obj (DerivedCategory.Q.obj ρI) :=
    (restrictModules D A).mapIso (IsTensorPair.firstHomologyIso (transferBiRestrictionIso g)
      (dualityResolution Y) j ≪≫
      @asIso _ _ _ _ _ hζ)
  have h₁ := IsZero.of_iso h₀ (e₁ ≪≫ (F.mapIso (asIso (DerivedCategory.Q.map
    ((ρ.mapHomologicalComplex (ComplexShape.up ℤ)).map (dualityResolutionι Y))))).symm)
  refine (IsZero.iff_id_eq_zero _).2 ?_
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun s => ?_)
  exact ((IsZero.iff_id_eq_zero _).1 (isZero_sectionsSupportedIn_of_isZero_restrictModules
    le_rfl h₁) |> congrArg fun F => F.val.app W s :)

/-- The identification, computed in given derived categories. -/
theorem nonempty_iso_sectionsSupportedIn_homology_embeddingDualityResolution_aux
    (hL : dimensionPairLocus g p ≠ ⊥) :
    Nonempty (sectionsSupportedIn ((transferFirstTensor g).obj
        ((dualityComplex Y).X (-(p.2 : ℤ)))) (dimensionPairLocus g p) ≅
      sectionsSupportedIn ((embeddingDualityResolution g).homology (-(p.1 : ℤ)))
        (dimensionPairLocus g p)) := by
  let D := dimensionPairLocus g p
  let γ := operatorConstants X
  let α := operatorConstants Y
  have hI := isKInjective_firstFactor Y (dualityResolution Y)
  obtain ⟨ν⟩ := SixOperations.nonempty_transferTensor_iso_homology g
    (isPresentedByPullbacks_transferBimoduleLeft g p)
    (functionSetting_isSheaf g)
    (fun η _ hI => nonempty_isoOn_topBimodule_of_isClosedImmersion g p η hI) hL
  let W := (dualityComplex Y).X (-(p.2 : ℤ))
  let T' := transferBimodule g
  let j₀ : W ⟶ (dualityResolution Y).X (-(p.2 : ℤ)) := (dualityResolutionι Y).f _
  have hj₀ : ∀ b, -(p.2 : ℤ) + 1 = b → j₀ ≫ (dualityResolution Y).d _ b = 0 := fun b _ =>
    ((dualityResolutionι Y).comm _ b).trans zero_comp
  obtain ⟨χ, hχ⟩ := IsTensorPair.exists_iso_restrict_homology
    (φ' := pairFirst γ (α.pullback g.left.base)) (π' := pairSecond γ (α.pullback g.left.base))
    (fun U a s => pairFirst_mul_pairSecond γ (α.pullback g.left.base) (op U) a s)
    (fun {_ _} h => toGerms h) (fun _ _ _ => Subtype.ext (funext fun _ => rfl))
    (fun {U} s x hx => by
      obtain ⟨U', V, r, hx', i, hU', hr⟩ := s.2 x hx
      exact ⟨U', i, V, hU', r, hx', Subtype.ext (funext fun w => hr w.1 w.2)⟩)
    (isTensorPair_biOperators Y) (φ := firstFactor Y) (π := secondFactor Y)
    (toE := toBiOperatorSheaf Y) rfl rfl
    (isLocalAlong_embeddingRestriction (transferBimoduleLeft g))
    (transferBiRestrictionIso g) (fun N _ _ hU r x => transferBiRestrictionIso_smul g N hU r x)
    (dualityResolution Y) (G := T'.sheafTensorOnSheaves)
    T'.isLocalAlong_sheafTensorOnSheaves_along
    (M := (transferFirstTensor g).obj W) (W := W)
    ((transferFirstTensorIso g).app W)
    (fun hU r x => transferFirstTensorIso_smul g W hU r x)
    ν j₀ hj₀ (isIso_map_singleToFirst_dualityResolutionι g p hj₀ _)
  exact (isTensorPair_pairPresheaf γ (α.pullback g.left.base)
    ).nonempty_sectionsSupportedIn_iso_of_restrictModules
      (toE := toPairSheaf γ (α.pullback g.left.base)) (φ := pairFirst γ (α.pullback g.left.base))
      (π := pairSecond γ (α.pullback g.left.base)) rfl rfl D χ hχ

end Aux

/-- On a part the cohomology of `Hom(D_{Y←X}, g⁻¹I_Y)` is in the degree of minus the dimension
of `X`. -/
theorem isZero_sectionsSupportedIn_homology_embeddingDualityResolution {j : ℤ}
    (hj : j ≠ -(p.1 : ℤ)) :
    IsZero (sectionsSupportedIn ((embeddingDualityResolution g).homology j)
      (dimensionPairLocus g p)) :=
  letI := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  letI := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf X))
  haveI := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Y)
  isZero_sectionsSupportedIn_homology_embeddingDualityResolution_aux g p hj

/-- **On a part the cohomology of `Hom(D_{Y←X}, g⁻¹I_Y)`** is the tensor product of `D_{X→Y}`
with the term of `D_Y ⊗ ω⁻¹[dim Y]`, with both actions. -/
theorem nonempty_iso_sectionsSupportedIn_homology_embeddingDualityResolution :
    Nonempty (sectionsSupportedIn ((transferFirstTensor g).obj
        ((dualityComplex Y).X (-(p.2 : ℤ)))) (dimensionPairLocus g p) ≅
      sectionsSupportedIn ((embeddingDualityResolution g).homology (-(p.1 : ℤ)))
        (dimensionPairLocus g p)) := by
  let D := dimensionPairLocus g p
  let γ := operatorConstants X
  let α := operatorConstants Y
  by_cases hL : D = ⊥
  · have hz : ∀ M : SheafOfModules.{u} (pairSheaf γ (α.pullback g.left.base)),
        IsZero (sectionsSupportedIn M D) := fun M =>
      isZero_sectionsSupportedIn_of_isZero_restrictModules le_rfl
        (isZero_restrictModules_of_forall_stalkAb fun x hx => absurd (hL.le hx) id)
    exact ⟨(hz _).iso (hz _)⟩
  let := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  let := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf X))
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Y)
  exact nonempty_iso_sectionsSupportedIn_homology_embeddingDualityResolution_aux g p hL

end ClassicalLanglands

end
