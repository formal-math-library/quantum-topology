import Canon.Lemmas.ClassicalLanglands.DModule.DualityChartComplex
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.BimoduleIso
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityProjectionParts
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityProjectionTransfer
import Canon.Lemmas.ClassicalLanglands.SixOperations.FibreChartPresentation
import Canon.Lemmas.ClassicalLanglands.SixOperations.LiftHomology
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamInducedComplex
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamMinus
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferLeftIdentification
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Sites.ConcreteSheafification

/-!
# `RHom(D_{X→Y}, D_X ⊗ ω⁻¹)` for a smooth morphism

For `f : X ⟶ Y` smooth of relative dimension `d` and an injective resolution `J` of `D_X ⊗ ω⁻¹`
with its two actions, homomorphisms out of `D_{X→Y}` into `J` have their cohomology in degree `d`
only, where it is `D_{Y←X} ⊗ (D_X ⊗ ω⁻¹)` with both actions.

## Main results

* `ClassicalLanglands.exactAt_transferLiftHom_resolution`
* `ClassicalLanglands.nonempty_homology_transferLiftHom_iso`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  LanglandsStatement SheafOfModules

namespace ClassicalLanglands

open SixOperations SixOperations.SheafRightQuotient

attribute [local instance] sectionsAlgebra

/-- A map bijective on the stalks at a point carries regular sequences back and forth. -/
theorem SixOperations.SheafRightQuotient.isStalkRegular_iff_of_bijective {X : TopCat.{u}}
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) {U : Opens X} {d : ℕ}
    (a : Fin d → R.obj.obj (op U)) {x : X} (hx : x ∈ U) {M N : SheafOfModules.{u} R} (g : M ⟶ N)
    (hg : Function.Bijective ((stalkAb R x).map g)) :
    IsStalkRegular R a hx M ↔ IsStalkRegular R a hx N := by
  have : IsIso ((DerivedTensor.moduleStalk R.obj x).map g.val) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hg
  let e := asIso ((DerivedTensor.moduleStalk R.obj x).map g.val)
  rw [isStalkRegular_iff, isStalkRegular_iff]
  exact ⟨fun h => h.of_retract e.inv_hom_id, fun h => h.of_retract e.hom_inv_id⟩

/-- Restriction of scalars is faithful. -/
theorem faithful_restrictScalars {X : TopCat.{u}}
    {R S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (φ : R ⟶ S) :
    (SheafOfModules.restrictScalars.{u} φ).Faithful where
  map_injective h := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext <| LinearMap.ext fun t => congrArg (fun g => g.val.app U t) h

variable {k : Type u} [Field k] [CharZero k]

/-- In a chart the germs of `D ⊗ ω⁻¹` for the first action are those of `D`. -/
theorem isStalkRegular_dualityTarget_iff (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    {U : X.left.Opens} {d : ℕ} (a : Fin d → (differentialOperatorSheaf X).obj.obj (op U))
    {x : X.left} (hx : x ∈ U) :
    IsStalkRegular (differentialOperatorSheaf X) a hx
        ((SheafOfModules.restrictScalars (firstFactor X)).obj (dualityTarget X)) ↔
      IsStalkRegular (differentialOperatorSheaf X) a hx
        (SheafOfModules.unit (differentialOperatorSheaf X)) := by
  obtain ⟨m, T, hT, hxT, haff, ⟨c⟩⟩ := exists_coordinateChart (X := X) (x := x) (U := ⊤) trivial
  rw [← SixOperations.SheafRightQuotient.isStalkRegular_iff_of_bijective _ a hx
      (generatorHom haff c (hT.trans inf_le_right))
    ((ConcreteCategory.isIso_iff_bijective _).1 (isIso_stalkAb_map_of_bijective T _
      (fun V hV => bijective_generatorHom haff c (hT.trans inf_le_right) hV) hxT))]
  exact SixOperations.SheafRightQuotient.isStalkRegular_iff_of_bijective _ a hx
      (sectionsSupportedInι _ T)
    ((ConcreteCategory.isIso_iff_bijective _).1 (isIso_stalkAb_sectionsSupportedInι _ hxT))

/-- Injective resolutions of modules can be chosen functorially. -/
theorem exists_injective_resolution_functor {X : TopCat.{u}}
    (S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) :
    ∃ (I : SheafOfModules.{u} S ⥤ CochainComplex (SheafOfModules.{u} S) ℤ)
      (η : HomologicalComplex.single (SheafOfModules.{u} S) (ComplexShape.up ℤ) 0 ⟶ I),
      (∀ M, QuasiIso (η.app M)) ∧ (∀ M, (I.obj M).IsKInjective) ∧
        ∀ M q, Injective ((I.obj M).X q) := by
  have := SheafOfModules.isGrothendieckAbelian S
  obtain ⟨R, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u}
    (SheafOfModules.{u} S)
  exact ⟨_, (Functor.whiskerLeft (HomologicalComplex.single _ _ 0) η :), fun _ => (h _).2.1,
    fun _ => (h _).2.2.1, fun _ => (h _).2.2.2⟩

/-- The shape of complexes over `ℤ` may be written with either of its two additions. -/
theorem homology_map_up {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
    [CategoryWithHomology B] (L : A ⥤ B) [L.Additive] (J : CochainComplex A ℤ) (i : ℤ) :
    ((L.mapHomologicalComplex _).obj J).homology i =
      ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homology i :=
  rfl

namespace IsTensorPair

variable {X : TopCat.{u}} {S S' P E E' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {K : Type u} [CommRing K] {cS : ∀ U : Opens X, K →+* S.obj.obj (op U)}
  {cS' : ∀ U : Opens X, K →+* S'.obj.obj (op U)} {cP : ∀ U : Opens X, K →+* P.obj.obj (op U)}
  {Q Q' : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {φ₀ : S.obj ⟶ Q} {π₀ : P.obj ⟶ Q} {φ₀' : S'.obj ⟶ Q'}
  {π₀' : P.obj ⟶ Q'} {toE : Q ⟶ E.obj} {toE' : Q' ⟶ E'.obj} {φ : S ⟶ E} {π : P ⟶ E}
  {φ' : S' ⟶ E'} {π' : P ⟶ E'} (h : IsTensorPair cS cP φ₀ π₀) (hφ : φ.hom = φ₀ ≫ toE)
  (hπ : π.hom = π₀ ≫ toE) (h' : IsTensorPair cS' cP φ₀' π₀') (hφ' : φ'.hom = φ₀' ≫ toE')
  (hπ' : π'.hom = π₀' ≫ toE') [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) toE']
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) toE']

/-- A module with two actions whose module for the first one is, compatibly with the second, the
value of a local functor is the value of the lift of an isomorphic one. -/
theorem nonempty_iso_liftFunctor_obj
    {F G : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S'} [F.Additive] [G.Additive]
    (hF : IsLocalAlong (𝟙 X) F) (hG : IsLocalAlong (𝟙 X) G)
    (hc : ∀ N : SheafOfModules.{u} E, ((h.moduleAction hφ hπ N).map hG).HasConstants cS' cP)
    {L : SheafOfModules.{u} E'} {N : SheafOfModules.{u} E}
    (e : (SheafOfModules.restrictScalars φ').obj L ≅
      F.obj ((SheafOfModules.restrictScalars φ).obj N))
    (he : (h'.moduleAction hφ' hπ' L).IsHom ((h.moduleAction hφ hπ N).map hF) e.hom)
    (τ : F ≅ G) : Nonempty (L ≅ (h.liftFunctor hφ hπ h' hφ' hπ' hG hc).obj N) := by
  let m := e ≪≫ τ.app _ ≪≫ (h.liftObjIso hφ hπ h' hφ' hπ' hG hc N).symm
  have hm := he.comp (((h.moduleAction hφ hπ N).isHom_natTrans hF hG τ.hom).comp
    (h.isHom_liftObjIso_inv hφ hπ h' hφ' hπ' hG hc N))
  let g := h'.ofIsHom hφ' hπ' m.hom hm
  have : IsIso g := isIso_of_stalkAb g fun x =>
    inferInstanceAs (IsIso ((stalkAb S' x).map m.hom))
  exact ⟨asIso g⟩

variable {T : RelativeBimodule (𝟙 X) S.obj S'.obj} {T' : RelativeBimodule (𝟙 X) S'.obj S.obj}
  (hc : ∀ N : SheafOfModules.{u} E,
    ((h.moduleAction hφ hπ N).map T.isLocalAlong_sheafHom).HasConstants cS' cP)
  (hc' : ∀ N : SheafOfModules.{u} E,
    ((h.moduleAction hφ hπ N).map T'.isLocalAlong_sheafTensorOnSheaves).HasConstants cS' cP)
  {d : ℕ} (hT : ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (e : T.carrier.obj (op U))
    (a : Fin d → S.obj.obj (op U)),
      IsPresentedBy T e a ∧ (∀ i i', Commute (a i) (a i')) ∧ IsLocallyRightRegular S a)
  {J : CochainComplex (SheafOfModules.{u} E) ℤ} {M : SheafOfModules.{u} E}
  (j : (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M ⟶ J) [QuasiIso j]
  [CochainComplex.IsKInjective
    (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj J)]

include j in
/-- If the top cohomology of `Hom` out of the presented bimodule `T` is the bimodule `T'`, then the
lift of `Hom(T, -)` has on the resolution of a module the value of the lift of `T' ⊗ -` as its
cohomology in that degree. -/
theorem nonempty_homology_sheafHom_iso_of_isoOn
    {I : SheafOfModules.{u} S ⥤ CochainComplex (SheafOfModules.{u} S) ℤ}
    (η : HomologicalComplex.single (SheafOfModules.{u} S) (ComplexShape.up ℤ) 0 ⟶ I)
    [∀ M, QuasiIso (η.app M)] (hK : ∀ M, (I.obj M).IsKInjective)
    (hI : ∀ M q, Injective ((I.obj M).X q))
    (e : RelativeBimodule.IsoOn (topBimodule η hI hT) T' ⊤) :
    Nonempty ((((h.liftFunctor hφ hπ h' hφ' hπ' T.isLocalAlong_sheafHom hc).mapHomologicalComplex
      _).obj J).homology (d : ℤ) ≅
        (h.liftFunctor hφ hπ h' hφ' hπ' T'.isLocalAlong_sheafTensorOnSheaves hc').obj M) := by
  have : (I ⋙ T.sheafHom.mapHomologicalComplex _ ⋙
      HomologicalComplex.homologyFunctor _ _ (d : ℤ)).Additive := topFunctor_additive η hI hT
  obtain ⟨e₁, he₁⟩ := h.exists_isHom_iso_homology hφ hπ h' hφ' hπ' T.isLocalAlong_sheafHom hc J
    (d : ℤ) η hK (isStalkLocalAlong_topFunctor η hI hT).isLocalAlong M j
  exact h.nonempty_iso_liftFunctor_obj hφ hπ h' hφ' hπ' _ T'.isLocalAlong_sheafTensorOnSheaves hc'
    e₁ he₁ ((topFunctorIso η hI hT).symm ≪≫ Functor.isoWhiskerLeft _ e.sheafTensorIso)

include j in
/-- The same without choosing resolutions, the functors given by their values. -/
theorem nonempty_homology_sheafHom_iso
    (hT' : ∀ {I : SheafOfModules.{u} S ⥤ CochainComplex (SheafOfModules.{u} S) ℤ}
      (η : HomologicalComplex.single (SheafOfModules.{u} S) (ComplexShape.up ℤ) 0 ⟶ I)
      [∀ M, QuasiIso (η.app M)] (hI : ∀ M q, Injective ((I.obj M).X q)),
        Nonempty (RelativeBimodule.IsoOn (topBimodule η hI hT) T' ⊤))
    {o : CochainComplex (SheafOfModules.{u} E) ℤ → CochainComplex (SheafOfModules.{u} E') ℤ}
    (ho : ((h.liftFunctor hφ hπ h' hφ' hπ' T.isLocalAlong_sheafHom hc).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj = o) {o' : SheafOfModules.{u} E → SheafOfModules.{u} E'}
    (ho' : (h.liftFunctor hφ hπ h' hφ' hπ' T'.isLocalAlong_sheafTensorOnSheaves hc').obj = o') :
    Nonempty ((o J).homology (d : ℤ) ≅ o' M) := by
  subst ho ho'
  obtain ⟨I, η, _, hK, hI⟩ := exists_injective_resolution_functor S
  obtain ⟨e⟩ := hT' η hI
  exact homology_map_up (h.liftFunctor hφ hπ h' hφ' hπ' T.isLocalAlong_sheafHom hc) J d ▸
    h.nonempty_homology_sheafHom_iso_of_isoOn hφ hπ h' hφ' hπ' hc hc' hT j η hK hI e

end IsTensorPair

section General

variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Preadditive A] [Preadditive A'] [Preadditive B] [Preadditive B'] [CategoryWithHomology A]
  [CategoryWithHomology A'] [CategoryWithHomology B] [HasZeroObject A] [HasZeroObject A']

/-- Let a functor `L` become `Θ` after restriction. If `Θ` has exact values in degree `q` on the
resolutions of the restriction of `M` with injective terms, so has `L` on those of `M`. -/
theorem exactAt_map_of_natIso (Θ : A' ⥤ B') [Θ.Additive] {ρ : A ⥤ A'} [ρ.Additive]
    [ρ.PreservesHomology] {l : A' ⥤ A} [l.PreservesMonomorphisms] (adj : l ⊣ ρ) {L : A ⥤ B}
    [L.Additive] {ρ' : B ⥤ B'} [ρ'.Additive] [ρ'.PreservesHomology] [ρ'.Faithful]
    (e : L ⋙ ρ' ≅ ρ ⋙ Θ) {M : A} {J : CochainComplex A ℤ} (hJ : ∀ q, Injective (J.X q))
    (j : (HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj M ⟶ J) [QuasiIso j] {q : ℤ}
    (h : ∀ (I : CochainComplex A' ℤ) (ε : (HomologicalComplex.single A' (ComplexShape.up ℤ) 0).obj
      (ρ.obj M) ⟶ I), QuasiIso ε → (∀ p, Injective (I.X p)) →
        ((Θ.mapHomologicalComplex _).obj I).ExactAt q)
    {o : CochainComplex A ℤ → CochainComplex B ℤ}
    (ho : (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj = o) : (o J).ExactAt q := by
  subst ho
  have := HomologicalComplex.quasiIso_map_of_preservesHomology j ρ
  exact (ShortComplex.exact_map_iff_of_faithful
    (((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).sc q) ρ').1
      ((ShortComplex.exact_iff_of_iso ((J.sc q).mapNatIso e)).2
        (h ((ρ.mapHomologicalComplex (ComplexShape.up ℤ)).obj J)
          ((HomologicalComplex.singleMapHomologicalComplex ρ (ComplexShape.up ℤ) 0).inv.app _ ≫
            (ρ.mapHomologicalComplex (ComplexShape.up ℤ)).map j) (quasiIso_comp _ _)
              fun p => adj.map_injective _ (hJ p)))

end General

variable {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) (d : ℕ)
  [SmoothOfRelativeDimension d f.left]
  {J : CochainComplex (SheafOfModules.{u} (biOperatorSheaf X)) ℤ}
  [J.IsKInjective] (hJ : ∀ q, Injective (J.X q))
  (j : (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (dualityTarget X) ⟶ J) [QuasiIso j]

omit [J.IsKInjective] in
include hJ j in
/-- **Concentration**: the cohomology of `Hom(D_{X→Y}, J)` vanishes away from degree `d`. -/
theorem exactAt_transferLiftHom_resolution {q : ℤ} (hq : q ≠ d) :
    ((RelativeBimodule.onComplexes (transferLiftHom f)).obj J).ExactAt q := by
  have := preservesHomology_restrictScalars (firstFactor X)
  have := preservesHomology_restrictScalars
    (pairSecond (operatorConstants X) ((operatorConstants Y).pullback f.left.base))
  have := faithful_restrictScalars
    (pairSecond (operatorConstants X) ((operatorConstants Y).pullback f.left.base))
  exact exactAt_map_of_natIso
    ((transferBimodule f).overInverseImage (isSheaf_transferBimodule f)).sheafHom
    (biInductionAdjunction X) (L := transferLiftHom f) (IsTensorPair.liftFunctorIso ..) hJ j
    (fun I ε hε hI => exactAt_sheafHom hI ε (fun x => by
      obtain ⟨U, hx, e, a, hT, hc, hreg, hu⟩ := exists_transfer_presentation f d x
      exact ⟨U, hx, e, a, hT, hc, hreg, (isStalkRegular_dualityTarget_iff X a hx).2 hu⟩) hq) rfl

variable [IsAlgClosed k]

include j in
/-- **The cohomology in degree `d`** is `D_{Y←X} ⊗ (D_X ⊗ ω⁻¹)` with both actions. -/
theorem nonempty_homology_transferLiftHom_iso :
    Nonempty (((RelativeBimodule.onComplexes (transferLiftHom f)).obj J).homology (d : ℤ) ≅
      (transferLeftLiftTensor f).obj (dualityTarget X)) := by
  have := isKInjective_firstFactor X J
  exact IsTensorPair.nonempty_homology_sheafHom_iso (isTensorPair_biOperators X) _ _ _ _ _ _ _
    (exists_presentation (exists_transfer_presentation f d)) j
    (fun η _ hI => nonempty_isoOn_topBimodule_transferBimoduleLeft f η hI _
      fun c => c.isPresentedBy)
    (o := (RelativeBimodule.onComplexes (transferLiftHom f)).obj) rfl
    (o' := (transferLeftLiftTensor f).obj) rfl

end ClassicalLanglands

end
