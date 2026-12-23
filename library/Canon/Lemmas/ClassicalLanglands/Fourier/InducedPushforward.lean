import Canon.ClassicalLanglands.DeRhamFourier
import Canon.Lemmas.Algebra.Homology.AcyclicClassKInjective
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.PushforwardSingle
import Canon.Lemmas.ClassicalLanglands.Fourier.FormsFrame
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.FlatPullback
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.ClassicalLanglands.SixOperations.CechDirectImage
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The transform of an induced module as a derived direct image

The forms of top degree along a factor with a global frame are the values themselves, so every
module is its own twist by them. For a quasi-coherent `F` and a finite cover adapted to a map,
the direct image of the Čech resolution of `F` is that of a K-injective resolution,
also after inverse image along a flat morphism.

## Main results

* `ClassicalLanglands.nonempty_relativeForms_top_iso`: forms of top degree in a frame.
* `ClassicalLanglands.nonempty_tensorObj_topForms_iso`: untwisting by the top forms.
* `ClassicalLanglands.exists_kInjective_iso_pullback_pushforward_cech`: the derived direct image.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
open AlgebraicGeometry.Scheme.Modules (qcProp cechFunctor qcPushforward)

namespace ClassicalLanglands

section TopForms

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))} {n : ℕ}
  (F : Fin n → vectorFields X ⊤)
  (hF : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
    ∑ j, a j • restrictVectorField (le_top : U ≤ ⊤) (F j))

include hF in
/-- With a global frame of `n` vector fields the forms of degree `n` are their values. -/
theorem nonempty_relativeForms_top_iso (p : Z ⟶ X) (N : Z.left.Modules) :
    Nonempty ((relativeForms p n).obj N ≅ N) := by
  classical
  let s₀ : Set.powersetCard (Fin n) n := ⟨Finset.univ, by simp⟩
  have : Subsingleton (Set.powersetCard (Fin n) n) := ⟨fun s t => Subtype.ext
    ((Finset.eq_univ_of_card s.1 (by simp)).trans
      (Finset.eq_univ_of_card t.1 (by simp)).symm)⟩
  let φ : (relativeForms p n).obj N ⟶ N := Scheme.Modules.homOfSections
    (M := (relativeForms p n).obj N)
    (fun W => AddMonoidHom.mk' (fun η : RelativeForm p N n W => η.frameValues F s₀)
      fun _ _ => rfl)
    (fun h η => RelativeForm.frameValues_restrict F h η s₀)
    fun W r η => (RelativeForm.smul_eval r η (fullDomain p W) _).trans
      (congrArg (fun c : Γ(Z.left, W) => c • (RelativeForm.frameValues F η s₀ : Γ(N, W)))
        (ConcreteCategory.congr_hom (Z.left.presheaf.map_id (op W)) r))
  have : IsIso φ := by
    refine Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun W => ?_
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun (η θ : RelativeForm p N n W) h => (RelativeForm.frameEquiv F hF).injective
        (funext fun s => ?_), fun c => ?_⟩
    · rw [Subsingleton.elim s s₀]
      exact h
    · obtain ⟨η, hη⟩ :=
        (RelativeForm.frameEquiv (p := p) (N := N) F hF).surjective fun _ => c
      exact ⟨η, congrFun hη s₀⟩
  exact ⟨asIso φ⟩

include hF in
/-- A module is its own tensor product with the forms of top degree. -/
theorem nonempty_tensorObj_topForms_iso (Q : X.left.Modules) :
    Nonempty (Scheme.Modules.tensorObj Q ((relativeForms (𝟙 X) n).obj
      (SheafOfModules.unit X.left.ringCatSheaf)) ≅ Q) := by
  obtain ⟨e⟩ := nonempty_relativeForms_top_iso F hF (𝟙 X)
    (SheafOfModules.unit X.left.ringCatSheaf)
  exact ⟨Scheme.Modules.tensorMapIso (Iso.refl Q) e ≪≫
    (PresheafOfModules.sheafification (𝟙 X.left.ringCatSheaf.obj)).mapIso
      (MonoidalCategory.rightUnitor
        (C := _root_.PresheafOfModules.{u} (X.left.presheaf ⋙ forget₂ _ _)) Q.val) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 X.left.ringCatSheaf.obj)).counit).app
      Q⟩

end TopForms

section Cech

variable {Z : Scheme.{u}} {κ : Type} [LinearOrder κ] [Fintype κ] (U : κ → Z.Opens)
  [∀ s : Finset κ, QuasiCompact (s.inf U).ι]

/-- The terms of the Čech resolution of a quasi-coherent module for a cover with affine inclusions
that meets the preimages of affine opens in affine opens are adapted to direct image. -/
theorem hasAcyclicPreimages_cechFunctor_single {Y : Scheme.{u}} (f : Z ⟶ Y)
    (hUi : ∀ s : Finset κ, s.Nonempty → IsAffineHom (s.inf U).ι)
    (hUf : ∀ s : Finset κ, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
      IsAffineOpen (s.inf U ⊓ f ⁻¹ᵁ W)) (F : (qcProp Z).FullSubcategory) (m : ℤ) :
    HasAcyclicPreimages (𝟙 Z.ringCatSheaf) f
      ((qcProp Z).ι.obj (((cechFunctor U).obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj F)).X m)) := by
  intro V hV
  refine Scheme.Modules.IsAcyclicOn.of_iso (Iso.refl _) ?_
  let e := PreservesProduct.iso (qcProp Z).ι
    fun s : AlternatingCech.nonemptyFamily κ =>
      ((Scheme.Modules.qcCechSystem U).flip.obj s.1).obj
        (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj F).X (m + 1 - (s.1.card : ℤ)))
  refine Scheme.Modules.IsAcyclicOn.of_iso e.symm (Scheme.Modules.isAcyclicOn_pi fun s => ?_)
  by_cases hs : m + 1 - (s.1.card : ℤ) = 0
  · have hs' := AlternatingCech.mem_nonemptyFamily.1 s.2
    have := hUi s.1 hs'
    refine Scheme.Modules.IsAcyclicOn.of_iso
      (((Scheme.Modules.qcCechSystem U).flip.obj s.1 ⋙ (qcProp Z).ι).mapIso
        ((eqToIso (congrArg
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj F).X hs)) ≪≫
          HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 F)).symm ?_
    have : F.obj.IsQuasicoherent := F.property
    refine Scheme.Modules.isAcyclicOn_pushforward_of_isAffineOpen (s.1.inf U).ι _ ?_
    rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (s.1.inf U).ι,
      Scheme.Modules.image_preimage_ι]
    exact hUf s.1 hs' V hV
  · exact Scheme.Modules.isAcyclicOn_of_isZero
      (((Scheme.Modules.qcCechSystem U).flip.obj s.1 ⋙ (qcProp Z).ι).map_isZero
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ hs)) _

/-- The Čech resolution of a module in degree zero vanishes in negative degrees. -/
theorem isZero_cechFunctor_single (F : (qcProp Z).FullSubcategory) {m : ℤ} (hm : m < 0) :
    IsZero (((cechFunctor U).obj
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj F)).X m) := by
  refine (IsZero.iff_id_eq_zero _).2 (AlternatingCech.hom_ext fun s hs q hq => ?_)
  have : q ≠ 0 := by
    have := Finset.card_pos.2 (AlternatingCech.mem_nonemptyFamily.1 hs)
    omega
  exact (((Scheme.Modules.qcCechSystem U).flip.obj s).map_isZero
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 F q this)).eq_of_tgt _ _

/-- Direct image keeps a quasi-isomorphism from a bounded below complex with acyclic terms to a
K-injective complex. -/
theorem quasiIso_pushforward_map_of_hasAcyclicPreimages {Y : Scheme.{u}} (f : Z ⟶ Y)
    {K I : CochainComplex Z.Modules ℤ} [hK : K.IsStrictlyGE 0] [hI : I.IsKInjective]
    (h : ∀ m, HasAcyclicPreimages (𝟙 Z.ringCatSheaf) f (K.X m)) (i : K ⟶ I)
    [hi : QuasiIso i] :
    QuasiIso (((Scheme.Modules.pushforward f).mapHomologicalComplex _).map i) := by
  have hG := SheafOfModules.isGrothendieckAbelian Z.ringCatSheaf
  have : PreservesLimitsOfSize.{0, 0} (Scheme.Modules.pushforward f) :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).rightAdjoint_preservesLimits
  have : PreservesFiniteLimits (Scheme.Modules.pushforward f) :=
    PreservesLimitsOfSize.preservesFiniteLimits _
  have : EnoughInjectives Z.Modules :=
    inferInstanceAs (EnoughInjectives (SheafOfModules.{u} Z.ringCatSheaf))
  have hP : (Scheme.Modules.pushforward f).IsAcyclicClass
      (HasAcyclicPreimages (𝟙 Z.ringCatSheaf) f) :=
    isAcyclicClass_pushforward_preimages (𝟙 Z.ringCatSheaf) f f.toRingCatSheafHom
  exact hP.quasiIso_map_of_isKInjective 0 h i

variable {k : Type u} [CommRing k] {Y S : Over (Spec (CommRingCat.of k))}
  [HasDerivedCategory.{w} S.left.Modules] 
  (f : Z ⟶ Y.left) [QuasiCompact f] [QuasiSeparated f] (π : S ⟶ Y) [Flat π.left]

/-- **The derived direct image.** For a quasi-coherent module and a finite cover adapted to `f`, the
inverse image along a flat morphism of the direct image of the Čech resolution is isomorphic in
the derived category to that of the direct image of a K-injective resolution. -/
theorem exists_kInjective_iso_pullback_pushforward_cech
    (hUi : ∀ s : Finset κ, s.Nonempty → IsAffineHom (s.inf U).ι)
    (hUf : ∀ s : Finset κ, s.Nonempty → ∀ W : Y.left.Opens, IsAffineOpen W →
      IsAffineOpen (s.inf U ⊓ f ⁻¹ᵁ W))
    (hU : ⨆ i, U i = ⊤) (F : (qcProp Z).FullSubcategory) :
    haveI : (Scheme.Modules.pullback π.left).Additive :=
      (Scheme.Modules.pullbackPushforwardAdjunction π.left).left_adjoint_additive
    ∃ (I : CochainComplex Z.Modules ℤ)
      (j : (HomologicalComplex.single Z.Modules (ComplexShape.up ℤ) 0).obj F.obj ⟶ I),
      QuasiIso j ∧ I.IsKInjective ∧
        Nonempty (DerivedCategory.Q.obj
            (((Scheme.Modules.pullback π.left).mapHomologicalComplex (ComplexShape.up ℤ)).obj
              (((qcProp Y.left).ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj
                (((qcPushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
                  ((cechFunctor U).obj
                    ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj F))))) ≅
          DerivedCategory.Q.obj
            (((Scheme.Modules.pullback π.left).mapHomologicalComplex (ComplexShape.up ℤ)).obj
              (((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
                I))) := by
  have : (Scheme.Modules.pullback π.left).Additive :=
    (Scheme.Modules.pullbackPushforwardAdjunction π.left).left_adjoint_additive
  have := preservesHomology_pullback π
  have : (qcProp Z).ι.PreservesHomology := by
    have := (qcProp Z).preservesKernels_ι
    have := (qcProp Z).preservesCokernels_ι
    have := Functor.preservesFiniteLimits_of_preservesKernels (qcProp Z).ι
    have := Functor.preservesFiniteColimits_of_preservesCokernels (qcProp Z).ι
    exact inferInstance
  have := SheafOfModules.isGrothendieckAbelian Z.ringCatSheaf
  let J := (qcProp Z).ι.mapHomologicalComplex (ComplexShape.up ℤ)
  let c : CochainComplex Z.Modules ℤ :=
    J.obj ((cechFunctor U).obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj F))
  have : c.IsStrictlyGE 0 := (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi =>
    (qcProp Z).ι.map_isZero (isZero_cechFunctor_single U F hi)
  obtain ⟨I, i, hi, hI, hI0⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (K := c) 0
  have := CochainComplex.isKInjective_of_injective I 0
  let a := J.map ((Scheme.Modules.cechUnit U).app
    ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj F))
  have : QuasiIso a := by
    have := Scheme.Modules.quasiIso_cechUnit_app U hU
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj F)
    infer_instance
  have : QuasiIso i := hi
  let s : (HomologicalComplex.single Z.Modules (ComplexShape.up ℤ) 0).obj F.obj ⟶
      J.obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj F) :=
    ((HomologicalComplex.singleMapHomologicalComplex (qcProp Z).ι (ComplexShape.up ℤ) 0).app
      F).inv
  have hai : QuasiIso (a ≫ i) := quasiIso_comp a i
  have hj : QuasiIso (s ≫ a ≫ i) := quasiIso_comp s (a ≫ i)
  refine ⟨I, s ≫ a ≫ i, hj, ‹I.IsKInjective›, ?_⟩
  have hq : QuasiIso (((Scheme.Modules.pushforward f).mapHomologicalComplex _).map i) :=
    quasiIso_pushforward_map_of_hasAcyclicPreimages (K := c) (I := I) f
      (hasAcyclicPreimages_cechFunctor_single U f hUi hUf F) i
  let b := ((Scheme.Modules.pullback π.left).mapHomologicalComplex (ComplexShape.up ℤ)).map
    (((Scheme.Modules.pushforward f).mapHomologicalComplex _).map i)
  have : QuasiIso b := inferInstance
  let e : ((qcProp Y.left).ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((qcPushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((cechFunctor U).obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj F))) ≅
      ((Scheme.Modules.pushforward f).mapHomologicalComplex _).obj c :=
    HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) fun _ _ _ =>
      (Category.id_comp _).trans (Category.comp_id _).symm
  exact ⟨DerivedCategory.Q.mapIso
      (((Scheme.Modules.pullback π.left).mapHomologicalComplex _).mapIso e) ≪≫
    asIso (DerivedCategory.Q.map b)⟩

end Cech

end ClassicalLanglands

end
