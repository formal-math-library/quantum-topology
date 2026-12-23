import Canon.Lemmas.CategoryTheory.Functor.RightDeformation
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Adapted
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Derived direct images of complexes of quasi-coherent modules

Let `f : X ⟶ Y` be quasi-compact and quasi-separated and `U` a finite cover of `X` whose
intersections meet the preimages of affine opens in affine opens. The direct image of the Čech
resolution preserves quasi-isomorphisms of unbounded complexes of quasi-coherent modules, and it
induces the right derived functor of the direct image.

## Main results

* `Scheme.Modules.quasiIso_map_cechFunctor_pushforward`
* `Scheme.Modules.derivedPushforward`, `Scheme.Modules.isRightDerivedFunctor_derivedPushforward`
-/

universe w w' u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- Sections over an affine open preserve homology on quasi-coherent modules. -/
theorem preservesHomology_affineSections {W : X.Opens} (hW : IsAffineOpen W) :
    (affineSections W).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun _ hS ↦ exact_affineSections hW hS

variable (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]

/-- The direct image of quasi-coherent modules. -/
def qcPushforward : (qcProp X).FullSubcategory ⥤ (qcProp Y).FullSubcategory :=
  (qcProp Y).lift ((qcProp X).ι ⋙ pushforward f) fun M ↦
    isQuasicoherent_pushforward_obj f (M := M.obj)

instance : (qcPushforward f).Additive where
  map_add {_ _ φ ψ} := InducedCategory.hom_ext ((pushforward f).map_add (f := φ.hom) (g := ψ.hom))

variable {ι : Type} [LinearOrder ι] (U : ι → X.Opens) [∀ s : Finset ι, QuasiCompact (s.inf U).ι]

omit [QuasiCompact f] [QuasiSeparated f] [LinearOrder ι] in
/-- Sections over `V` of the level `s` are exact as soon as `U_s ⊓ V` is affine. -/
lemma preservesHomology_qcCechSystem_sections {s : Finset ι} {V : X.Opens}
    (h : IsAffineOpen (s.inf U ⊓ V)) :
    ((qcCechSystem U).flip.obj s ⋙ affineSections V).PreservesHomology := by
  refine Functor.preservesHomology_of_map_exact _ fun S hS ↦ ?_
  let e (M : (qcProp X).FullSubcategory) :
      ((qcCechSystem U).flip.obj s ⋙ affineSections V).obj M ≅
        (affineSections (s.inf U ⊓ V)).obj M :=
    AddEquiv.toAddCommGrpIso (extendEquiv (s.inf U) M.obj V)
  refine (ShortComplex.exact_iff_of_iso ?_).2 (exact_affineSections h hS)
  refine ShortComplex.isoMk (e S.X₁) (e S.X₂) (e S.X₃) ?_ ?_ <;> ext x <;>
    exact (extendEquiv_extendOpenMap _ _ _).symm

variable [Fintype ι]

variable (hUf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
  IsAffineOpen (s.inf U ⊓ f ⁻¹ᵁ W))
include hUf

/-- The direct image of the Čech resolution preserves quasi-isomorphisms. -/
theorem quasiIso_map_cechFunctor_pushforward {K L : CochainComplex (qcProp X).FullSubcategory ℤ}
    (φ : K ⟶ L) [QuasiIso φ] :
    QuasiIso (((qcPushforward f).mapHomologicalComplex (.up ℤ)).map ((cechFunctor U).map φ)) := by
  refine quasiIso_of_affineSections (fun _ : Unit ↦ (⊤ : Y.Opens)) (ciSup_const) _ fun W hW _ ↦ ?_
  let F := affineSections (X := X) (f ⁻¹ᵁ W)
  suffices QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map ((cechFunctor U).map φ)) from this
  let hu := AlternatingCech.isUpperFamily_nonemptyFamily ι
  rw [← quasiIso_iff_comp_right _
    (AlternatingCech.mapTotalIso F hu ((qcCechComplexSystem U).obj L)).hom]
  have := AlternatingCech.mapTotalIso_naturality F hu ((qcCechComplexSystem U).map φ)
  have hq : QuasiIso ((AlternatingCech.totalFunctor hu).map
      (Functor.whiskerRight ((qcCechComplexSystem U).map φ) (F.mapHomologicalComplex _))) := by
    refine AlternatingCech.quasiIso_mapTotal hu _ fun s hs ↦ ?_
    have := preservesHomology_qcCechSystem_sections U
      (hUf s (AlternatingCech.mem_nonemptyFamily.1 hs) W hW)
    exact (inferInstance : QuasiIso
      ((((qcCechSystem U).flip.obj s ⋙ F).mapHomologicalComplex (.up ℤ)).map φ))
  erw [this]
  infer_instance

omit hUf in
/-- The augmentation of a Čech resolution of a Čech resolution stays a quasi-isomorphism after
direct image. -/
theorem quasiIso_map_cechUnit_pushforward (K : CochainComplex (qcProp X).FullSubcategory ℤ) :
    QuasiIso (((qcPushforward f).mapHomologicalComplex (.up ℤ)).map
      ((cechUnit U).app ((cechFunctor U).obj K))) :=
  quasiIso_of_affineSections (fun _ : Unit ↦ (⊤ : Y.Opens)) ciSup_const _ fun W _ _ ↦
    quasiIso_sections_cechUnit_cechFunctor U K (f ⁻¹ᵁ W)

section Derived

variable [HasDerivedCategory.{w} (qcProp X).FullSubcategory]
  [HasDerivedCategory.{w'} (qcProp Y).FullSubcategory]

omit [HasDerivedCategory.{w} (qcProp X).FullSubcategory] in
/-- Direct images of Čech resolutions invert quasi-isomorphisms in the derived category. -/
lemma isInvertedBy_cechFunctor_pushforward :
    (HomologicalComplex.quasiIso (qcProp X).FullSubcategory (.up ℤ)).IsInvertedBy
      (cechFunctor U ⋙ (qcPushforward f).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) :=
  fun _ _ φ hφ ↦
    have : QuasiIso φ := hφ
    have := quasiIso_map_cechFunctor_pushforward f U hUf φ
    (inferInstance : IsIso (DerivedCategory.Q.map
      (((qcPushforward f).mapHomologicalComplex (.up ℤ)).map ((cechFunctor U).map φ))))

/-- The derived direct image: the functor induced by the direct image of Čech resolutions. -/
def derivedPushforward :
    DerivedCategory (qcProp X).FullSubcategory ⥤ DerivedCategory (qcProp Y).FullSubcategory :=
  Localization.lift _ (isInvertedBy_cechFunctor_pushforward f U hUf) DerivedCategory.Q

instance : Localization.Lifting DerivedCategory.Q
    (HomologicalComplex.quasiIso (qcProp X).FullSubcategory (.up ℤ))
    (cechFunctor U ⋙ (qcPushforward f).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (derivedPushforward f U hUf) := by
  unfold derivedPushforward
  infer_instance

/-- The canonical map from the direct image to the derived direct image. -/
def derivedPushforwardUnit : (qcPushforward f).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶
    DerivedCategory.Q ⋙ derivedPushforward f U hUf :=
  Functor.resolutionUnit (HomologicalComplex.quasiIso _ (.up ℤ)) (cechUnit U) _

/-- The canonical map is invertible on Čech resolutions. -/
lemma isIso_derivedPushforwardUnit_app (K : CochainComplex (qcProp X).FullSubcategory ℤ) :
    IsIso ((derivedPushforwardUnit f U hUf).app ((cechFunctor U).obj K)) := by
  refine Functor.isIso_resolutionUnit_app _ _ _ (fun K ↦ ?_) K
  have := quasiIso_map_cechUnit_pushforward f U K
  rw [Functor.comp_map]
  infer_instance

/-- **The derived direct image**: for a cover, the direct image of the Čech resolution is the
right derived functor of the direct image. -/
theorem isRightDerivedFunctor_derivedPushforward (hU : ⨆ i, U i = ⊤) :
    (derivedPushforward f U hUf).IsRightDerivedFunctor (derivedPushforwardUnit f U hUf)
      (HomologicalComplex.quasiIso _ (.up ℤ)) :=
  Functor.isRightDerivedFunctor_of_resolution (cechUnit U) _
    (fun K ↦ quasiIso_cechUnit_app U hU K) (isIso_derivedPushforwardUnit_app f U hUf)

/-- It remains a right derived functor after composition with any functor. -/
theorem isRightDerivedFunctor_derivedPushforward_comp (hU : ⨆ i, U i = ⊤) {E : Type*}
    [Category* E] (G : DerivedCategory (qcProp Y).FullSubcategory ⥤ E) :
    (derivedPushforward f U hUf ⋙ G).IsRightDerivedFunctor
      (Functor.whiskerRight (derivedPushforwardUnit f U hUf) G ≫ (Functor.associator _ _ _).hom)
      (HomologicalComplex.quasiIso _ (.up ℤ)) :=
  Functor.isRightDerivedFunctor_whiskerRight_of_resolution (cechUnit U) _ G
    (fun K ↦ quasiIso_cechUnit_app U hU K) (isIso_derivedPushforwardUnit_app f U hUf)

end Derived

end AlgebraicGeometry.Scheme.Modules
