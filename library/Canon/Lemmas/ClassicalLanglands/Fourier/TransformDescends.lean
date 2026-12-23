import Canon.Lemmas.Algebra.Homology.AlternatingCech.Derived
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Natural
import Canon.Lemmas.Algebra.Homology.AlternatingCech.TotalPreserves
import Canon.Lemmas.Algebra.Homology.DerivedCategory.DescendLift
import Canon.Lemmas.Algebra.Homology.FiniteTotalisation
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.LeftAdjoint
import Canon.Lemmas.Algebra.Homology.TotalPreserves
import Canon.Lemmas.Algebra.Homology.TotalisationTriangle
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.ComplexResolution
import Canon.Lemmas.ClassicalLanglands.Fourier.Transform
import Canon.Lemmas.ClassicalLanglands.Fourier.TransformTerms
import Canon.Lemmas.SatakeTheory.RankOne.ComplexTransformations
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape
import Canon.Lemmas.SatakeTheory.RankOne.SectionComplexes

/-!
# The transform of D-modules descends to derived categories

The transform by Čech complexes commutes with shifts and carries cone triangles to cone
triangles. If the intersections of the opens lie over affine opens of `X` and meet the preimages
of affine opens of `S` in affine opens, `p` is flat and `P` invertible, it preserves
quasi-isomorphisms, monomorphisms and colimits, hence is a left adjoint.

## Main results

* `ClassicalLanglands.ConnectionAlong.commShiftCechTransformQc`
* `ClassicalLanglands.ConnectionAlong.mapsConeTriangles_cechTransformQc`,
  `ClassicalLanglands.ConnectionAlong.mapsQuasiIsos_cechTransformQc`
* `ClassicalLanglands.ConnectionAlong.preservesMonomorphisms_cechTransformQc`,
  `ClassicalLanglands.ConnectionAlong.isLeftAdjoint_cechTransformQc`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
  AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalLanglands.ConnectionAlong

variable {k : Type u} [Field k] {X Z S : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X}
  {q : Z ⟶ S} {P : Z.left.Modules} [P.IsQuasicoherent] (C : ConnectionAlong p q P)

/-- `M ↦ DR(p^* M ⊗ P)` is additive. -/
instance additive_deRhamFunctor (n : ℕ) :
    ((isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n).Additive where
  map_add := HomologicalComplex.hom_ext _ _ fun j =>
    (C.additive_deRhamFunctor_eval n j).map_add

instance commShiftTotalDeRham (n : ℕ) : (C.totalDeRham n).CommShift ℤ :=
  HomologicalComplex₂.totalisationCommShift ((isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n)

instance mapsConeTriangles_totalDeRham (n : ℕ) :
    CochainComplex.MapsConeTriangles (C.totalDeRham n) :=
  have := SheafOfModules.isGrothendieckAbelian (pulledBackSheaf q.left)
  HomologicalComplex₂.mapsConeTriangles_totalisation
    ((isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n)

variable {κ : Type} [LinearOrder κ] [Fintype κ] (V : κ → Z.left.Opens)

instance commShiftCechTransform (n : ℕ) : (C.cechTransform n V).CommShift ℤ :=
  inferInstanceAs ((C.totalDeRham n ⋙
    AlternatingCech.totalOn (extendSystem (R := pulledBackSheaf q.left) V)
      (AlternatingCech.isUpperFamily_nonemptyFamily κ) ⋙
    (relativePushforward q.left).mapHomologicalComplex (ComplexShape.up ℤ)).CommShift ℤ)

instance mapsConeTriangles_cechTransform (n : ℕ) :
    CochainComplex.MapsConeTriangles (C.cechTransform n V) :=
  have := SheafOfModules.isGrothendieckAbelian (pulledBackSheaf q.left)
  inferInstanceAs (CochainComplex.MapsConeTriangles (C.totalDeRham n ⋙
    AlternatingCech.totalOn (extendSystem (R := pulledBackSheaf q.left) V)
      (AlternatingCech.isUpperFamily_nonemptyFamily κ) ⋙
    (relativePushforward q.left).mapHomologicalComplex (ComplexShape.up ℤ)))

variable {n : ℕ} (F : Fin n → vectorFields X ⊤)
  (hF : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
    ∑ j, a j • restrictVectorField (le_top : U ≤ ⊤) (F j))
  [QuasiCompact q.left] [QuasiSeparated q.left] [∀ s : Finset κ, QuasiCompact (s.inf V).ι]

attribute [local instance] sectionsAlgebra

/-- The transform commutes with shifts as the transform to all modules does. -/
instance commShiftCechTransformQc : (C.cechTransformQc V F hF).CommShift ℤ :=
  letI : (C.cechTransformQc V F hF ⋙
      (Scheme.Modules.qcProp S.left).ι.mapHomologicalComplex (ComplexShape.up ℤ)).CommShift ℤ :=
    C.commShiftCechTransform V n
  Functor.CommShift.ofComp (Iso.refl (C.cechTransformQc V F hF ⋙
    (Scheme.Modules.qcProp S.left).ι.mapHomologicalComplex (ComplexShape.up ℤ))) ℤ

/-- The transform carries cone triangles to cone triangles. -/
instance mapsConeTriangles_cechTransformQc :
    CochainComplex.MapsConeTriangles (C.cechTransformQc V F hF) :=
  letI : (C.cechTransformQc V F hF ⋙
      (Scheme.Modules.qcProp S.left).ι.mapHomologicalComplex (ComplexShape.up ℤ)).CommShift ℤ :=
    C.commShiftCechTransform V n
  haveI : CochainComplex.MapsConeTriangles (C.cechTransformQc V F hF ⋙
      (Scheme.Modules.qcProp S.left).ι.mapHomologicalComplex (ComplexShape.up ℤ)) :=
    C.mapsConeTriangles_cechTransform V n
  CochainComplex.mapsConeTriangles_of_comp (C.cechTransformQc V F hF)
    (Scheme.Modules.qcProp S.left).ι

/-- The Čech diagrams of sections over the preimage of an open of `S`. -/
abbrev sectionsSystem (W : S.left.Opens) :
    SheafOfModules.{u} (pulledBackSheaf q.left) ⥤ Finset κ ⥤ AddCommGrpCat.{u} :=
  extendSystem (R := pulledBackSheaf q.left) V ⋙
    (Functor.whiskeringRight _ _ _).obj (sectionsAt (q.left ⁻¹ᵁ W))

/-- The sections of the transform over an open of `S` are the Čech complex of the sections of the
total de Rham complex. -/
def cechSectionsIso (W : S.left.Opens) :
    C.cechTransformQc V F hF ⋙ (affineSections W).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      C.totalDeRham n ⋙ AlternatingCech.totalOn (sectionsSystem (q := q) V W)
        (AlternatingCech.isUpperFamily_nonemptyFamily κ) :=
  haveI : PreservesFiniteBiproducts (sectionsAt (R := pulledBackSheaf q.left) (q.left ⁻¹ᵁ W)) :=
    Functor.preservesFiniteBiproductsOfAdditive _
  SatakeTheory.RankOne.liftTermsPostcomp (T := C.totalDeRham n)
    (R := relativePushforward q.left) (G := Scheme.Modules.openSectionsFunctor W)
    (AlternatingCech.totalOnPostcompIso (extendSystem (R := pulledBackSheaf q.left) V)
      (AlternatingCech.isUpperFamily_nonemptyFamily κ) (sectionsAt (q.left ⁻¹ᵁ W)))

include hF in
/-- The sections of the total de Rham complex over an open are the totalisation of the sections. -/
def totalDeRhamSectionsIso (A : Z.left.Opens) :
    HomologicalComplex₂.totalisation (((isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n) ⋙
        (sectionsAt A).mapHomologicalComplex (ComplexShape.up ℤ)) ≅
      C.totalDeRham n ⋙ (sectionsAt A).mapHomologicalComplex (ComplexShape.up ℤ) :=
  HomologicalComplex₂.totalisationMapIsoOfFinite (sectionsAt A)
    ((isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n) (Finset.Icc (-(n : ℤ)) 0)
    fun M j hj => C.isZero_deRhamFunctor_X F hF M.obj j hj

/-- The terms of the Čech complex of the sections are the sections on the intersections. -/
def sectionsSystemIso (W : S.left.Opens) (s : Finset κ) :
    sectionsSystem (q := q) V W ⋙ (evaluation (Finset κ) AddCommGrpCat.{u}).obj s ≅
      sectionsAt (s.inf V ⊓ q.left ⁻¹ᵁ W) :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    fun _ => (Category.comp_id _).trans (Category.id_comp _).symm

variable (hflat : Flat p.left) (hP : P.IsInvertible)
  (hVX : ∀ i, ∃ U : X.left.Opens, IsAffineOpen U ∧ V i ≤ p.left ⁻¹ᵁ U)
  (hVq : ∀ s : Finset κ, s.Nonempty → ∀ W : S.left.Opens, IsAffineOpen W →
    IsAffineOpen (s.inf V ⊓ q.left ⁻¹ᵁ W))

omit [LinearOrder κ] [Fintype κ] [QuasiCompact q.left] [QuasiSeparated q.left]
  [∀ s : Finset κ, QuasiCompact (s.inf V).ι] in
include hVX in
/-- The intersections lie over affine opens of `X`. -/
theorem exists_affine_over {s : Finset κ} (hs : s.Nonempty) (W : S.left.Opens) :
    ∃ U : X.left.Opens, IsAffineOpen U ∧ s.inf V ⊓ q.left ⁻¹ᵁ W ≤ p.left ⁻¹ᵁ U := by
  obtain ⟨i, hi⟩ := hs
  obtain ⟨U, hU, hiU⟩ := hVX i
  exact ⟨U, hU, inf_le_left.trans ((Finset.inf_le hi).trans hiU)⟩

include hflat hP hVX hVq in
/-- The transform preserves quasi-isomorphisms. -/
theorem mapsQuasiIsos_cechTransformQc :
    CochainComplex.MapsQuasiIsos (C.cechTransformQc V F hF) := by
  refine ⟨fun {K L} φ hφ => Scheme.Modules.quasiIso_of_affineSections
    (fun _ : Unit => (⊤ : S.left.Opens)) ciSup_const _ fun W hW _ => ?_⟩
  refine SatakeTheory.RankOne.quasiIso_map_of_iso_totalOn (by exact rfl) (by exact rfl)
    (C.cechSectionsIso V F hF W) (fun s => sectionsAt (s.inf V ⊓ q.left ⁻¹ᵁ W))
    (sectionsSystemIso (q := q) V W) (Finset.Icc (-(n : ℤ)) 0)
    (fun b hb => (Finset.mem_Icc.1 hb).2)
    (fun M b hb => C.isZero_deRhamFunctor_X F hF M.obj b hb) (fun s hs b => ?_) (fun s hs b => ?_)
    φ hφ
  · have hs' := AlternatingCech.mem_nonemptyFamily.1 hs
    obtain ⟨U, hU, hle⟩ := exists_affine_over (q := q) V hVX hs' W
    exact C.preservesFiniteLimits_deRhamSections hle hU (hVq s hs' W hW) F hF hflat hP b
  · have hs' := AlternatingCech.mem_nonemptyFamily.1 hs
    obtain ⟨U, hU, hle⟩ := exists_affine_over (q := q) V hVX hs' W
    have := C.preservesColimits_deRhamSections hle hU (hVq s hs' W hW) F hF b
    exact PreservesColimits.preservesFiniteColimits _

variable [AlgebraicGeometry.IsNoetherian X.left] [CharZero k] [Smooth X.hom]

omit [AlgebraicGeometry.IsNoetherian X.left] [CharZero k] [Smooth X.hom] in
include hflat hP hVX hVq in
/-- Each degree of the transform preserves finite limits. -/
theorem preservesFiniteLimits_cechTransformQc_eval (m : ℤ) :
    PreservesFiniteLimits (C.cechTransformQc V F hF ⋙ HomologicalComplex.eval _ _ m) := by
  refine preservesFiniteLimits_of_affineSections _ fun W hW => ?_
  have := AlternatingCech.preservesFiniteLimits_comp_totalOn_eval (sectionsSystem (q := q) V W)
    (AlternatingCech.isUpperFamily_nonemptyFamily κ) m (C.totalDeRham n) fun s hs j => by
      have hs' := AlternatingCech.mem_nonemptyFamily.1 hs
      obtain ⟨U, hU, hle⟩ := exists_affine_over (q := q) V hVX hs' W
      let A := s.inf V ⊓ q.left ⁻¹ᵁ W
      let Φ := ((isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n) ⋙
        (sectionsAt A).mapHomologicalComplex (ComplexShape.up ℤ)
      have (b : ℤ) : PreservesFiniteLimits
          (Φ ⋙ HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.up ℤ) b) :=
        C.preservesFiniteLimits_deRhamSections hle hU (hVq s hs' W hW) F hF hflat hP b
      have := HomologicalComplex₂.preservesFiniteLimits_totalisation_eval Φ j
      exact preservesFiniteLimits_of_natIso
        (Functor.isoWhiskerRight (C.totalDeRhamSectionsIso F hF A)
          (HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.up ℤ) j) ≪≫
        Functor.isoWhiskerLeft (C.totalDeRham n ⋙ HomologicalComplex.eval _ _ j)
          (sectionsSystemIso (q := q) V W s).symm)
  exact preservesFiniteLimits_of_natIso ((Functor.associator _ _ _).symm ≪≫
    (Functor.isoWhiskerRight (C.cechSectionsIso V F hF W)
      (HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.up ℤ) m)).symm)

omit [AlgebraicGeometry.IsNoetherian X.left] [CharZero k] [Smooth X.hom] in
include hflat hP hVX hVq in
/-- The transform preserves monomorphisms. -/
theorem preservesMonomorphisms_cechTransformQc :
    (C.cechTransformQc V F hF).PreservesMonomorphisms where
  preserves {K L} φ _ := HomologicalComplex.mono_of_mono_f _ fun m => by
    have := C.preservesFiniteLimits_cechTransformQc_eval V F hF hflat hP hVX hVq m
    exact (C.cechTransformQc V F hF ⋙ HomologicalComplex.eval _ _ m).map_mono φ

omit [AlgebraicGeometry.IsNoetherian X.left] [CharZero k] [Smooth X.hom] in
include hVX hVq in
/-- The transform preserves colimits. -/
theorem preservesColimits_cechTransformQc :
    PreservesColimitsOfSize.{u, u} (C.cechTransformQc V F hF) := by
  refine ⟨fun {J} _ => HomologicalComplex.preservesColimitsOfShape_of_eval _ fun m => ?_⟩
  refine preservesColimitsOfShape_of_affineSections _ J fun W hW => ?_
  have := AlternatingCech.preservesColimitsOfShape_comp_totalOn_eval (sectionsSystem (q := q) V W)
    (AlternatingCech.isUpperFamily_nonemptyFamily κ) m (C.totalDeRham n) J fun s hs j => by
      have hs' := AlternatingCech.mem_nonemptyFamily.1 hs
      obtain ⟨U, hU, hle⟩ := exists_affine_over (q := q) V hVX hs' W
      let A := s.inf V ⊓ q.left ⁻¹ᵁ W
      let Φ := ((isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n) ⋙
        (sectionsAt A).mapHomologicalComplex (ComplexShape.up ℤ)
      have (b : ℤ) : PreservesColimitsOfShape J
          (Φ ⋙ HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.up ℤ) b) :=
        have := C.preservesColimits_deRhamSections hle hU (hVq s hs' W hW) F hF b
        inferInstanceAs (PreservesColimitsOfShape J (C.deRhamSections A n b))
      have := HomologicalComplex₂.preservesColimitsOfShape_totalisation_eval Φ j J
      exact preservesColimitsOfShape_of_natIso
        (Functor.isoWhiskerRight (C.totalDeRhamSectionsIso F hF A)
          (HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.up ℤ) j) ≪≫
        Functor.isoWhiskerLeft (C.totalDeRham n ⋙ HomologicalComplex.eval _ _ j)
          (sectionsSystemIso (q := q) V W s).symm)
  exact preservesColimitsOfShape_of_natIso ((Functor.associator _ _ _).symm ≪≫
    (Functor.isoWhiskerRight (C.cechSectionsIso V F hF W)
      (HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.up ℤ) m)).symm)

include hVX hVq in
/-- **The transform is a left adjoint.** -/
theorem isLeftAdjoint_cechTransformQc : (C.cechTransformQc V F hF).IsLeftAdjoint :=
  have := C.preservesColimits_cechTransformQc V F hF hVX hVq
  CochainComplex.isLeftAdjoint_of_preservesColimits _

end ClassicalLanglands.ConnectionAlong

end
