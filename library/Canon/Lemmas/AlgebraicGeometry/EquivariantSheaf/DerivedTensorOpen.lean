/-
Derived tensor products of modules, open by open.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.DerivedTensor
import Canon.Lemmas.Algebra.Homology.ResolutionTensor.Diagonal
import Canon.Lemmas.Algebra.Homology.ResolutionTensor.External
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BarOpenHomology
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductCoherent
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SingleObjects

/-!
# Derived tensor products of modules, open by open

On an open `U` the cohomology of the derived tensor product of two modules in degree zero is that
of a flat resolution over `X.ring U` of the sections of the first, tensored with the sections of
the second.

## Main results

* `GradedRingDiagram.DerivedTensorOpen.nonempty_derivedTensor_single_iso`
* `GradedRingDiagram.DerivedTensorOpen.nonempty_homology_diagonal_bar_iso`
-/

open CategoryTheory CategoryTheory.Linear Limits MonoidalCategory ComplexShape HomologicalComplex
open scoped TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.DerivedTensorOpen

open CategoryTheory.Linear.RightModule

/-- Extension of scalars along a left inverse is tensoring with the target, restricted along a
section. -/
def extendScalarsSectionIso {R T : Type} [CommRing R] [CommRing T] (p : R →+* T) (μ : T →+* R)
    (hp : μ.comp p = RingHom.id R) :
    ModuleCat.extendScalars.{0, 0, 0} μ ≅
      tensorRight ((ModuleCat.restrictScalars μ).obj (ModuleCat.of R R)) ⋙
        ModuleCat.restrictScalars p :=
  let r := ModuleCat.restrictScalars.{0} μ
  let s := ModuleCat.restrictScalars.{0} p
  let e : r ⋙ s ≅ 𝟭 _ :=
    (ModuleCat.restrictScalarsComp'.{0} p μ _ rfl).symm ≪≫ ModuleCat.restrictScalarsId' _ hp
  (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ e.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (show ModuleCat.extendScalars.{0, 0, 0} μ ⋙ r ≅ _ from
        BraidedCategory.tensorLeftIsoTensorRight (r.obj (ModuleCat.of R R))) s

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} (M N : X.Modules)

/-- The derived tensor product of modules in degree zero is the bar complex of their external
product along the diagonal. -/
theorem nonempty_derivedTensor_single_iso :
    Nonempty (((derivedTensor X).obj (DerivedCategory.Q.obj ((single _ (up ℤ) 0).obj M))).obj
        (DerivedCategory.Q.obj ((single _ (up ℤ) 0).obj N)) ≅
      DerivedCategory.Q.obj ((bar (Map.diagonal X).bimodule).obj
        (((externalProduct X X).obj M).obj N))) := by
  obtain ⟨e⟩ := BarOpen.nonempty_derivedPullback_single_iso (Map.diagonal X)
    (((externalProduct X X).obj M).obj N)
  exact ⟨(derivedPullback (Map.diagonal X)).mapIso
    (((Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
        (HomologicalComplex.quasiIso X.Modules (up ℤ))
        (HomologicalComplex.quasiIso X.Modules (up ℤ))
        (externalTotal X X ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
        (Localization.lift₂ _ (isInvertedBy₂_externalTotal X X) DerivedCategory.Q
          DerivedCategory.Q)).app _).app _ ≪≫
      DerivedCategory.Q.mapIso (externalTotalSingleIso M N)) ≪≫ e⟩

/-- **Derived tensor products of modules are derived tensor products on sections.** -/
theorem nonempty_homology_diagonal_bar_iso (U : P)
    {F : CochainComplex (ModuleCat.{0} (X.ring U)) ℤ} [F.IsStrictlyLE 0]
    (hF : ∀ p, Module.Flat (X.ring U) (F.X p))
    (π : F ⟶ (single _ (up ℤ) 0).obj ((totFunctor U).obj M)) [QuasiIso π] (n : ℤ) :
    Nonempty ((((totFunctor U).mapHomologicalComplex (up ℤ)).obj
        ((bar (Map.diagonal X).bimodule).obj (((externalProduct X X).obj M).obj N))).homology n ≅
      (((tensorRight ((totFunctor U).obj N)).mapHomologicalComplex (up ℤ)).obj F).homology n) := by
  let W₀ := ((externalProduct X X).obj M).obj N
  let p := ModuleCat.leftRingHom ℂ (X.ring U) (X.ring U)
  let q := ModuleCat.rightRingHom ℂ (X.ring U) (X.ring U)
  let μ : X.ring U ⊗[ℂ] X.ring U →+* X.ring U := ((Map.diagonal X).app U).toRingHom
  have hp : μ.comp p = RingHom.id _ := RingHom.ext fun a =>
    (Algebra.TensorProduct.lift_tmul (AlgHom.id ℂ _) (AlgHom.id ℂ _)
      (fun _ _ => Commute.all _ _) a 1).trans (mul_one a)
  have hq : μ.comp q = RingHom.id _ := RingHom.ext fun a =>
    (Algebra.TensorProduct.lift_tmul (AlgHom.id ℂ _) (AlgHom.id ℂ _)
      (fun _ _ => Commute.all _ _) 1 a).trans (one_mul a)
  let ι : Tot M U ⊗[ℂ] Tot N U ≃+ Tot W₀ (U, U) :=
    (External.totEquivPairTot M N (U, U)).symm.toAddEquiv
  have hι (a b : X.ring U) (x : Tot M U) (y : Tot N U) :
      ι ((a • x) ⊗ₜ[ℂ] (b • y)) =
        (show (X.prod X).ring (U, U) from a ⊗ₜ[ℂ] b) • ι (x ⊗ₜ[ℂ] y) := by
    apply ι.symm.injective
    rw [AddEquiv.symm_apply_apply]
    refine Eq.trans ?_ (External.totToPairTot_smul M N (U, U) _ _).symm
    rw [show External.totToPairTot M N (U, U) (ι (x ⊗ₜ[ℂ] y)) = x ⊗ₜ[ℂ] y from
      ι.symm_apply_apply _]
    erw [External.pairAct_tmul, TensorProduct.map_tmul]
    rfl
  let (K : X.Modules) : Module ℂ ((totFunctor U).obj K) := inferInstanceAs (Module ℂ (Tot K U))
  have (K : X.Modules) : IsScalarTower ℂ (X.ring U) ((totFunctor U).obj K) :=
    inferInstanceAs (IsScalarTower ℂ (X.ring U) (Tot K U))
  let eW := ModuleCat.externalProductIso (k := ℂ) (M := (totFunctor U).obj M)
    (N := (totFunctor U).obj N) (W := (totFunctor (U, U)).obj W₀) ι hι
  have hN := ModuleCat.flat_restrictScalars_extendScalars (k := ℂ) (A := X.ring U)
    ((totFunctor U).obj N)
  let C : CochainComplex (ModuleCat.{0} (X.ring U ⊗[ℂ] X.ring U)) ℤ := totResolution W₀ (U, U)
  have : CochainComplex.IsStrictlyLE C 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyLE (totResolution W₀ (U, U)) 0)
  let τ : C ⟶ (single _ (up ℤ) 0).obj ((totFunctor (U, U)).obj W₀ :
      ModuleCat.{0} (X.ring U ⊗[ℂ] X.ring U)) := totResolutionAug W₀ (U, U)
  have : QuasiIso τ := inferInstanceAs (QuasiIso (totResolutionAug W₀ (U, U)))
  have hC (i : ℤ) : Module.Flat (X.ring U ⊗[ℂ] X.ring U) (C.X i) :=
    inferInstanceAs (Module.Flat ((X.prod X).ring (U, U)) ((totResolution W₀ (U, U)).X i))
  obtain ⟨e⟩ := CochainComplex.nonempty_homology_restrictScalars_diagonal p q μ hp hq
    (ModuleCat.flat_rightRingHom ℂ (X.ring U) (X.ring U)) hN eW hC τ hF π n
  exact ⟨(homologyFunctor _ _ n).mapIso (BarOpen.barIso (Map.diagonal X) U W₀).symm ≪≫
    (homologyFunctor _ _ n).mapIso
      ((NatIso.mapHomologicalComplex (extendScalarsSectionIso p μ hp) (up ℤ)).app C) ≪≫
    (show _ ≅ _ from CochainComplex.homologyRestrictScalarsIso p
      (((tensorRight ((ModuleCat.restrictScalars μ).obj
        (ModuleCat.of (X.ring U) (X.ring U)))).mapHomologicalComplex (up ℤ)).obj C) n) ≪≫ e⟩

end AlgebraicGeometry.GradedRingDiagram.DerivedTensorOpen

end
