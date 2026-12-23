/-
Sums of weights of pullbacks.
-/
import Canon.Lemmas.Algebra.Homology.ResolutionTensor
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Pairing
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BarOpen
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BarExact
import Mathlib.RingTheory.FiniteType

/-!
# Sums of weights of pullbacks

Where the bar complex is exact away from degree zero the sum of the weights of the tensor product
with the bimodule of a morphism is the extension of scalars of that of the module.  So a pairing
into a module whose sums of weights are finite and isomorphic to these extensions is an
isomorphism as soon as it is surjective on them.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.nonempty_tot_tensorWith_iso`
* `AlgebraicGeometry.GradedRingDiagram.isIso_descTensor_of_surjective`
-/

open CategoryTheory CategoryTheory.Linear Limits ComplexShape HomologicalComplex MonoidalCategory

noncomputable section

namespace CochainComplex

/-- A flat resolution extended along a ring map still resolves the extended module in degree
zero. -/
theorem quasiIsoAt_zero_map_extendScalars {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {F : CochainComplex (ModuleCat.{0} R) ℤ} [F.IsStrictlyLE 0] {M : ModuleCat.{0} R}
    (π : F ⟶ (single _ (up ℤ) 0).obj M) [QuasiIso π] :
    QuasiIsoAt (((ModuleCat.extendScalars.{0, 0, 0} f).mapHomologicalComplex _).map π) 0 := by
  let r := ModuleCat.restrictScalars.{0} f
  let L := r.obj (ModuleCat.of S S)
  let ε : ModuleCat.extendScalars.{0, 0, 0} f ⋙ r ≅ tensorRight L :=
    show tensorLeft L ≅ tensorRight L from BraidedCategory.tensorLeftIsoTensorRight L
  let E' := (ModuleCat.extendScalars.{0, 0, 0} f).mapHomologicalComplex (up ℤ)
  refine (quasiIsoAt_map_iff_of_preservesHomology (E'.map π) r 0).1 ?_
  have h := quasiIsoAt_zero_tensorRight π L
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (up ℤ) 0
  rw [quasiIsoAt_iff_isIso_homologyMap] at h ⊢
  let g := ((tensorRight L).mapHomologicalComplex (up ℤ)).map π
  let g' := ((ModuleCat.extendScalars.{0, 0, 0} f ⋙ r).mapHomologicalComplex (up ℤ)).map π
  have e : Arrow.mk g' ≅ Arrow.mk g := Arrow.isoMk
    ((NatIso.mapHomologicalComplex ε (up ℤ)).app F)
    ((NatIso.mapHomologicalComplex ε (up ℤ)).app _)
    ((NatTrans.mapHomologicalComplex ε.hom (up ℤ)).naturality π).symm
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (H.mapArrow.mapIso e)).2 h

end CochainComplex

namespace AlgebraicGeometry.GradedRingDiagram

open CategoryTheory.Linear.RightModule

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} (φ : Map X Y) {N : Y.Modules}

/-- **The sum of the weights of a pullback** is the extension of scalars. -/
theorem nonempty_tot_tensorWith_iso
    (h : ∀ i : ℤ, i ≠ 0 → ((bar φ.bimodule).obj N).ExactAt i) (U : P) :
    Nonempty ((totFunctor U).obj ((tensorWith φ.bimodule).obj N) ≅
      (ModuleCat.extendScalars (φ.app U).toRingHom).obj ((totFunctor (φ.base U)).obj N)) := by
  let E := ModuleCat.extendScalars.{0, 0, 0} (φ.app U).toRingHom
  let T := totFunctor (X := X) U
  let π := totResolutionAug N (φ.base U)
  have := CochainComplex.quasiIsoAt_zero_map_extendScalars (φ.app U).toRingHom π
  have := quasiIso_barToTensor_of_exactAt φ.bimodule h
  let α := (T.mapHomologicalComplex (up ℤ)).map ((barToTensor φ.bimodule).app N)
  have : QuasiIso α := quasiIso_map_of_preservesHomology _ T
  exact ⟨(singleObjHomologySelfIso (up ℤ) 0 _).symm ≪≫
    (homologyFunctor _ _ 0).mapIso ((singleMapHomologicalComplex T (up ℤ) 0).app _).symm ≪≫
    (isoOfQuasiIsoAt α 0).symm ≪≫
    (homologyFunctor _ _ 0).mapIso (BarOpen.barIso φ U N).symm ≪≫
    isoOfQuasiIsoAt ((E.mapHomologicalComplex (up ℤ)).map π) 0 ≪≫
    (homologyFunctor _ _ 0).mapIso ((singleMapHomologicalComplex E (up ℤ) 0).app _) ≪≫
    singleObjHomologySelfIso (up ℤ) 0 _⟩

/-- A map of modules bijective on sums of weights is an isomorphism. -/
theorem isIso_of_bijective_totMap {M L : X.Modules} (f : M ⟶ L)
    (h : ∀ U, Function.Bijective (totMap U f)) : IsIso f := by
  classical
  have key : ∀ A : X.Site, IsIso (f.hom.app A) := fun A => by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun y => ?_⟩
    · intro x x' hxx
      refine DirectSum.of_injective (β := fun d : ℤ => M.obj.obj (⟨A.pos, d⟩ : X.Site)) A.wt
        ((h A.pos).1 ?_)
      show totMapLin A.pos f (totOf M A.pos A.wt x) = totMapLin A.pos f (totOf M A.pos A.wt x')
      rw [totMapLin_totOf, totMapLin_totOf]
      exact congrArg _ hxx
    · obtain ⟨z, hz⟩ := (h A.pos).2 (totOf L A.pos A.wt y)
      refine ⟨z A.wt, (totMapLin_apply f z A.wt).symm.trans ?_⟩
      exact (congrArg (fun w : Tot L A.pos => w A.wt) hz).trans
        (DirectSum.lof_apply (R := ℂ) (M := fun d : ℤ => L.obj.obj (⟨A.pos, d⟩ : X.Site)) _ _)
  have : ∀ A : X.Site, IsIso ((valueAt ℂ A).map f) := key
  exact (RightModule.jointlyReflectIsomorphisms_valueAt (k := ℂ) (D := X.Site)).isIso f

/-- **A surjective pairing onto a finite module isomorphic to the extension of scalars on every
open is the pullback.** -/
theorem isIso_descTensor_of_surjective
    (h : ∀ i : ℤ, i ≠ 0 → ((bar φ.bimodule).obj N).ExactAt i) {L : X.Modules}
    (β : Pairing φ.bimodule N L) (hfin : ∀ U, Module.Finite (X.ring U) (Tot L U))
    (hiso : ∀ U, Nonempty ((ModuleCat.extendScalars (φ.app U).toRingHom).obj
      ((totFunctor (φ.base U)).obj N) ≅ (totFunctor U).obj L))
    (hsurj : ∀ U, Function.Surjective (totMap U β.descTensor)) : IsIso β.descTensor := by
  refine isIso_of_bijective_totMap _ fun U => ⟨?_, hsurj U⟩
  obtain ⟨e⟩ := nonempty_tot_tensorWith_iso φ h U
  obtain ⟨e'⟩ := hiso U
  let i : Tot L U ≃ₗ[X.ring U] Tot ((tensorWith φ.bimodule).obj N) U :=
    (e ≪≫ e').symm.toLinearEquiv
  have := hfin U
  have hi := OrzechProperty.injective_of_surjective_endomorphism
    (totMap U β.descTensor ∘ₗ i.toLinearMap) ((hsurj U).comp i.surjective)
  intro x x' hxx
  obtain ⟨y, rfl⟩ := i.surjective x
  obtain ⟨y', rfl⟩ := i.surjective x'
  exact congrArg i (hi hxx)

end AlgebraicGeometry.GradedRingDiagram

end
