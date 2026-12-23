/-
Sections of injective resolutions of quasi-coherent D-modules over affine opens.
-/
import Canon.DerivedGeometry.DModules
import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Affine
import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Resolution
import Canon.Lemmas.ClassicalLanglands.DModule.Exact

/-!
# Sections of injective resolutions of quasi-coherent D-modules

An injective sheaf of D-modules is flasque, so as an `O`-module it has no cohomology, and an
injective resolution of a quasi-coherent D-module has exact sections in positive degrees over
every affine open. This is how sheaves of maps out of a free module of finite rank into an
injective resolution are computed on affine opens.

## Main results

* `ClassicalLanglands.exists_app_d_eq_of_injective`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- An injective sheaf of D-modules is flasque. -/
theorem isFlasque_forgetAction_of_injective (I : SheafOfModules.{u} (differentialOperatorSheaf X))
    [Injective I] : ((forgetAction X).obj I).IsFlasque :=
  fun _ _ h => Scheme.Modules.surjective_map_of_injective I (homOfLE h)

variable {F : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- Over an affine open the sections of an injective resolution of a quasi-coherent D-module are
exact in positive degrees. -/
theorem exists_app_d_eq_of_injective (hF : isQuasicoherentDModule X F)
    (K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℕ)
    (hK : ∀ m, Injective (K.X m)) (ε : F ⟶ K.X 0) [Mono ε] (w : ε ≫ K.d 0 1 = 0)
    (hε : (ShortComplex.mk ε _ w).Exact) (hex : ∀ m, (K.sc' m (m + 1) (m + 1 + 1)).Exact)
    {U : X.left.Opens} (hU : IsAffineOpen U) (m : ℕ) (s : (K.X (m + 1)).val.obj (.op U))
    (hs : (K.d (m + 1) (m + 1 + 1)).val.app (.op U) s = 0) :
    ∃ t, (K.d m (m + 1)).val.app (.op U) t = s := by
  have : ((forgetAction X).obj F).IsQuasicoherent := hF
  have hmono : Mono ((forgetAction X).map ε) := (forgetAction X).map_mono ε
  have : (forgetAction X).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  have hw : (forgetAction X).map ε ≫ (forgetAction X).map (K.d 0 1) = 0 := by
    rw [← Functor.map_comp, w, Functor.map_zero]
  refine (@Scheme.Modules.forall_openCohomology_eq_zero_iff _ U
    (((forgetAction X).mapHomologicalComplex _).obj K) _ ((forgetAction X).map ε) hmono hw
    (hε.map (forgetAction X)) (fun m => (hex m).map (forgetAction X))
    (fun m => (isFlasque_forgetAction_of_injective (K.X m)).isAcyclicOn U) m).1 ?_ s hs
  exact Scheme.Modules.isAcyclicOn_of_isAffineOpen hU m

end ClassicalLanglands
