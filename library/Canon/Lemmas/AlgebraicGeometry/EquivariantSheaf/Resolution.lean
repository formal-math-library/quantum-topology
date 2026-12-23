/-
Free resolutions of the sums of weights, open by open.
-/
import Canon.Lemmas.Algebra.Homology.AugmentedResolutionTail
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Exact
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.FreeCover
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TotalisationNatural
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Free resolutions open by open

At an open the powers of the free cover give a resolution of the sum of the weights of a module by
free modules over the functions on the open, compatibly with restriction to smaller opens.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.totResolution`
* `AlgebraicGeometry.GradedRingDiagram.totResolutionAug`: a quasi-isomorphism.
* `AlgebraicGeometry.GradedRingDiagram.totResolutionRes`: restriction to a smaller open.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Linear.RightModule ZeroObject

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

variable (M : X.Modules) (V : P)

/-- The resolution of the sum of the weights at `V` by free modules. -/
def totResolution : CochainComplex (ModuleCat.{0} (X.ring V)) ℤ :=
  ((totFunctor V).mapHomologicalComplex _).obj (AugmentedResolution.tail M (freeCounit ℂ X.Site))

/-- Its augmentation. -/
def totResolutionAug :
    totResolution M V ⟶
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj ((totFunctor V).obj M) :=
  ((totFunctor V).mapHomologicalComplex _).map (AugmentedResolution.tailAug M _) ≫
    (HomologicalComplex.singleMapHomologicalComplex (totFunctor V) _ 0).hom.app M

/-- It is a resolution. -/
instance : QuasiIso (totResolutionAug M V) :=
  have := AugmentedResolution.quasiIso_tailAug (I := M) (ε := freeCounit ℂ X.Site)
    (isZero_zero _) (acyclic_freeResolution M)
  inferInstanceAs (QuasiIso (((totFunctor V).mapHomologicalComplex _).map
    (AugmentedResolution.tailAug M (freeCounit ℂ X.Site)) ≫ _))

/-- In every degree it is free. -/
instance (p : ℤ) : Module.Free (X.ring V) ((totResolution M V).X p) :=
  match p with
  | Int.negSucc n => free_tot_freeCover (AugmentedResolution.power (freeCover ℂ X.Site) M (n + 1)) V
  | Int.ofNat 0 => free_tot_freeCover M V
  | Int.ofNat (_ + 1) =>
    have : Subsingleton (Tot (0 : X.Modules) V) :=
      ModuleCat.subsingleton_of_isZero ((totFunctor (X := X) V).map_isZero (isZero_zero _))
    Module.Free.of_subsingleton (X.ring V) (Tot (0 : X.Modules) V)

instance : (totResolution M V).IsStrictlyLE 0 := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro p hp
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = (n : ℤ) + 1 := ⟨(p - 1).toNat, by omega⟩
  exact (totFunctor V).map_isZero (isZero_zero _)

variable {V} in
/-- Restriction to a smaller open. -/
def totResolutionRes {W : P} (h : V ≤ W) :
    totResolution M V ⟶
      ((ModuleCat.restrictScalars (X.res h).toRingHom).mapHomologicalComplex _).obj
        (totResolution M W) :=
  (NatTrans.mapHomologicalComplex (totResNat h) _).app
    (AugmentedResolution.tail M (freeCounit ℂ X.Site))

end AlgebraicGeometry.GradedRingDiagram
