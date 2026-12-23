/-
Stratified factorization homology in a sifted-complete symmetric monoidal infinity-category.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision.Proofs.LeftKanExtension
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.SiftedShapes
import Canon.InfinityCat.SiftedComplete

/-!
# Stratified factorization homology with sifted colimits

When the disks over every `B`-manifold form a sifted shape with a small sifted final part, an
algebra on disks in a sifted-complete symmetric monoidal `∞`-category has factorization homology,
a symmetric monoidal left Kan extension.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, §2.

## Main results

* `BManifold.exists_leftKanExtension_of_isSiftedComplete`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  SimplicialCategory SSet Topology InfinityCat
open InfinityCat.DiskKanExtension (HasCofinalCylinder)
open InfinityCat.Rectification (IsSmallSiftedShape)

noncomputable section

namespace BManifold

variable (B : CategoryOfBasics) (P : ∀ (X : Type) [TopologicalSpace X], Prop)
  {V : SSet.{1}} (q : V ⟶ NFin.{1}) [hq : IsSymmetricMonoidal q]

/-- In a sifted-complete symmetric monoidal infinity-category every algebra on disks has its
disk colimits, the values of a symmetric monoidal left Kan extension, when the disks over every
`B`-manifold have small sifted final parts and lifts have cofinal cylinders of disks. -/
theorem exists_leftKanExtension_of_isSiftedComplete
    [∀ X Y : SnglrFam, KanComplex (sHom X Y)] [IsManifoldProperty P] [Quasicategory snglrNerve]
    (hcyl : ∀ (x : (mfldTensor B P) _⦋0⦌) (f : NFin.{1} _⦋1⦌),
      NFin.δ 1 f = (mfldTensor.proj B P).app _ x → NFin.δ 0 f = NFin.pt 1 →
        ∃ e : (mfldTensor B P) _⦋1⦌, (mfldTensor B P).δ 1 e = x ∧
          (mfldTensor.proj B P).app _ e = f ∧ IsCoCartesianEdge (mfldTensor.proj B P) e ∧
          HasCofinalCylinder (mfldTensor.proj B P) (fun v => v ∈ diskFamilies B P) e)
    (hsift : ∀ M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌,
      IsSmallSiftedShape (memberDiskSlice M : SSet.{1}))
    (hV : IsSiftedComplete q) (A : (AlgDisk B q P).obj _⦋0⦌) :
    (∀ M, ∃ x, IsDiskColimit M q (AlgDisk.toHom q A) x) ∧
      ∃ F : mfldTensor B P ⟶ V,
        IsSymMonFunctor (mfldTensor.proj B P) q F ∧
        IsLeftKanExtendedFromDisks B q F ∧
        (∀ M, ∃ x : (underlying q : SSet.{1}) _⦋0⦌,
          x.1 = F.app _ M.1 ∧ IsDiskColimit M q (AlgDisk.toHom q A) x) ∧
        RestrictsTo q F A :=
  exists_leftKanExtension_of_goodShapes B P q hcyl (Rectification.isGoodShapes_isSmallSiftedShape hV)
    (Rectification.exists_isColimitCylinder_underlying_of_isGood hV)
    (fun e h => IsSmallSiftedShape.of_iso e h) hsift A

end BManifold
