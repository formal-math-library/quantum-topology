/-
Cells into the identity of an object factor through the counit of a base point.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.CopointSurjective
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Whiskers
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.CounitClasses
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.PairedAdjunction

/-!
# The counit of a base point is universal

Let `p` be the product algebra of the vector spaces and `Y`, let `q` go back from `Y` with `Y`
acting on it freely, and let `ε` be a 2-morphism from `q ≫ p`, free of rank one on the left along
`p`, to a 1-morphism on which `Y` acts freely on the right, such as the identity. A 2-morphism
into that 1-morphism is determined by the left module category over the second factor of its
source, and every such module category comes from a cell into `p`.

* `BraidedDualizability.LevelOne.surjective_whiskerLeft_counit`: every 2-morphism from `q ≫ D` is
  a whiskered one followed by the counit.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory PrTensor
open HigherCat HigherCat.NUpleSimplicialSpace

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.LevelOne

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {k : Type u} [Field k] {S : SubBrTens k} (hS : S.IsBrFus)
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)

include hS

variable {B : Type u'} [Bicategory.{w, w'} B] (C₀ : Reading.Comparison P.complete B)

open Reading in
/-- At a base point every 2-morphism from `q ≫ D` is a whiskered one followed by a counit free of
rank one on the left along the second factor, when the target is free over `Y` on the right. -/
theorem surjective_whiskerLeft_counit {j : (oneLabels P).Bicat C₀} {W : BrTensCat k}
    (π : BrTensCat.Product (BrTensCat.vect k) j.val.1.bop W) {p : vectObj P C₀ ⟶ j}
    (hp : ((oneLabels P).label C₀ p).1 = TwoCells.productAlg π) {q : j ⟶ vectObj P C₀}
    (hq : (((oneLabels P).label C₀ q).1.left ⋙
      Center.forget ((oneLabels P).label C₀ q).1.carrier).IsEquivalence)
    {r : j ⟶ j} (hr : (((oneLabels P).label C₀ r).1.right ⋙
      Center.forget ((oneLabels P).label C₀ r).1.carrier).IsEquivalence)
    {ε : q ≫ p ⟶ r} (hε : FreeOutOfSnd ε) (D : vectObj P C₀ ⟶ j) :
    Function.Surjective fun t : D ⟶ p => q ◁ t ≫ ε := by
  intro ψ
  obtain ⟨M, m, rfl, hm⟩ := hε
  obtain ⟨N, rfl⟩ := exists_twoMor_eq P ψ
  obtain ⟨J, hJ⟩ := exists_two_whiskerLeft_counit hS π hp ((oneLabels P).label C₀ D)
    (labelComposite q p) (labelComposite q D) M m hm N
  refine ⟨twoMor P C₀ J, ?_⟩
  obtain ⟨Q, ⟨h⟩, hQ⟩ := exists_whiskerLeft P C₀ q J
  change q ◁ twoMor P C₀ J ≫ twoMor P C₀ M = _
  rw [hQ]
  refine (twoMor_comp P (M := Q) (N := M) (twoComposite Q M).2).trans ?_
  refine congrArg ((oneLabels P).cell C₀) ?_
  obtain ⟨Φ, hΦ, hc, hl⟩ := hJ Q _ h (twoComposite Q M).2
  exact twoClass_eq_of_leftLinear_sndInclusion hS P hq hr (labelComposite q D) Φ hc hl

end BraidedDualizability.LevelOne

end
