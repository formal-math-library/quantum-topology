/-
The fold presentations of the built data give standard values of the generators.
-/
import Canon.BordismPresentation.Generators
import Canon.Lemmas.BordismPresentation.Model.FoldProduct
import Canon.Lemmas.BordismPresentation.Model.StandardParts

/-!
# Folds are folded products

The folds and cofolds by which the data are built are, after the change of parameter of
`Model.FoldProduct`, the folded products of the standard values.  A cofold read backwards in time
is a fold of the reversed surface, so one conversion serves the four kinds of cells.

## Main results

* `BordismPresentation.Model.isFoldUnit_of_fold`, `isFoldCounit_of_fold`: a fold is a folded
  product, and so is its time reversal.
* `BordismPresentation.Model.areFoldedHandles_of_fold`: the four classes of a surface.
* `BordismPresentation.Model.BuildInput.IsCircleInput.isStandard`: the built data are standard.
-/

open scoped Manifold ContDiff
open Set Function BordismB BordismB.TwoBordism CategoryTheory
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.Model

variable {X Y : ClosedOrientedManifold 1} {S : BordismB X Y} {S' : BordismB Y X}
  {r : S.carrier → S'.carrier} {R : S'.carrier → S.carrier}

/-- **A fold is a folded product.** -/
theorem isFoldUnit_of_fold {W : TwoBordism (BordismB.cylinder X) (glue S S')}
    {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier} (hq : Fold.IsFoldMap r W q)
    (hrR : ∀ p, r (R p) = p) : IsFoldUnit S S' R (Class.mk W) :=
  exists_foldedProduct_of_fold hq hrR

/-- **A fold read backwards in time is a folded product** to the cylinder. -/
theorem isFoldCounit_of_fold {W : TwoBordism (BordismB.cylinder X) (glue S S')}
    {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier} (hq : Fold.IsFoldMap r W q)
    (hrR : ∀ p, r (R p) = p) : IsFoldCounit S S' R (Class.mk (timeReverse W)) :=
  exists_foldedProduct_timeReverse hq hrR

/-- The identity of points identifies the reversed bordism with the bordism read backwards. -/
theorem isReversal_reverse (T : BordismB X Y) :
    IsReversal T (BordismB.reverse T) (Diffeomorph.refl (𝓡∂ (1 + 1)) T.carrier ∞) :=
  ⟨by
      change (-T.orientation).Preserves (-T.orientation) id
      exact Manifold.Orientation.Preserves.id _,
    ⟨1, one_pos, fun _ _ => rfl⟩, 1, one_pos, fun _ _ => rfl⟩

/-- **The four classes of a surface are folded handles**: a fold, a cofold and their time
reversals. -/
theorem areFoldedHandles_of_fold (T : BordismB X Y)
    {a : Class (BordismB.cylinder X) (glue T (BordismB.reverse T))}
    {b : Class (glue (BordismB.reverse T) T) (BordismB.cylinder Y)}
    (ha : ∃ W q, Class.mk W = a ∧ Fold.IsFoldMap (BuildInput.reversePoint T) W q)
    (hb : ∃ W q, Class.mk W = b ∧ Fold.IsCofoldMap (BuildInput.reversePoint T) W q) :
    AreFoldedHandles T (BordismB.reverse T) a b (classTimeReverse a) (classTimeReverse b) := by
  obtain ⟨W, q, rfl, hq⟩ := ha
  obtain ⟨W', q', rfl, hq'⟩ := hb
  have h := isFoldMap_timeReverse hq'
  refine ⟨Diffeomorph.refl (𝓡∂ (1 + 1)) T.carrier ∞, isReversal_reverse T,
    isFoldUnit_of_fold hq fun _ => rfl, ?_, isFoldCounit_of_fold hq fun _ => rfl,
    isFoldUnit_of_fold h fun _ => rfl⟩
  rw [← classTimeReverse_classTimeReverse (Class.mk W'), classTimeReverse_mk, classTimeReverse_mk]
  exact isFoldCounit_of_fold h fun _ => rfl

namespace BuildInput.IsCircleInput

open Bicategory

variable {I : BuildInput} (hI : I.IsCircleInput)
include hI

/-- **The built data are standard**, once the equations of a balanced pseudomonoid hold for
them. -/
theorem isStandard
    (hpent : Pseudomonoid.PentagonLaw (BordismBicat 1).monoidal.pentagonator I.mul I.assoc)
    (htri : Pseudomonoid.TriangleLaw (BordismBicat 1).monoidal.twoUnitors I.mul I.unit I.assoc
      I.leftUnit I.rightUnit)
    (hhex : BalancedPseudomonoid.HexagonLaw (BordismBicat 1).symmetric.hexagonators I.mul I.assoc
      I.braid)
    (hhex' : BalancedPseudomonoid.HexagonLaw' (BordismBicat 1).symmetric.hexagonators I.mul I.assoc
      I.braid) : IsStandard I.data := by
  refine ⟨rfl, hI.exists_isCirclePseudomonoid hpent htri hhex hhex', ?_, ?_⟩
  · exact areFoldedHandles_of_fold I.mul hI.eta hI.epsilon
  · exact areFoldedHandles_of_fold I.unit hI.nu hI.mu

end BuildInput.IsCircleInput

end BordismPresentation.Model
