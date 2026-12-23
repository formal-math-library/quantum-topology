import Canon.DerivedGeometry.PerfectStack
import Canon.Lemmas.DerivedGeometry.PerfectStacks.CoverInduction
import Canon.Lemmas.InfinityCat.Operators.Dualisable

/-!
# Perfect stacks from their monoidal homotopy categories

Whether a stack with affine diagonal and compactly generated sheaves is perfect is seen in the
symmetric monoidal homotopy category of its sheaves, as soon as compactness there agrees with
compactness of sheaves. This passes from the results on triangulated monoidal categories to
perfect stacks.

## Main results

* `DerivedGeometry.PerfectStacks.isPerfectStack_of_isPerfectCategory`: the criterion.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat InfinityCat.Operators
open CategoryTheory.Triangulated.CompactThick

namespace DerivedGeometry.PerfectStacks

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The symmetric monoidal infinity-category of quasi-coherent sheaves, bundled. -/
noncomputable abbrev qcohTensorCategory (Y : Prestack k)
    (hY : IsSymmetricMonoidal (Prestack.qcohProj Y)) :
    SymmetricMonoidalInfinityCategory.{u + 1} :=
  ⟨(Prestack.QCohTensor Y : SSet.{u + 1}), Prestack.qcohProj Y, hY⟩

/-- The monoidal homotopy category of quasi-coherent sheaves. -/
abbrev HomotopyQCoh (Y : Prestack k) (hY : IsSymmetricMonoidal (Prestack.qcohProj Y)) :=
  Colours (isOperatorCategory_homotopyIndex (qcohTensorCategory Y hY))

/-- The class of a quasi-coherent sheaf in the monoidal homotopy category. -/
noncomputable abbrev homotopyClass {Y : Prestack k}
    (hY : IsSymmetricMonoidal (Prestack.qcohProj Y))
    (x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) : HomotopyQCoh Y hY :=
  (underlyingToColours (qcohTensorCategory Y hY)).obj (Truncated.HomotopyCategory.mk x)

/-- A stack whose monoidal homotopy category of sheaves is a perfect category, for the sheaves
with perfect values, is perfect. -/
theorem isPerfectStack_of_isPerfectCategory (Y : Prestack k)
    (hY : IsSymmetricMonoidal (Prestack.qcohProj Y))
    (hdiag : HasAffineDiagonal Y.proj)
    (hcg : InfinityCat.IsCompactlyGenerated.{u} (Prestack.QCoh Y : SSet.{u + 1}))
    [Preadditive (HomotopyQCoh Y hY)] [HasShift (HomotopyQCoh Y hY) ℤ]
    {perfect : ObjectProperty (HomotopyQCoh Y hY)} (h : IsPerfectCategory.{u} perfect)
    (hperfect : ∀ x, perfect (homotopyClass hY x) ↔ Prestack.IsPerfectObject Y x)
    (hcompact : ∀ x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact Cardinal.aleph0.{u} x ↔
        factorsFiniteSums.{u} _ (homotopyClass hY x)) :
    Prestack.IsPerfectStack Y := by
  have hdual : ∀ x, IsDualisable (Prestack.qcohProj Y) x ↔ perfect (homotopyClass hY x) :=
    fun x => (isDualisable_iff_exactPairing (C := qcohTensorCategory Y hY)).trans (h.dual_iff _).symm
  exact ⟨hdiag, hcg, fun x => ((hcompact x).trans (h.compact_iff _)).trans (hdual x).symm,
    fun x => (hdual x).trans (hperfect x)⟩

end DerivedGeometry.PerfectStacks
