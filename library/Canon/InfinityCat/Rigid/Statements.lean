import Canon.InfinityCat.CompactlyGenerated
import Canon.InfinityCat.Dualisable
import Canon.InfinityCat.IndSymmetricMonoidal
import Canon.InfinityCat.Rigid

/-!
# Rigidity of compactly generated symmetric monoidal infinity-categories

Small means `w`-small; the infinity-categories range over every universe that holds the small
simplicial sets as small ones.
-/

universe w u

open CategoryTheory Simplicial

namespace InfinityCat

/-- Let `A` be a presentably stable symmetric monoidal ∞-category that is compactly generated.
It is rigid exactly when its unit is compact and every compact object is dualisable, and then
an object is compact exactly when it is dualisable.  For a small stable symmetric monoidal
∞-category `C₀` with exact tensor product all of whose objects are dualisable, `Ind(C₀)` with
the extended tensor product exists, and every model of it is rigid.

Catalogue: qt-thm-w-gl-rigid-symmetric-monoidal-categories
First proved or stated (we believe): Gaitsgory (2012), Notes on geometric Langlands: Generalities on DG categories.
See more: gaitsgory-rozenblyum-vol1 p.117 -/
theorem rigidSymmetricMonoidalCategories :
    (∀ A : SymmetricMonoidalInfinityCategory.{max u (w + 1)},
      A.IsPresentablyStableSymmetricMonoidal.{w} →
      IsCompactlyGenerated.{w} (underlying A.proj : SSet.{max u (w + 1)}) →
        (A.IsRigid.{w} ↔
          (∀ x, A.IsUnitObject x → SSet.IsCardinalCompact.{w} Cardinal.aleph0 x) ∧
            ∀ x : (underlying A.proj : SSet.{max u (w + 1)}) _⦋0⦌,
              SSet.IsCardinalCompact.{w} Cardinal.aleph0 x → IsDualisable A.proj x) ∧
        (A.IsRigid.{w} → ∀ x : (underlying A.proj : SSet.{max u (w + 1)}) _⦋0⦌,
          SSet.IsCardinalCompact.{w} Cardinal.aleph0 x ↔ IsDualisable A.proj x)) ∧
    ∀ C₀ : SymmetricMonoidalInfinityCategory.{max u (w + 1)},
      (∀ n, Small.{w} (C₀.total.obj n)) →
      SSet.IsStableCategory (underlying C₀.proj : SSet.{max u (w + 1)}) →
      C₀.HasExactTensorProduct →
      (∀ x : (underlying C₀.proj : SSet.{max u (w + 1)}) _⦋0⦌, IsDualisable C₀.proj x) →
        (∃ (A : SymmetricMonoidalInfinityCategory.{max u (w + 1)}) (j : C₀.total ⟶ A.total),
          C₀.IsIndExtension.{w} A j) ∧
        ∀ (A : SymmetricMonoidalInfinityCategory.{max u (w + 1)}) (j : C₀.total ⟶ A.total),
          C₀.IsIndExtension.{w} A j → A.IsRigid.{w} := sorry

end InfinityCat
