/-
Constructible factorization algebras on the line are pointed bimodules.
-/
import Canon.FactorizationHomology.ConstructibleAlgebra
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.DeltaExtension
import Canon.Lemmas.Checks.PointedMorita.LineRows
import Canon.Lemmas.Checks.PointedMorita.OpenLifts
import Canon.Lemmas.Checks.PointedMorita.ShapeZero
import Canon.Lemmas.Topology.StratifiedModels

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat HigherCat ComparisonTheorems.TCPresentation FactorizationHomology

namespace Checks.PointedMorita

universe u

section

variable {n : ℕ} {V C : SSet.{u}} {q : V ⟶ NFin.{u}} {p : C ⟶ NDelta.{u} n} {t : C ⟶ V}

/-- In a shape with all sides of length at most one, every algebra is the value at the identity of a
composite algebra in the first power of `q`, if there are good relative tensor products. -/
theorem exists_isComposite_of_le_one (hq : InfinityCat.IsSymmetricMonoidal q)
    (hg : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r)
    (ht : IsCutPullback q p t) {I : Fin n → SimplexCategory} (hI : ∀ k, (I k).len ≤ 1)
    {M : NDelta.over.{u} I ⟶ C} (hM : IsDeltaAlg (NDelta.overProj I) p M) :
    ∃ X : NDelta.over.{u} I ⟶ (deltaPower q n (1 : ℕ) : SSet.{u}),
      DeltaAlg.IsComposite (deltaPower.proj q n (1 : ℕ)) I X ∧ X ≫ evalOne q n = M ≫ t := by
  obtain ⟨e, he, het, hr⟩ := exists_evaluation_deltaPower_one hq.isCoCartesianFibration ht
  obtain ⟨X, -, hX⟩ := exists_lift_of_rlp_mono hr
    (⊥ : (NDelta.over.{u} I).Subcomplex).ι (Subcomplex.isInitialBot.to _)
    M (Subcomplex.isInitialBot.hom_ext _ _)
  have hp := isDeltaMonoidal_of_isPullback_cut ht hq
  refine ⟨X, ?_, ?_⟩
  · rw [← he]
    refine isComposite_of_le_one (isDeltaMonoidal_comp_of_rlp hr hp)
      (fun _ _ _ => hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_comp hr hp
        fun D r h => hg D r (IsDeltaOfSymmetric.of_isUnderlyingMonoidal ⟨t, ht⟩ h)) hI ?_
    rw [isDeltaAlg_comp_iff_of_rlp hr, hX]
    exact hM
  · rw [← hX, Category.assoc, het]
    rfl

end

section

variable {N : ℕ} {V C : SSet.{0}} {q : V ⟶ NFin.{0}} {p : C ⟶ NDelta.{0} 1} {t : C ⟶ V}

/-- The number of intervals of a row is the number of steps of its monotone map. -/
theorem toFam_comp_proj : nerveMap (LineRow.toFam (N := N)) ≫ OpenFam.proj ℝ =
    nerveMap LineRow.toOver ≫ NDelta.overProj.{0} (fun _ : Fin 1 => ⦋N⦌) ≫ NDelta.cut 1 :=
  rfl

/-- Let the monotone maps to `[N]` be the localization of the rows of intervals at a class of
morphisms.  A map on families of open subsets of the line that inverts this class, and sends lifts of
inert morphisms to coCartesian edges, is an algebra over the monotone maps to `[N]` on the rows of
intervals. -/
theorem exists_isDeltaAlg_of_lineRow {W : (nerve (LineRow N)) _⦋1⦌ → Prop}
    (hL : IsLocalizationAt W (nerveMap (LineRow.toOver (N := N))))
    (hq : InfinityCat.IsSymmetricMonoidal q) (ht : IsCutPullback q p t)
    {A : nerve (OpenFam ℝ) ⟶ V} (hA : A ≫ q = OpenFam.proj ℝ)
    (hv : ∀ e, W e → V.IsInvertibleEdge ((nerveMap LineRow.toFam ≫ A).app _ e))
    (hi : ∀ e, NDelta.IsInertEdge ((NDelta.overProj.{0} fun _ : Fin 1 => ⦋N⦌).app _ e) →
      ∃ d, (nerveMap LineRow.toOver).app _ d = e ∧
        IsCoCartesianEdge q ((nerveMap LineRow.toFam ≫ A).app _ d)) :
    ∃ M : NDelta.over.{0} (fun _ : Fin 1 => ⦋N⦌) ⟶ C, IsDeltaAlg (NDelta.overProj _) p M ∧
      AreNaturallyEquivalentOver q (nerveMap LineRow.toOver ≫ M ≫ t)
        (nerveMap LineRow.toFam ≫ A) :=
  ComparisonTheorems.RelativeTensor.exists_isDeltaAlg_extension hL hq.isCoCartesianFibration ht
    (by rw [Category.assoc, hA, toFam_comp_proj]) hv fun e _ he => hi e he

end

end Checks.PointedMorita
