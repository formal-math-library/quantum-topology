import Canon.InfinityCat.CutPullback
import Canon.Lemmas.ComparisonTheorems.TCPresentation.FirstPower.ShortShapes
import Canon.Lemmas.ComparisonTheorems.TCPresentation.FirstPower.TrivialFibrations
import Canon.Lemmas.ComparisonTheorems.TCPresentation.PowerEvaluation
import Canon.Lemmas.InfinityCat.CutAxis
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.TrivialDelta

/-!
# Composite algebras of the shape `([0], …, [0])`

Let `q` be a symmetric monoidal infinity-category, and let `p` be the infinity-category with `n`
tensor products that comes from it.  The composite algebras of the shape `([0], …, [0])` in the
first power of `q` are, by evaluation at the identity of `⟨1⟩`, algebras with `n` compatible
multiplications in `p`.

## Main results

* `Checks.PointedMorita.exists_isDeltaAlg_of_isComposite`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat HigherCat ComparisonTheorems.TCPresentation

namespace Checks.PointedMorita

variable {n : ℕ} {V C : SSet.{u}} {q : V ⟶ NFin.{u}} {p : C ⟶ NDelta.{u} n} {t : C ⟶ V}

/-- Good relative tensor products in every direction lift along a trivial fibration. -/
theorem hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_comp {C' D : SSet.{u}} {φ : C' ⟶ C}
    (hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ) (hp : IsDeltaMonoidal n p) {k : Fin n}
    (hg : ∀ (E : SSet.{u}) (r : E ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    {r : D ⟶ NDelta.{u} 1} (hr : IsUnderlyingMonoidal (φ ≫ p) k r) :
    HasGoodRelativeTensorProducts r := by
  obtain ⟨-, s, sq'⟩ := hr
  have sq := IsPullback.of_hasPullback p (NDelta.incl.{u} k)
  have w : (s ≫ φ) ≫ p = r ≫ NDelta.incl.{u} k := by rw [Category.assoc, sq'.w]
  have hψ : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.lift (s ≫ φ) r w : D ⟶ pullback p (NDelta.incl.{u} k)) := by
    refine MorphismProperty.of_isPullback (IsPullback.of_bot (h₁₁ := s) ?_ ?_ sq) hφ
    · rwa [pullback.lift_snd]
    · exact (pullback.lift_fst _ _ _).symm
  exact pullback.lift_snd (s ≫ φ) r w ▸
    hasGoodRelativeTensorProducts_comp_of_rlp hψ (hg _ _ ⟨hp, _, sq⟩)

/-- Evaluation of the first power of a symmetric monoidal infinity-category at the identity of
`⟨1⟩`. -/
noncomputable def evalOne (q : V ⟶ NFin.{u}) (n : ℕ) :
    (deltaPower q n (1 : ℕ) : SSet.{u}) ⟶ V :=
  lift (SSet.const (gammaVertex (𝟙 _))) (𝟙 _) ≫
    MonoidalClosed.uncurry ((deltaPower q n (1 : ℕ)).ι ≫ fst _ _)

/-- A composite algebra of the shape `([0], …, [0])` in the first power of `q` is, by evaluation at
the identity, an algebra with `n` compatible multiplications. -/
theorem exists_isDeltaAlg_of_isComposite (hq : InfinityCat.IsSymmetricMonoidal q)
    (ht : IsCutPullback q p t)
    {X : NDelta.over.{u} (fun _ : Fin n => ⦋0⦌) ⟶ (deltaPower q n (1 : ℕ) : SSet.{u})}
    (hX : DeltaAlg.IsComposite (deltaPower.proj q n (1 : ℕ)) (fun _ => ⦋0⦌) X) :
    ∃ A : NDelta.{u} n ⟶ C, IsDeltaAlg (𝟙 _) p A ∧
      NDelta.overProj.{u} (fun _ : Fin n => ⦋0⦌) ≫ A ≫ t = X ≫ evalOne q n := by
  obtain ⟨e, he, het, hr⟩ := exists_evaluation_deltaPower_one hq.isCoCartesianFibration ht
  have := NDelta.isIso_overProj_zero.{u} n
  have h := hX.2.2.1
  rw [← he, isDeltaAlg_comp_iff_of_rlp hr] at h
  refine ⟨inv (NDelta.overProj.{u} (fun _ : Fin n => ⦋0⦌)) ≫ X ≫ e, ?_, ?_⟩
  · rw [← isDeltaAlg_overProj_zero_comp_iff, IsIso.hom_inv_id_assoc]
    exact h
  · rw [Category.assoc, IsIso.hom_inv_id_assoc, Category.assoc, het]
    rfl

end Checks.PointedMorita
