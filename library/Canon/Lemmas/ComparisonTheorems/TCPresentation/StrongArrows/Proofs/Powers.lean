/-
Composite algebras in the powers and symmetric monoidal functors that detect colimits.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Existence
import Canon.Lemmas.ComparisonTheorems.TCPresentation.PowerEvaluation
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.CompositePowers
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Proofs.Detection
import Canon.Lemmas.HigherCat.DeltaPowerPush

/-!
# Composite algebras in the powers, detected by symmetric monoidal functors

Let `U i` be symmetric monoidal functors from `q₁` to `q` that together detect colimits and
coCartesian edges.  Then an algebra in the `m`-th power of `q₁` is composite if and only if its
images under the functors `U i` are.

## Main results

* `InfinityCat.isComposite_deltaPower_iff_of_detectsColimits`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat ComparisonTheorems.TCPresentation

namespace InfinityCat

variable {ι : Type*} {V V₁ : SSet.{u}} {q : V ⟶ NFin.{u}} {q₁ : V₁ ⟶ NFin.{u}} {U : ι → (V₁ ⟶ V)}
  {hU : ∀ i, U i ≫ q = q₁} {n : ℕ} {I : Fin n → SimplexCategory}
  (hq : IsSymmetricMonoidal q) (hq₁ : IsSymmetricMonoidal q₁)
  (hg : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r)
  (hg₁ : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric q₁ r → HasGoodRelativeTensorProducts r)
  (hUc : ∀ e, IsCoCartesianEdge q₁ e ↔ ∀ i, IsCoCartesianEdge q ((U i).app _ e))
  (hd : ∀ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I, DetectsColimits (nerve (DeltaN.ActCell ξ)ᵒᵖ) hU)
include hq hq₁ hg hg₁ hd

/-- An algebra in the first power is composite if and only if its images under symmetric monoidal
functors that together detect colimits are. -/
theorem isComposite_deltaPower_one_iff_of_detectsColimits
    {X : NDelta.over.{u} I ⟶ (deltaPower q₁ n (1 : ℕ) : SSet.{u})}
    (hX : X ≫ deltaPower.proj q₁ n (1 : ℕ) = NDelta.overProj.{u} I) :
    DeltaAlg.IsComposite (deltaPower.proj q₁ n (1 : ℕ)) I X ↔
      ∀ i, DeltaAlg.IsComposite (deltaPower.proj q n (1 : ℕ)) I
        (X ≫ deltaPowerPush (hU i) (fun e he => (hUc e).1 he i) n (1 : ℕ)) := by
  have ht : IsCutPullback q _ _ := IsPullback.of_hasPullback q (NDelta.cut.{u} n)
  have ht₁ : IsCutPullback q₁ _ _ := IsPullback.of_hasPullback q₁ (NDelta.cut.{u} n)
  obtain ⟨e, he, he', hrlp⟩ := exists_evaluation_deltaPower_one hq.isCoCartesianFibration ht
  obtain ⟨e₁, he₁, he₁', hrlp₁⟩ := exists_evaluation_deltaPower_one hq₁.isCoCartesianFibration ht₁
  choose W hWt hWp using fun i => show ∃ W : Limits.pullback q₁ (NDelta.cut.{u} n) ⟶
      Limits.pullback q (NDelta.cut.{u} n), W ≫ pullback.fst _ _ = pullback.fst _ _ ≫ U i ∧
        W ≫ pullback.snd _ _ = pullback.snd _ _ from
    ⟨ht.lift (pullback.fst _ _ ≫ U i) (pullback.snd _ _) (by rw [Category.assoc, hU, ht₁.w]),
      ht.lift_fst _ _ _, ht.lift_snd _ _ _⟩
  have h (i) : e₁ ≫ W i = deltaPowerPush (hU i) (fun e he => (hUc e).1 he i) n (1 : ℕ) ≫ e := by
    refine ht.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hWt, he', reassoc_of% he₁', comp_lift_const_assoc,
        ← MonoidalClosed.uncurry_natural_left, deltaPowerPush_ι_assoc, whiskerRight_fst,
        ← MonoidalClosed.uncurry_natural_right, Category.assoc]
    · rw [Category.assoc, Category.assoc, hWp, he, he₁, deltaPowerPush_proj]
  have hpi := hq.isCoCartesianFibration.1
  have : SSet.InnerFibration (pullback.snd q (NDelta.cut.{u} n)) :=
    ⟨MorphismProperty.of_isPullback ht hpi.mem⟩
  have : SSet.InnerFibration (pullback.snd q₁ (NDelta.cut.{u} n)) :=
    ⟨MorphismProperty.of_isPullback ht₁ hq₁.isCoCartesianFibration.1.mem⟩
  rw [← he₁, DeltaAlg.isComposite_comp_iff_of_rlp hrlp₁ _ I,
    isComposite_iff_of_detectsColimits hq hq₁ hg hg₁ hUc hd ht ht₁ hWt hWp
      (by rw [Category.assoc, he₁, hX])]
  refine forall_congr' fun i => ?_
  rw [← he, DeltaAlg.isComposite_comp_iff_of_rlp hrlp _ I, Category.assoc, Category.assoc, h]

/-- **An algebra in a power is composite if and only if its images under symmetric monoidal functors
that together detect colimits are.** -/
theorem isComposite_deltaPower_iff_of_detectsColimits (hn : 1 ≤ n) {m : ℕ}
    {X : NDelta.over.{u} I ⟶ (deltaPower q₁ n (m : ℕ) : SSet.{u})}
    (hX : X ≫ deltaPower.proj q₁ n (m : ℕ) = NDelta.overProj.{u} I) :
    DeltaAlg.IsComposite (deltaPower.proj q₁ n (m : ℕ)) I X ↔
      ∀ i, DeltaAlg.IsComposite (deltaPower.proj q n (m : ℕ)) I
        (X ≫ deltaPowerPush (hU i) (fun e he => (hUc e).1 he i) n (m : ℕ)) := by
  have h (β : Fin m) : (X ≫ deltaPowerMap q₁ n (SegalGamma.segalMorphism m β)) ≫
      deltaPower.proj q₁ n (1 : ℕ) = NDelta.overProj.{u} I := by
    rw [Category.assoc, deltaPowerMap_proj, hX]
  have hpush (i) (β : Fin m) : (X ≫ deltaPowerPush (hU i) (fun e he => (hUc e).1 he i) n (m : ℕ)) ≫
      deltaPowerMap q n (SegalGamma.segalMorphism m β) =
        (X ≫ deltaPowerMap q₁ n (SegalGamma.segalMorphism m β)) ≫
          deltaPowerPush (hU i) (fun e he => (hUc e).1 he i) n (1 : ℕ) := by
    rw [Category.assoc, Category.assoc, deltaPowerMap_comp_deltaPowerPush]
  have hXi (i) : (X ≫ deltaPowerPush (hU i) (fun e he => (hUc e).1 he i) n (m : ℕ)) ≫
      deltaPower.proj q n (m : ℕ) = NDelta.overProj.{u} I := by
    rw [Category.assoc, deltaPowerPush_proj, hX]
  refine ⟨fun H i => isComposite_deltaPower_of_components hq hg hn (hXi i) fun β => ?_,
    fun H => isComposite_deltaPower_of_components hq₁ hg₁ hn hX fun β => ?_⟩
  · rw [hpush]
    exact (isComposite_deltaPower_one_iff_of_detectsColimits hq hq₁ hg hg₁ hUc hd (h β)).1
      ((Bridge.exists_predStable_deltaPower hq₁ hn hg₁).2 _ I X hX H) i
  · refine (isComposite_deltaPower_one_iff_of_detectsColimits hq hq₁ hg hg₁ hUc hd (h β)).2
      fun i => ?_
    rw [← hpush]
    exact (Bridge.exists_predStable_deltaPower hq hn hg).2 _ I _ (hXi i) (H i)

end InfinityCat
