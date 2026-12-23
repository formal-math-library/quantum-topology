/-
The powers pushed along maps which keep coCartesian edges.
-/
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Bridge.Proofs.InfinityCat.Powers.Fibrations
import Canon.Lemmas.HigherCat.DeltaPowerPush

/-!
# Powers pushed along maps keeping coCartesian edges

A map over the nerve of pointed finite sets which sends coCartesian edges to coCartesian edges
induces maps between the powers (`Canon.Lemmas.HigherCat.DeltaPowerPush`).  They keep
coCartesian edges, as evaluation at the identity is a trivial fibration, so they send algebras
to algebras.

## Main results

* `InfinityCat.isCoCartesianEdge_deltaPowerPush`
* `InfinityCat.isDeltaAlg_comp_deltaPowerPush`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- Evaluation at a vertex of adjoint maps is natural. -/
theorem comp_lift_const_uncurry {P K L B C : SSet.{u}} (x : P _⦋0⦌) (s : K ⟶ (ihom P).obj B)
    (t : L ⟶ (ihom P).obj C) (φ : K ⟶ L) (ψ : B ⟶ C) (h : φ ≫ t = s ≫ (ihom P).map ψ) :
    φ ≫ lift (SSet.const x) (𝟙 L) ≫ MonoidalClosed.uncurry t =
      (lift (SSet.const x) (𝟙 K) ≫ MonoidalClosed.uncurry s) ≫ ψ := by
  rw [comp_lift_const_assoc, ← MonoidalClosed.uncurry_natural_left, Category.assoc,
    ← MonoidalClosed.uncurry_natural_right, h]

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {r : W ⟶ NFin.{u}} {F : V ⟶ W}
  (hF : F ≫ r = q) (hc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (F.app _ e))

include hF hc

/-- The maps between the powers keep coCartesian edges. -/
theorem isCoCartesianEdge_deltaPowerPush (hq : IsCoCartesianFibration q)
    (hr : IsCoCartesianFibration r) (n : ℕ) (k : HigherCat.SegalGamma)
    {e : (deltaPower q n k : SSet.{u}) _⦋1⦌} (he : IsCoCartesianEdge (deltaPower.proj q n k) e) :
    IsCoCartesianEdge (deltaPower.proj r n k) ((deltaPowerPush hF hc n k).app _ e) := by
  let g := lift (SSet.const (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj k)))))
    (𝟙 (NDelta.{u} n)) ≫ gammaBase.{u} n k
  obtain ⟨a, ha₁, ha₂, ha⟩ := hq.exists_evaluation_trivialFibration
    (P := Under (FinPtd.ofGamma.{u}.obj k)) (g := gammaBase.{u} n k) Under.mkIdInitial
    (IsPullback.of_hasPullback q g)
  obtain ⟨b, hb₁, hb₂, hb⟩ := hr.exists_evaluation_trivialFibration
    (P := Under (FinPtd.ofGamma.{u}.obj k)) (g := gammaBase.{u} n k) Under.mkIdInitial
    (IsPullback.of_hasPullback r g)
  have hcomm : deltaPowerPush hF hc n k ≫ b ≫ pullback.fst r g =
      a ≫ pullback.fst q g ≫ F := by
    refine (congrArg (deltaPowerPush hF hc n k ≫ ·) hb₂).trans (Eq.trans ?_
      ((congrArg (· ≫ F) ha₂).symm.trans (Category.assoc _ _ _)))
    refine comp_lift_const_uncurry _ _ _ _ F ?_
    refine (deltaPowerPush_ι_assoc hF hc n k _).trans ?_
    exact (congrArg ((deltaPower q n k).ι ≫ ·) (whiskerRight_fst _ _)).trans
      (Category.assoc _ _ _).symm
  have hproj : ∀ {U : SSet.{u}} {p : U ⟶ NFin.{u}} (c : (deltaPower p n k : SSet.{u}) ⟶
      pullback p g), c ≫ pullback.snd p g = (deltaPower p n k).ι ≫ snd _ _ →
      (MorphismProperty.monomorphisms SSet.{u}).rlp c → ∀ x,
        IsCoCartesianEdge (deltaPower.proj p n k) x ↔
          IsCoCartesianEdge (pullback.snd p g) (c.app _ x) := fun {U p} c hc hrlp x => by
    rw [deltaPower.proj, ← hc]
    exact isCoCartesianEdge_comp_iff_of_rlp hrlp _ x
  rw [hproj b hb₁ hb]
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback r g) ?_
  have h := hc _ (IsCoCartesianEdge.app_of_isPullback (IsPullback.of_hasPullback q g) hq
    ((hproj a ha₁ ha e).1 he))
  exact (congrArg (fun φ : (deltaPower q n k : SSet.{u}) ⟶ W => φ.app _ e) hcomm).symm ▸ h

/-- The maps between the powers send algebras to algebras. -/
theorem isDeltaAlg_comp_deltaPowerPush (hq : IsCoCartesianFibration q)
    (hr : IsCoCartesianFibration r) (n : ℕ) (k : HigherCat.SegalGamma) {O : SSet.{u}}
    {p : O ⟶ NDelta.{u} n} {M : O ⟶ (deltaPower q n k : SSet.{u})}
    (hM : IsDeltaAlg p (deltaPower.proj q n k) M) :
    IsDeltaAlg p (deltaPower.proj r n k) (M ≫ deltaPowerPush hF hc n k) :=
  ⟨by rw [Category.assoc, deltaPowerPush_proj, hM.1],
    fun e he hi => isCoCartesianEdge_deltaPowerPush hF hc hq hr n k (hM.2 e he hi)⟩

end InfinityCat
