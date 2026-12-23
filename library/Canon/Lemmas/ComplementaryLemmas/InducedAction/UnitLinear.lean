import Canon.Lemmas.ComplementaryLemmas.InducedAction.BalancedLinear
import Canon.Lemmas.FurtherTheory.RelativeTensor.LocalizedBar
import Canon.Lemmas.InfinityCat.InverseOverBase

/-!
# The functor of the unit law as a linear functor

Let `B` act on the right module `M` over `A`, commuting with the action of `A`.  A localisation of
the bar construction of the families `(b₁, …, bᵢ, m, a₁, …, aⱼ)` that sends a pair of `m` and a
fixed scalar to `m` is naturally equivalent to a functor over `B`.

## Main results

* `ComplementaryLemmas.InducedAction.exists_isLinearFunctor`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace ComplementaryLemmas.InducedAction

variable {A B M N : SSet.{u}} {q : B ⟶ NDelta.{u} 1} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
  {l : N ⟶ A} (c : ActionOnModule q p r)

/-- **A localisation of the bar construction is linear**, up to natural equivalence, if it has a
section that keeps the module entry and if it preserves the coCartesian edges over `B`. -/
theorem exists_isLinearFunctor (hl : IsLeftTensored p l)
    {P : pullback c.toRight l ⟶ (tensoredUnderlying p c.toRight : SSet.{u})}
    {σ : (tensoredUnderlying p c.toRight : SSet.{u}) ⟶
      fibre (barToBase p c.toRight l) (NDelta.pt fun _ => ⦋0⦌)}
    (hloc : IsLocalization P {e | IsCoCartesianEdge (barToBase p c.toRight l) e})
    (hσP : AreNaturallyEquivalent (σ ≫ (fibre _ _).ι ≫ P) (𝟙 _))
    (hσ : AreNaturallyEquivalent (σ ≫ barEnds p c.toRight l ≫ fst _ _) (𝟙 _))
    (hPc : ∀ e, IsCoCartesianEdge (pullback.fst c.toRight l ≫ c.toLeft ≫ q) e →
      IsCoCartesianEdge (c.toLeft ≫ q) (P.app _ e).1) :
    ∃ Q : pullback c.toRight l ⟶ (tensoredUnderlying p c.toRight : SSet.{u}),
      IsLinearFunctor q (pullback.fst c.toRight l ≫ c.toLeft)
        ((tensoredUnderlying p c.toRight).ι ≫ c.toLeft) Q ∧ AreNaturallyEquivalent P Q := by
  have := quasicategory_nDelta_one.{u}
  have hF := isLeftTensored_underlying c
  have := hF.isIsofibration.1
  have := hF.isIsofibration.2.1
  have hb := FurtherTheory.RightTensored.isCoCartesianFibration c.isRightTensored
  have hcomp := (FurtherTheory.StableRelativeTensor.isCoCartesianFibration_and_components
    hl.isDeltaMonoidal.isCoCartesianFibration hb hl.isCoCartesianFibration
    (FurtherTheory.RightTensored.isCoCartesianEdge_map c.isRightTensored)
    hl.isCoCartesianEdge_map hl.isIsofibration).2
  -- the families in `B` stay as they are
  obtain ⟨g, hg⟩ := FurtherTheory.exists_factor_of_isLocalization hloc
    (G := pullback.fst c.toRight l ≫ c.toLeft) fun e he =>
      c.isInvertibleEdge_toLeft _ (hcomp e he).1
  have hg' : AreNaturallyEquivalent g ((tensoredUnderlying p c.toRight).ι ≫ c.toLeft) := by
    have h₁ := hσP.comp_right g
    have h₂ := hg.comp_left (σ ≫ (fibre _ _).ι)
    have h₃ := hσ.comp_right ((tensoredUnderlying p c.toRight).ι ≫ c.toLeft)
    have e : (barEnds p c.toRight l ≫ fst _ _) ≫ (tensoredUnderlying p c.toRight).ι =
        (fibre (barToBase p c.toRight l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ pullback.fst c.toRight l :=
      (congrArg (· ≫ _) (lift_fst _ _)).trans (Subcomplex.lift_ι _ _)
    have e' : (σ ≫ barEnds p c.toRight l ≫ fst _ _) ≫ (tensoredUnderlying p c.toRight).ι ≫
        c.toLeft = (σ ≫ (fibre _ _).ι) ≫ pullback.fst c.toRight l ≫ c.toLeft := by
      simp only [Category.assoc] at e ⊢
      rw [reassoc_of% e]
    rw [Category.id_comp] at h₁ h₃
    rw [e'] at h₃
    refine h₁.symm.trans (AreNaturallyEquivalent.trans ?_ h₃)
    simpa only [Category.assoc] using h₂
  obtain ⟨v, v₀, v₁, hv⟩ := (hg'.comp_left P).symm.trans hg
  obtain ⟨H, H₀, Hr, hH⟩ := hF.isIsofibration.exists_lift_transformation P v v₀.symm hv
  have hPQ : AreNaturallyEquivalent P (ι₁ ≫ H) := ⟨H, H₀, rfl, hH⟩
  refine ⟨ι₁ ≫ H, ⟨by rw [Category.assoc, Hr, v₁], fun e he => ?_⟩, hPQ⟩
  obtain ⟨hc, hFc⟩ := isCoCartesianFibration_fibre c.isLeftTensored.isCoCartesianFibration
    (isInvertibleEdge_right c) (NDelta.pt fun _ => ⦋0⦌)
  have := hc.1
  exact (CatTransfer.isCoCartesianEdge_app_iff hc
    (FurtherTheory.areNaturallyEquivalentOver_nDelta hPQ) e).1 ((hFc _).2 (hPc e he))

end ComplementaryLemmas.InducedAction
