/-
The loop of one turn along a family of arrows which moves to a constant one over a lifted target.
-/
import Canon.Lemmas.FusionFieldTheory.RotationSphere.DetectsTurn
import Canon.FusionFieldTheory.Proofs.RotationSphere.MiddleWitnesses

/-!
# The loop of one turn along a family that moves to a constant

Let a family of arrows out of `a` over the rotations move to a constant one, the targets following
a family which lifts to arrows into `c`. Then witnesses of composition with the lift at the base
have null composites. If composition detects the turn there, the loop of one turn bounds along
the family.

## Main results

* `FusionFieldTheory.RotationSphere.isNullTurn_of_movingTarget`: the criterion.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat HigherBord Matrix CobordismLow.DualLink

noncomputable section

namespace FusionFieldTheory.RotationSphere

variable {Y : SimplicialObject SSet.{0}} {a b c : (Y _⦋0⦌) _⦋0⦌}

/-- Witnesses of composition with given first sides and a given second side exist. -/
theorem exists_compositionWitnesses (hY : IsSegalSpace Y) {K : SSet.{0}}
    (φ : K ⟶ mapSpace Y a b) (r : (mapSpace Y b c) _⦋0⦌) :
    ∃ ω : K ⟶ compSpace Y a b c,
      HomotopyClass.mk (ω ≫ compSpace.first Y a b c) = HomotopyClass.mk φ ∧
        HomotopyClass.mk (ω ≫ compSpace.second Y a b c) = HomotopyClass.mk (SSet.const r) := by
  have hk : ∀ m : ℕ, SSet.KanComplex (Y _⦋m⦌) := hY.1
  have := (kanComplex_mapSpace_and_compSpace hk a b c).2
  have := (kanComplex_mapSpace_and_compSpace hk a b c).1
  have := (kanComplex_mapSpace_and_compSpace hk b c c).1
  have := kanComplex_tensor (mapSpace Y a b) (mapSpace Y b c)
  have hW : HigherCat.IsWeakEquivalence (lift (compSpace.first Y a b c)
      (compSpace.second Y a b c)) :=
    isWeakEquivalence_lift_hoPullback_map_δ Y hY.isHomotopyPullback_δ.isWeakEquivalence_lift _ _ _ _
  obtain ⟨q, -, hq⟩ := hW.exists_homotopyInverse
  have h : HomotopyClass.mk ((lift φ (SSet.const r) ≫ q) ≫ lift (compSpace.first Y a b c)
      (compSpace.second Y a b c)) = HomotopyClass.mk (lift φ (SSet.const r)) := by
    simpa using HomotopyClass.mk_comp_congr_right (lift φ (SSet.const r)) hq
  refine ⟨lift φ (SSet.const r) ≫ q, ?_, ?_⟩
  · simpa using HomotopyClass.mk_comp_congr_left h (fst _ _)
  · simpa using HomotopyClass.mk_comp_congr_left h (snd _ _)

/-- **Null turns from a moving target.** Let `H` move the family `φ` to the constant `x`, the
targets following `s ≫ v` with `v` lifted by `Φ` to arrows into `c`. If composition detects the
turn at `φ` of the unit and at the lift over the base, the loop of one turn bounds along `φ`. -/
theorem isNullTurn_of_movingTarget (hY : IsSegalSpace Y) {S : SSet.{0}} {v : S ⟶ Y _⦋0⦌}
    {Φ : S ⟶ arrowsInto Y c} (hΦ : Φ ≫ hoPullback.snd _ _ = v) {s₀ : S _⦋0⦌}
    (hb : v.app (op ⦋0⦌) s₀ = b) (s : (ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup
        2)) ⊗ Δ[1] ⟶ S) (hs₀ : SSet.ι₀ ≫ s = SSet.const s₀)
    (hs₁ : SSet.ι₁ ≫ s = SSet.const s₀) (H : (ContinuousMap.yonedaPresheaf extSimplexTop
        (rotationGroup 2)) ⊗ Δ[1] ⟶ arrowsFrom Y a)
    (hH : H ≫ hoPullback.snd _ _ = s ≫ v) {φ : (ContinuousMap.yonedaPresheaf extSimplexTop
        (rotationGroup 2)) ⟶ mapSpace Y a b}
    {x : (mapSpace Y a b) _⦋0⦌} (h₀ : SSet.ι₀ ≫ H = φ ≫ targetIncl Y a b)
    (h₁ : SSet.ι₁ ≫ H = SSet.const x ≫ targetIncl Y a b) {f : (mapSpace Y a b) _⦋0⦌}
    (hf : SSet.π₀.mk (φ.app _ (oneApp ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup
        2))) _)) = SSet.π₀.mk f)
    (hdet : ∀ r, (sourceIncl Y c b).app (op ⦋0⦌) r = Φ.app (op ⦋0⦌) s₀ →
      CompositionDetectsTurn (X := Y) (z := c) f r) :
    IsNullTurn φ := by
  have hk : ∀ m : ℕ, SSet.KanComplex (Y _⦋m⦌) := hY.1
  have := (kanComplex_mapSpace_and_compSpace hk a b c).1
  have := (kanComplex_mapSpace_and_compSpace hk a c c).1
  have sq : IsPullback (sourceIncl Y c b) (hoPullback.snd _ _)
      (hoPullback.snd (arrowEnds Y) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c))) (SSet.const b) :=
    isPullback_hoPullback_map_snd_of_eq _ _ _ _
  have w : (SSet.const (Φ.app _ s₀) : Δ[0] ⟶ _) ≫ hoPullback.snd _ _ =
      𝟙 _ ≫ SSet.const b := by
    rw [SSet.const_comp, SSet.comp_const, ← hb, ← hΦ]
    rfl
  let r := SSet.yonedaEquiv (sq.lift _ _ w)
  have hr : (sourceIncl Y c b).app (op ⦋0⦌) r = Φ.app (op ⦋0⦌) s₀ := by
    rw [← SSet.yonedaEquiv_comp, sq.lift_fst, SSet.yonedaEquiv_const]
  obtain ⟨ω, hω₁, hω₂⟩ := exists_compositionWitnesses hY φ r
  obtain ⟨ω₁, hω₁', hω₂'⟩ := exists_compositionWitnesses hY (SSet.const x : Δ[0] ⟶ _) r
  let t : (ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2)) ⟶ Δ[0] :=
      SSet.stdSimplex.isTerminalObj₀.from _
  have pull : ∀ {P : SSet.{0}} [SSet.KanComplex P] {p : Δ[0] ⟶ P} {y : P _⦋0⦌},
      HomotopyClass.mk p = HomotopyClass.mk (SSet.const y) →
        HomotopyClass.mk (t ≫ p) = HomotopyClass.mk (SSet.const y) := fun h ↦
    (HomotopyClass.mk_comp_congr_right t h).trans (congrArg _ (SSet.comp_const _ _))
  have := (kanComplex_mapSpace_and_compSpace hk b c c).1
  have key := mk_compositeArrow_eq hY hΦ s hs₀ hs₁ H hH h₀ h₁ hr (ω := ω) (ω' := t ≫ ω₁) hω₁ hω₂
    ((congrArg _ (Category.assoc _ _ _)).trans (pull hω₁'))
    ((congrArg _ (Category.assoc _ _ _)).trans (pull hω₂'))
  refine (hdet r hr ω ((compSpace.composite Y a b c).app _ (SSet.yonedaEquiv ω₁)) ?_ hω₂ ?_
    ).of_mk_eq hω₁
  · exact (π₀_mk_app_eq_of_mk_eq hω₁ _).trans hf
  · rw [key, Category.assoc]
    refine pull (congrArg _ ?_)
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

end FusionFieldTheory.RotationSphere
