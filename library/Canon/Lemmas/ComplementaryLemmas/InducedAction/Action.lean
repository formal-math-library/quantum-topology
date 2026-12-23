import Canon.Lemmas.ComplementaryLemmas.InducedAction.Fibre
import Canon.Lemmas.FurtherTheory.RelativeTensor.RightSegal
import Canon.Lemmas.InfinityCat.CoCartesianTransfer

/-!
# The right action is linear

Let `B` act on the right module `M` over `A`, commuting with the action of `A`.  The action
`(m, a) ↦ m a` of `A` on the families `(b₁, …, bᵢ, m)` is linear over `B`: with `a` fixed up to an
isomorphism it preserves coCartesian edges.

## Main results

* `ComplementaryLemmas.InducedAction.exists_action`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace ComplementaryLemmas.InducedAction

/-- Naturally equivalent maps to the nerve of the opposite of the simplex category are equal. -/
theorem eq_of_areNaturallyEquivalent {K : SSet.{u}} {f g : K ⟶ NDelta.{u} 1}
    (h : AreNaturallyEquivalent f g) : f = g := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have e := congrArg (ι₁ ≫ ·) (FurtherTheory.eq_fst_of_isInvertibleTransformation hH)
  simp only [ι₁_fst_assoc, h₀, h₁] at e
  exact e.symm

variable {A B M : SSet.{u}} {q : B ⟶ NDelta.{u} 1} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- What acts from the right is a monoidal infinity-category. -/
theorem isDeltaMonoidal_of_isRightTensored (h : IsLeftTensored (reversedMonoidal p) r) :
    IsDeltaMonoidal 1 p := by
  have := h.isDeltaMonoidal.reversedMonoidal
  rwa [FurtherTheory.RightTensored.reversedMonoidal_reversedMonoidal] at this

variable (c : ActionOnModule q p r)

/-- **The right action is linear.**  The scalar acts on the families `(b₁, …, bᵢ, m)` by a functor
`T` that preserves coCartesian edges when the scalar is fixed up to an isomorphism. -/
theorem exists_action :
    ∃ (F D : (fibre (c.toRight ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶
        tensoredUnderlying p c.toRight)
      (T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p c.toRight : SSet.{u}) ⟶
        (tensoredUnderlying p c.toRight : SSet.{u})),
      IsAssociatedFunctor (c.toRight ≫ p) (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) F ∧
        IsAssociatedFunctor (c.toRight ≫ p) (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) D ∧
        AreNaturallyEquivalent D
          (lift (fibreMap c.toRight rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F ≫ T) ∧
        ∀ z, (deltaUnderlying 1 p : SSet.{u}).IsInvertibleEdge z.1 →
          IsCoCartesianEdge (c.toLeft ≫ q) z.2.1 →
            IsCoCartesianEdge (c.toLeft ≫ q) (T.app _ z).1 := by
  have hp := isDeltaMonoidal_of_isRightTensored c.isRightTensored
  have := quasicategory_nDelta_one.{u}
  have := hp.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 p : SSet.{u}) := quasicategory_fibre _ _
  have ha := c.isLeftTensored.isCoCartesianFibration
  have hb := FurtherTheory.RightTensored.isCoCartesianFibration c.isRightTensored
  have hab := isInvertibleEdge_right c
  have hba := isInvertibleEdge_left c
  obtain ⟨F, hF, hE⟩ := FurtherTheory.RightTensored.segal c.isRightTensored 1
  obtain ⟨D, hD⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hb
    (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
  obtain ⟨_, _, G, hG, hG'⟩ := hE
  have hGe : InfinityCat.IsEquivalence G := ⟨inferInstance, inferInstance, _, hG'.symm, hG.symm⟩
  have hG₀ : G ≫ (fibre (c.toRight ≫ p) (NDelta.pt fun _ => ⦋1⦌)).ι ≫ c.toLeft ≫ q =
      snd _ _ ≫ (tensoredUnderlying p c.toRight).ι ≫ c.toLeft ≫ q := by
    have h := eq_of_areNaturallyEquivalent (hG'.comp_right
      (snd _ _ ≫ (tensoredUnderlying p c.toRight).ι ≫ c.toLeft ≫ q))
    rw [Category.assoc, lift_snd_assoc, Category.id_comp] at h
    rw [← (comp_eq_of_isAssociatedFunctor ha hba hF).1]
    exact h
  have hT := hG.comp_right D
  rw [Category.id_comp, Category.assoc] at hT
  refine ⟨F, D, G ≫ D, hF, hD, hT, fun z hz₁ hz₂ => ?_⟩
  refine (comp_eq_of_isAssociatedFunctor ha hba hD).2 _
    (((isCoCartesianFibration_fibre ha hab _).2 _).1 ?_)
  have hz : IsCoCartesianEdge (snd (deltaUnderlying 1 p : SSet.{u}) _ ≫
      (tensoredUnderlying p c.toRight).ι ≫ c.toLeft ≫ q) z :=
    (isCoCartesianEdge_snd_of_invertible hz₁).comp_of_app
      (((isCoCartesianFibration_fibre ha hab _).2 _).2 hz₂)
  exact hGe.isCoCartesianEdge_app (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    ((congrArg (fun φ => IsCoCartesianEdge φ z) hG₀).mpr hz)

end ComplementaryLemmas.InducedAction
