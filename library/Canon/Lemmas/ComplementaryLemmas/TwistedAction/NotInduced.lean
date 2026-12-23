/-
A twisted action is not induced by the trivial action.
-/
import Canon.Lemmas.ComplementaryLemmas.TwistedAction.LeftTensored
import Canon.Lemmas.ComplementaryLemmas.TwistedAction.Splitting
import Canon.Lemmas.ComplementaryLemmas.TwistedAction.TrivialAction
import Canon.Lemmas.InfinityCat.TrivialDelta
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Subgroup.Center

/-!
# A twisted action is not induced by the trivial action

A central extension of a group `Γ` gives an action of `Γ` on a groupoid with one object for which
every element acts by the identity functor, as in the trivial action.  If the extension does not
split, this action is not induced by the trivial action on a factor of a relative tensor product.
So an induced action is more than its action functor.

## Main results

* `ComplementaryLemmas.TwistedAction.not_isInducedModuleAction`
* `ComplementaryLemmas.TwistedAction.exists_not_isInducedModuleAction`: two actions on one infinity-category
  with the same action functor, of which one is induced and the other is not.
-/

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.MonoidNerve SSet Limits
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace ComplementaryLemmas.TwistedAction

variable {E Γ : Type} [Group E] [Group Γ] {π : E →* Γ} {A M N T : SSet.{0}}
  {p : A ⟶ NDelta.{0} 1} {r : M ⟶ A} {l : N ⟶ A}

variable (Γ) in
/-- The trivial action of `Γ` on a module. -/
abbrev trivialAction (hr : IsLeftTensored (reversedMonoidal p) r) : ActionOnModule (proj Γ) p r :=
  TrivialAction.trivialOnModule (emptyFamily Γ) (isDeltaMonoidal_proj Γ) hr

/-- **A twisted action is not induced by the trivial action**, if the extension does not split. -/
theorem not_isInducedModuleAction (hπ : ¬∃ σ : Γ →* E, π.comp σ = MonoidHom.id Γ)
    (hr : IsLeftTensored (reversedMonoidal p) r) (P : pullback r l ⟶ T)
    (x : (pullback r l : SSet.{0}) _⦋0⦌) :
    ¬IsInducedModuleAction (trivialAction Γ hr) P (nerveMap (forgetLabels π)) := fun h =>
  have ⟨s, hs⟩ := TrivialAction.exists_section_of_isInducedModuleAction _ _ hr h x
  hπ (exists_splitting_of_section s hs)

/-! ### The group of order four -/

/-- The group of order four as an extension of the group of order two. -/
def fourToTwo : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

theorem fourToTwo_surjective : Function.Surjective fourToTwo :=
  ZMod.castHom_surjective (by decide : 2 ∣ 4)

theorem ker_fourToTwo_le_center : fourToTwo.ker ≤ Subgroup.center _ :=
  fun x _ => Subgroup.mem_center_iff.2 fun y => mul_comm y x

theorem fourToTwo_not_split :
    ¬∃ σ : Multiplicative (ZMod 2) →* Multiplicative (ZMod 4), fourToTwo.comp σ = MonoidHom.id _ := by
  rintro ⟨σ, hσ⟩
  have h₁ := DFunLike.congr_fun hσ (Multiplicative.ofAdd 1)
  have h₂ : σ (Multiplicative.ofAdd 1) * σ (Multiplicative.ofAdd 1) = 1 :=
    (map_mul σ _ _).symm.trans (map_one σ)
  have h : ∀ x : ZMod 4, x + x = 0 → ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x ≠ 1 := by decide
  exact h _ h₂ h₁

/-- **An induced action is more than its action functor.**  Let the point act on an infinity-category
`T` from the right, and let `c` be an action on `T` from the left that commutes with it.  Of two
actions on the relative tensor product `T` for which every object acts by the identity functor, one
is induced by `c` and the other is not. -/
theorem exists_not_isInducedModuleAction :
    ∃ (B S T : SSet.{0}) (q : B ⟶ NDelta.{0} 1) (t : S ⟶ B)
      (e : T ⟶ (tensoredUnderlying q t : SSet.{0}))
      (c : ActionOnModule q (𝟙 (NDelta.{0} 1)) (fst (NDelta.{0} 1) T)),
      (IsLeftTensored q t ∧ IsActionFunctor q t (snd _ _) ∧ IsEquivalence e ∧
          ¬IsInducedModuleAction (l := 𝟙 _) c (pullback.fst _ _ ≫ snd _ _) t) ∧
        IsActionFunctor q (fst B T) (snd _ _) ∧
          IsInducedModuleAction (l := 𝟙 _) c (pullback.fst _ _ ≫ snd _ _) (fst B T) := by
  let Γ := Multiplicative (ZMod 2)
  let T := nerve (SingleObj fourToTwo.ker)
  have hr : IsLeftTensored (reversedMonoidal (𝟙 (NDelta.{0} 1))) (fst (NDelta.{0} 1) T) :=
    TrivialAction.isLeftTensored_fst (isDeltaMonoidal_of_isIso _).reversedMonoidal T
  have := quasicategory_nDelta_one.{0}
  let f : (NDelta.{0} 1 ⊗ T : SSet.{0}) ⟶ pullback (fst (NDelta.{0} 1) T) (𝟙 (NDelta.{0} 1)) :=
    pullback.lift (𝟙 _) (fst _ _) (by simp)
  let x := f.app (op ⦋0⦌) (NDelta.pt fun _ => ⦋0⦌, nerveEquiv.symm (SingleObj.star _))
  exact ⟨_, _, T, proj Γ, nerveMap (forgetLabels fourToTwo), underlying fourToTwo,
    trivialAction Γ hr, ⟨isLeftTensored_forgetLabels fourToTwo_surjective ker_fourToTwo_le_center,
      isActionFunctor_snd fourToTwo_surjective ker_fourToTwo_le_center, isEquivalence_of_isIso _,
      not_isInducedModuleAction fourToTwo_not_split hr _ x⟩,
    TrivialAction.isActionFunctor_snd (isDeltaMonoidal_proj Γ) T,
    TrivialAction.isInducedModuleAction_fst _ _ hr _⟩

end ComplementaryLemmas.TwistedAction
