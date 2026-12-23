/-
The twisted action of a group on the groupoid with one object.
-/
import Canon.Lemmas.ComplementaryLemmas.TwistedAction.Fibres
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs

/-!
# The twisted action of a group

For a central extension `π : E → Γ` the group `Γ`, as a discrete monoidal infinity-category, acts on
the groupoid with one object and the kernel of `π` as its automorphisms.  Every element acts by the
identity functor, and the associativity of the action is given by the extension.

## Main results

* `ComplementaryLemmas.TwistedAction.isLeftTensored_forgetLabels`: the families with labels in `E` are an
  action of `Γ`.
* `ComplementaryLemmas.TwistedAction.isIso_underlying`: on the groupoid with one object.
* `ComplementaryLemmas.TwistedAction.isActionFunctor_snd`: every element acts by the identity functor.
-/

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.MonoidNerve SSet
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace ComplementaryLemmas.TwistedAction

variable {E Γ : Type} [Group E] [Group Γ] {π : E →* Γ}

/-- A factor with only one family does not matter. -/
theorem isIso_lift_const {A Z : SSet.{0}} (v : A _⦋0⦌) (hA : ∀ {K : SSet.{0}} (g h : K ⟶ A), g = h) :
    IsIso (lift (SSet.const v) (𝟙 Z)) :=
  ⟨snd _ _, lift_snd _ _, CartesianMonoidalCategory.hom_ext _ _ (hA _ _) (by simp)⟩

/-- A splitting of `F` into families and a constant part, and one of `F'` with only one family. -/
theorem isIso_lift_of_split {A A' Z F F' : SSet.{0}} (s : A ⊗ Z ⟶ F) [IsIso s] (s' : A' ⊗ Z ⟶ F')
    [IsIso s'] (u : A ⟶ A') (v : A' _⦋0⦌) (hA' : ∀ {K : SSet.{0}} (g h : K ⟶ A'), g = h) {t : F ⟶ A}
    (ht : s ≫ t = fst A Z) : IsIso (lift t (inv s ≫ (u ▷ Z) ≫ s')) := by
  have h₀ := isIso_lift_const (Z := Z) v hA'
  have h₁ : s ≫ lift t (inv s ≫ (u ▷ Z) ≫ s') = A ◁ (lift (SSet.const v) (𝟙 Z) ≫ s') := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, whiskerLeft_fst, ht]
    · rw [Category.assoc, lift_snd, whiskerLeft_snd, IsIso.hom_inv_id_assoc, ← Category.assoc]
      exact congrArg (· ≫ s') (CartesianMonoidalCategory.hom_ext _ _ (hA' _ _) (by simp))
  exact IsIso.of_isIso_fac_left h₁

/-- The object `[n]` of the opposite of the simplex category. -/
abbrev level (n : ℕ) : (DeltaN.{0} 1)ᵒᵖ :=
  op (DeltaN.of fun _ => ⦋n⦌)

variable (Γ) in
/-- The empty family of elements of `Γ`. -/
def emptyFamily : (fibre (proj Γ) (nerveEquiv.symm (level 0)) : SSet.{0}) _⦋0⦌ :=
  (fibreElementsEquiv (barFunctor Γ) (level 0) (op ⦋0⦌)).symm fun i : Fin 0 => i.elim0

/-- There is only one family without elements. -/
theorem hom_ext_zero {K : SSet.{0}}
    (g h : K ⟶ (fibre (proj Γ) (nerveEquiv.symm (level 0)) : SSet.{0})) : g = h :=
  fibreElements_hom_ext (barFunctor Γ) fun _ _ => funext fun i : Fin 0 => i.elim0

/-- The objects over `[n]` are families of `n` elements with an object over `[0]`. -/
theorem isIso_segal {n : ℕ} (f : level n ⟶ level 0) :
    IsIso (lift (fibreMap (p := nerveMap (toBase π)) (q := proj Γ) (nerveMap (forgetLabels π)) rfl
      (nerveEquiv.symm (level n))) (push (π := π) f)) := by
  refine isIso_lift_of_split (split π (level n)) (split π (level 0))
    (fibreElementsMap (barFunctor Γ) f) (emptyFamily Γ) hom_ext_zero ?_
  ext d ⟨x, s⟩
  obtain ⟨a, rfl⟩ := (fibreElementsEquiv (barFunctor Γ) (level n) d).symm.surjective x
  refine Subtype.ext ?_
  exact congrArg (fun c : ComposableArrows (Family π) _ => c ⋙ forgetLabels π)
    (split_app (level n) d a s)

/-- The morphism of the opposite of the simplex category given by a map of the simplex category. -/
abbrev vertexHom {n : ℕ} (φ : ⦋0⦌ ⟶ ⦋n⦌) : level n ⟶ level 0 :=
  Quiver.Hom.op (show DeltaN.of.{0} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of fun _ => ⦋n⦌ from fun _ => φ)

variable (π) in
/-- The groupoid with one object and the kernel as automorphisms, on which `Γ` acts. -/
def underlying : nerve (SingleObj π.ker) ⟶
    (tensoredUnderlying (proj Γ) (nerveMap (forgetLabels π)) : SSet.{0}) :=
  lift (SSet.const (emptyFamily Γ)) (𝟙 _) ≫ split π (level 0)

instance isIso_underlying : IsIso (underlying π) :=
  have := isIso_lift_const (Z := nerve (SingleObj π.ker)) (emptyFamily Γ) hom_ext_zero
  inferInstanceAs (IsIso (lift (SSet.const (emptyFamily Γ)) (𝟙 _) ≫ split π (level 0)))

variable (hπ : Function.Surjective π) (hK : π.ker ≤ Subgroup.center E)

include hπ hK

/-- **The twisted action.**  For a central extension `π : E → Γ` the families of elements of `Γ`
with labels in `E` are an action of `Γ` on the kernel as a groupoid with one object. -/
theorem isLeftTensored_forgetLabels : IsLeftTensored (proj Γ) (nerveMap (forgetLabels π)) where
  isDeltaMonoidal := isDeltaMonoidal_proj Γ
  isIsofibration := isIsofibration_of_isCoCartesianFibration (isCoCartesianFibration_forgetLabels hπ)
  isCoCartesianFibration := isCoCartesianFibration_toBase hπ
  isCoCartesianEdge_map _ _ := isCoCartesianEdge_nerveMap_π _ _
  segal n := ⟨push (vertexHom (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))),
    isAssociatedFunctor_push hπ hK _, @isEquivalence_of_isIso _ _ _ (isIso_segal _)
      (@quasicategory_fibre _ _ _ (isCoCartesianFibration_toBase hπ).1 _)⟩

/-- Each element of `Γ` acts by the identity functor. -/
theorem isActionFunctor_snd :
    IsActionFunctor (proj Γ) (nerveMap (forgetLabels π)) (snd _ _) := by
  refine ⟨push (vertexHom (SimplexCategory.δ 0)), push (vertexHom (SimplexCategory.δ 1)),
    isAssociatedFunctor_push hπ hK _, isAssociatedFunctor_push hπ hK _, ?_⟩
  have h : push (π := π) (vertexHom (SimplexCategory.δ (0 : Fin 2))) =
      push (vertexHom (SimplexCategory.δ 1)) :=
    congrArg (fun u => inv (split π (level 1)) ≫ (u ▷ _) ≫ split π (level 0)) (hom_ext_zero _ _)
  exact (congrArg (AreNaturallyEquivalent _) ((lift_snd _ _).trans h)).mpr
    (areNaturallyEquivalent_refl _)

end ComplementaryLemmas.TwistedAction
