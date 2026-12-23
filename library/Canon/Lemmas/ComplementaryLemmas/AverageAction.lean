import Canon.Lemmas.ComplementaryLemmas.SingleObjFunctor
import Canon.RepresentationTheory.GeometricLanglands.HeckeEigen.Induction
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# An action that respects multiples but not sums

Let `Pair` be the ring of functions on `Bool` with values in `𝔽₂`.  On the category with one object
and the morphisms `Pair`, the product of the two values of a function respects multiplication by
`𝔽₂`, but not sums.  Its powers are an action of the natural numbers, which commutes with the
functor that takes the first value, as it fixes the constants.

## Main definitions

* `ComplementaryLemmas.AverageAction.valueAlong`: the first value, along a proper inequality.
* `ComplementaryLemmas.AverageAction.endAction`: a commutative monoid acts by endomorphisms of morphisms.
* `ComplementaryLemmas.AverageAction.average`: the product of the two values.
-/

noncomputable section

open CategoryTheory MonoidalCategory

attribute [local instance] SingleObj.commMonoidalCategory SingleObj.linearOfAlgebra

namespace ComplementaryLemmas.AverageAction

/-- The functions on `Bool` with values in `𝔽₂`. -/
abbrev Pair : Type := Bool → ZMod 2

/-- The first value for different `i` and `j`, the identity for `i = j`. -/
def valueAlong {I : Type} [DecidableEq I] (i j : I) : Pair →* Pair where
  toFun φ b := φ (if i = j then b else true)
  map_one' := rfl
  map_mul' _ _ := rfl

variable {I : Type} [DecidableEq I]

/-- Along an equality nothing happens. -/
theorem valueAlong_self (i : I) : (valueAlong i i).toFunctor = 𝟭 (SingleObj Pair) := by
  have h : valueAlong i i = MonoidHom.id Pair :=
    MonoidHom.ext fun φ => funext fun b => congrArg φ (if_pos rfl)
  rw [h]
  rfl

/-- The values along inequalities compose. -/
theorem valueAlong_comp [PartialOrder I] {i j l : I} (h : i ≤ j) (h' : j ≤ l) :
    (valueAlong i l).toFunctor = (valueAlong j l).toFunctor ⋙ (valueAlong i j).toFunctor := by
  have e : valueAlong i l = (valueAlong i j).comp (valueAlong j l) :=
    MonoidHom.ext fun φ => funext fun b => congrArg φ (by
      by_cases hij : i = j
      · rw [hij, if_pos rfl]
      · rw [if_neg hij, if_neg fun hil : i = l => hij (le_antisymm h (hil ▸ h')), ite_self])
  rw [e]
  rfl

/-- The monoid `S` acts on a category with one object by endomorphisms of its morphisms. -/
abbrev endAction {S M : Type} [CommMonoid S] [CommMonoid M] (ψ : S →* Monoid.End M) :
    MonoidalRightAction (Discrete S) (SingleObj M) where
  actionObj N _ := N
  actionHomLeft f s := ψ s.as f
  actionHomRight N _ _ _ := 𝟙 N
  actionAssocIso N _ _ := Iso.refl N
  actionUnitIso N := Iso.refl N
  actionHom_def _ _ := rfl
  actionHomRight_id _ _ := rfl
  id_actionHomLeft s _ := map_one (ψ s.as)
  actionHom_comp {c c' c'' d d' d''} f₁ f₂ g₁ g₂ := by
    obtain rfl : c = c' := Discrete.ext (Discrete.eq_of_hom g₁)
    obtain rfl : c = c'' := Discrete.ext (Discrete.eq_of_hom g₂)
    simp only [Category.comp_id]
    exact map_mul (ψ c.as) (show M from f₂) (show M from f₁)
  actionAssocIso_hom_naturality {d₁ d₂ c₁ c₂ c₃ c₄} f g h := by
    obtain rfl : c₁ = c₂ := Discrete.ext (Discrete.eq_of_hom g)
    obtain rfl : c₃ = c₄ := Discrete.ext (Discrete.eq_of_hom h)
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    change ψ (c₁.as * c₃.as) (show M from f) = ψ c₃.as (ψ c₁.as (show M from f))
    rw [mul_comm, map_mul]
    rfl
  actionUnitIso_hom_naturality {d d'} f := by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    change (show M from f) = ψ 1 (show M from f)
    rw [map_one]
    rfl
  actionHomRight_whiskerRight _ c _ := by
    simp only [Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp]
    exact (map_one (ψ c.as)).symm
  whiskerRight_actionHomLeft _ _ _ _ _ := by
    simp only [Iso.refl_hom, Iso.refl_inv, Category.comp_id]
  actionHom_associator _ _ c _ := by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact (map_one (ψ c.as)).symm
  actionHom_leftUnitor c _ := by
    simp only [Iso.refl_hom, Category.id_comp]
    exact (map_one (ψ c.as)).symm
  actionHom_rightUnitor _ _ := by
    simp only [Iso.refl_hom, Category.comp_id]

/-- The constant function with value the product of the two values. -/
def average : Monoid.End Pair where
  toFun φ _ := φ true * φ false
  map_one' := rfl
  map_mul' _ _ := funext fun _ => mul_mul_mul_comm _ _ _ _

/-- The average does not respect sums. -/
theorem average_add_ne :
    ∃ φ ψ : Pair, average (φ + ψ) ≠ average φ + average ψ :=
  ⟨fun b => if b then 1 else 0, fun b => if b then 0 else 1, fun h =>
    absurd (congrFun h true) (by decide)⟩

/-- The averages fix the constant functions. -/
theorem average_pow_const (n : ℕ) (a : ZMod 2) : (average ^ n) (fun _ => a) = fun _ => a := by
  have h : a * a = a := by revert a; decide
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    exact (congrArg (average ^ n) (funext fun _ => h)).trans ih

/-- The averages respect multiplication by `𝔽₂`. -/
theorem average_pow_smul (n : ℕ) (a : ZMod 2) (φ : Pair) :
    (average ^ n) (a • φ) = a • (average ^ n) φ := by
  have h : a = 0 ∨ a = 1 := by revert a; decide
  obtain rfl | rfl := h
  · rw [zero_smul, zero_smul]
    exact average_pow_const n 0
  · rw [one_smul, one_smul]

/-- The first value along a proper inequality is fixed by the averages. -/
theorem average_pow_valueAlong {i j : I} (h : i ≠ j) (n : ℕ) (φ : Pair) :
    (average ^ n) (valueAlong i j φ) = valueAlong i j φ := by
  have e : valueAlong i j φ = fun _ => φ true := funext fun b => congrArg φ (if_neg h)
  rw [e, average_pow_const]

/-- The averages commute with the tensor products by first values. -/
abbrev averageBimodule {i j : I} (h : i ≠ j) :
    letI := endAction (powersHom _ average)
    letI := toFunctorMonoidal (valueAlong i j)
    letI := MonoidalLeftAction.ofMonoidalFunctor (SingleObj Pair) (valueAlong i j).toFunctor
    BimoduleAction (SingleObj Pair) (Discrete (Multiplicative ℕ)) (SingleObj Pair) :=
  letI := endAction (powersHom _ average)
  letI := toFunctorMonoidal (valueAlong i j)
  letI := MonoidalLeftAction.ofMonoidalFunctor (SingleObj Pair) (valueAlong i j).toFunctor
  { middleAssoc := fun _ N _ => Iso.refl N
    middleAssoc_naturality_left := fun f N r =>
      (Category.comp_id _).trans ((average_pow_valueAlong h r.as.toAdd f).trans
        (Category.id_comp (X := N) (Y := N) (valueAlong i j f)).symm)
    middleAssoc_naturality_mid := fun _ _ _ _ _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm
    middleAssoc_naturality_right := fun _ _ _ _ _ => rfl
    pentagon_left := fun _ _ N r => by
      refine Eq.trans (b := 𝟙 N) rfl ?_
      exact (congrArg (· ≫ 𝟙 N) (map_one (powersHom _ average r.as))).symm
    pentagon_right := fun _ N _ r => by
      refine Eq.trans (b := 𝟙 N) rfl ?_
      exact (congrArg (𝟙 N ≫ · ≫ 𝟙 N) (map_one (powersHom _ average r.as))).symm
    triangle_left := fun _ r => (map_one (powersHom _ average r.as)).symm
    triangle_right := fun _ _ => rfl }

end ComplementaryLemmas.AverageAction

end
