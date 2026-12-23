import Canon.Lemmas.ComplementaryLemmas.GradedVectorSpaces.Triangulated

/-!
# Maps from the unit to graded vector spaces

A map from the shifted unit to a graded vector space is given by an element of the part in the
corresponding degree.
-/

universe u

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace ComplementaryLemmas.GradedVectorSpaces

variable {k : Type u} [Field k] {I : Type} [AddCommGroup I] [DecidableEq I] {b : I}

/-- The part of the unit in degree zero is the field. -/
def partUnit {t : I} (ht : t = 0) : (𝟙_ (GradedVectorSpaces k b)).part t ≃ₗ[k] k :=
  ht ▸ (GradedObject.Monoidal.tensorUnit₀ (I := I) (C := ModuleCat.{u} k)).toLinearEquiv

/-- The parts of the unit in other degrees are zero. -/
theorem subsingleton_partUnit {t : I} (ht : t ≠ 0) :
    Subsingleton ((𝟙_ (GradedVectorSpaces k b)).part t) :=
  have h : IsInitial ((𝟙_ (GradedVectorSpaces k b)).part t) :=
    GradedObject.Monoidal.isInitialTensorUnitApply t ht
  ModuleCat.subsingleton_of_isZero (h.isZero)

variable (X : GradedVectorSpaces k b) (n : ℤ)

/-- The map from the shifted unit with the value `x` at the unit. -/
def ofElement (x : X.part (-(n • b))) : (𝟙_ (GradedVectorSpaces k b))⟦n⟧ ⟶ X :=
  ofParts fun t => if ht : t = -(n • b) then
      (LinearMap.toSpanSingleton k (X.part t) (ht ▸ x)) ∘ₗ
        (partUnit (show t + n • b = 0 by rw [ht, neg_add_cancel])).toLinearMap
    else 0

/-- The maps from the shifted unit to a graded vector space. -/
def homUnitEquiv : ((𝟙_ (GradedVectorSpaces k b))⟦n⟧ ⟶ X) ≃+ X.part (-(n • b)) where
  toFun f := partMap f (-(n • b)) ((partUnit (neg_add_cancel (n • b))).symm 1)
  invFun := ofElement X n
  left_inv f := hom_ext fun t => by
    by_cases ht : t = -(n • b)
    · subst ht
      let e : ((𝟙_ (GradedVectorSpaces k b))⟦n⟧).part (-(n • b)) ≃ₗ[k] k :=
        partUnit (neg_add_cancel (n • b))
      refine (dif_pos rfl).trans (LinearMap.ext fun y => ?_)
      change e y • partMap f _ (e.symm 1) = partMap f _ y
      rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]
    · refine (dif_neg ht).trans (LinearMap.ext fun y => ?_)
      have : Subsingleton (((𝟙_ (GradedVectorSpaces k b))⟦n⟧).part t) :=
        subsingleton_partUnit fun h => ht (eq_neg_of_add_eq_zero_left h)
      rw [Subsingleton.elim y 0, map_zero, map_zero]
  right_inv x := by
    let e : (𝟙_ (GradedVectorSpaces k b)).part (-(n • b) + n • b) ≃ₗ[k] k :=
      partUnit (neg_add_cancel (n • b))
    refine (LinearMap.congr_fun (dif_pos rfl) (e.symm 1)).trans ?_
    change e (e.symm 1) • x = x
    rw [LinearEquiv.apply_symm_apply, one_smul]
  map_add' _ _ := rfl

variable {X n}

/-- A map from the shifted unit is zero if the part in the corresponding degree is zero. -/
theorem eq_zero_of_subsingleton (h : Subsingleton (X.part (-(n • b))))
    (f : (𝟙_ (GradedVectorSpaces k b))⟦n⟧ ⟶ X) : f = 0 :=
  (homUnitEquiv X n).injective (Subsingleton.elim _ _)

/-- Maps between different shifts of the unit are zero. -/
theorem eq_zero_of_smul_ne_zero (hn : n • b ≠ 0)
    (f : (𝟙_ (GradedVectorSpaces k b))⟦n⟧ ⟶ 𝟙_ (GradedVectorSpaces k b)) : f = 0 :=
  eq_zero_of_subsingleton (subsingleton_partUnit (neg_ne_zero.2 hn)) f

variable (k b) in
/-- The endomorphisms of the unit. -/
def endUnitEquiv : (𝟙_ (GradedVectorSpaces k b) ⟶ 𝟙_ (GradedVectorSpaces k b)) ≃+ k where
  toFun f := partUnit rfl (partMap f 0 ((partUnit rfl).symm 1))
  invFun c := ofParts fun t => c • .id
  left_inv f := hom_ext fun t => by
    by_cases ht : t = 0
    · subst ht
      let e : (𝟙_ (GradedVectorSpaces k b)).part 0 ≃ₗ[k] k := partUnit rfl
      refine LinearMap.ext fun y => e.injective ?_
      obtain ⟨c, rfl⟩ := e.symm.surjective y
      change e (e (partMap f 0 (e.symm 1)) • e.symm c) = e (partMap f 0 (e.symm c))
      rw [← mul_one c, ← smul_eq_mul, map_smul, map_smul, map_smul, map_smul, map_smul,
        e.apply_symm_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
    · have := subsingleton_partUnit (k := k) (b := b) ht
      exact LinearMap.ext fun y => Subsingleton.elim _ _
  right_inv c := by
    let e : (𝟙_ (GradedVectorSpaces k b)).part 0 ≃ₗ[k] k := partUnit rfl
    change e (c • e.symm 1) = c
    rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
  map_add' f g := map_add (partUnit rfl) _ _

end ComplementaryLemmas.GradedVectorSpaces
