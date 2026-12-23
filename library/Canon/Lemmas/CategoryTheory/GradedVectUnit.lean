import Canon.CategoryTheory.Monoidal.TensorCategory.Basic

/-!
# The unit graded vector space and its tensor powers

For a monoid `G` and a field `k`, the unit object of the monoidal category of `G`-graded
`k`-vector spaces is `k` in the degree of the unit of `G` and zero in the other degrees.

* `CategoryTheory.MonoidGradedVect.not_isZero_tensorUnit_zero`: it is not zero in degree `0`;
* `CategoryTheory.MonoidGradedVect.isZero_tensorUnit_apply`: it is zero in the other degrees;
* `CategoryTheory.MonoidGradedVect.tensorUnit₃_hom_ext`: a linear map out of a degree of the
  tensor product of three copies of it is determined on the summand of the degrees `(0, 0, 0)`;
* `CategoryTheory.MonoidGradedVect.smul_associator_tensorUnit_injective`: the associativity
  constraint of three copies of it is not zero in degree `0`.
-/

universe u

namespace CategoryTheory

namespace MonoidGradedVect

open MonoidalCategory

variable {k : Type u} [Field k] {G : Type u} [Monoid G] [DecidableEq G]

/-- The unit graded vector space is zero in the degrees other than `0`. -/
theorem isZero_tensorUnit_apply {a : Additive G} (ha : a ≠ 0) :
    Limits.IsZero ((𝟙_ (MonoidGradedVect k G)) a) :=
  (GradedObject.Monoidal.isInitialTensorUnitApply (I := Additive G) (C := ModuleCat.{u} k) a
    ha).isZero

/-- A tensor product of three vector spaces one of which is zero is zero. -/
theorem isZero_tensor₃ {X Y Z : ModuleCat.{u} k}
    (h : Limits.IsZero X ∨ Limits.IsZero Y ∨ Limits.IsZero Z) : Limits.IsZero ((X ⊗ Y) ⊗ Z) := by
  refine (Limits.IsZero.iff_id_eq_zero _).2 ?_
  rcases h with h | h | h
  · rw [← MonoidalCategory.id_whiskerRight, ← MonoidalCategory.id_whiskerRight,
      h.eq_of_src (𝟙 X) 0, MonoidalPreadditive.zero_whiskerRight,
      MonoidalPreadditive.zero_whiskerRight]
  · rw [← MonoidalCategory.id_whiskerRight, ← MonoidalCategory.whiskerLeft_id,
      h.eq_of_src (𝟙 Y) 0, MonoidalPreadditive.whiskerLeft_zero,
      MonoidalPreadditive.zero_whiskerRight]
  · rw [← MonoidalCategory.whiskerLeft_id, h.eq_of_src (𝟙 Z) 0,
      MonoidalPreadditive.whiskerLeft_zero]

/-- Two linear maps out of a degree of the tensor product of three copies of the unit graded
vector space are equal when they agree on the summand of the degrees `(0, 0, 0)`. -/
theorem tensorUnit₃_hom_ext {j : Additive G} {A : ModuleCat.{u} k}
    (f g : (((𝟙_ (MonoidGradedVect k G) ⊗ 𝟙_ _) ⊗ 𝟙_ _) : MonoidGradedVect k G) j ⟶ A)
    (h : ∀ h0 : (0 : Additive G) + 0 + 0 = j,
      GradedObject.Monoidal.ιTensorObj₃' (𝟙_ (MonoidGradedVect k G)) (𝟙_ _) (𝟙_ _) 0 0 0 j h0 ≫ f =
        GradedObject.Monoidal.ιTensorObj₃' (𝟙_ (MonoidGradedVect k G)) (𝟙_ _) (𝟙_ _) 0 0 0 j h0 ≫
          g) : f = g := by
  refine GradedObject.Monoidal.tensorObj₃'_ext f g fun a b c habc => ?_
  by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h0
    exact h habc
  · refine (isZero_tensor₃ ?_).eq_of_src _ _
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · exact Or.inr (Or.inr (isZero_tensorUnit_apply fun hc => h0 ⟨ha, hb, hc⟩))
      · exact Or.inr (Or.inl (isZero_tensorUnit_apply hb))
    · exact Or.inl (isZero_tensorUnit_apply ha)

/-- The component of an isomorphism of graded vector spaces in one degree. -/
def isoApply {X Y : MonoidGradedVect k G} (e : X ≅ Y) (j : Additive G) : X j ≅ Y j where
  hom := e.hom j
  inv := e.inv j
  hom_inv_id := congrFun e.hom_inv_id j
  inv_hom_id := congrFun e.inv_hom_id j

/-- The unit graded vector space is not zero in degree `0`. -/
theorem not_isZero_tensorUnit_zero :
    ¬ Limits.IsZero ((𝟙_ (MonoidGradedVect k G)) (0 : Additive G)) := fun h => by
  have h1 : Limits.IsZero (𝟙_ (ModuleCat.{u} k)) :=
    h.of_iso (GradedObject.Monoidal.tensorUnit₀ (I := Additive G) (C := ModuleCat.{u} k)).symm
  have h2 : Subsingleton k := ModuleCat.isZero_iff_subsingleton.mp h1
  exact zero_ne_one (Subsingleton.elim (0 : k) 1)

/-- The associativity constraint of three copies of the unit graded vector space is not zero in
degree `0`: two scalar multiples of it are equal only when the scalars are. -/
theorem smul_associator_tensorUnit_injective {r s : k}
    (h : r • (α_ (𝟙_ (MonoidGradedVect k G)) (𝟙_ _) (𝟙_ _)).hom (0 : Additive G) =
      s • (α_ (𝟙_ (MonoidGradedVect k G)) (𝟙_ _) (𝟙_ _)).hom 0) : r = s := by
  by_contra hrs
  have hsub :
      (r - s) • (α_ (𝟙_ (MonoidGradedVect k G)) (𝟙_ _) (𝟙_ _)).hom (0 : Additive G) = 0 := by
    rw [sub_smul, h, sub_self]
  have h0 : (α_ (𝟙_ (MonoidGradedVect k G)) (𝟙_ _) (𝟙_ _)).hom (0 : Additive G) = 0 := by
    have := congrArg (fun f => (r - s)⁻¹ • f) hsub
    simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hrs)] using this
  have hz : Limits.IsZero (((𝟙_ (MonoidGradedVect k G) ⊗ 𝟙_ _) ⊗ 𝟙_ _) (0 : Additive G)) := by
    refine (Limits.IsZero.iff_id_eq_zero _).mpr ?_
    have h1 := (isoApply (α_ (𝟙_ (MonoidGradedVect k G)) (𝟙_ _) (𝟙_ _)) 0).hom_inv_id
    rw [show (isoApply (α_ (𝟙_ (MonoidGradedVect k G)) (𝟙_ _) (𝟙_ _)) 0).hom = 0 from h0,
      Limits.zero_comp] at h1
    exact h1.symm
  exact not_isZero_tensorUnit_zero (k := k) (G := G)
    (hz.of_iso (isoApply (ρ_ (𝟙_ (MonoidGradedVect k G) ⊗ 𝟙_ _) ≪≫ ρ_ (𝟙_ _)) 0).symm)

end MonoidGradedVect

end CategoryTheory
