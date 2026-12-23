import Canon.CategoryTheory.Monoidal.TensorCategory.Basic

/-!
# The summands of a triple tensor product of graded vector spaces

For a monoid `G` and a field `k`, the degree `j` of the tensor product `(X ⊗ Y) ⊗ Z` of three
`G`-graded `k`-vector spaces is the direct sum of the spaces `(X_a ⊗ Y_b) ⊗ Z_c` over the
degrees with `a + b + c = j`.

* `CategoryTheory.MonoidGradedVect.exists_ιTensorObj₃'_comp_eq_id`: the inclusion of a summand
  has a retraction;
* `CategoryTheory.MonoidGradedVect.smul_ι_associator_injective`: on a summand that is not zero,
  two scalar multiples of the associativity constraint are equal only when the scalars are;
* `CategoryTheory.MonoidGradedVect.not_isZero_tensorUnit₃`: the summand `(k ⊗ k) ⊗ k` is not
  zero.
-/

universe u

namespace CategoryTheory

namespace MonoidGradedVect

open MonoidalCategory

variable {k : Type u} [Field k] {G : Type u} [Monoid G] [DecidableEq G]

/-- The inclusion of the summand `(X_a ⊗ Y_b) ⊗ Z_c` into the degree `j = a + b + c` of
`(X ⊗ Y) ⊗ Z` has a retraction: the projection that is zero on the other summands. -/
theorem exists_ιTensorObj₃'_comp_eq_id (X Y Z : MonoidGradedVect k G) (a b c j : Additive G)
    (h : a + b + c = j) :
    ∃ r : ((X ⊗ Y) ⊗ Z : MonoidGradedVect k G) j ⟶ (X a ⊗ Y b) ⊗ Z c,
      GradedObject.Monoidal.ιTensorObj₃' X Y Z a b c j h ≫ r = 𝟙 _ := by
  classical
  refine ⟨GradedObject.mapBifunctor₁₂BifunctorDesc
    (ρ₁₂ := GradedObject.Monoidal.ρ₁₂ (I := Additive G))
    (fun a' b' c' _ => if e : a' = a ∧ b' = b ∧ c' = c then
      eqToHom (by obtain ⟨rfl, rfl, rfl⟩ := e; rfl) else 0), ?_⟩
  refine (GradedObject.ι_mapBifunctor₁₂BifunctorDesc
    (ρ₁₂ := GradedObject.Monoidal.ρ₁₂ (I := Additive G)) _ _ _ _ h).trans ?_
  rw [dif_pos ⟨rfl, rfl, rfl⟩, eqToHom_refl]
  rfl

/-- On a summand `(X_a ⊗ Y_b) ⊗ Z_c` that is not zero, two scalar multiples of the associativity
constraint of `X`, `Y`, `Z` are equal only when the scalars are. -/
theorem smul_ι_associator_injective (X Y Z : MonoidGradedVect k G) (a b c j : Additive G)
    (h : a + b + c = j) (hne : ¬ Limits.IsZero ((X a ⊗ Y b) ⊗ Z c)) {r s : k}
    (e : r • (GradedObject.Monoidal.ιTensorObj₃' X Y Z a b c j h ≫ (α_ X Y Z).hom j) =
      s • (GradedObject.Monoidal.ιTensorObj₃' X Y Z a b c j h ≫ (α_ X Y Z).hom j)) : r = s := by
  by_contra hrs
  have hsub : (r - s) •
      (GradedObject.Monoidal.ιTensorObj₃' X Y Z a b c j h ≫ (α_ X Y Z).hom j) = 0 := by
    rw [sub_smul, e, sub_self]
  have h0 : GradedObject.Monoidal.ιTensorObj₃' X Y Z a b c j h ≫ (α_ X Y Z).hom j = 0 := by
    have := congrArg (fun f => (r - s)⁻¹ • f) hsub
    simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hrs)] using this
  have h1 : GradedObject.Monoidal.ιTensorObj₃' X Y Z a b c j h = 0 := by
    have h2 : (α_ X Y Z).hom j ≫ (α_ X Y Z).inv j = 𝟙 _ := congrFun (α_ X Y Z).hom_inv_id j
    have h3 : (GradedObject.Monoidal.ιTensorObj₃' X Y Z a b c j h ≫ (α_ X Y Z).hom j) ≫
        (α_ X Y Z).inv j = 0 := by rw [h0, Limits.zero_comp]
    rw [Category.assoc, h2] at h3
    exact (Category.comp_id _).symm.trans h3
  obtain ⟨ret, hret⟩ := exists_ιTensorObj₃'_comp_eq_id X Y Z a b c j h
  rw [h1, Limits.zero_comp] at hret
  exact hne ((Limits.IsZero.iff_id_eq_zero _).mpr hret.symm)

/-- The vector space `(k ⊗ k) ⊗ k` is not zero. -/
theorem not_isZero_tensorUnit₃ :
    ¬ Limits.IsZero ((ModuleCat.of k k ⊗ ModuleCat.of k k) ⊗ ModuleCat.of k k) := fun h => by
  have h1 : Limits.IsZero (𝟙_ (ModuleCat.{u} k)) :=
    h.of_iso (ρ_ (𝟙_ (ModuleCat.{u} k) ⊗ 𝟙_ (ModuleCat.{u} k)) ≪≫ ρ_ (𝟙_ (ModuleCat.{u} k))).symm
  have h2 : Subsingleton k := ModuleCat.isZero_iff_subsingleton.mp h1
  exact zero_ne_one (Subsingleton.elim (0 : k) 1)

end MonoidGradedVect

end CategoryTheory
