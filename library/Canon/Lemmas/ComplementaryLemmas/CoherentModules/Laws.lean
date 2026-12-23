import Canon.CategoryTheory.Presentable.DGCategory.ActionLaws
import Canon.Lemmas.ComplementaryLemmas.CoherentModules.LinearLaws
import Canon.Lemmas.ComplementaryLemmas.CoherentMonoidal.Cylinder

/-!
# The laws of coherent actions and of linear functors

An infinity-category tensored over a monoidal infinity-category `C`, in the sense of coCartesian
fibrations over the simplex category, has an action functor with an associativity and a unit
transformation.  They satisfy the pentagon and the triangle for families of objects; for `C` itself
these are the laws of its tensor product.  A linear functor commutes with the actions up to a
transformation that respects associativity and unit.

## Main definitions and results

* `ComplementaryLemmas.CoherentModules.associatorHomotopy`, `leftHomotopy`, `rightHomotopy`: the
  transformations.
* `ComplementaryLemmas.CoherentModules.actionLaws`: their laws.
* `ComplementaryLemmas.CoherentModules.linearHomotopy`: the comparison of a linear functor.
* `ComplementaryLemmas.CoherentModules.linearHomotopy_associativity`, `linearHomotopy_unitality`: its laws.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.HomotopyAction
open ComplementaryLemmas.CoherentMonoidal (toHomotopy componentwiseInvertible_iff)

namespace ComplementaryLemmas

namespace CoherentModules

/-- Two equal composites of arrows, as composites of homotopies. -/
theorem exists_prisms {K X : SSet.{u}} {p : X ⟶ NDelta.{u} 1} {n : ℕ}
    (hp : IsCoCartesianFibration p) {x₀ x₁ x₂ x₃ y : K ⟶ (fibre p (pt n) : SSet.{u})}
    {H₁ H₂ H₃ G₁ G₂ : K ⊗ Δ[1] ⟶ (fibre p (pt n) : SSet.{u})} {a₁ : ι₀ ≫ H₁ = x₀}
    {b₁ : ι₁ ≫ H₁ = x₁} {a₂ : ι₀ ≫ H₂ = x₁} {b₂ : ι₁ ≫ H₂ = x₂} {a₃ : ι₀ ≫ H₃ = x₂}
    {b₃ : ι₁ ≫ H₃ = x₃} {c₁ : ι₀ ≫ G₁ = x₀} {d₁ : ι₁ ≫ G₁ = y} {c₂ : ι₀ ≫ G₂ = y}
    {d₂ : ι₁ ≫ G₂ = x₃}
    (h : vert G₁ c₁ d₁ ≫ vert G₂ c₂ d₂ = vert H₁ a₁ b₁ ≫ vert H₂ a₂ b₂ ≫ vert H₃ a₃ b₃) :
    ∃ s t r : K ⊗ Δ[2] ⟶ (fibre p (pt n) : SSet.{u}),
      K ◁ stdSimplex.δ 2 ≫ s = H₁ ∧ K ◁ stdSimplex.δ 0 ≫ s = H₂ ∧
      K ◁ stdSimplex.δ 2 ≫ t = K ◁ stdSimplex.δ 1 ≫ s ∧ K ◁ stdSimplex.δ 0 ≫ t = H₃ ∧
      K ◁ stdSimplex.δ 2 ≫ r = G₁ ∧ K ◁ stdSimplex.δ 0 ≫ r = G₂ ∧
      K ◁ stdSimplex.δ 1 ≫ r = K ◁ stdSimplex.δ 1 ≫ t := by
  have := (isCoCartesianFibration_powerProj K p hp).quasicategory_nDelta
  obtain ⟨u, u₀, u₁, hu⟩ := exists_vert (φ := vert H₁ a₁ b₁ ≫ vert H₂ a₂ b₂)
    ((isOver_vert H₁ a₁ b₁).comp (isOver_vert H₂ a₂ b₂) fun _ => rfl)
  obtain ⟨v, v₀, v₁, hv⟩ := exists_vert (φ := vert u u₀ u₁ ≫ vert H₃ a₃ b₃)
    ((isOver_vert u u₀ u₁).comp (isOver_vert H₃ a₃ b₃) fun _ => rfl)
  obtain ⟨s, s₂, s₀, s₁⟩ := isComposite_of_vert_comp hu.symm
  obtain ⟨t, t₂, t₀, t₁⟩ := isComposite_of_vert_comp hv.symm
  obtain ⟨r, r₂, r₀, r₁⟩ := isComposite_of_vert_comp
    (h.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hu.symm).trans hv.symm)))
  exact ⟨s, t, r, s₂, s₀, t₂.trans s₁.symm, t₀, r₂, r₀, r₁.trans t₁.symm⟩

section Generic

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {π : M ⟶ NDelta.{u} 1} {j : ℕ}
  (hp : IsDeltaMonoidal 1 p) (𝒮 : Setting p r π j)
  {T : (fibre p (pt 1) : SSet.{u}) ⊗ (fibre p (pt 1) : SSet.{u}) ⟶ (fibre p (pt 1) : SSet.{u})}
  {S : (fibre p (pt 1) : SSet.{u}) ⊗ (fibre π (pt j) : SSet.{u}) ⟶ (fibre π (pt j) : SSet.{u})}
  (C : TensorData (selfSetting hp).over T) (D : TensorData 𝒮.over S) {K : SSet.{u}}

/-- The associativity transformation of three universal variables. -/
theorem exists_associatorHomotopy :
    ∃ H : Homotopy ((α_ (fibre p (pt 1) : SSet.{u}) (fibre p (pt 1) : SSet.{u})
        (fibre π (pt j) : SSet.{u})).inv ≫ T ▷ (fibre π (pt j) : SSet.{u}) ≫ S)
        ((fibre p (pt 1) : SSet.{u}) ◁ S ≫ S),
      IsInvertibleTransformation H.h ∧ TensorData.IsAssociator hp 𝒮 C D (fst _ _)
        (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _) (vert H.h H.h₀ H.h₁) := by
  obtain ⟨H, h₀, h₁, h, h'⟩ := TensorData.exists_associator hp 𝒮 C D
    (fst (fibre p (pt 1) : SSet.{u}) ((fibre p (pt 1) : SSet.{u}) ⊗ (fibre π (pt j) : SSet.{u})))
    (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _)
  exact ⟨toHomotopy H h₀ h₁, h, h'⟩

/-- The associativity transformation. -/
noncomputable def associatorHomotopy :
    Homotopy ((α_ (fibre p (pt 1) : SSet.{u}) (fibre p (pt 1) : SSet.{u})
      (fibre π (pt j) : SSet.{u})).inv ≫ T ▷ (fibre π (pt j) : SSet.{u}) ≫ S)
      ((fibre p (pt 1) : SSet.{u}) ◁ S ≫ S) :=
  (exists_associatorHomotopy hp 𝒮 C D).choose

/-- The associativity transformation is invertible. -/
theorem associatorHomotopy_invertible :
    (associatorHomotopy hp 𝒮 C D).ComponentwiseInvertible :=
  have := 𝒮.isCoCartesianFibration.1
  have := quasicategory_fibre π (pt j)
  (componentwiseInvertible_iff _).2 (exists_associatorHomotopy hp 𝒮 C D).choose_spec.1

/-- The associativity transformation at a family of objects. -/
theorem isAssociator_associatorHomotopy (a b : K ⟶ (fibre p (pt 1) : SSet.{u}))
    (m : K ⟶ (fibre π (pt j) : SSet.{u})) :
    TensorData.IsAssociator hp 𝒮 C D a b m
      (vert (lift a (lift b m) ▷ Δ[1] ≫ (associatorHomotopy hp 𝒮 C D).h)
        (by rw [ι₀_comp_assoc, Homotopy.h₀]; rfl) (by rw [ι₁_comp_assoc, Homotopy.h₁]; rfl)) := by
  have h := TensorData.isAssociator_res hp 𝒮 C D (exists_associatorHomotopy hp 𝒮 C D).choose_spec.2
    (lift a (lift b m))
  exact (congrArg (TensorData.IsAssociator hp 𝒮 C D a b m) (res_vert (lift a (lift b m)) rfl rfl
    (associatorHomotopy hp 𝒮 C D).h (associatorHomotopy hp 𝒮 C D).h₀
      (associatorHomotopy hp 𝒮 C D).h₁)).mp h

variable {e : (fibre p (pt 1) : SSet.{u}) _⦋0⦌} (U : UnitData p e)

include hp in
/-- The unit transformation of a universal variable. -/
theorem exists_leftHomotopy :
    ∃ H : Homotopy (lift (SSet.const e) (𝟙 (fibre π (pt j) : SSet.{u})) ≫ S) (𝟙 _),
      IsInvertibleTransformation H.h ∧ U.IsLeftUnit 𝒮 D (𝟙 _) (vert H.h H.h₀ H.h₁) := by
  obtain ⟨H, h₀, h₁, h, h'⟩ := U.exists_leftUnit hp 𝒮 D (𝟙 _)
  exact ⟨toHomotopy H h₀ h₁, h, h'⟩

/-- The unit transformation of an action. -/
noncomputable def leftHomotopy :
    Homotopy (lift (SSet.const e) (𝟙 (fibre π (pt j) : SSet.{u})) ≫ S) (𝟙 _) :=
  (exists_leftHomotopy hp 𝒮 D U).choose

/-- The unit transformation is invertible. -/
theorem leftHomotopy_invertible : (leftHomotopy hp 𝒮 D U).ComponentwiseInvertible :=
  have := 𝒮.isCoCartesianFibration.1
  have := quasicategory_fibre π (pt j)
  (componentwiseInvertible_iff _).2 (exists_leftHomotopy hp 𝒮 D U).choose_spec.1

/-- The unit transformation at a family of objects. -/
theorem isLeftUnit_leftHomotopy (m : K ⟶ (fibre π (pt j) : SSet.{u})) :
    U.IsLeftUnit 𝒮 D m (vert (m ▷ Δ[1] ≫ (leftHomotopy hp 𝒮 D U).h)
      (by rw [ι₀_comp_assoc, Homotopy.h₀]; rfl) (by rw [ι₁_comp_assoc, Homotopy.h₁]; rfl)) := by
  have h := U.isLeftUnit_res hp 𝒮 D (exists_leftHomotopy hp 𝒮 D U).choose_spec.2 m
  exact (congrArg (U.IsLeftUnit 𝒮 D m) (res_vert m rfl rfl (leftHomotopy hp 𝒮 D U).h
    (leftHomotopy hp 𝒮 D U).h₀ (leftHomotopy hp 𝒮 D U).h₁)).mp h

/-- The right unit transformation of a universal variable. -/
theorem exists_rightHomotopy :
    ∃ H : Homotopy (lift (𝟙 (fibre p (pt 1) : SSet.{u})) (SSet.const e) ≫ T) (𝟙 _),
      IsInvertibleTransformation H.h ∧ U.IsRightUnit hp C (𝟙 _) (vert H.h H.h₀ H.h₁) := by
  obtain ⟨H, h₀, h₁, h, h'⟩ := U.exists_rightUnit hp C (𝟙 _)
  exact ⟨toHomotopy H h₀ h₁, h, h'⟩

/-- The right unit transformation of a tensor product. -/
noncomputable def rightHomotopy :
    Homotopy (lift (𝟙 (fibre p (pt 1) : SSet.{u})) (SSet.const e) ≫ T) (𝟙 _) :=
  (exists_rightHomotopy hp C U).choose

/-- The right unit transformation is invertible. -/
theorem rightHomotopy_invertible : (rightHomotopy hp C U).ComponentwiseInvertible :=
  have := hp.isCoCartesianFibration.1
  have := quasicategory_fibre p (pt 1)
  (componentwiseInvertible_iff _).2 (exists_rightHomotopy hp C U).choose_spec.1

/-- The right unit transformation at a family of objects. -/
theorem isRightUnit_rightHomotopy (a : K ⟶ (fibre p (pt 1) : SSet.{u})) :
    U.IsRightUnit hp C a (vert (a ▷ Δ[1] ≫ (rightHomotopy hp C U).h)
      (by rw [ι₀_comp_assoc, Homotopy.h₀]; rfl) (by rw [ι₁_comp_assoc, Homotopy.h₁]; rfl)) := by
  have h := U.isRightUnit_res hp C (exists_rightHomotopy hp C U).choose_spec.2 a
  exact (congrArg (U.IsRightUnit hp C a) (res_vert a rfl rfl (rightHomotopy hp C U).h
    (rightHomotopy hp C U).h₀ (rightHomotopy hp C U).h₁)).mp h

/-- **The laws of an action**: the pentagon and the triangle. -/
theorem actionLaws : ActionLaws (associatorHomotopy hp (selfSetting hp) C C) (rightHomotopy hp C U)
    (associatorHomotopy hp 𝒮 C D) (leftHomotopy hp 𝒮 D U) where
  pentagon a b c m := exists_prisms 𝒮.isCoCartesianFibration (TensorData.pentagon
    (isAssociator_associatorHomotopy hp (selfSetting hp) C C a b c)
    (isAssociator_associatorHomotopy hp 𝒮 C D (lift a b ≫ T) c m)
    (isAssociator_associatorHomotopy hp 𝒮 C D a b (lift c m ≫ S))
    (isAssociator_associatorHomotopy hp 𝒮 C D a (lift b c ≫ T) m)
    (isAssociator_associatorHomotopy hp 𝒮 C D b c m))
  triangle a m := by
    have := 𝒮.quasicategory
    exact isComposite_of_vert_comp (UnitData.triangle (isRightUnit_rightHomotopy hp C U a)
      (isLeftUnit_leftHomotopy hp 𝒮 D U m)
      (isAssociator_associatorHomotopy hp 𝒮 C D a (SSet.const e) m)).symm

end Generic

section Linear

variable {A M M' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : M' ⟶ A} {F : M ⟶ M'}
  (hF : IsLinearFunctor p r r' F) (h : IsLeftTensored p r) (h' : IsLeftTensored p r')
  {T : (fibre p (pt 1) : SSet.{u}) ⊗ (fibre p (pt 1) : SSet.{u}) ⟶ (fibre p (pt 1) : SSet.{u})}
  {S : (fibre p (pt 1) : SSet.{u}) ⊗ (fibre (r ≫ p) (pt 0) : SSet.{u}) ⟶
    (fibre (r ≫ p) (pt 0) : SSet.{u})}
  {S' : (fibre p (pt 1) : SSet.{u}) ⊗ (fibre (r' ≫ p) (pt 0) : SSet.{u}) ⟶
    (fibre (r' ≫ p) (pt 0) : SSet.{u})}
  (C : TensorData (selfSetting h.isDeltaMonoidal).over T) (D : TensorData (moduleSetting h).over S)
  (D' : TensorData (moduleSetting h').over S') {K : SSet.{u}}

/-- The comparison of a linear functor at universal variables. -/
theorem exists_linearHomotopy :
    ∃ H : Homotopy (S ≫ hF.underlying) ((fibre p (pt 1) : SSet.{u}) ◁ hF.underlying ≫ S'),
      IsInvertibleTransformation H.h ∧ IsLinear hF h h' D D' (fst _ _) (snd _ _)
        (vert H.h H.h₀ H.h₁) := by
  obtain ⟨H, h₀, h₁, k, k'⟩ := exists_linear hF h h' D D' (fst _ _) (snd _ _)
  exact ⟨toHomotopy H h₀ h₁, k, k'⟩

/-- The comparison of a linear functor. -/
noncomputable def linearHomotopy :
    Homotopy (S ≫ hF.underlying) ((fibre p (pt 1) : SSet.{u}) ◁ hF.underlying ≫ S') :=
  (exists_linearHomotopy hF h h' D D').choose

/-- The comparison of a linear functor is invertible. -/
theorem linearHomotopy_invertible : (linearHomotopy hF h h' D D').ComponentwiseInvertible :=
  have := h'.isCoCartesianFibration.1
  have := quasicategory_fibre (r' ≫ p) (pt 0)
  (componentwiseInvertible_iff _).2 (exists_linearHomotopy hF h h' D D').choose_spec.1

/-- The comparison of a linear functor at a family of objects. -/
theorem isLinear_linearHomotopy (a : K ⟶ (fibre p (pt 1) : SSet.{u}))
    (m : K ⟶ (fibre (r ≫ p) (pt 0) : SSet.{u})) :
    IsLinear hF h h' D D' a m (vert (lift a m ▷ Δ[1] ≫ (linearHomotopy hF h h' D D').h)
      (by rw [ι₀_comp_assoc, Homotopy.h₀]; rfl) (by rw [ι₁_comp_assoc, Homotopy.h₁]; rfl)) := by
  have k := isLinear_res hF h h' D D' (exists_linearHomotopy hF h h' D D').choose_spec.2 (lift a m)
  exact (congrArg (IsLinear hF h h' D D' a m) (res_vert (lift a m) rfl rfl
    (linearHomotopy hF h h' D D').h (linearHomotopy hF h h' D D').h₀
      (linearHomotopy hF h h' D D').h₁)).mp k

/-- **The comparison of a linear functor respects the associativity.** -/
theorem linearHomotopy_associativity (a b : K ⟶ (fibre p (pt 1) : SSet.{u}))
    (m : K ⟶ (fibre (r ≫ p) (pt 0) : SSet.{u})) :
    ∃ s t r : K ⊗ Δ[2] ⟶ (fibre (r' ≫ p) (pt 0) : SSet.{u}),
      K ◁ stdSimplex.δ 2 ≫ s = (lift a (lift b m) ▷ Δ[1] ≫
        (associatorHomotopy h.isDeltaMonoidal (moduleSetting h) C D).h) ≫ hF.underlying ∧
      K ◁ stdSimplex.δ 0 ≫ s = lift a (lift b m ≫ S) ▷ Δ[1] ≫ (linearHomotopy hF h h' D D').h ∧
      K ◁ stdSimplex.δ 2 ≫ t = K ◁ stdSimplex.δ 1 ≫ s ∧
      K ◁ stdSimplex.δ 0 ≫ t =
        lift (fst K Δ[1] ≫ a) (lift b m ▷ Δ[1] ≫ (linearHomotopy hF h h' D D').h) ≫ S' ∧
      K ◁ stdSimplex.δ 2 ≫ r = lift (lift a b ≫ T) m ▷ Δ[1] ≫ (linearHomotopy hF h h' D D').h ∧
      K ◁ stdSimplex.δ 0 ≫ r = lift a (lift b (m ≫ hF.underlying)) ▷ Δ[1] ≫
        (associatorHomotopy h.isDeltaMonoidal (moduleSetting h') C D').h ∧
      K ◁ stdSimplex.δ 1 ≫ r = K ◁ stdSimplex.δ 1 ≫ t :=
  exists_prisms h'.isCoCartesianFibration (linear_associator
    (isAssociator_associatorHomotopy h.isDeltaMonoidal (moduleSetting h) C D a b m)
    (isAssociator_associatorHomotopy h.isDeltaMonoidal (moduleSetting h') C D' a b
      (m ≫ hF.underlying))
    (isLinear_linearHomotopy hF h h' D D' (lift a b ≫ T) m)
    (isLinear_linearHomotopy hF h h' D D' b m)
    (isLinear_linearHomotopy hF h h' D D' a (lift b m ≫ S))).symm

/-- **The comparison of a linear functor respects the unit.** -/
theorem linearHomotopy_unitality {e : (fibre p (pt 1) : SSet.{u}) _⦋0⦌} (U : UnitData p e)
    (m : K ⟶ (fibre (r ≫ p) (pt 0) : SSet.{u})) :
    IsCompositeTransformation
      (lift (SSet.const e) m ▷ Δ[1] ≫ (linearHomotopy hF h h' D D').h)
      ((m ≫ hF.underlying) ▷ Δ[1] ≫ (leftHomotopy h.isDeltaMonoidal (moduleSetting h') D' U).h)
      ((m ▷ Δ[1] ≫ (leftHomotopy h.isDeltaMonoidal (moduleSetting h) D U).h) ≫ hF.underlying) := by
  have := (moduleSetting h').quasicategory
  exact isComposite_of_vert_comp (linear_unit
    (isLeftUnit_leftHomotopy h.isDeltaMonoidal (moduleSetting h) D U m)
    (isLeftUnit_leftHomotopy h.isDeltaMonoidal (moduleSetting h') D' U (m ≫ hF.underlying))
    (isLinear_linearHomotopy hF h h' D D' (SSet.const e) m)).symm

end Linear

end CoherentModules

end ComplementaryLemmas
