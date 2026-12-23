import Canon.AlgebraicTopology.Chromatic.KnLocal
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Even cyclic homotopy groups and cofibers

The condition that the homotopy groups vanish in odd degrees, and those in even degrees are
generated over `π₀E` by one element.
-/

universe u

open CategoryTheory Limits MonoidalCategory Pretriangulated IsLocalRing

namespace ComplementaryLemmas.MoravaCoefficients

section Action

variable {D : Type*} [Category* D] [MonoidalCategory D]

/-- The action of an endomorphism `r` of the unit on an object. -/
def act (r : End (𝟙_ D)) (X : D) : X ⟶ X :=
  (λ_ X).inv ≫ r ▷ X ≫ (λ_ X).hom

/-- The action of an endomorphism of the unit is natural. -/
theorem act_naturality (r : End (𝟙_ D)) {X Y : D} (f : X ⟶ Y) : f ≫ act r Y = act r X ≫ f := by
  simp only [act, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality,
    Category.assoc]

/-- On the unit, an endomorphism acts as itself. -/
theorem act_unit (r : End (𝟙_ D)) : act r (𝟙_ D) = r := by
  rw [act, unitors_equal, rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]

/-- The action of a product is the composite of the actions. -/
theorem act_mul (r s : End (𝟙_ D)) (X : D) : act (r * s) X = act s X ≫ act r X := by
  simp [act, End.mul_def]

/-- The action of the unit is the identity. -/
theorem act_one (X : D) : act (1 : End (𝟙_ D)) X = 𝟙 X := by
  simp [act, End.one_def]

/-- The action of an endomorphism `r` of the unit on an object, from the right. -/
def actRight (r : End (𝟙_ D)) (X : D) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ r ≫ (ρ_ X).hom

/-- The action from the right is natural. -/
theorem actRight_naturality (r : End (𝟙_ D)) {X Y : D} (f : X ⟶ Y) :
    f ≫ actRight r Y = actRight r X ≫ f := by
  simp only [actRight, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality, Category.assoc]

/-- On the unit, an endomorphism acts as itself from the right. -/
theorem actRight_unit (r : End (𝟙_ D)) : actRight r (𝟙_ D) = r := by
  rw [actRight, ← unitors_equal, leftUnitor_naturality, unitors_equal, Iso.inv_hom_id_assoc]

/-- An endomorphism of the unit acts on a product through the first factor. -/
theorem act_tensor (r : End (𝟙_ D)) (X Y : D) : act r (X ⊗ Y) = act r X ▷ Y := by
  simp [act]

/-- The action from the right on the first factor is the action on the second one. -/
theorem actRight_whiskerRight (r : End (𝟙_ D)) (X Y : D) : actRight r X ▷ Y = X ◁ act r Y := by
  simp [act, actRight]

variable [Preadditive D] [MonoidalPreadditive D]

/-- The action is additive. -/
theorem act_add (r s : End (𝟙_ D)) (X : D) : act (r + s) X = act r X + act s X :=
  (congrArg (fun f => (λ_ X).inv ≫ f ≫ (λ_ X).hom)
    (MonoidalPreadditive.add_whiskerRight (X := X) (f := r) (g := s))).trans (by simp [act])

/-- The action of a difference is the difference of the actions. -/
theorem act_sub (r s : End (𝟙_ D)) (X : D) : act (r - s) X = act r X - act s X :=
  eq_sub_of_add_eq (by rw [← act_add, sub_add_cancel])

end Action

section Coefficients

variable (T : MultiplicativeCohomologyTheory.{u})

/-- The product of two elements with a right inverse has a right inverse. -/
theorem mul_mul_eq_one {S : TopCat.{u}} {i i' j j' k k' : ℤ} (hi : i + i' = 0) (hj : j + j' = 0)
    (hk : i + j = k) (hk' : j' + i' = k') (h : k + k' = 0) {b c b' c'}
    (hb : T.mul S hi b c = T.one S) (hb' : T.mul S hj b' c' = T.one S) :
    T.mul S h (T.mul S hk b b') (T.mul S hk' c' c) = T.one S := by
  rw [T.mul_assoc S hk h (show j + k' = i' by omega) hi,
    ← T.mul_assoc S hj (zero_add i') hk' (show j + k' = i' by omega), hb', T.one_mul, hb]

/-- The coefficients of a periodic theory have a unit in every even degree. -/
theorem exists_unit (hT : T.IsPeriodic) {k : ℤ} (hk : Even k) :
    ∃ (b : T.coeff k) (c : T.coeff (-k)), T.mul _ (add_neg_cancel k) b c = T.one _ ∧
      T.mul _ (neg_add_cancel k) c b = T.one _ := by
  obtain ⟨x, y, hxy, hyx⟩ := hT
  obtain ⟨m, hm⟩ := hk
  obtain rfl : k = 2 * m := hm.trans (two_mul m).symm
  clear hm
  induction m using Int.induction_on with
  | zero => exact ⟨T.one _, T.one _, T.one_mul _ _ _, T.one_mul _ _ _⟩
  | succ m ih =>
    obtain ⟨b, c, h₁, h₂⟩ := ih
    exact ⟨T.mul _ (show 2 * (m : ℤ) + 2 = 2 * (m + 1) by ring) b y,
      T.mul _ (show -2 + -(2 * (m : ℤ)) = -(2 * (m + 1)) by ring) x c,
      mul_mul_eq_one T _ _ _ _ _ h₁ hyx, mul_mul_eq_one T _ _ _ _ _ hxy h₂⟩
  | pred m ih =>
    obtain ⟨b, c, h₁, h₂⟩ := ih
    exact ⟨T.mul _ (show 2 * (-(m : ℤ)) + -2 = 2 * (-m - 1) by ring) b x,
      T.mul _ (show 2 + -(2 * (-(m : ℤ))) = -(2 * (-m - 1)) by ring) y c,
      mul_mul_eq_one T _ _ _ _ _ h₁ hxy, mul_mul_eq_one T _ _ _ _ _ hyx h₂⟩

end Coefficients

/-- A map from `Σᵏ⁺¹` of an object to `ΣX` is the suspension of one from `Σᵏ` of it to `X`. -/
theorem exists_suspension {D : Type*} [Category* D] [HasShift D ℤ] {k l : ℤ} (h : l + 1 = k)
    {A X : D} (x : A⟦k⟧ ⟶ X⟦(1 : ℤ)⟧) :
    ∃ z : A⟦l⟧ ⟶ X, x = (shiftFunctorAdd' D l 1 k h).hom.app A ≫ z⟦(1 : ℤ)⟧' := by
  obtain ⟨z, hz⟩ := (shiftFunctor D (1 : ℤ)).map_surjective
    ((shiftFunctorAdd' D l 1 k h).inv.app A ≫ x)
  exact ⟨z, by rw [hz, Iso.hom_inv_id_app_assoc]⟩

section Cofiber

variable {D : Type*} [Category* D] [MonoidalCategory D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {R : Type*} [CommRing R] (π : End (𝟙_ D) ≃+* R)

/-- The homotopy groups of `X` vanish in odd degrees, and those in even degrees are generated over
`R` by one element with the annihilator `I`. -/
def IsEvenCyclic (I : Ideal R) (X : D) : Prop :=
  (∀ k : ℤ, Odd k → ∀ x : (𝟙_ D)⟦k⟧ ⟶ X, x = 0) ∧
    ∀ k : ℤ, Even k → ∃ y : (𝟙_ D)⟦k⟧ ⟶ X, (∀ x, ∃ r, x = y ≫ act r X) ∧
      ∀ r, y ≫ act r X = 0 ↔ π r ∈ I

variable {π}

/-- Let `Y` have homotopy groups `R ⧸ I` in even degrees, and let `u` be regular modulo `I`. Then
the cofiber of `u` on `Y` has the homotopy groups `R ⧸ (I, u)` in even degrees. -/
theorem IsEvenCyclic.cofiber [MonoidalPreadditive D] {I : Ideal R} {Y M : D}
    (hY : IsEvenCyclic π I Y) {u : End (𝟙_ D)}
    (hu : ∀ a, π u * a ∈ I → a ∈ I) {g : 𝟙_ D ⟶ M} {h' : M ⊗ Y ⟶ (𝟙_ D ⊗ Y)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((u : 𝟙_ D ⟶ 𝟙_ D) ▷ Y) (g ▷ Y) h' ∈ distTriang D) :
    IsEvenCyclic π (I ⊔ Ideal.span {π u}) (M ⊗ Y) := by
  have ex₂ {k : ℤ} (x : (𝟙_ D)⟦k⟧ ⟶ 𝟙_ D ⊗ Y) (hx : x ≫ g ▷ Y = 0) :
      ∃ w : (𝟙_ D)⟦k⟧ ⟶ 𝟙_ D ⊗ Y, x = w ≫ (u : 𝟙_ D ⟶ 𝟙_ D) ▷ Y :=
    Triangle.coyoneda_exact₂ _ hT x hx
  have ex₃ {k : ℤ} (x : (𝟙_ D)⟦k⟧ ⟶ M ⊗ Y) (hx : x ≫ h' = 0) :
      ∃ w : (𝟙_ D)⟦k⟧ ⟶ 𝟙_ D ⊗ Y, x = w ≫ g ▷ Y :=
    Triangle.coyoneda_exact₃ _ hT x hx
  have hug : (u : 𝟙_ D ⟶ 𝟙_ D) ▷ Y ≫ g ▷ Y = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hzero {k : ℤ} (hk : Odd k) (z : (𝟙_ D)⟦k⟧ ⟶ 𝟙_ D ⊗ Y) : z = 0 := by
    rw [← cancel_mono (λ_ Y).hom, zero_comp]
    exact hY.1 _ hk _
  have hact {k : ℤ} (z : (𝟙_ D)⟦k⟧ ⟶ 𝟙_ D ⊗ Y) :
      (z ≫ (λ_ Y).hom) ≫ act u Y = (z ≫ (u : 𝟙_ D ⟶ 𝟙_ D) ▷ Y) ≫ (λ_ Y).hom := by
    simp [act]
  refine ⟨fun k hk x => ?_, fun k hk => ?_⟩
  · have hx : x ≫ h' = 0 := by
      obtain ⟨z, hz⟩ := exists_suspension (sub_add_cancel k 1) (x ≫ h')
      obtain ⟨y, hy, hy'⟩ := hY.2 (k - 1) (hk.sub_odd odd_one)
      have h₁ : z ≫ (u : 𝟙_ D ⟶ 𝟙_ D) ▷ Y = 0 := by
        refine (shiftFunctor D (1 : ℤ)).map_injective ?_
        have h₂ := comp_distTriang_mor_zero₃₁ _ hT
        have h₃ : (x ≫ h') ≫ ((u : 𝟙_ D ⟶ 𝟙_ D) ▷ Y)⟦(1 : ℤ)⟧' = 0 := by
          rw [Category.assoc]
          exact (congrArg (x ≫ ·) h₂).trans comp_zero
        rw [hz, Category.assoc, ← Functor.map_comp] at h₃
        rw [Functor.map_zero]
        exact (Preadditive.IsIso.comp_left_eq_zero _ _).1 h₃
      obtain ⟨a, ha⟩ := hy (z ≫ (λ_ Y).hom)
      have h₄ : y ≫ act (u * a) Y = 0 := by
        rw [act_mul, ← Category.assoc, ← ha, hact, h₁, zero_comp]
      have h₅ : z ≫ (λ_ Y).hom = 0 := by
        rw [ha, hy']
        exact hu _ (by rw [← map_mul]; exact (hy' _).1 h₄)
      rw [hz, (cancel_mono (λ_ Y).hom).1 (h₅.trans zero_comp.symm), Functor.map_zero, comp_zero]
    obtain ⟨w, hw⟩ := ex₃ x hx
    rw [hw, hzero hk w, zero_comp]
  · obtain ⟨y, hy, hy'⟩ := hY.2 k hk
    have key (r) : (y ≫ (λ_ Y).inv ≫ g ▷ Y) ≫ act r (M ⊗ Y) =
        (y ≫ act r Y) ≫ (λ_ Y).inv ≫ g ▷ Y := by
      simp only [Category.assoc, act_naturality]
    refine ⟨y ≫ (λ_ Y).inv ≫ g ▷ Y, fun x => ?_, fun r => ?_⟩
    · have hx : x ≫ h' = 0 := by
        obtain ⟨z, hz⟩ := exists_suspension (sub_add_cancel k 1) (x ≫ h')
        rw [hz, hzero (hk.sub_odd odd_one) z, Functor.map_zero, comp_zero]
      obtain ⟨w, hw⟩ := ex₃ x hx
      obtain ⟨a, ha⟩ := hy (w ≫ (λ_ Y).hom)
      refine ⟨a, ?_⟩
      rw [key, ← ha, hw, Category.assoc, Iso.hom_inv_id_assoc]
    · rw [key]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨w, hw⟩ := ex₂ ((y ≫ act r Y) ≫ (λ_ Y).inv) ((Category.assoc _ _ _).trans h)
        obtain ⟨b, hb⟩ := hy (w ≫ (λ_ Y).hom)
        have h₁ : y ≫ act (r - u * b) Y = 0 := by
          rw [act_sub, Preadditive.comp_sub, act_mul, ← Category.assoc y (act b Y), ← hb, hact,
            sub_eq_zero, ← cancel_mono (λ_ Y).inv, hw, Category.assoc, Iso.hom_inv_id,
            Category.comp_id]
        have h₂ := (hy' _).1 h₁
        rw [map_sub, map_mul] at h₂
        rw [← sub_add_cancel (π r) (π u * π b)]
        exact add_mem (Ideal.mem_sup_left h₂) (Ideal.mem_sup_right
          (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
      · obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1 h
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 hc
        have h₁ : r = π.symm a + u * π.symm b := π.injective (by
          rw [map_add, map_mul, π.apply_symm_apply, π.apply_symm_apply, hac])
        have h₂ : y ≫ act (π.symm a) Y = 0 := (hy' _).2 (by rwa [π.apply_symm_apply])
        have h₃ : act u Y ≫ (λ_ Y).inv ≫ g ▷ Y = 0 := by simp [act, hug]
        rw [h₁, act_add, Preadditive.comp_add, h₂, zero_add, act_mul, Category.assoc,
          Category.assoc, h₃, comp_zero, comp_zero]

end Cofiber

end ComplementaryLemmas.MoravaCoefficients
