import Canon.Lemmas.ComplementaryLemmas.DualHopf.HopfMonoid

/-!
# The transform of a bimultiplicative kernel

For Hopf monoids `A` and `B` in a symmetric monoidal category and a dual `A'` of `A`, the maps
`F : A' ⟶ B` are the same as the kernels `κ : 𝟙 ⟶ A ⊗ B`. If `κ` is multiplicative in both
variables, then `F` is a map of bimonoids. This is tested in commutative monoids `M`: for
`f : A ⟶ M` and `g : B ⟶ M` the kernel has the value `κ ≫ (f ⊗ g) ≫ μ : 𝟙 ⟶ M`.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj ExactPairing

noncomputable section

namespace ComplementaryLemmas.DualHopf

section Monoidal

variable {C : Type*} [Category* C] [MonoidalCategory C] {A A' B B' M : C} [ExactPairing A A']
  [ExactPairing B B']

omit [ExactPairing B B'] in
/-- The transform `A' ⟶ B` with kernel `κ : 𝟙 ⟶ A ⊗ B` gives `κ` back. -/
theorem coevaluation_transform (κ : 𝟙_ C ⟶ A ⊗ B) :
    η_ A A' ≫ A ◁ ((ρ_ A').inv ≫ A' ◁ κ ≫ (α_ _ _ _).inv ≫ ε_ A A' ▷ B ≫ (λ_ B).hom) = κ := by
  refine Eq.trans ?_ ((tensorLeftHomEquiv (𝟙_ C) A A' B).right_inv κ)
  change _ = (λ_ _).inv ≫ η_ _ _ ▷ _ ≫ (α_ _ _ _).hom ≫
    A ◁ (A' ◁ κ ≫ (α_ _ _ _).inv ≫ ε_ A A' ▷ B ≫ (λ_ B).hom)
  monoidal

omit [ExactPairing B B'] in
/-- Maps from the dual `A'` are determined by their kernels. -/
theorem hom_ext_coevaluation {f g : A' ⟶ B} (h : η_ A A' ≫ A ◁ f = η_ A A' ≫ A ◁ g) : f = g := by
  have key (f : A' ⟶ B) :
      tensorLeftHomEquiv (𝟙_ C) A A' B ((ρ_ A').hom ≫ f) = η_ A A' ≫ A ◁ f := by
    change (λ_ _).inv ≫ η_ _ _ ▷ _ ≫ (α_ _ _ _).hom ≫ A ◁ _ = _
    monoidal
  rw [← key, ← key, EmbeddingLike.apply_eq_iff_eq, cancel_epi] at h
  exact h

/-- The transpose `g : B' ⟶ A'` of `f : A ⟶ B`, by the coevaluations: `eᵢ ⊗ g eⁱ = f eᵢ ⊗ eⁱ`. -/
theorem IsTranspose.coevaluation {f : A ⟶ B} {g : B' ⟶ A'} (h : IsTranspose f g) :
    η_ B B' ≫ B ◁ g = η_ A A' ≫ f ▷ A' := by
  rw [h.eq (@rightAdjointMate_comp_evaluation C _ _ A B ⟨A'⟩ ⟨B'⟩ f)]
  exact @coevaluation_comp_rightAdjointMate C _ _ A B ⟨A'⟩ ⟨B'⟩ f

variable [MonObj M]

omit [ExactPairing A A'] [ExactPairing B B'] in
/-- `(ab)(cd) = a((bc)d)` in a monoid. -/
theorem mul_mul_eq : (μ ⊗ₘ μ) ≫ μ[M] =
    (α_ M M (M ⊗ M)).hom ≫ M ◁ (α_ M M M).inv ≫ M ◁ (μ ▷ M) ≫ M ◁ μ ≫ μ := by
  simp only [mon_tauto]

/-- `∑ f₁(eᵢ) f₂(dⱼ) g₂(dʲ) g₁(eⁱ) = ∑ f₁(eᵢ) c g₁(eⁱ)` for `c = ∑ f₂(dⱼ) g₂(dʲ)`, in a monoid. -/
theorem coevaluation_tensor_mul (f₁ : A ⟶ M) (f₂ : B ⟶ M) (g₁ : A' ⟶ M) (g₂ : B' ⟶ M) :
    η_ (A ⊗ B) (B' ⊗ A') ≫ ((f₁ ⊗ₘ f₂) ≫ μ ⊗ₘ (g₂ ⊗ₘ g₁) ≫ μ) ≫ μ =
      η_ A A' ≫ (f₁ ⊗ₘ g₁) ≫ M ◁ ((λ_ M).inv ≫ (η_ B B' ≫ (f₂ ⊗ₘ g₂) ≫ μ) ▷ M ≫ μ) ≫ μ := by
  rw [← tensorHom_comp_tensorHom, Category.assoc, mul_mul_eq, tensor_coevaluation]
  calc
    _ = η_ A A' ≫ (𝟙 A ⊗ₘ (λ_ A').inv) ≫ (𝟙 A ⊗ₘ (η_ B B' ⊗ₘ 𝟙 A')) ≫
          (f₁ ⊗ₘ ((f₂ ⊗ₘ g₂) ⊗ₘ g₁)) ≫ (𝟙 M ⊗ₘ (μ ⊗ₘ 𝟙 M)) ≫ M ◁ μ ≫ μ := by
      monoidal
    _ = η_ A A' ≫ (𝟙 A ⊗ₘ (λ_ A').inv) ≫ (f₁ ⊗ₘ ((η_ B B' ≫ (f₂ ⊗ₘ g₂) ≫ μ) ⊗ₘ g₁)) ≫
          M ◁ μ ≫ μ := by
      simp only [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Category.id_comp,
        Category.comp_id]
    _ = _ := by
      rw [tensorHom_comp_tensorHom_assoc, leftUnitor_inv_comp_tensorHom]
      simp only [Category.id_comp, ← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc,
        Category.comp_id]

end Monoidal

section Symmetric

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C] {A A' B M : C}
  [ExactPairing A A'] [MonObj M]

omit [ExactPairing A A'] in
/-- A point of a commutative monoid multiplies from the left as from the right. -/
theorem point_mul [IsCommMonObj M] (c : 𝟙_ C ⟶ M) :
    (λ_ M).inv ≫ c ▷ M ≫ μ = (ρ_ M).inv ≫ M ◁ c ≫ μ := by
  have h := BraidedCategory.braiding_naturality_left c M
  calc
    _ = (λ_ M).inv ≫ (c ▷ M ≫ (β_ M M).hom) ≫ μ := by rw [Category.assoc, IsCommMonObj.mul_comm]
    _ = _ := by
      rw [h, braiding_tensorUnit_left]
      simp

omit [ExactPairing A A'] in
/-- Points of a commutative monoid commute. -/
theorem point_mul_comm [IsCommMonObj M] (x y : 𝟙_ C ⟶ M) :
    (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y) ≫ μ = (λ_ (𝟙_ C)).inv ≫ (y ⊗ₘ x) ≫ μ := by
  conv_lhs => rw [← IsCommMonObj.mul_comm M, BraidedCategory.braiding_naturality_assoc]
  rw [braiding_tensorUnit_left]
  simp [unitors_equal]

/-- `∑ f₁(eᵢ) f₂(dⱼ) g₂(dʲ) g₁(eⁱ) = ∑ f₁(eᵢ) g₁(eⁱ) · ∑ f₂(dⱼ) g₂(dʲ)` in a commutative monoid. -/
theorem coevaluation_tensor [IsCommMonObj M] {B' : C} [ExactPairing B B'] (f₁ : A ⟶ M) (f₂ : B ⟶ M)
    (g₁ : A' ⟶ M) (g₂ : B' ⟶ M) :
    η_ (A ⊗ B) (B' ⊗ A') ≫ ((f₁ ⊗ₘ f₂) ≫ μ ⊗ₘ (g₂ ⊗ₘ g₁) ≫ μ) ≫ μ =
      (λ_ (𝟙_ C)).inv ≫ (η_ A A' ≫ (f₁ ⊗ₘ g₁) ≫ μ ⊗ₘ η_ B B' ≫ (f₂ ⊗ₘ g₂) ≫ μ) ≫ μ := by
  rw [coevaluation_tensor_mul, point_mul, ← Category.assoc (η_ A A'),
    ← Category.assoc (η_ A A') _ μ]
  generalize η_ B B' ≫ (f₂ ⊗ₘ g₂) ≫ μ = c, η_ A A' ≫ (f₁ ⊗ₘ g₁) = d
  calc
    _ = d ≫ (ρ_ (M ⊗ M)).inv ≫ (M ⊗ M) ◁ c ≫ μ ▷ M ≫ μ := by
      rw [MonObj.mul_assoc]; monoidal
    _ = (ρ_ (𝟙_ C)).inv ≫ (d ≫ μ) ▷ (𝟙_ C) ≫ M ◁ c ≫ μ := by
      rw [whisker_exchange_assoc]; monoidal
    _ = _ := by rw [← unitors_inv_equal, tensorHom_def, Category.assoc]

omit [MonObj M] in
/-- The maps from a dual Hopf monoid, in terms of the transposes of its structure maps. -/
theorem isBimonHom_of_eq {H : HopfObj A} {K : HopfObj B} {F : A' ⟶ B} {mA : MonObj A}
    {mB : MonObj B} (hA : H.toMonObj = mA) (hB : K.toMonObj = mB)
    (one : transpose (Y' := 𝟙_ C) H.counit ≫ F = mB.one)
    (mul : transpose (Y' := A' ⊗ A') H.comul ≫ F = (F ⊗ₘ F) ≫ mB.mul)
    (counit : F ≫ K.counit = transpose (X' := 𝟙_ C) mA.one)
    (comul : F ≫ K.comul = transpose (X' := A' ⊗ A') mA.mul ≫ (F ⊗ₘ F)) :
    letI := dualHopfObj A A'
    IsBimonHom F := by
  subst hA hB
  let := dualHopfObj A A'
  exact { one_hom := one, mul_hom := mul, hom_counit := counit, hom_comul := comul }

variable {κ : 𝟙_ C ⟶ A ⊗ B} {F : A' ⟶ B} (hF : η_ A A' ≫ A ◁ F = κ)

include hF

omit [SymmetricCategory C] in
/-- The value of the kernel of `F` in a monoid. -/
theorem kernel_comp (f : A ⟶ M) (g : B ⟶ M) :
    κ ≫ (f ⊗ₘ g) ≫ μ = η_ A A' ≫ (f ⊗ₘ F ≫ g) ≫ μ := by
  rw [← hF, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- A transform is multiplicative if its kernel is multiplicative in the first variable:
`κ(a₁ + a₂, b) = κ(a₁, b) κ(a₂, b)`. -/
theorem transform_mul [ComonObj A] [MonObj B] [IsCommMonObj M] {f₁ f₂ : A ⟶ M} {g : B ⟶ M}
    [IsMonHom g] [Mono (((f₁ ⊗ₘ f₂) ≫ μ ⊗ₘ g) ≫ μ)]
    (h : κ ≫ (Δ[A] ≫ (f₁ ⊗ₘ f₂) ≫ μ ⊗ₘ g) ≫ μ =
      (λ_ (𝟙_ C)).inv ≫ (κ ≫ (f₁ ⊗ₘ g) ≫ μ ⊗ₘ κ ≫ (f₂ ⊗ₘ g) ≫ μ) ≫ μ) :
    transpose (Y' := A' ⊗ A') Δ[A] ≫ F = (F ⊗ₘ F) ≫ μ := by
  refine hom_ext_coevaluation (A := A ⊗ A) ?_
  rw [← cancel_mono (((f₁ ⊗ₘ f₂) ≫ μ ⊗ₘ g) ≫ μ)]
  calc
    _ = (η_ (A ⊗ A) (A' ⊗ A') ≫ (A ⊗ A) ◁ transpose Δ[A]) ≫ ((f₁ ⊗ₘ f₂) ≫ μ ⊗ₘ F ≫ g) ≫ μ := by
      simp only [← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = η_ A A' ≫ (Δ[A] ≫ (f₁ ⊗ₘ f₂) ≫ μ ⊗ₘ F ≫ g) ≫ μ := by
      rw [(isTranspose_transpose Δ[A]).coevaluation]
      simp only [← tensorHom_id, Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = η_ (A ⊗ A) (A' ⊗ A') ≫ ((f₁ ⊗ₘ f₂) ≫ μ ⊗ₘ (F ≫ g ⊗ₘ F ≫ g) ≫ μ) ≫ μ := by
      rw [coevaluation_tensor, ← kernel_comp hF, ← kernel_comp hF, ← kernel_comp hF, h]
    _ = _ := by
      simp only [← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
        IsMonHom.mul_hom]

/-- A transform is comultiplicative if its kernel is multiplicative in the second variable:
`κ(a, b₁ + b₂) = κ(a, b₁) κ(a, b₂)`. -/
theorem transform_comul [MonObj A] [ComonObj B] [IsCommMonObj M] {f : A ⟶ M} {g₁ g₂ : B ⟶ M}
    [IsMonHom f] [Mono ((f ⊗ₘ (g₁ ⊗ₘ g₂) ≫ μ) ≫ μ)]
    (h : κ ≫ (f ⊗ₘ Δ[B] ≫ (g₁ ⊗ₘ g₂) ≫ μ) ≫ μ =
      (λ_ (𝟙_ C)).inv ≫ (κ ≫ (f ⊗ₘ g₁) ≫ μ ⊗ₘ κ ≫ (f ⊗ₘ g₂) ≫ μ) ≫ μ) :
    F ≫ Δ[B] = transpose (X' := A' ⊗ A') μ[A] ≫ (F ⊗ₘ F) := by
  refine hom_ext_coevaluation (A := A) ?_
  rw [← cancel_mono ((f ⊗ₘ (g₁ ⊗ₘ g₂) ≫ μ) ≫ μ)]
  calc
    _ = η_ A A' ≫ (f ⊗ₘ F ≫ Δ[B] ≫ (g₁ ⊗ₘ g₂) ≫ μ) ≫ μ := by
      simp only [← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = η_ (A ⊗ A) (A' ⊗ A') ≫ ((f ⊗ₘ f) ≫ μ ⊗ₘ (F ≫ g₁ ⊗ₘ F ≫ g₂) ≫ μ) ≫ μ := by
      rw [coevaluation_tensor, ← kernel_comp hF, ← kernel_comp hF, ← kernel_comp hF, h,
        point_mul_comm]
    _ = (η_ (A ⊗ A) (A' ⊗ A') ≫ μ[A] ▷ (A' ⊗ A')) ≫ (f ⊗ₘ (F ≫ g₁ ⊗ₘ F ≫ g₂) ≫ μ) ≫ μ := by
      simp only [← tensorHom_id, Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
        IsMonHom.mul_hom]
    _ = _ := by
      rw [← (isTranspose_transpose (Y' := A') μ[A]).coevaluation]
      simp only [← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp]

omit [SymmetricCategory C] in
/-- A transform keeps the unit if its kernel is trivial at zero in the first variable. -/
theorem transform_one [ComonObj A] [MonObj B] (h : κ ≫ ε[A] ▷ B ≫ (λ_ B).hom = η) :
    transpose (Y' := 𝟙_ C) ε[A] ≫ F = η := by
  have hε := (isTranspose_transpose (X' := A') (Y' := 𝟙_ C) ε[A]).coevaluation
  rw [← h, ← hF, Category.assoc, whisker_exchange_assoc, ← reassoc_of% hε,
    show η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv from rfl]
  monoidal

omit [SymmetricCategory C] in
/-- A transform keeps the counit if its kernel is trivial at zero in the second variable. -/
theorem transform_counit [MonObj A] [ComonObj B] (h : κ ≫ A ◁ ε[B] ≫ (ρ_ A).hom = η) :
    F ≫ ε[B] = transpose (X' := 𝟙_ C) η[A] := by
  refine hom_ext_coevaluation (A := A) ?_
  rw [(isTranspose_transpose (X' := 𝟙_ C) (Y' := A') η[A]).coevaluation, ← h,
    MonoidalCategory.whiskerLeft_comp, reassoc_of% hF,
    show η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv from rfl]
  monoidal

/-- The transform of a bimultiplicative kernel is a map of Hopf monoids. -/
theorem isBimonHom_transform [HopfObj A] [HopfObj B] [IsCommMonObj M] {N : C} [MonObj N]
    [IsCommMonObj N] {f₁ f₂ : A ⟶ M} {g : B ⟶ M} [IsMonHom g] [Mono (((f₁ ⊗ₘ f₂) ≫ μ ⊗ₘ g) ≫ μ)]
    {f : A ⟶ N} {g₁ g₂ : B ⟶ N} [IsMonHom f] [Mono ((f ⊗ₘ (g₁ ⊗ₘ g₂) ≫ μ) ≫ μ)]
    (mul₁ : κ ≫ (Δ[A] ≫ (f₁ ⊗ₘ f₂) ≫ μ ⊗ₘ g) ≫ μ =
      (λ_ (𝟙_ C)).inv ≫ (κ ≫ (f₁ ⊗ₘ g) ≫ μ ⊗ₘ κ ≫ (f₂ ⊗ₘ g) ≫ μ) ≫ μ)
    (one₁ : κ ≫ ε[A] ▷ B ≫ (λ_ B).hom = η)
    (mul₂ : κ ≫ (f ⊗ₘ Δ[B] ≫ (g₁ ⊗ₘ g₂) ≫ μ) ≫ μ =
      (λ_ (𝟙_ C)).inv ≫ (κ ≫ (f ⊗ₘ g₁) ≫ μ ⊗ₘ κ ≫ (f ⊗ₘ g₂) ≫ μ) ≫ μ)
    (one₂ : κ ≫ A ◁ ε[B] ≫ (ρ_ A).hom = η) :
    letI := dualHopfObj A A'
    IsBimonHom F :=
  isBimonHom_of_eq rfl rfl (transform_one hF one₁) (transform_mul hF mul₁)
    (transform_counit hF one₂) (transform_comul hF mul₂)

end Symmetric

end ComplementaryLemmas.DualHopf
