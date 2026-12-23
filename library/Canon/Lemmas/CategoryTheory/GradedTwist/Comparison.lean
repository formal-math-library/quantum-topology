import Canon.CategoryTheory.Monoidal.TensorCategory.GrCategory
import Canon.Lemmas.CategoryTheory.GradedTwist.Lines

/-!
# Functors to graded spaces and to twisted graded spaces

Twisting the associativity isomorphism of graded vector spaces by a 3-cocycle `ω` of the group of
degrees gives a second tensor structure.  If one fully faithful functor is monoidal for both, then
`ω` is symmetric in the weak sense that its alternating product over the permutations of three
degrees of lines is one.

## Main statements

* `CategoryTheory.GradedTwist.eq_of_monoidal`: the condition on the cocycle.
-/

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.GradedTwist

section Linear

variable {k C D : Type*} [Field k] [Category C] [MonoidalCategory C] [Category D]
  [MonoidalCategory D] [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]

/-- Let a functor have two comparisons `μ` and `ν` with tensor products, `μ` associative and `ν`
associative up to the factor `w`.  If `μ` is a multiple of `ν` on the four products of three
objects, then `w` is the quotient of the factors. -/
theorem mul_mul_eq_mul {F : C ⥤ D} {μ ν : ∀ A B : C, F.obj A ⊗ F.obj B ⟶ F.obj (A ⊗ B)}
    {A B E : C} {r s t u w : k}
    (hr : μ A B = r • ν A B) (hs : μ (A ⊗ B) E = s • ν (A ⊗ B) E)
    (ht : μ B E = t • ν B E) (hu : μ A (B ⊗ E) = u • ν A (B ⊗ E))
    (hμ : μ A B ▷ F.obj E ≫ μ (A ⊗ B) E ≫ F.map (α_ A B E).hom =
      (α_ _ _ _).hom ≫ F.obj A ◁ μ B E ≫ μ A (B ⊗ E))
    (hν : ν A B ▷ F.obj E ≫ ν (A ⊗ B) E ≫ F.map (α_ A B E).hom =
      w • (α_ _ _ _).hom ≫ F.obj A ◁ ν B E ≫ ν A (B ⊗ E))
    (hne : (α_ _ _ _).hom ≫ F.obj A ◁ ν B E ≫ ν A (B ⊗ E) ≠ 0) :
    r * s * w = t * u := by
  rw [hr, hs, ht, hu] at hμ
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, hν, smul_smul] at hμ
  refine smul_left_injective k hne ?_
  simpa [mul_comm, mul_left_comm, mul_assoc] using hμ

end Linear

section Twist

variable {k G : Type} [Field k] [CommGroup G] [DecidableEq G]

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive
  PrTensorLemmas.gradedObjectLinear

open MonoidGradedVect GradedObject.Monoidal in
/-- On three lines the twist by `ω` is multiplication by the value of `ω` at their degrees. -/
theorem twist_eq_smul (ω : G × G × G → kˣ) {X Y Z : MonoidGradedVect k G} {a b c : G}
    (hX : IsLineAt X (.ofMul a)) (hY : IsLineAt Y (.ofMul b)) (hZ : IsLineAt Z (.ofMul c)) :
    twist ω X Y Z = (ω (a, b, c) : k) • 𝟙 ((X ⊗ Y) ⊗ Z) := by
  funext j
  refine tensorObj₃'_ext _ _ fun a' b' c' h => ?_
  refine (GradedObject.ι_mapBifunctor₁₂BifunctorDesc
    (ρ₁₂ := ρ₁₂ (I := Additive G)) _ _ _ _ h).trans ?_
  change _ = _ ≫ ((ω (a, b, c) : k) • 𝟙 (((X ⊗ Y) ⊗ Z) j))
  rw [Linear.comp_smul]
  by_cases h0 : a' = .ofMul a ∧ b' = .ofMul b ∧ c' = .ofMul c
  · obtain ⟨rfl, rfl, rfl⟩ := h0
    exact congrArg _ (Category.comp_id _).symm
  · refine IsZero.eq_of_src (isZero_tensor_of_or ?_) _ _
    by_cases ha : a' = .ofMul a
    · by_cases hb : b' = .ofMul b
      · exact Or.inr (hZ.isZero _ fun hc => h0 ⟨ha, hb, hc⟩)
      · exact Or.inl (isZero_tensor_of_or (Or.inr (hY.isZero _ hb)))
    · exact Or.inl (isZero_tensor_of_or (Or.inl (hX.isZero _ ha)))

/-- The tensor product of maps of graded vector spaces is additive in each variable. -/
theorem monoidalPreadditive : MonoidalPreadditive (MonoidGradedVect k G) :=
  GradedModuleObject.monoidalPreadditive

attribute [local instance] monoidalPreadditive

/-- The tensor product of maps of graded vector spaces is linear in each variable. -/
theorem monoidalLinear : MonoidalLinear k (MonoidGradedVect k G) where
  whiskerLeft_smul X {Y Z} r f := by
    funext n
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun i j h => ?_
    change _ ≫ GradedObject.Monoidal.tensorHom (𝟙 X) (r • f) n =
      _ ≫ (r • GradedObject.Monoidal.tensorHom (𝟙 X) f n)
    rw [Linear.comp_smul, GradedObject.Monoidal.ι_tensorHom, GradedObject.Monoidal.ι_tensorHom]
    change (𝟙 (X i) ⊗ₘ (r • f j)) ≫ _ = r • ((𝟙 (X i) ⊗ₘ f j) ≫ _)
    rw [id_tensorHom, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, id_tensorHom]
  smul_whiskerRight r {Y Z} f X := by
    funext n
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun i j h => ?_
    change _ ≫ GradedObject.Monoidal.tensorHom (r • f) (𝟙 X) n =
      _ ≫ (r • GradedObject.Monoidal.tensorHom f (𝟙 X) n)
    rw [Linear.comp_smul, GradedObject.Monoidal.ι_tensorHom, GradedObject.Monoidal.ι_tensorHom]
    change ((r • f i) ⊗ₘ 𝟙 (X j)) ≫ _ = r • ((f i ⊗ₘ 𝟙 (X j)) ≫ _)
    rw [tensorHom_id, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, tensorHom_id]

attribute [local instance] monoidalLinear

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- On lines of given degrees two natural comparisons of a functor with tensor products differ by a
scalar that depends on the degrees alone. -/
theorem exists_scale {F : C ⥤ MonoidGradedVect k G} [F.Full] [F.Faithful]
    {μ ν : ∀ A B : C, F.obj A ⊗ F.obj B ≅ F.obj (A ⊗ B)}
    (hμ : ∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
      (F.map f ⊗ₘ F.map g) ≫ (μ A' B').hom = (μ A B).hom ≫ F.map (f ⊗ₘ g))
    (hν : ∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
      (F.map f ⊗ₘ F.map g) ≫ (ν A' B').hom = (ν A B).hom ≫ F.map (f ⊗ₘ g))
    {A B : C} {a b : Additive G} (hA : IsLineAt (F.obj A) a) (hB : IsLineAt (F.obj B) b) :
    ∃ s : k, s ≠ 0 ∧ ∀ A' B' : C, IsLineAt (F.obj A') a → IsLineAt (F.obj B') b →
      (μ A' B').hom = s • (ν A' B').hom := by
  have hAB := hA.tensor hB
  obtain ⟨s, hs⟩ := hAB.exists_smul ((μ A B).hom ≫ (ν A B).inv)
  have hs' : (μ A B).hom = s • (ν A B).hom := by
    have h := congrArg (· ≫ (ν A B).hom) hs
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Linear.smul_comp,
      Category.id_comp] using h
  refine ⟨s, ?_, fun A' B' hA' hB' => ?_⟩
  · rintro rfl
    refine hAB.id_ne_zero ?_
    rw [← (μ A B).hom_inv_id, hs', zero_smul, zero_comp]
  · obtain ⟨e⟩ := hA.iso hA'
    obtain ⟨e'⟩ := hB.iso hB'
    have h₁ := hμ (F.preimageIso e).hom (F.preimageIso e').hom
    have h₂ := hν (F.preimageIso e).hom (F.preimageIso e').hom
    rw [hs', Linear.smul_comp, ← h₂, ← Linear.comp_smul] at h₁
    have : IsIso (F.map (F.preimageIso e).hom ⊗ₘ F.map (F.preimageIso e').hom) := inferInstance
    exact (cancel_epi _).1 h₁

/-- Let a fully faithful functor to graded vector spaces have two natural comparisons with tensor
products, one associative and the other associative on lines up to the values of `ω` at their
degrees.  Then the alternating product of `ω` over the permutations of the degrees of three lines
is one. -/
theorem eq_of_comparison {F : C ⥤ MonoidGradedVect k G} [F.Full] [F.Faithful]
    {μ ν : ∀ A B : C, F.obj A ⊗ F.obj B ≅ F.obj (A ⊗ B)}
    (hμ : ∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
      (F.map f ⊗ₘ F.map g) ≫ (μ A' B').hom = (μ A B).hom ≫ F.map (f ⊗ₘ g))
    (hν : ∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
      (F.map f ⊗ₘ F.map g) ≫ (ν A' B').hom = (ν A B).hom ≫ F.map (f ⊗ₘ g))
    (hμ' : ∀ A B D : C, (μ A B).hom ▷ F.obj D ≫ (μ (A ⊗ B) D).hom ≫ F.map (α_ A B D).hom =
      (α_ _ _ _).hom ≫ F.obj A ◁ (μ B D).hom ≫ (μ A (B ⊗ D)).hom)
    {ω : G × G × G → kˣ}
    (hν' : ∀ {A B D : C} {a b d : G}, IsLineAt (F.obj A) (.ofMul a) →
      IsLineAt (F.obj B) (.ofMul b) → IsLineAt (F.obj D) (.ofMul d) →
      (ν A B).hom ▷ F.obj D ≫ (ν (A ⊗ B) D).hom ≫ F.map (α_ A B D).hom =
        (ω (a, b, d) : k) • (α_ _ _ _).hom ≫ F.obj A ◁ (ν B D).hom ≫ (ν A (B ⊗ D)).hom)
    {X Y Z : C} {a b c : G} (hX : IsLineAt (F.obj X) (.ofMul a))
    (hY : IsLineAt (F.obj Y) (.ofMul b)) (hZ : IsLineAt (F.obj Z) (.ofMul c)) :
    ω (a, b, c) * ω (b, c, a) * ω (c, a, b) = ω (b, a, c) * ω (a, c, b) * ω (c, b, a) := by
  have hT : ∀ {A B : C} {a b : G}, IsLineAt (F.obj A) (.ofMul a) → IsLineAt (F.obj B) (.ofMul b) →
      IsLineAt (F.obj (A ⊗ B)) (.ofMul (a * b)) := fun hA hB => (hA.tensor hB).of_iso (μ _ _)
  have key : ∀ {A B D : C} {a b d : G} {r s t u : k}, IsLineAt (F.obj A) (.ofMul a) →
      IsLineAt (F.obj B) (.ofMul b) → IsLineAt (F.obj D) (.ofMul d) →
      (μ A B).hom = r • (ν A B).hom → (μ (A ⊗ B) D).hom = s • (ν (A ⊗ B) D).hom →
      (μ B D).hom = t • (ν B D).hom → (μ A (B ⊗ D)).hom = u • (ν A (B ⊗ D)).hom →
      r * s * ω (a, b, d) = t * u := fun {A B D a b d r s t u} hA hB hD hr hs ht hu =>
    mul_mul_eq_mul (F := F) (μ := fun A B => (μ A B).hom) (ν := fun A B => (ν A B).hom)
      hr hs ht hu (hμ' A B D) (hν' hA hB hD) fun h0 => by
        refine ((hA.tensor hB).tensor hD).id_ne_zero ?_
        have e := (α_ _ _ _ ≪≫ whiskerLeftIso (F.obj A) (ν B D) ≪≫ ν A (B ⊗ D)).hom_inv_id
        rw [← e, Iso.trans_hom, Iso.trans_hom, whiskerLeftIso_hom, h0, zero_comp]
  obtain ⟨sab, hab, eab⟩ := exists_scale hμ hν hX hY
  obtain ⟨sba, hba, eba⟩ := exists_scale hμ hν hY hX
  obtain ⟨sbc, hbc, ebc⟩ := exists_scale hμ hν hY hZ
  obtain ⟨scb, hcb, ecb⟩ := exists_scale hμ hν hZ hY
  obtain ⟨sca, hca, eca⟩ := exists_scale hμ hν hZ hX
  obtain ⟨sac, hac, eac⟩ := exists_scale hμ hν hX hZ
  obtain ⟨t₁, ht₁, e₁⟩ := exists_scale hμ hν (hT hX hY) hZ
  obtain ⟨t₂, ht₂, e₂⟩ := exists_scale hμ hν (hT hY hZ) hX
  obtain ⟨t₃, ht₃, e₃⟩ := exists_scale hμ hν (hT hZ hX) hY
  obtain ⟨u₁, -, f₁⟩ := exists_scale hμ hν hX (hT hY hZ)
  obtain ⟨u₂, -, f₂⟩ := exists_scale hμ hν hY (hT hZ hX)
  obtain ⟨u₃, -, f₃⟩ := exists_scale hμ hν hZ (hT hX hY)
  have hYX := mul_comm b a ▸ hT hY hX
  have hXZ := mul_comm a c ▸ hT hX hZ
  have hZY := mul_comm c b ▸ hT hZ hY
  have E₁ := key hX hY hZ (eab _ _ hX hY) (e₁ _ _ (hT hX hY) hZ) (ebc _ _ hY hZ)
    (f₁ _ _ hX (hT hY hZ))
  have E₂ := key hY hZ hX (ebc _ _ hY hZ) (e₂ _ _ (hT hY hZ) hX) (eca _ _ hZ hX)
    (f₂ _ _ hY (hT hZ hX))
  have E₃ := key hZ hX hY (eca _ _ hZ hX) (e₃ _ _ (hT hZ hX) hY) (eab _ _ hX hY)
    (f₃ _ _ hZ (hT hX hY))
  have E₄ := key hY hX hZ (eba _ _ hY hX) (e₁ _ _ hYX hZ) (eac _ _ hX hZ) (f₂ _ _ hY hXZ)
  have E₅ := key hX hZ hY (eac _ _ hX hZ) (e₃ _ _ hXZ hY) (ecb _ _ hZ hY) (f₁ _ _ hX hZY)
  have E₆ := key hZ hY hX (ecb _ _ hZ hY) (e₂ _ _ hZY hX) (eba _ _ hY hX) (f₃ _ _ hZ hYX)
  have F₁ := congr($E₁ * $E₂ * $E₃)
  have F₂ := congr($E₄ * $E₅ * $E₆)
  refine Units.ext (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hab hbc) hca)
    (mul_ne_zero (mul_ne_zero ht₁ ht₂) ht₃)) (mul_left_cancel₀
      (mul_ne_zero (mul_ne_zero hba hac) hcb) ?_))
  simp only [Units.val_mul]
  linear_combination sba * sac * scb * F₁ - sab * sbc * sca * F₂

/-- A functor to graded vector spaces as a functor to those on which `ω` twists the associativity
isomorphism. -/
abbrev twistedFunctor (ω : G × G × G → kˣ) (F : C ⥤ MonoidGradedVect k G) :
    C ⥤ TwistedGradedObject k ω :=
  F

open MonoidGradedVect in
/-- **Let a fully faithful functor to graded vector spaces be monoidal both for their tensor product
and for that twisted by `ω`.  Then the alternating product of `ω` over the permutations of the
degrees of three lines is one.** -/
theorem eq_of_monoidal {ω : G × G × G → kˣ} (hω : groupCohomology.IsMulCocycle₃OnProd ω)
    {F : C ⥤ MonoidGradedVect k G} [F.Full] [F.Faithful] [F.Monoidal]
    (h : letI := TwistedMonoidGradedVect k ω hω; (twistedFunctor ω F).Monoidal)
    {X Y Z : C} {a b c : G} (hX : IsLineAt (F.obj X) (.ofMul a))
    (hY : IsLineAt (F.obj Y) (.ofMul b)) (hZ : IsLineAt (F.obj Z) (.ofMul c)) :
    ω (a, b, c) * ω (b, c, a) * ω (c, a, b) = ω (b, a, c) * ω (a, c, b) * ω (c, b, a) := by
  let := TwistedMonoidGradedVect k ω hω
  let ν : ∀ A B : C, F.obj A ⊗ F.obj B ≅ F.obj (A ⊗ B) :=
    fun A B => Functor.Monoidal.μIso (twistedFunctor ω F) A B
  refine eq_of_comparison (F := F) (μ := Functor.Monoidal.μIso F) (ν := ν) ?_ ?_ ?_ ?_ hX hY hZ
  · intro A A' B B' f g
    exact Functor.LaxMonoidal.μ_natural F f g
  · intro A A' B B' f g
    exact Functor.LaxMonoidal.μ_natural (twistedFunctor ω F) f g
  · intro A B D
    exact Functor.LaxMonoidal.associativity F A B D
  · intro A B D a b d hA hB hD
    have e : (twistIso ω (F.obj A) (F.obj B) (F.obj D) ≪≫
        α_ (F.obj A) (F.obj B) (F.obj D)).hom = (ω (a, b, d) : k) • (α_ _ _ _).hom := by
      change twist ω _ _ _ ≫ _ = _
      rw [twist_eq_smul ω hA hB hD, Linear.smul_comp]
      exact congrArg _ (Category.id_comp _)
    exact (Functor.LaxMonoidal.associativity (twistedFunctor ω F) A B D).trans
      ((congrArg (· ≫ F.obj A ◁ (ν B D).hom ≫ (ν A (B ⊗ D)).hom) e).trans
        (Linear.smul_comp _ _ _ _ _ _))

end Twist

end CategoryTheory.GradedTwist
