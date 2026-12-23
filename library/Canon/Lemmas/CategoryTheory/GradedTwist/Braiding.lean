import Canon.Lemmas.CategoryTheory.GradedTwist.Comparison

/-!
# Braidings and twisted graded spaces

Twisting the associativity isomorphism of graded vector spaces by a 3-cocycle `ω` of the group of
degrees gives a second tensor structure.  If a braided category has a monoidal functor to it, then
the alternating product of `ω` over the permutations of the degrees of three lines is one.

## Main statements

* `CategoryTheory.GradedTwist.eq_of_braided`: the condition on the cocycle.
-/

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.GradedTwist

variable {k G : Type} [Field k] [CommGroup G] [DecidableEq G]

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive
  PrTensorLemmas.gradedObjectLinear monoidalPreadditive monoidalLinear

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  {F : C ⥤ MonoidGradedVect k G} {ν : ∀ A B : C, F.obj A ⊗ F.obj B ≅ F.obj (A ⊗ B)}

/-- On two lines a braiding is a multiple of the exchange of graded spaces. -/
theorem exists_map_braiding {A B : C} {a b : Additive G} (hA : IsLineAt (F.obj A) a)
    (hB : IsLineAt (F.obj B) b) : ∃ s : k, (ν A B).hom ≫ F.map (β_ A B).hom =
      s • (β_ (F.obj A) (F.obj B)).hom ≫ (ν B A).hom := by
  obtain ⟨s, hs⟩ := (hA.tensor hB).exists_smul
    ((ν A B).hom ≫ F.map (β_ A B).hom ≫ (ν B A).inv ≫ (β_ (F.obj A) (F.obj B)).inv)
  refine ⟨s, ?_⟩
  have h := congrArg (· ≫ (β_ (F.obj A) (F.obj B)).hom ≫ (ν B A).hom) hs
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    Linear.smul_comp, Category.id_comp] using h

/-- The multiples for an object `A` and two isomorphic objects are equal. -/
theorem smul_map_braiding_congr
    (hν : ∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
      (F.map f ⊗ₘ F.map g) ≫ (ν A' B').hom = (ν A B).hom ≫ F.map (f ⊗ₘ g))
    {A B B' : C} (e : B ≅ B') {s : k} (hs : (ν A B).hom ≫ F.map (β_ A B).hom =
      s • (β_ (F.obj A) (F.obj B)).hom ≫ (ν B A).hom) :
    (ν A B').hom ≫ F.map (β_ A B').hom = s • (β_ (F.obj A) (F.obj B')).hom ≫ (ν B' A).hom := by
  have h₁ := hν (𝟙 A) e.hom
  have h₂ := hν e.hom (𝟙 A)
  rw [F.map_id, id_tensorHom, id_tensorHom] at h₁
  rw [F.map_id, tensorHom_id, tensorHom_id] at h₂
  refine (cancel_epi (F.obj A ◁ F.map e.hom)).1 ?_
  rw [reassoc_of% h₁, ← F.map_comp, BraidedCategory.braiding_naturality_right, F.map_comp,
    reassoc_of% hs, Linear.comp_smul, BraidedCategory.braiding_naturality_right_assoc, h₂]
  simp only [Linear.smul_comp, Category.assoc]

/-- The hexagon of a braiding on three lines of the degrees `a`, `b` and `d`. -/
theorem mul_eq_of_hexagon
    (hν : ∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
      (F.map f ⊗ₘ F.map g) ≫ (ν A' B').hom = (ν A B).hom ≫ F.map (f ⊗ₘ g))
    {ω : G × G × G → kˣ}
    (hν' : ∀ {A B D : C} {a b d : G}, IsLineAt (F.obj A) (.ofMul a) →
      IsLineAt (F.obj B) (.ofMul b) → IsLineAt (F.obj D) (.ofMul d) →
      (ν A B).hom ▷ F.obj D ≫ (ν (A ⊗ B) D).hom ≫ F.map (α_ A B D).hom =
        (ω (a, b, d) : k) • (α_ _ _ _).hom ≫ F.obj A ◁ (ν B D).hom ≫ (ν A (B ⊗ D)).hom)
    {A B D : C} {a b d : G} (hA : IsLineAt (F.obj A) (.ofMul a))
    (hB : IsLineAt (F.obj B) (.ofMul b)) (hD : IsLineAt (F.obj D) (.ofMul d)) {r s t : k}
    (hr : (ν A B).hom ≫ F.map (β_ A B).hom = r • (β_ (F.obj A) (F.obj B)).hom ≫ (ν B A).hom)
    (hs : (ν A D).hom ≫ F.map (β_ A D).hom = s • (β_ (F.obj A) (F.obj D)).hom ≫ (ν D A).hom)
    (ht : (ν A (B ⊗ D)).hom ≫ F.map (β_ A (B ⊗ D)).hom =
      t • (β_ (F.obj A) (F.obj (B ⊗ D))).hom ≫ (ν (B ⊗ D) A).hom) :
    ω (a, b, d) * ω (b, d, a) * t = r * s * ω (b, a, d) := by
  have h := congrArg (fun f => (ν A B).hom ▷ F.obj D ≫ (ν (A ⊗ B) D).hom ≫ F.map f)
    (BraidedCategory.hexagon_forward A B D)
  simp only [F.map_comp] at h
  have h₁ := hν (β_ A B).hom (𝟙 D)
  have h₂ := hν (𝟙 B) (β_ A D).hom
  rw [F.map_id, tensorHom_id, tensorHom_id] at h₁
  rw [F.map_id, id_tensorHom, id_tensorHom] at h₂
  have e₁ := hν' hA hB hD
  have e₂ := hν' hB hD hA
  have e₃ := hν' hB hA hD
  have hL : (ν A B).hom ▷ F.obj D ≫ (ν (A ⊗ B) D).hom ≫ F.map (α_ A B D).hom ≫
      F.map (β_ A (B ⊗ D)).hom ≫ F.map (α_ B D A).hom =
      ((ω (a, b, d) * ω (b, d, a) * t : k)) • (α_ _ _ _).hom ≫ (β_ (F.obj A) _).hom ≫
        (α_ _ _ _).hom ≫ F.obj B ◁ (ν D A).hom ≫ (ν B (D ⊗ A)).hom := by
    rw [reassoc_of% e₁]
    simp only [Linear.smul_comp, Category.assoc]
    rw [reassoc_of% ht]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
    rw [BraidedCategory.braiding_naturality_right_assoc, e₂]
    simp only [Linear.comp_smul, smul_smul]
    congr 1
    ring
  have hR : (ν A B).hom ▷ F.obj D ≫ (ν (A ⊗ B) D).hom ≫ F.map ((β_ A B).hom ▷ D) ≫
      F.map (α_ B A D).hom ≫ F.map (B ◁ (β_ A D).hom) =
      (r * s * ω (b, a, d) : k) • (β_ (F.obj A) (F.obj B)).hom ▷ F.obj D ≫ (α_ _ _ _).hom ≫
        F.obj B ◁ (β_ (F.obj A) (F.obj D)).hom ≫ F.obj B ◁ (ν D A).hom ≫ (ν B (D ⊗ A)).hom := by
    rw [← reassoc_of% h₁, ← comp_whiskerRight_assoc, hr]
    simp only [MonoidalLinear.smul_whiskerRight, comp_whiskerRight, Linear.smul_comp,
      Category.assoc]
    rw [reassoc_of% e₃]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
    rw [← h₂, ← whiskerLeft_comp_assoc, hs]
    simp only [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_comp, Linear.smul_comp,
      Linear.comp_smul, Category.assoc, smul_smul]
    congr 1
    ring
  rw [hL, hR, ← reassoc_of% (BraidedCategory.hexagon_forward (F.obj A) (F.obj B) (F.obj D))] at h
  refine smul_left_injective k (fun h0 => ((hA.tensor hB).tensor hD).id_ne_zero ?_) h
  have e := ((α_ _ _ _) ≪≫ β_ (F.obj A) _ ≪≫ (α_ _ _ _) ≪≫ whiskerLeftIso (F.obj B) (ν D A) ≪≫
    ν B (D ⊗ A)).hom_inv_id
  rw [← e]
  simp only [Iso.trans_hom, whiskerLeftIso_hom]
  rw [h0, zero_comp]

/-- **Let a braided category have a monoidal functor to the graded vector spaces on which `ω` twists
the associativity isomorphism.  Then the alternating product of `ω` over the permutations of the
degrees of three lines is one.** -/
theorem eq_of_braided {ω : G × G × G → kˣ} (hω : groupCohomology.IsMulCocycle₃OnProd ω)
    {F : C ⥤ MonoidGradedVect k G}
    (h : letI := TwistedMonoidGradedVect k ω hω; (twistedFunctor ω F).Monoidal)
    {X Y Z : C} {a b c : G} (hX : IsLineAt (F.obj X) (.ofMul a))
    (hY : IsLineAt (F.obj Y) (.ofMul b)) (hZ : IsLineAt (F.obj Z) (.ofMul c)) :
    ω (a, b, c) * ω (b, c, a) * ω (c, a, b) = ω (b, a, c) * ω (a, c, b) * ω (c, b, a) := by
  let := TwistedMonoidGradedVect k ω hω
  let ν : ∀ A B : C, F.obj A ⊗ F.obj B ≅ F.obj (A ⊗ B) :=
    fun A B => Functor.Monoidal.μIso (twistedFunctor ω F) A B
  have hν : ∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
      (F.map f ⊗ₘ F.map g) ≫ (ν A' B').hom = (ν A B).hom ≫ F.map (f ⊗ₘ g) := fun f g =>
    Functor.LaxMonoidal.μ_natural (twistedFunctor ω F) f g
  have hν' : ∀ {A B D : C} {a b d : G}, IsLineAt (F.obj A) (.ofMul a) →
      IsLineAt (F.obj B) (.ofMul b) → IsLineAt (F.obj D) (.ofMul d) →
      (ν A B).hom ▷ F.obj D ≫ (ν (A ⊗ B) D).hom ≫ F.map (α_ A B D).hom =
        (ω (a, b, d) : k) • (α_ _ _ _).hom ≫ F.obj A ◁ (ν B D).hom ≫ (ν A (B ⊗ D)).hom :=
    fun {A B D a b d} hA hB hD => by
      have e : (MonoidGradedVect.twistIso ω (F.obj A) (F.obj B) (F.obj D) ≪≫
          α_ (F.obj A) (F.obj B) (F.obj D)).hom = (ω (a, b, d) : k) • (α_ _ _ _).hom := by
        change MonoidGradedVect.twist ω _ _ _ ≫ _ = _
        rw [twist_eq_smul ω hA hB hD, Linear.smul_comp]
        exact congrArg _ (Category.id_comp _)
      exact (Functor.LaxMonoidal.associativity (twistedFunctor ω F) A B D).trans
        ((congrArg (· ≫ F.obj A ◁ (ν B D).hom ≫ (ν A (B ⊗ D)).hom) e).trans
          (Linear.smul_comp _ _ _ _ _ _))
  have hYZ := (hY.tensor hZ).of_iso (ν Y Z)
  obtain ⟨r, hr⟩ := exists_map_braiding (ν := ν) hX hY
  obtain ⟨s, hs⟩ := exists_map_braiding (ν := ν) hX hZ
  obtain ⟨t, ht⟩ := exists_map_braiding (ν := ν) hX hYZ
  have h₁ := mul_eq_of_hexagon hν hν' hX hY hZ hr hs ht
  have h₂ := mul_eq_of_hexagon hν hν' hX hZ hY hs hr (smul_map_braiding_congr hν (β_ Y Z) ht)
  have ht0 : t ≠ 0 := by
    rintro rfl
    refine (hX.tensor hYZ).id_ne_zero ?_
    rw [← (ν X (Y ⊗ Z) ≪≫ F.mapIso (β_ X (Y ⊗ Z))).hom_inv_id, Iso.trans_hom, F.mapIso_hom, ht,
      zero_smul, zero_comp]
  refine Units.ext (mul_left_cancel₀ ht0 ?_)
  simp only [Units.val_mul]
  linear_combination (ω (c, a, b) : k) * h₁ - (ω (b, a, c) : k) * h₂

end CategoryTheory.GradedTwist
