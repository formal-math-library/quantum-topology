import Canon.Lemmas.FusionMat.PositiveDagger
import Canon.Lemmas.TensorCat.Measurement.HalfTwist

/-!
# A pair beside an anyon when the braiding is not a scalar

If the braiding of `a` with itself is no scalar, then a vacuum pair beside an `a` is not
restored by crossing that `a`, and the exchanges of the first two and of the last two of three
`a`'s differ. The Fibonacci anyon is an example.

## Main results

* `TensorCat.Measurement.eq_smul_of_pairFirst_comp`: an action behind the first charge of a pair
  which multiplies the pair by a scalar is that scalar.
* `TensorCat.Measurement.pairFirst_crossing_ne_smul`: the pair is moved by the crossing.
* `TensorCat.Measurement.atFirst_braiding_ne_whiskerLeft`: the two exchanges differ.
* `TensorCat.Measurement.atFirst_braiding_not_comm`: nor do they commute.
* `FSymbol.Fibonacci.Fib.braiding_tau_ne_smul`: the braiding of `τ` with itself is no scalar.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace TensorCat.Measurement

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryBraidedFusion C]
  [IsCStarFusion C] {a b : C}

omit [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryBraidedFusion C]
  [IsCStarFusion C] in
/-- An action on the first two of two factors which is a scalar is that of a scalar. -/
theorem eq_smul_of_atFirst_unit {x y : C} {f : x ⊗ y ⟶ x ⊗ y} {z : ℂ}
    (h : atFirst f (𝟙_ C) = z • 𝟙 _) : f = z • 𝟙 _ := by
  have hf : f = (ρ_ (x ⊗ y)).inv ≫ (α_ x y (𝟙_ C)).hom ≫ atFirst f (𝟙_ C) ≫
      (α_ x y (𝟙_ C)).inv ≫ (ρ_ (x ⊗ y)).hom := by
    simp [atFirst]
  rw [hf, h]
  simp

variable [Simple a]

omit [BraidedCategory C] [IsUnitaryBraidedFusion C] in
/-- An action behind the first charge of a vacuum pair that multiplies the pair by a scalar is
that scalar. -/
theorem eq_smul_of_pairFirst_comp (q : ExactPairing a b) {w : 𝟙_ C ⟶ b ⊗ a}
    (hw : w ≫ dagger w = 𝟙 (𝟙_ C)) {X : C} {f : a ⊗ X ⟶ a ⊗ X} {c : ℂ}
    (h : pairFirst w X ≫ b ◁ f = c • pairFirst w X) : f = c • 𝟙 _ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨u, hu⟩ := exists_isometry_unit_hom q
  obtain ⟨k, hk, hsnake⟩ :=
    exists_snake_scalar q (ne_zero_of_isometry hu) (ne_zero_of_isometry hw)
  have hs := snake_dagger hsnake
  have key : ∀ g : a ⊗ X ⟶ a ⊗ X,
      a ◁ (pairFirst w X ≫ b ◁ g) ≫ (α_ a b (a ⊗ X)).inv ≫ dagger u ▷ (a ⊗ X) ≫
        (λ_ (a ⊗ X)).hom = starRingEnd ℂ k • g := fun g => by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc, leftUnitor_naturality]
    calc _ = ((ρ_ a).inv ≫ a ◁ w ≫ (α_ a b a).inv ≫ dagger u ▷ a ≫ (λ_ a).hom) ▷ X ≫ g := by
          simp only [pairFirst]
          monoidal
      _ = _ := by rw [hs, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
            Category.id_comp]
  have h1 := key (c • 𝟙 (a ⊗ X))
  rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.comp_smul,
    Category.comp_id, ← h, key f] at h1
  exact smul_right_injective _ (by simpa using hk) h1

omit [BraidedCategory C] [IsUnitaryBraidedFusion C] [Simple a] in
/-- Tensoring with a charge that has a dual loses nothing. -/
theorem eq_of_whiskerLeft_eq {w : 𝟙_ C ⟶ b ⊗ a} (hw : w ≫ dagger w = 𝟙 (𝟙_ C)) {X Y : C}
    {f g : X ⟶ Y} (h : a ◁ f = a ◁ g) : f = g := by
  have key : ∀ k : X ⟶ Y, k = pairFirst w X ≫ b ◁ a ◁ k ≫ dagger (pairFirst w Y) := fun k => by
    rw [← Category.assoc, ← pairFirst_naturality, Category.assoc, pairFirst_comp_dagger hw,
      Category.comp_id]
  rw [key f, key g, h]

/-- A vacuum pair beside an `a` is no multiple of the same pair after crossing that `a`, if the
braiding of `a` with itself is no scalar. -/
theorem pairFirst_crossing_ne_smul (q : ExactPairing a b) {w : 𝟙_ C ⟶ b ⊗ a}
    (hw : w ≫ dagger w = 𝟙 (𝟙_ C)) (hβ : ∀ z : ℂ, (β_ a a).hom ≠ z • 𝟙 _) (z : ℂ) :
    pairFirst w (a ⊗ 𝟙_ C) ≫ b ◁ atFirst (β_ a a).inv (𝟙_ C) ≠ z • pairFirst w (a ⊗ 𝟙_ C) := by
  intro h
  have h' := congrArg dagger (eq_smul_of_atFirst_unit (eq_smul_of_pairFirst_comp q hw h))
  rw [IsUnitaryBraidedFusion.dagger_braiding_inv, dagger_smul, dagger_id] at h'
  exact hβ _ h'

/-- The exchanges of the first two and of the last two of three `a`'s differ, if the braiding of
`a` with itself is no scalar. -/
theorem atFirst_braiding_ne_whiskerLeft (q : ExactPairing a b) {w : 𝟙_ C ⟶ b ⊗ a}
    (hw : w ≫ dagger w = 𝟙 (𝟙_ C)) (hβ : ∀ z : ℂ, (β_ a a).hom ≠ z • 𝟙 _) :
    atFirst (β_ a a).inv (a ⊗ 𝟙_ C) ≠ a ◁ atFirst (β_ a a).inv (𝟙_ C) := by
  intro h
  obtain ⟨τ, -, hov⟩ := exists_overlap_first q hw
  obtain ⟨⟨h12, -, -⟩, -⟩ := overlaps_of_first hov (𝟙_ C)
  have hE := pairFirst_comp_dagger hw (a ⊗ (a ⊗ 𝟙_ C))
  rw [h, ← pairFirst_naturality w (atFirst (β_ a a).inv (𝟙_ C)), dagger_comp, dagger_atFirst,
    IsUnitaryBraidedFusion.dagger_braiding_inv, ← Category.assoc, hE, Category.id_comp] at h12
  exact hβ τ (eq_smul_of_atFirst_unit h12)

/-- Nor do these two exchanges commute: by the braid relation they would be equal. -/
theorem atFirst_braiding_not_comm (q : ExactPairing a b) {w : 𝟙_ C ⟶ b ⊗ a}
    (hw : w ≫ dagger w = 𝟙 (𝟙_ C)) (hβ : ∀ z : ℂ, (β_ a a).hom ≠ z • 𝟙 _) :
    atFirst (β_ a a).hom (a ⊗ 𝟙_ C) ≫ a ◁ atFirst (β_ a a).hom (𝟙_ C) ≠
      a ◁ atFirst (β_ a a).hom (𝟙_ C) ≫ atFirst (β_ a a).hom (a ⊗ 𝟙_ C) := by
  intro h
  refine atFirst_braiding_ne_whiskerLeft q hw hβ ?_
  have hS : IsIso (atFirst (β_ a a).hom (a ⊗ 𝟙_ C)) := by
    rw [atFirst]; infer_instance
  have hT : IsIso (a ◁ atFirst (β_ a a).hom (𝟙_ C)) := by
    rw [atFirst]; infer_instance
  have hyb := BraidRep.braidFirst_yang_baxter a (𝟙_ C)
  simp only [BraidRep.braidFirst_hom] at hyb
  have hd : (atFirst (β_ a a).hom (a ⊗ 𝟙_ C)) = a ◁ atFirst (β_ a a).hom (𝟙_ C) := by
    have h' : atFirst (β_ a a).hom (a ⊗ 𝟙_ C) ≫ a ◁ atFirst (β_ a a).hom (𝟙_ C) ≫
        atFirst (β_ a a).hom (a ⊗ 𝟙_ C) = a ◁ atFirst (β_ a a).hom (𝟙_ C) ≫
          atFirst (β_ a a).hom (a ⊗ 𝟙_ C) ≫ a ◁ atFirst (β_ a a).hom (𝟙_ C) := hyb
    rw [← h, ← Category.assoc (a ◁ atFirst (β_ a a).hom (𝟙_ C)), ← h, Category.assoc,
      cancel_epi, cancel_mono] at h'
    exact h'
  have := congrArg dagger hd
  rwa [dagger_atFirst, IsUnitaryFusion.dagger_whiskerLeft, dagger_atFirst,
    IsUnitaryBraidedFusion.dagger_braiding] at this

end TensorCat.Measurement

namespace FSymbol.Fibonacci

attribute [local instance] Fib.isFusion

/-- The braiding of `τ` with itself takes different values on the two channels. -/
theorem Fib.braiding_tau_ne_smul (z : ℂ) :
    (β_ (Fib.obj complexDatum 1) (Fib.obj complexDatum 1)).hom ≠ z • 𝟙 _ := by
  intro h
  have hval : ∀ u : Fin 2, fusion 1 1 u → z = rSymbol (zeta ^ 6) (zeta ^ 3) 1 1 u := by
    intro u hu
    have hv := FusionMat.vec_braidHom (k := ℂ) symmFusion (rSymbol (zeta ^ 6) (zeta ^ 3)) 1 1 u
    change (Fib.realization complexDatum).v 1 1 u ≫
      (β_ (Fib.obj complexDatum 1) (Fib.obj complexDatum 1)).hom =
        rSymbol (zeta ^ 6) (zeta ^ 3) 1 1 u • (Fib.realization complexDatum).v 1 1 u at hv
    rw [h] at hv
    have hv' : z • (Fib.realization complexDatum).v 1 1 u =
        rSymbol (zeta ^ 6) (zeta ^ 3) 1 1 u • (Fib.realization complexDatum).v 1 1 u :=
      (((Linear.comp_smul _ _ _ ((Fib.realization complexDatum).v 1 1 u) z (𝟙 _)).trans
        (congrArg (z • ·) (Category.comp_id _))).symm.trans hv)
    rw [← sub_eq_zero, ← sub_smul] at hv'
    rcases smul_eq_zero.1 hv' with h0 | h0
    · exact sub_eq_zero.1 h0
    · have h4 := (Fib.realization complexDatum).coeff_id u
      rw [← (Fib.realization complexDatum).v_w 1 1 u hu, h0, Limits.zero_comp,
        FSymbol.Realization.coeff_zero] at h4
      exact absurd h4 zero_ne_one
  have h0 := (hval 0 (by decide)).symm.trans (hval 1 (by decide))
  simp [rSymbol, fusion] at h0
  have h5 := zeta_pow_five
  have hne : zeta ≠ 0 := by
    intro h'
    rw [h'] at h5
    norm_num at h5
  have h3 : zeta ^ 3 = 1 :=
    mul_right_cancel₀ (pow_ne_zero 3 hne) (by rw [one_mul, ← pow_add]; exact h0)
  have : (zeta ^ 3) ^ 5 = (zeta ^ 5) ^ 3 := by ring
  rw [h3, h5] at this
  norm_num at this

end FSymbol.Fibonacci
