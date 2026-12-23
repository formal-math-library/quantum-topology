import Canon.CategoryTheory.Monoidal.Fusion.Anyon.Ising.Sanity


noncomputable section
namespace CategoryTheory.FusionAnyonIsingSanity
open MonoidalCategory IsingAnyonLabel


theorem channel_fusionMult (x : Channel) :
    fusionMult sigma sigma x.1 = 1 ∧ fusionMult x.1 sigma sigma = 1 ∧
      fusionMult sigma x.1 sigma = 1 := by
  obtain ⟨x, hx⟩ := x
  cases x
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact absurd rfl hx

theorem linearIndependent_channel_of_dual {D : Type*} [Category D] [Preadditive D]
    [Linear ℂ D] {X Y : D} [Simple X] (v : Channel → (X ⟶ Y)) (P : Channel → (Y ⟶ X))
    (hP : ∀ i j, v j ≫ P i = if j = i then 𝟙 X else 0) : LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 := congrArg (fun f => f ≫ P i) hg
  simp only [Preadditive.sum_comp, Linear.smul_comp, hP, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Limits.zero_comp] at h1
  by_contra hne
  apply id_nonzero X
  rw [← one_smul ℂ (𝟙 X), ← inv_mul_cancel₀ hne, mul_smul, h1, smul_zero]

theorem sixteenfoldCategory_sectors_fusion (κ : ℤˣ) :
    (∀ X : SixteenfoldCategory κ, X.label ∈ [1, εL, eL, mL]) ∧
      (∀ X Y : SixteenfoldCategory κ, Nonempty (X ≅ Y) → X = Y) ∧
      ((⟨εL⟩ ⊗ ⟨εL⟩ : SixteenfoldCategory κ).label = 1 ∧
        (⟨εL⟩ ⊗ ⟨eL⟩ : SixteenfoldCategory κ).label = mL ∧
        (⟨εL⟩ ⊗ ⟨mL⟩ : SixteenfoldCategory κ).label = eL ∧
        (⟨eL⟩ ⊗ ⟨eL⟩ : SixteenfoldCategory κ).label = 1 ∧
        (⟨mL⟩ ⊗ ⟨mL⟩ : SixteenfoldCategory κ).label = 1 ∧
        (⟨eL⟩ ⊗ ⟨mL⟩ : SixteenfoldCategory κ).label = εL) := by
  refine ⟨fun X => ?_, fun X Y ⟨e⟩ => ?_, ?_⟩
  · have hx : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ∈ [1, εL, eL, mL] := by decide
    exact hx X.label
  · obtain ⟨x⟩ := X
    obtain ⟨y⟩ := Y
    have h : x = y := label_eq_of_iso e
    rw [h]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show εL * εL = 1
      decide
    · show εL * eL = mL
      decide
    · show εL * mL = eL
      decide
    · show eL * eL = 1
      decide
    · show mL * mL = 1
      decide
    · show eL * mL = εL
      decide

theorem sixteenfoldCocycle_not_coboundary :
    ¬ ∃ f : Multiplicative (ZMod 2 × ZMod 2) → Multiplicative (ZMod 2 × ZMod 2) → Circle,
      ∀ x y z, sixteenfoldCocycle (-1) x y z * f (x * y) z * f x y = f y z * f x (y * z) := by
  rintro ⟨f, hf⟩
  have w1 : sixteenfoldCocycle (-1) eL 1 eL = 1 := by
    unfold sixteenfoldCocycle; exact if_neg (by decide)
  have w2 : sixteenfoldCocycle (-1) eL eL eL = -1 := by
    unfold sixteenfoldCocycle; exact if_pos (by decide)
  have hee : eL * eL = 1 := by decide
  have h1 := congrArg (fun u : Circle => (u : ℂ)) (hf eL 1 eL)
  have h2 := congrArg (fun u : Circle => (u : ℂ)) (hf eL eL eL)
  simp only [w1, w2, hee, mul_one, one_mul, Circle.coe_mul, Circle.coe_one, Circle.coe_neg]
    at h1 h2
  have h3 : (2 : ℂ) * ((f 1 eL : ℂ) * (f eL eL : ℂ)) = 0 := by
    linear_combination (-1 : ℂ) * h2 + (-1 : ℂ) * h1
  rcases mul_eq_zero.1 h3 with h | h
  · norm_num at h
  · rcases mul_eq_zero.1 h with h | h
    · exact Circle.coe_ne_zero _ h
    · exact Circle.coe_ne_zero _ h

end CategoryTheory.FusionAnyonIsingSanity
end
