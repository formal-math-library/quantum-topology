import Canon.AlgebraicTopology.Spectrum.Diagram.Basic.ShiftDesuspMap

section

universe u

namespace MatrixGroupSpectrum

variable (G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ))

/-- The map of a based continuous map commutes with the left `G(n)`-action `shiftDesuspAct`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Examples 4.1, 4.2, 4.4.
Catalogue: ht-con-shift-desuspension-smash-product-and-morphism-category-for-n,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-s,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-o. -/
theorem shiftDesuspMap_act {A A' : Type u} [TopologicalSpace A] [TopologicalSpace A']
    {a₀ : A} {a₀' : A'} (f : C(A, A')) (hf : f a₀ = a₀') (m n : ℕ) (g : G n)
    (x : shiftDesusp G a₀ m n) :
    shiftDesuspMap G f hf m n (shiftDesuspAct G a₀ m n g x) =
      shiftDesuspAct G a₀' m n g (shiftDesuspMap G f hf m n x) := by
  induction x using Quot.ind with
  | mk x => rcases x with t | ⟨⟩ <;> rfl

end MatrixGroupSpectrum

end

noncomputable section

namespace DiagramSpectrum.ShiftDesuspMapSanity

open OnePoint MatrixGroupSpectrum
open scoped Matrix

/-- The reflection `t ↦ -t` of `S¹` acts on `(F_0 S¹)(1)` over `N` by `[1, 1, 0] ↦ [1, -1, 0]`.
Catalogue: ht-con-shift-desuspension-smash-product-and-morphism-category-for-n. -/
theorem shiftDesuspMap_neg_mk :
    shiftDesuspMap natGroup (a₀ := (∞ : sphere 1)) (a₀' := (∞ : sphere 1))
        ((Homeomorph.neg (Fin 1 → ℝ)).onePointCongr : C(sphere 1, sphere 1)) rfl 0 1 (Quot.mk _
          (.inl ⟨(1, ((1 : Fin 1 → ℝ) : sphere 1),
            ((0 : Fin (1 - 0) → ℝ) : OnePoint (Fin (1 - 0) → ℝ))), Nat.zero_le 1⟩)) =
      Quot.mk _ (.inl ⟨(1, ((-1 : Fin 1 → ℝ) : sphere 1),
          ((0 : Fin (1 - 0) → ℝ) : OnePoint (Fin (1 - 0) → ℝ))), Nat.zero_le 1⟩) :=
  rfl

/-- The reflection `t ↦ -t` of `S¹` moves the `A`-coordinate of `(F_0 S¹)(1)` over `N`:
`[1, 1, 0] ↦ [1, -1, 0]`, and `[1, -1, 0] ≠ [1, 1, 0]`.
Catalogue: ht-con-shift-desuspension-smash-product-and-morphism-category-for-n. -/
theorem shiftDesuspMap_neg_ne :
    shiftDesuspMap natGroup (a₀ := (∞ : sphere 1)) (a₀' := (∞ : sphere 1))
        ((Homeomorph.neg (Fin 1 → ℝ)).onePointCongr : C(sphere 1, sphere 1)) rfl 0 1 (Quot.mk _
          (.inl ⟨(1, ((1 : Fin 1 → ℝ) : sphere 1),
            ((0 : Fin (1 - 0) → ℝ) : OnePoint (Fin (1 - 0) → ℝ))), Nat.zero_le 1⟩)) ≠
      Quot.mk _ (.inl ⟨(1, ((1 : Fin 1 → ℝ) : sphere 1),
          ((0 : Fin (1 - 0) → ℝ) : OnePoint (Fin (1 - 0) → ℝ))), Nat.zero_le 1⟩) := by
  intro h
  let f : (Subtype fun _ : natGroup 1 × sphere 1 × OnePoint (Fin (1 - 0) → ℝ) => 0 ≤ 1) ⊕
      PUnit.{1} → Prop :=
    Sum.elim (fun t => t.1.2.2 ≠ ∞ ∧ t.1.2.1 = ((1 : Fin 1 → ℝ) : sphere 1)) fun _ => False
  have hdeg : ∀ x, Sum.elim (fun t => t.1.2.1 = (∞ : sphere 1) ∨ t.1.2.2 = ∞)
      (fun _ => True) x → f x = False := by
    rintro (⟨⟨γ, a, v⟩, hs⟩ | ⟨⟩) hx
    · refine eq_false fun ⟨hv, ha⟩ => ?_
      rcases hx with hx | hx
      · exact coe_ne_infty _ (ha.symm.trans hx)
      · exact hv hx
    · rfl
  have hmap : ∀ (B : Matrix (Fin (1 - 0)) (Fin (1 - 0)) ℝ) (w : OnePoint (Fin (1 - 0) → ℝ)),
      OnePoint.map (B *ᵥ ·) w = ∞ ↔ w = ∞ := by
    intro B w
    cases w with
    | infty => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | coe w => exact ⟨fun h => (coe_ne_infty _ h).elim, fun h => (coe_ne_infty w h).elim⟩
  let F : shiftDesusp natGroup (∞ : sphere 1) 0 1 → Prop := Quot.lift f (by
    rintro x y (⟨hx, hy⟩ | ⟨⟨⟨γ, a, v⟩, hs⟩, B, C, -, rfl, rfl⟩)
    · exact (hdeg x hx).trans (hdeg y hy).symm
    · simp only [f, Sum.elim_inl, ne_eq, hmap])
  have h1 : F (Quot.mk _ (.inl ⟨(1, ((1 : Fin 1 → ℝ) : sphere 1),
      ((0 : Fin (1 - 0) → ℝ) : OnePoint (Fin (1 - 0) → ℝ))), Nat.zero_le 1⟩)) :=
    ⟨coe_ne_infty _, rfl⟩
  have h2 := cast (congrArg F h.symm) h1
  have h3 : ((-(1 : Fin 1 → ℝ) : Fin 1 → ℝ) : sphere 1) = ((1 : Fin 1 → ℝ) : sphere 1) :=
    And.right h2
  have h4 := congrFun (OnePoint.coe_injective h3) 0
  norm_num at h4

/-- Over `Σ`, the map of the reflection of `S¹` commutes with the `Σ₂`-action of the `Σ`-space
`F_0 S¹` (`shiftDesuspSpace` at the permutation matrices).
Catalogue: ht-con-shift-desuspension-smash-product-and-morphism-category-for-s. -/
theorem permShiftDesuspSpace_map_act (g : permGroup 2)
    (x : shiftDesusp permGroup (∞ : sphere 1) 0 2) :
    shiftDesuspMap permGroup (a₀ := (∞ : sphere 1)) (a₀' := (∞ : sphere 1))
        ((Homeomorph.neg (Fin 1 → ℝ)).onePointCongr : C(sphere 1, sphere 1)) rfl 0 2
        ((shiftDesuspSpace permGroup (∞ : sphere 1) 0).act 2 g x) =
      (shiftDesuspSpace permGroup (∞ : sphere 1) 0).act 2 g
        (shiftDesuspMap permGroup (a₀ := (∞ : sphere 1)) (a₀' := (∞ : sphere 1))
          ((Homeomorph.neg (Fin 1 → ℝ)).onePointCongr : C(sphere 1, sphere 1)) rfl 0 2 x) :=
  shiftDesuspMap_act permGroup _ rfl 0 2 g x

end DiagramSpectrum.ShiftDesuspMapSanity
