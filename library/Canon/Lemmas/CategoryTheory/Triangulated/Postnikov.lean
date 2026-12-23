/-
Existence and uniqueness of convolutions of complexes in a pretriangulated category.
-/
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Convolutions of complexes

A Postnikov system of a sequence `X₀ ⟶ X₁ ⟶ ⋯` with vanishing composites, in the sense of Orlov, is
given by objects `Bᵢ`, morphisms `hᵢ : Xᵢ ⟶ Bᵢ` with `h₀` invertible and `gᵢ : Bᵢ ⟶ Xᵢ₊₁` with
`hᵢ ≫ gᵢ` the `i`-th morphism of the sequence, and distinguished triangles
`Bᵢ ⟶ Xᵢ₊₁ ⟶ Bᵢ₊₁ ⟶ Bᵢ⟦1⟧`; each `Bᵢ` is a convolution of the first `i + 1` terms.  A finite
sequence is continued by zero objects.

## Main results

* `CategoryTheory.Pretriangulated.hom_shift_convolution_eq_zero`: vanishing passes from the terms
  to the convolutions.
* `CategoryTheory.Pretriangulated.exists_iso_convolution`: convolutions are unique if
  `Hom(Xᵢ⟦k⟧, Xᵢ₊ₖ₊₁) = 0` for `k ≥ 1`.
* `CategoryTheory.Pretriangulated.exists_postnikovSystem`: they exist if
  `Hom(Xᵢ⟦k⟧, Xᵢ₊ₖ₊₂) = 0` for `k ≥ 1`.
-/

namespace CategoryTheory.Pretriangulated

open Category Limits Preadditive

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A morphism out of a translate of a third object vanishes if it vanishes on the translate of the
second object and there is no nonzero morphism out of the next translate of the first. -/
theorem hom_shift_obj₃_eq_zero {B X B' Y : C} {g : B ⟶ X} {h : X ⟶ B'} {δ : B' ⟶ B⟦(1 : ℤ)⟧}
    (hT : Triangle.mk g h δ ∈ distTriang C) {k k' : ℤ} (hk : k + 1 = k')
    (h₂ : ∀ φ : X⟦k⟧ ⟶ Y, φ = 0) (h₁ : ∀ φ : B⟦k'⟧ ⟶ Y, φ = 0) (φ : B'⟦k⟧ ⟶ Y) : φ = 0 := by
  obtain ⟨ψ, hψ⟩ := Triangle.yoneda_exact₃ _ (Triangle.shift_distinguished _ hT k) φ (h₂ _)
  have h0 : ∀ χ : (B⟦k⟧)⟦(1 : ℤ)⟧ ⟶ Y, χ = 0 := fun χ =>
    (cancel_epi ((shiftFunctorAdd' C k 1 k' hk).app B).hom).1 ((h₁ _).trans comp_zero.symm)
  exact hψ.trans ((congrArg _ (h0 ψ)).trans comp_zero)

variable {X : ℕ → C}

/-- If all `Hom(Xᵢ⟦k⟧, Xᵢ₊ₖ₊d)` with `k ≥ 1` vanish, so do all `Hom(Bᵢ⟦k⟧, Xᵢ₊ₖ₊d)`. -/
theorem hom_shift_convolution_eq_zero {B : ℕ → C} {g : ∀ i, B i ⟶ X (i + 1)}
    {h : ∀ i, X i ⟶ B i} {δ : ∀ i, B (i + 1) ⟶ (B i)⟦(1 : ℤ)⟧} [IsIso (h 0)]
    (hT : ∀ i, Triangle.mk (g i) (h (i + 1)) (δ i) ∈ distTriang C) {d : ℕ}
    (hX : ∀ i k j : ℕ, 1 ≤ k → i + k + d = j → ∀ φ : (X i)⟦(k : ℤ)⟧ ⟶ X j, φ = 0) :
    ∀ i k j : ℕ, 1 ≤ k → i + k + d = j → ∀ φ : (B i)⟦(k : ℤ)⟧ ⟶ X j, φ = 0 := by
  intro i
  induction i with
  | zero =>
    intro k j hk hj φ
    rw [← cancel_epi ((h 0)⟦(k : ℤ)⟧' ), comp_zero]
    exact hX 0 k j hk hj _
  | succ i ih =>
    intro k j hk hj
    exact hom_shift_obj₃_eq_zero (hT i) (k' := ((k + 1 : ℕ) : ℤ)) (by simp)
      (hX (i + 1) k j hk hj) (ih (k + 1) j (by omega) (by omega))

/-- **Uniqueness of convolutions**: two Postnikov systems of one sequence are isomorphic if
`Hom(Xᵢ⟦k⟧, Xᵢ₊ₖ₊₁) = 0` for all `k ≥ 1`. -/
theorem exists_iso_convolution {f : ∀ i, X i ⟶ X (i + 1)} {B B' : ℕ → C}
    {g : ∀ i, B i ⟶ X (i + 1)} {h : ∀ i, X i ⟶ B i} {δ : ∀ i, B (i + 1) ⟶ (B i)⟦(1 : ℤ)⟧}
    {g' : ∀ i, B' i ⟶ X (i + 1)} {h' : ∀ i, X i ⟶ B' i}
    {δ' : ∀ i, B' (i + 1) ⟶ (B' i)⟦(1 : ℤ)⟧} [IsIso (h 0)] [IsIso (h' 0)]
    (hT : ∀ i, Triangle.mk (g i) (h (i + 1)) (δ i) ∈ distTriang C)
    (hT' : ∀ i, Triangle.mk (g' i) (h' (i + 1)) (δ' i) ∈ distTriang C)
    (hf : ∀ i, h i ≫ g i = f i) (hf' : ∀ i, h' i ≫ g' i = f i)
    (hX : ∀ i k j : ℕ, 1 ≤ k → i + k + 1 = j → ∀ φ : (X i)⟦(k : ℤ)⟧ ⟶ X j, φ = 0) (i : ℕ) :
    ∃ e : B i ≅ B' i, h i ≫ e.hom = h' i ∧ e.hom ≫ g' i = g i := by
  induction i with
  | zero =>
    refine ⟨(asIso (h 0)).symm ≪≫ asIso (h' 0), by simp, ?_⟩
    rw [← cancel_epi (h 0)]
    simp [hf, hf']
  | succ i ih =>
    obtain ⟨e, -, he⟩ := ih
    obtain ⟨E, -, hE₂⟩ := exists_iso_of_arrow_iso _ _ (hT i) (hT' i)
      (Arrow.isoMk e (Iso.refl (X (i + 1))) (he.trans (comp_id _).symm))
    let e' : B (i + 1) ≅ B' (i + 1) := Triangle.π₃.mapIso E
    have he' : h (i + 1) ≫ e'.hom = h' (i + 1) := by
      have h1 : h (i + 1) ≫ e'.hom = E.hom.hom₂ ≫ h' (i + 1) := E.hom.comm₂
      rw [h1, hE₂]
      exact id_comp _
    refine ⟨e', he', ?_⟩
    rw [← sub_eq_zero]
    obtain ⟨ψ, hψ⟩ : ∃ ψ : (B i)⟦(1 : ℤ)⟧ ⟶ X (i + 1 + 1),
        e'.hom ≫ g' (i + 1) - g (i + 1) = δ i ≫ ψ :=
      Triangle.yoneda_exact₃ _ (hT i) (e'.hom ≫ g' (i + 1) - g (i + 1)) (by
        change h (i + 1) ≫ (e'.hom ≫ g' (i + 1) - g (i + 1)) = 0
        rw [comp_sub, ← assoc, he', hf, hf', sub_self])
    rw [hψ, hom_shift_convolution_eq_zero hT hX i 1 (i + 1 + 1) le_rfl rfl ψ, comp_zero]

/-- **Existence of convolutions**: a sequence with vanishing composites has a Postnikov system if
`Hom(Xᵢ⟦k⟧, Xᵢ₊ₖ₊₂) = 0` for all `k ≥ 1`. -/
theorem exists_postnikovSystem (f : ∀ i, X i ⟶ X (i + 1)) (hf : ∀ i, f i ≫ f (i + 1) = 0)
    (hX : ∀ i k j : ℕ, 1 ≤ k → i + k + 2 = j → ∀ φ : (X i)⟦(k : ℤ)⟧ ⟶ X j, φ = 0) :
    ∃ (B : ℕ → C) (g : ∀ i, B i ⟶ X (i + 1)) (h : ∀ i, X i ⟶ B i)
      (δ : ∀ i, B (i + 1) ⟶ (B i)⟦(1 : ℤ)⟧), IsIso (h 0) ∧ (∀ i, h i ≫ g i = f i) ∧
        ∀ i, Triangle.mk (g i) (h (i + 1)) (δ i) ∈ distTriang C := by
  let S : ℕ → Type (max u v) := fun i =>
    { p : Σ Bi : C, (X i ⟶ Bi) × (Bi ⟶ X (i + 1)) // p.2.1 ≫ p.2.2 = f i ∧
      p.2.2 ≫ f (i + 1) = 0 ∧
      ∀ k j : ℕ, 1 ≤ k → i + k + 2 = j → ∀ φ : p.1⟦(k : ℤ)⟧ ⟶ X j, φ = 0 }
  have step : ∀ i (s : S i), ∃ (t : S (i + 1)) (δ : t.1.1 ⟶ s.1.1⟦(1 : ℤ)⟧),
      Triangle.mk s.1.2.2 t.1.2.1 δ ∈ distTriang C := by
    intro i ⟨⟨Bi, hi, gi⟩, hcomp, hzero, hvan⟩
    dsimp only at hcomp hzero hvan
    obtain ⟨B', h', δ', hd⟩ := distinguished_cocone_triangle gi
    obtain ⟨g', hg'⟩ : ∃ g' : B' ⟶ X (i + 1 + 1), f (i + 1) = h' ≫ g' :=
      Triangle.yoneda_exact₂ _ hd (f (i + 1)) hzero
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Bi⟦(1 : ℤ)⟧ ⟶ X (i + 1 + 1 + 1), g' ≫ f (i + 1 + 1) = δ' ≫ ψ :=
      Triangle.yoneda_exact₃ _ hd _ (by
        change h' ≫ g' ≫ f (i + 1 + 1) = 0
        rw [← assoc, ← hg', hf])
    exact ⟨⟨⟨B', h', g'⟩, hg'.symm, by rw [hψ, hvan 1 _ le_rfl rfl ψ, comp_zero],
      fun k j hk hj => hom_shift_obj₃_eq_zero hd (k' := ((k + 1 : ℕ) : ℤ)) (by simp)
        (hX (i + 1) k j hk hj) (hvan (k + 1) j (by omega) (by omega))⟩, δ', hd⟩
  choose next dnext hnext using step
  let s₀ : S 0 := ⟨⟨X 0, 𝟙 _, f 0⟩, id_comp _, hf 0, hX 0⟩
  let s : ∀ i, S i := fun i => Nat.rec (motive := S) s₀ (fun j sj => next j sj) i
  exact ⟨fun i => (s i).1.1, fun i => (s i).1.2.2, fun i => (s i).1.2.1, fun i => dnext i (s i),
    inferInstanceAs (IsIso (𝟙 (X 0))), fun i => (s i).2.1, fun i => hnext i (s i)⟩

end CategoryTheory.Pretriangulated
