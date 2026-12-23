import Canon.CategoryTheory.Triangulated.TodaBracket

universe v u

namespace CategoryTheory

open Category Limits

namespace Pretriangulated

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [Preadditive C] {W X Y Z : C}

section Bracket

variable [HasZeroObject C] [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

/-- The Toda bracket `⟨α, β, γ⟩` is nonempty if and only if `β ≫ α = 0` and `γ ≫ β = 0`.

See more: Schwede, Symmetric spectra, Construction IV.2.1.
Catalogue: ht-con-toda-bracket-2. -/
theorem todaBracket_nonempty_iff (α : Y ⟶ Z) (β : X ⟶ Y) (γ : W ⟶ X) :
    (todaBracket α β γ).Nonempty ↔ β ≫ α = 0 ∧ γ ≫ β = 0 := by
  constructor
  · rintro ⟨t, E, i, p, hT, a, c, ha, hc, -⟩
    have h₁ : β ≫ i = 0 := comp_distTriang_mor_zero₁₂ _ hT
    have h₃ : p ≫ β⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
    refine ⟨by rw [← ha, ← assoc, h₁, zero_comp], ?_⟩
    apply (shiftFunctor C (1 : ℤ)).map_injective
    rw [Functor.map_comp, Functor.map_zero, ← hc, assoc, h₃, comp_zero]
  · rintro ⟨h₁, h₂⟩
    obtain ⟨E, i, p, hT⟩ := distinguished_cocone_triangle β
    obtain ⟨a, ha⟩ := Triangle.yoneda_exact₂ _ hT α h₁
    have h₃ : γ⟦(1 : ℤ)⟧' ≫ β⟦(1 : ℤ)⟧' = 0 := by
      rw [← Functor.map_comp, h₂, Functor.map_zero]
    obtain ⟨c, hc⟩ := Triangle.coyoneda_exact₁ _ hT (γ⟦(1 : ℤ)⟧') h₃
    exact ⟨c ≫ a, E, i, p, hT, a, c, ha.symm, hc.symm, rfl⟩

/-- Membership in `⟨α, β, γ⟩` may be tested on any one distinguished triangle `(β, i, p)`:
`t` lies in the bracket iff `t = c ≫ a` with `i ≫ a = α` and `c ≫ p = γ⟦1⟧'`.

See more: Schwede, Symmetric spectra, Construction IV.2.1.
Catalogue: ht-con-toda-bracket-2. -/
theorem mem_todaBracket_iff_of_distTriang (α : Y ⟶ Z) (β : X ⟶ Y) (γ : W ⟶ X) {E : C}
    (i : Y ⟶ E) (p : E ⟶ X⟦(1 : ℤ)⟧) (hT : Triangle.mk β i p ∈ distTriang C)
    (t : W⟦(1 : ℤ)⟧ ⟶ Z) :
    t ∈ todaBracket α β γ ↔
      ∃ (a : E ⟶ Z) (c : W⟦(1 : ℤ)⟧ ⟶ E), i ≫ a = α ∧ c ≫ p = γ⟦(1 : ℤ)⟧' ∧ t = c ≫ a := by
  constructor
  · rintro ⟨E', i', p', hT', a', c', ha, hc, rfl⟩
    obtain ⟨φ, ψ, hψφ, h₂, h₃⟩ : ∃ (φ : E ⟶ E') (ψ : E' ⟶ E),
        ψ ≫ φ = 𝟙 E' ∧ i ≫ φ = i' ∧ ψ ≫ p = p' := by
      let e := isoTriangleOfIso₁₂ _ _ hT hT' (Iso.refl X) (Iso.refl Y)
        ((comp_id β).trans (id_comp β).symm)
      have h₂ : i ≫ e.hom.hom₃ = 𝟙 Y ≫ i' := e.hom.comm₂
      have h₃ : p' ≫ (𝟙 X)⟦(1 : ℤ)⟧' = e.inv.hom₃ ≫ p := e.inv.comm₃
      refine ⟨e.hom.hom₃, e.inv.hom₃, e.inv_hom_id_triangle_hom₃, ?_, ?_⟩
      · exact h₂.trans (id_comp i')
      · exact h₃.symm.trans
          (by rw [Functor.map_id, comp_id] : p' ≫ (𝟙 X)⟦(1 : ℤ)⟧' = p')
    refine ⟨φ ≫ a', c' ≫ ψ, ?_, ?_, ?_⟩
    · rw [← assoc, h₂, ha]
    · rw [assoc, h₃, hc]
    · rw [assoc, ← assoc ψ, hψφ, id_comp]
  · rintro ⟨a, c, ha, hc, rfl⟩
    exact ⟨E, i, p, hT, a, c, ha, hc, rfl⟩

/-- For a distinguished triangle `X --f--> Y --g--> Z --h--> X⟦1⟧`, the Toda bracket
`⟨h, g, f⟩ ⊆ (X⟦1⟧ ⟶ X⟦1⟧)` contains `-𝟙`.

See more: Schwede, Symmetric spectra, Construction IV.2.1.
Catalogue: ht-con-toda-bracket-2. -/
theorem neg_id_mem_todaBracket_of_distTriang (T : Triangle C) (hT : T ∈ distTriang C) :
    -𝟙 (T.obj₁⟦(1 : ℤ)⟧) ∈ todaBracket T.mor₃ T.mor₂ T.mor₁ :=
  ⟨_, T.mor₃, -T.mor₁⟦(1 : ℤ)⟧', rot_of_distTriang _ hT, 𝟙 _, -𝟙 _, comp_id _,
    by simp only [Preadditive.comp_neg, Preadditive.neg_comp, id_comp, neg_neg],
    by simp only [comp_id]⟩

/-- The degenerate bracket `⟨0, 𝟙 X, 0⟩` is `{0}`: the cone of an identity is zero.

See more: Schwede, Symmetric spectra, Construction IV.2.1.
Catalogue: ht-con-toda-bracket-2. -/
theorem todaBracket_zero_id_zero :
    todaBracket (0 : X ⟶ Z) (𝟙 X) (0 : W ⟶ X) = {0} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩
  · exact ⟨_, _, _, contractible_distinguished X, 0, 0, comp_zero,
      by simp only [comp_zero, Functor.map_zero], by simp only [comp_zero]⟩
  · rintro t ⟨E, i, p, hT, a, c, -, -, rfl⟩
    have hE : IsZero E := Triangle.isZero₃_of_isIso₁ _ hT (inferInstanceAs (IsIso (𝟙 X)))
    rw [hE.eq_of_src a 0, comp_zero]

end Bracket

section Indeterminacy

/-- The indeterminacy subgroup of `⟨𝟙 Y, β, γ⟩` is the whole group `W⟦1⟧ ⟶ Y`.

See more: Schwede, Symmetric spectra, Prop. IV.2.3 (i).
Catalogue: ht-con-toda-bracket-2. -/
theorem todaBracketIndeterminacy_id_left (γ : W ⟶ X) :
    todaBracketIndeterminacy (𝟙 Y) γ = ⊤ :=
  eq_top_iff.2 fun t _ => AddSubgroup.mem_sup_left ⟨t, comp_id t⟩

/-- The indeterminacy subgroup of `⟨α, β, 𝟙 X⟩` is the whole group `X⟦1⟧ ⟶ Z`.

See more: Schwede, Symmetric spectra, Prop. IV.2.3 (i).
Catalogue: ht-con-toda-bracket-2. -/
theorem todaBracketIndeterminacy_id_right (α : Y ⟶ Z) :
    todaBracketIndeterminacy α (𝟙 X) = ⊤ :=
  eq_top_iff.2 fun t _ => AddSubgroup.mem_sup_right
    ⟨t, show (𝟙 X)⟦(1 : ℤ)⟧' ≫ t = t by simp only [Functor.map_id, id_comp]⟩

end Indeterminacy

end Pretriangulated

end CategoryTheory
