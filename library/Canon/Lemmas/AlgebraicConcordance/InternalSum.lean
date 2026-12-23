/-
The orthogonal sum of two abstract Seifert forms inside a module.
-/
import Canon.Knot.AlgebraicConcordanceGroup

/-!
# Orthogonal sums of abstract Seifert forms, recognised inside a module

A form on a module is isometric to the orthogonal sum of two abstract Seifert forms exactly when
the module is the direct sum of two submodules that are orthogonal to each other on both sides and
on which the form is isometric to the one and to the other.
-/

namespace AbstractSeifertForm

variable {M : Type*} [AddCommGroup M]

/-- **The orthogonal sum as an internal direct sum.**  A bilinear form on a module `M` is
isometric to `U ⊕ V` if and only if `M = M₁ ⊕ M₂` with `M₁` and `M₂` orthogonal to each other on
both sides, the form being isometric to `U` on `M₁` and to `V` on `M₂`. -/
theorem exists_isometry_add_iff (B : LinearMap.BilinForm ℤ M) (U V : AbstractSeifertForm) :
    (∃ e : M ≃ₗ[ℤ] (Fin (add U V).rank → ℤ), ∀ x y, (add U V).form (e x) (e y) = B x y) ↔
      ∃ M₁ M₂ : Submodule ℤ M, IsCompl M₁ M₂ ∧ (∀ x ∈ M₁, ∀ y ∈ M₂, B x y = 0 ∧ B y x = 0) ∧
        (∃ e : M₁ ≃ₗ[ℤ] (Fin U.rank → ℤ), ∀ x y, U.form (e x) (e y) = B x y) ∧
          ∃ e : M₂ ≃ₗ[ℤ] (Fin V.rank → ℤ), ∀ x y, V.form (e x) (e y) = B x y := by
  constructor
  · rintro ⟨e, he⟩
    let f : M ≃ₗ[ℤ] (Fin U.rank → ℤ) × (Fin V.rank → ℤ) := e ≪≫ₗ splitEquiv U.rank V.rank
    have hf (x y : M) : B x y = U.form (f x).1 (f y).1 + V.form (f x).2 (f y).2 := (he x y).symm
    have h₁ (x : LinearMap.ker (LinearMap.snd ℤ _ _ ∘ₗ f.toLinearMap)) : (f x).2 = 0 := x.2
    have h₂ (x : LinearMap.ker (LinearMap.fst ℤ _ _ ∘ₗ f.toLinearMap)) : (f x).1 = 0 := x.2
    refine ⟨LinearMap.ker (LinearMap.snd ℤ _ _ ∘ₗ f.toLinearMap),
      LinearMap.ker (LinearMap.fst ℤ _ _ ∘ₗ f.toLinearMap), ?_, ?_, ?_, ?_⟩
    · refine isCompl_iff.2 ⟨Submodule.disjoint_def.2 fun x hx hy => ?_,
        codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
      · exact f.map_eq_zero_iff.1 (Prod.ext hy hx)
      · refine Submodule.mem_sup.2 ⟨f.symm ((f x).1, 0), ?_, f.symm (0, (f x).2), ?_, ?_⟩
        · simp
        · simp
        · rw [← map_add]
          simp
    · intro x hx y hy
      rw [hf, hf, h₁ ⟨x, hx⟩, h₂ ⟨y, hy⟩]
      simp
    · refine ⟨{ LinearMap.fst ℤ _ _ ∘ₗ f.toLinearMap ∘ₗ Submodule.subtype _ with
        invFun a := ⟨f.symm (a, 0), by simp⟩
        left_inv x := Subtype.ext (f.injective (Prod.ext (by simp) (by simpa using (h₁ x).symm)))
        right_inv a := by simp }, fun x y => ?_⟩
      rw [hf, h₁ x, h₁ y]
      simp
    · refine ⟨{ LinearMap.snd ℤ _ _ ∘ₗ f.toLinearMap ∘ₗ Submodule.subtype _ with
        invFun a := ⟨f.symm (0, a), by simp⟩
        left_inv x := Subtype.ext (f.injective (Prod.ext (by simpa using (h₂ x).symm) (by simp)))
        right_inv a := by simp }, fun x y => ?_⟩
      rw [hf, h₂ x, h₂ y]
      simp
  · rintro ⟨M₁, M₂, hM, h, ⟨e₁, h₁⟩, e₂, h₂⟩
    let p := M₁.prodEquivOfIsCompl M₂ hM
    refine ⟨p.symm ≪≫ₗ e₁.prodCongr e₂ ≪≫ₗ (splitEquiv U.rank V.rank).symm, fun x y => ?_⟩
    obtain ⟨⟨x₁, x₂⟩, rfl⟩ := p.surjective x
    obtain ⟨⟨y₁, y₂⟩, rfl⟩ := p.surjective y
    have hx := h x₁ x₁.2 y₂ y₂.2
    have hy := h y₁ y₁.2 x₂ x₂.2
    simp [add, p, h₁, h₂, hx.1, hy.2]

end AbstractSeifertForm
