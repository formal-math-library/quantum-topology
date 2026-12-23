import Canon.CategoryTheory.Monoidal.Symmetric.LieObject
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

universe u

namespace LieObjectAgreement

open CategoryTheory MonoidalCategory

/-- For a purely even super vector space (`L₁ = 0`), with the module `LieSuperalgebra` over a
field `k`, a bilinear map `b` is the bracket of a Lie superalgebra structure on `(L, 𝓛)` iff
`x ⊗ y ↦ b x y` is the bracket of a Lie algebra object `LieObj` on `L` in `Vec = ModuleCat k`,
the full subcategory of purely even objects of sVec (on which `c(x ⊗ y) = y ⊗ x`). The explicit
axioms of `LieSuperalgebra` are the unfolding of `β ∘ (id + (12)) = 0` and
`β ∘ (β ⊗ id) ∘ (id + (123) + (132)) = 0`; no `[x, x] = 0` or `[x, [x, x]] = 0` axiom is
imposed in characteristic `2` or `3`, following the source, and none is needed here.
Module: `Canon.CategoryTheory.Monoidal.Symmetric.LieObject`.
See more: EGNO, Tensor categories, Exercise 9.9.7(iii).
Catalogue: qt-def-lie-superalgebra. -/
theorem lieSuperalgebra_iff_lieObj_of_odd_eq_bot {k : Type u} [Field k] {L : Type u}
    [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L} [DirectSum.Decomposition 𝓛]
    (h1 : 𝓛 1 = ⊥) (b : L →ₗ[k] L →ₗ[k] L) :
    (∃ S : LieSuperalgebra 𝓛, S.bracket = b) ↔
      ∃ h : LieObj (ModuleCat.of k L), h.bracket = ModuleCat.ofHom (TensorProduct.lift b) := by
  have hz : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  have h0 : ∀ x : L, x ∈ 𝓛 0 := by
    refine DirectSum.Decomposition.inductionOn 𝓛 (Submodule.zero_mem _) (fun {i} m => ?_)
      (fun _ _ => Submodule.add_mem _)
    rcases hz i with rfl | rfl
    · exact m.2
    · obtain ⟨x, hx⟩ := m
      rw [h1, Submodule.mem_bot] at hx
      subst hx
      exact Submodule.zero_mem _
  have hom : ∀ (i : ZMod 2) (x : L), x ∈ 𝓛 i → i = 0 ∨ x = 0 := by
    intro i x hx
    rcases hz i with rfl | rfl
    · exact Or.inl rfl
    · rw [h1, Submodule.mem_bot] at hx
      exact Or.inr hx
  constructor
  · rintro ⟨S, rfl⟩
    have hs : ∀ x y : L, S.bracket x y + S.bracket y x = 0 := fun x y => by
      rw [S.skew 0 0 x y (h0 x) (h0 y)]
      simp
    have hj : ∀ x y z : L, S.bracket (S.bracket x y) z + S.bracket (S.bracket y z) x +
        S.bracket (S.bracket z x) y = 0 := fun x y z => by
      have := S.jacobi 0 0 0 x y z (h0 x) (h0 y) (h0 z)
      simpa using this
    refine ⟨{ bracket := ModuleCat.ofHom (TensorProduct.lift S.bracket)
              skew := ?_
              jacobi := ?_ }, rfl⟩
    · rw [Preadditive.add_comp, Category.id_comp]
      refine ModuleCat.MonoidalCategory.tensor_ext fun (x y : L) => ?_
      change S.bracket x y + S.bracket y x = 0
      exact hs x y
    · rw [Preadditive.add_comp, Preadditive.add_comp, Category.id_comp]
      refine ModuleCat.MonoidalCategory.tensor_ext₃' fun (x y z : L) => ?_
      change S.bracket (S.bracket x y) z + S.bracket (S.bracket y z) x +
        S.bracket (S.bracket z x) y = 0
      exact hj x y z
  · rintro ⟨h, hb⟩
    have hs : ∀ x y : L, b x y + b y x = 0 := fun x y => by
      have e := h.skew
      rw [Preadditive.add_comp, Category.id_comp] at e
      have := congrArg (fun f : _ ⟶ ModuleCat.of k L => f.hom (x ⊗ₜ[k] y)) e
      change h.bracket.hom (x ⊗ₜ[k] y) + h.bracket.hom (y ⊗ₜ[k] x) = 0 at this
      rw [hb] at this
      exact this
    have hj : ∀ x y z : L, b (b x y) z + b (b y z) x + b (b z x) y = 0 := fun x y z => by
      have e := h.jacobi
      rw [Preadditive.add_comp, Preadditive.add_comp, Category.id_comp] at e
      have := congrArg (fun f : _ ⟶ ModuleCat.of k L => f.hom ((x ⊗ₜ[k] y) ⊗ₜ[k] z)) e
      change h.bracket.hom (h.bracket.hom (x ⊗ₜ[k] y) ⊗ₜ[k] z) +
        h.bracket.hom (h.bracket.hom (y ⊗ₜ[k] z) ⊗ₜ[k] x) +
          h.bracket.hom (h.bracket.hom (z ⊗ₜ[k] x) ⊗ₜ[k] y) = 0 at this
      rw [hb] at this
      exact this
    refine ⟨⟨b, fun i j x y hx hy => ?_, fun i j x y hx hy => ?_,
      fun i j l x y z hx hy hz' => ?_⟩, rfl⟩
    · rcases hom i x hx with rfl | rfl
      · rcases hom j y hy with rfl | rfl
        · simpa using h0 (b x y)
        · simp
      · simp
    · rcases hom i x hx with rfl | rfl
      · rcases hom j y hy with rfl | rfl
        · simpa [eq_neg_iff_add_eq_zero] using hs x y
        · simp
      · simp
    · rcases hom i x hx with rfl | rfl
      · rcases hom j y hy with rfl | rfl
        · rcases hom l z hz' with rfl | rfl
          · simpa using hj x y z
          · simp
        · simp
      · simp

end LieObjectAgreement
