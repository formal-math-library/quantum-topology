import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.CategoryTheory.Preadditive.Projective.Resolution

/-!
# Extensions beyond the length of a projective resolution

If a projective resolution is zero in one positive degree, its part above is contractible, so
extensions out of the resolved object vanish from that degree on.

## Main results

* `CategoryTheory.ProjectiveResolution.subsingleton_ext_of_isZero`.
-/

universe w v u

open CategoryTheory Limits Abelian

noncomputable section

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X : C}
  (R : ProjectiveResolution X) {n : ℕ}

/-- **No extensions from a degree on where a resolution is zero.** -/
theorem subsingleton_ext_of_isZero (h : IsZero (R.complex.X (n + 1))) (Y : C) {p : ℕ}
    (hp : n + 1 ≤ p) : Subsingleton (Ext X Y p) := by
  have key : ∀ i : ℕ, ∃ (s : R.complex.X (n + i) ⟶ R.complex.X (n + i + 1))
      (s' : R.complex.X (n + i + 1) ⟶ R.complex.X (n + i + 2)),
      R.complex.d (n + i + 1) (n + i) ≫ s + s' ≫ R.complex.d (n + i + 2) (n + i + 1) = 𝟙 _ := by
    intro i
    induction i with
    | zero => exact ⟨0, 0, h.eq_of_src _ _⟩
    | succ i ih =>
      obtain ⟨s, s', hs⟩ := ih
      have hex := R.exact_succ (n + i + 1)
      have hf : (𝟙 (R.complex.X (n + i + 2)) - R.complex.d (n + i + 2) (n + i + 1) ≫ s') ≫
          R.complex.d (n + i + 2) (n + i + 1) = 0 := by
        rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, sub_eq_zero,
          ← sub_eq_of_eq_add' hs.symm, Preadditive.comp_sub, Category.comp_id,
          HomologicalComplex.d_comp_d_assoc, zero_comp, sub_zero]
      refine ⟨s', hex.liftFromProjective _ hf, ?_⟩
      have := hex.liftFromProjective_comp _ hf
      dsimp at this
      exact (congrArg (_ + ·) this).trans (add_sub_cancel _ _)
  refine subsingleton_of_forall_eq 0 fun α => ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨φ, hφ, rfl⟩ := R.extMk_surjective α _ rfl
  cases i with
  | zero =>
    obtain rfl : φ = 0 := h.eq_of_src _ _
    simp
  | succ i =>
    obtain ⟨s, s', hs⟩ := key (i + 1)
    refine (R.extMk_eq_zero_iff φ _ rfl hφ _ (show n + (i + 1) + 1 = n + 1 + (i + 1) by omega)).2 ?_
    revert φ
    rw [show n + 1 + (i + 1) = n + (i + 1) + 1 by omega]
    intro φ hφ
    exact ⟨s ≫ φ, by
      rw [← Category.assoc, eq_sub_of_add_eq hs, Preadditive.sub_comp, Category.id_comp,
        Category.assoc, hφ, comp_zero, sub_zero]⟩

end CategoryTheory.ProjectiveResolution
