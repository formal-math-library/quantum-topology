import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Idempotents split in triangulated categories with countable sums

Bökstedt–Neeman: in a pretriangulated category with countable coproducts every idempotent `e` of
an object `X` splits.  The telescope map `1 - shift ∘ e` of the sum of countably many copies of `X`
is a split monomorphism, with the left inverse that is the identity on the part `1 - e` and minus
the sum of the earlier summands on the part `e`; so the cofibre is its cokernel, and the maps given
by `e` split `e` there.  No condition on generators is needed.

See more: Stacks Project, Tag 05QW; Krause, Localization theory for triangulated categories,
arXiv:0806.1324, Remark 4.1.1.

## Main results

* `CategoryTheory.Triangulated.IdempotentSplitting.isIdempotentComplete_of_hasCoproducts`: such a
  category is idempotent complete.
-/

universe v u

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated.IdempotentSplitting

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A pretriangulated category with countable coproducts is idempotent complete. -/
theorem isIdempotentComplete_of_hasCoproducts [HasCoproductsOfShape ℕ C] :
    IsIdempotentComplete C := by
  refine ⟨fun X e he => ?_⟩
  let ι : ℕ → (X ⟶ ∐ fun _ : ℕ => X) := Sigma.ι fun _ : ℕ => X
  let φ : (∐ fun _ : ℕ => X) ⟶ ∐ fun _ : ℕ => X := Sigma.desc fun n => ι n - e ≫ ι (n + 1)
  let ψ : (∐ fun _ : ℕ => X) ⟶ ∐ fun _ : ℕ => X :=
    Sigma.desc fun n => (𝟙 X - e) ≫ ι n - e ≫ ∑ k ∈ Finset.range n, ι k
  have hee : e ≫ (𝟙 X - e) = 0 := by rw [Preadditive.comp_sub, Category.comp_id, he, sub_self]
  have hφn : ∀ n, ι n ≫ φ = ι n - e ≫ ι (n + 1) := fun n => Sigma.ι_desc _ n
  have hψn : ∀ n, ι n ≫ ψ = (𝟙 X - e) ≫ ι n - e ≫ ∑ k ∈ Finset.range n, ι k :=
    fun n => Sigma.ι_desc _ n
  have hψ : φ ≫ ψ = 𝟙 _ := Sigma.hom_ext _ _ fun n => by
    change ι n ≫ φ ≫ ψ = ι n ≫ 𝟙 _
    rw [reassoc_of% hφn n, Preadditive.sub_comp, Category.assoc, hψn n, hψn (n + 1),
      Category.comp_id, Finset.sum_range_succ]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_add, Category.id_comp,
      reassoc_of% he]
    abel
  obtain ⟨Y, j, δ, hT⟩ := distinguished_cocone_triangle φ
  have hmono : IsSplitMono φ := IsSplitMono.mk' ⟨ψ, hψ⟩
  have hj : Epi j := (Triangle.mk φ j δ).epi₂ hT (by
    have := comp_distTriang_mor_zero₃₁ _ hT
    exact (cancel_mono (φ⟦(1 : ℤ)⟧' )).1 (this.trans zero_comp.symm))
  have hleg : ∀ n, ι n ≫ j = e ≫ ι (n + 1) ≫ j := fun n => by
    have h : φ ≫ j = 0 := comp_distTriang_mor_zero₁₂ _ hT
    have := congrArg (ι n ≫ ·) h
    simp only [reassoc_of% hφn n, Preadditive.sub_comp, Category.assoc, comp_zero,
      sub_eq_zero] at this
    exact this
  have hfix : ∀ n, e ≫ ι n ≫ j = ι n ≫ j := fun n => by rw [hleg n, reassoc_of% he]
  have hall : ∀ n, ι n ≫ j = ι 0 ≫ j := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [← hfix, ← hleg n, ih]
  have hd : ∀ n, ι n ≫ (Sigma.desc fun _ => e : (∐ fun _ : ℕ => X) ⟶ X) = e :=
    fun n => Sigma.ι_desc _ n
  obtain ⟨s, hs⟩ : ∃ s : Y ⟶ X, (Sigma.desc fun _ => e) = j ≫ s :=
    Triangle.yoneda_exact₂ _ hT _ (Sigma.hom_ext _ _ fun n => by
      change ι n ≫ φ ≫ _ = ι n ≫ 0
      rw [reassoc_of% hφn n, Preadditive.sub_comp, Category.assoc, hd, hd, he, sub_self,
        comp_zero])
  have hs' : ∀ n, ι n ≫ j ≫ s = e := fun n =>
    (congrArg (ι n ≫ ·) hs).symm.trans (hd n)
  refine ⟨Y, s, ι 0 ≫ j, (cancel_epi j).1 (Sigma.hom_ext _ _ fun n => ?_), ?_⟩
  · change ι n ≫ j ≫ s ≫ ι 0 ≫ j = ι n ≫ j ≫ 𝟙 Y
    rw [reassoc_of% hs' n, hfix 0, Category.comp_id, hall n]
  · exact (Category.assoc _ _ _).trans (hs' 0)

end CategoryTheory.Triangulated.IdempotentSplitting
