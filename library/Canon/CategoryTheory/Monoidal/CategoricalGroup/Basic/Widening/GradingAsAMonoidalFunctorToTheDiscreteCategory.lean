import Canon.CategoryTheory.Monoidal.CategoricalGroup.Basic

universe w u

namespace CategoryTheory.GradingAsAMonoidalFunctor

/-- For a group `G` in any universe and a small monoidal category `C`: the gradings of `C` by `G`
are in bijection with the pairs of a functor `C ⥤ Discrete G` and a strong monoidal structure on it,
by a bijection that keeps the underlying functor.
Catalogue: qt-def-grading-of-a-monoidal-category-by-a-group. -/
theorem exists_equiv_sigma_monoidal (G : Type w) [Group G] (C : Type u) [SmallCategory C]
    [MonoidalCategory C] :
    ∃ e : MonoidalCategory.GradingFunctor G C ≃ (Σ F : C ⥤ Discrete G, F.Monoidal),
      ∀ d, (e d).1 = d.toFunctor :=
  ⟨{ toFun := fun d => ⟨d.toFunctor, d.monoidal⟩
     invFun := fun p => ⟨p.1, p.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => rfl⟩

end CategoryTheory.GradingAsAMonoidalFunctor
