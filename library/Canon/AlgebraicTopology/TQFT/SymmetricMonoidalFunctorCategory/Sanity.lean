import Canon.AlgebraicTopology.TQFT.SymmetricMonoidalFunctorCategory

open CategoryTheory Limits Opposite

noncomputable section

universe u

namespace CategoryTheory.SymmetricMonoidalInftyNCategory

open NFoldSimplicialObject

variable {n : ℕ} {C D : SpecialSegalGammaObject.{u} n}

/-- Naturality at the identity. -/
example (F : FunctorCategory C D) (E : InftyNCategory.{u} n)
    (g : (levelwiseWeakEquivalences n).Q.obj E.obj ⟶
      (levelwiseWeakEquivalences n).Q.obj F.obj.obj) :
    (F.curry E).symm (𝟙 ((levelwiseWeakEquivalences n).Q.obj E.obj) ≫ g) =
      (prodGammaHo C).map (𝟙 ((levelwiseWeakEquivalences n).Q.obj E.obj)) ≫
        (F.curry E).symm g :=
  F.curry_symm_comp (𝟙 _) g

/-- By Yoneda: uncurrying is composition with the evaluation. -/
theorem FunctorCategory.curry_symm_eq (F : FunctorCategory C D) (E : InftyNCategory.{u} n)
    (g : (levelwiseWeakEquivalences n).Q.obj E.obj ⟶
      (levelwiseWeakEquivalences n).Q.obj F.obj.obj) :
    (F.curry E).symm g = (prodGammaHo C).map g ≫ F.ev := by
  rw [← F.curry_symm_id, ← F.curry_symm_comp, Category.comp_id]

/-- `prodGammaHo` on objects is `E ↦ E × C⟨•⟩`. -/
example (E : NFoldSimplicialObject n DeltaGenerated.{u}) :
    (prodGammaHo C).obj ((levelwiseWeakEquivalences n).Q.obj E) =
      (gammaWeakEquivalences n).Q.obj (prodGamma C E) := rfl

/-- Two structures on the same `C`, `D` have isomorphic objects in `Ho`. -/
theorem FunctorCategory.nonempty_iso (F F' : FunctorCategory C D) :
    Nonempty ((levelwiseWeakEquivalences n).Q.obj F.obj.obj ≅
      (levelwiseWeakEquivalences n).Q.obj F'.obj.obj) := by
  have key : ∀ (F F' : FunctorCategory C D),
      F'.curry F.obj F.ev ≫ F.curry F'.obj F'.ev = 𝟙 _ := by
    intro F F'
    apply (F.curry F.obj).symm.injective
    rw [F.curry_symm_comp, Equiv.symm_apply_apply, F.curry_symm_id,
      ← F'.curry_symm_eq, Equiv.symm_apply_apply]
  exact ⟨⟨F'.curry F.obj F.ev, F.curry F'.obj F'.ev, key F F', key F' F⟩⟩

end CategoryTheory.SymmetricMonoidalInftyNCategory
