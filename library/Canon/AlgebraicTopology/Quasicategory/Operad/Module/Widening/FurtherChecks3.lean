import Canon.AlgebraicTopology.Quasicategory.Operad.Module

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed

namespace SSet

variable {C : SSet.{u}} (q : C ⟶ bmNerve.{u})

/-- The universal property of `leftModuleFamily q`: for every `p : K → RM⊗` and every
`g : LM⊗ × K → C⊗` over `BM⊗` (`q ∘ g = Pr ∘ (id × p)`), there is exactly one `f : K → LMod(C_m)⊗`
over `RM⊗` whose adjoint is `g`.
See more: Lurie, Higher Algebra, Construction 4.3.2.2.
Catalogue: qt-con-relative-infinity-operad-of-left-module-objects. -/
theorem leftModuleFamily_existsUnique {K : SSet.{u}} (p : K ⟶ rmNerve.{u})
    (g : lmNerve.{u} ⊗ K ⟶ C) (hg : g ≫ q = lmNerve.{u} ◁ p ≫ prNerveMap) :
    ∃! f : K ⟶ leftModuleFamily q,
      f ≫ pullback.snd _ _ = p ∧ uncurry (f ≫ pullback.fst _ _) = g := by
  refine ⟨pullback.lift (curry g) p ?_, ⟨pullback.lift_snd _ _ _, ?_⟩, ?_⟩
  · rw [← curry_natural_right, hg, curry_natural_left]
  · rw [pullback.lift_fst, uncurry_curry]
  · rintro f ⟨h2, h1⟩
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, ← h1, curry_uncurry]
    · rw [pullback.lift_snd, h2]

/-- The canonical bijection of HA Construction 4.3.2.2:
`Hom_{/RM⊗}(K, LMod(C_m)⊗) ≃ Hom_{/BM⊗}(LM⊗ × K, C⊗)`, `f ↦ uncurry (pr₁ ∘ f)`.
See more: Lurie, Higher Algebra, Construction 4.3.2.2.
Catalogue: qt-con-relative-infinity-operad-of-left-module-objects. -/
noncomputable def leftModuleFamilyEquiv {K : SSet.{u}} (p : K ⟶ rmNerve.{u}) :
    {f : K ⟶ leftModuleFamily q // f ≫ pullback.snd _ _ = p} ≃
      {g : lmNerve.{u} ⊗ K ⟶ C // g ≫ q = lmNerve.{u} ◁ p ≫ prNerveMap} where
  toFun f := ⟨uncurry (f.1 ≫ pullback.fst _ _), by
    rw [← uncurry_natural_right, Category.assoc, pullback.condition, ← Category.assoc, f.2,
      uncurry_natural_left, uncurry_curry]⟩
  invFun g := ⟨pullback.lift (curry g.1) p (by
      rw [← curry_natural_right, g.2, curry_natural_left]), pullback.lift_snd _ _ _⟩
  left_inv f := Subtype.ext (pullback.hom_ext (by
      simp only [pullback.lift_fst, curry_uncurry]) (by rw [pullback.lift_snd, f.2]))
  right_inv g := Subtype.ext (by simp only [pullback.lift_fst, uncurry_curry])

/-- The value of the canonical bijection: `f ↦ uncurry (pr₁ ∘ f)`.
See more: Lurie, Higher Algebra, Construction 4.3.2.2.
Catalogue: qt-con-relative-infinity-operad-of-left-module-objects. -/
theorem leftModuleFamilyEquiv_apply {K : SSet.{u}} (p : K ⟶ rmNerve.{u})
    (f : {f : K ⟶ leftModuleFamily q // f ≫ pullback.snd _ _ = p}) :
    (leftModuleFamilyEquiv q p f).1 = uncurry (f.1 ≫ pullback.fst _ _) :=
  rfl

end SSet
