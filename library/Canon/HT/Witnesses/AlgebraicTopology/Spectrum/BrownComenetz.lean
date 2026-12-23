import Canon.AlgebraicTopology.Spectrum.BrownComenetz
import Canon.AlgebraicTopology.Spectrum.BrownComenetz.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

open CategoryTheory MonoidalCategory Opposite

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.BrownComenetz

/-- `π_0 X = Hom(ℤ, X) ≅ X`, evaluation at `1`. -/
def homotopyZeroEquiv (X : ModuleCat.{0} ℤ) : (𝟙_ (ModuleCat.{0} ℤ) ⟶ X) ≃+ X where
  toFun x := x.hom (1 : ℤ)
  invFun m := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ X m)
  left_inv x := by
    ext
    exact LinearMap.toSpanSingleton_apply_one ℤ X (x.hom 1)
  right_inv m := by
    exact LinearMap.toSpanSingleton_apply_one ℤ X m
  map_add' x y := rfl

/-- The Brown–Comenetz dual of `ℤ` in abelian groups: `I = ℚ/ℤ`, with `[X, ℚ/ℤ] ≅ Hom(X, ℚ/ℤ)`
`= Hom(π_0 X, ℚ/ℤ)`, the character of `g : X → ℚ/ℤ` at `x : ℤ → X` being `g (x 1)`.
This is the torsion dual `X ↦ Hom(X, ℚ/ℤ)` of Schwede, Symmetric spectra, Example 5.20, read in
the heart `Ab` of the source's stable homotopy category. -/
def ratModIntDual : BrownComenetzDual (ModuleCat.{0} ℤ) where
  obj := ModuleCat.of ℤ (AddCircle (1 : ℚ))
  equiv X :=
    { toFun g := g.hom.toAddMonoidHom.comp (homotopyZeroEquiv X).toAddMonoidHom
      invFun c := ModuleCat.ofHom
        { toFun m := c ((homotopyZeroEquiv X).symm m)
          map_add' m m' := by rw [map_add, map_add]
          map_smul' n m := by
            have h := map_intCast_smul (c.comp (homotopyZeroEquiv X).symm.toAddMonoidHom) ℤ ℤ n m
            simp only [Int.cast_id] at h
            exact h }
      left_inv g := by
        ext m
        change g.hom ((homotopyZeroEquiv X) ((homotopyZeroEquiv X).symm m)) = g.hom m
        rw [AddEquiv.apply_symm_apply]
      right_inv c := by
        ext x
        change c ((homotopyZeroEquiv X).symm ((homotopyZeroEquiv X) x)) = c x
        rw [AddEquiv.symm_apply_apply]
      map_add' g g' := rfl }
  equiv_comp f g x := rfl

/-- The model is not degenerate: its object is `ℚ/ℤ`. -/
theorem ratModIntDual_obj : ratModIntDual.obj = ModuleCat.of ℤ (AddCircle (1 : ℚ)) :=
  rfl

/-- In abelian groups `π_0 𝕊 = End(ℤ)` is free on the identity. -/
theorem bijective_zmultiplesHom_unit :
    Function.Bijective (zmultiplesHom (𝟙_ (ModuleCat.{0} ℤ) ⟶ 𝟙_ (ModuleCat.{0} ℤ))
      (𝟙 (𝟙_ (ModuleCat.{0} ℤ)))) := by
  refine ⟨fun m n h => ?_, fun x => ⟨x.hom (1 : ℤ), ?_⟩⟩
  · have h1 := congr_arg (fun φ : 𝟙_ (ModuleCat.{0} ℤ) ⟶ 𝟙_ (ModuleCat.{0} ℤ) => φ.hom 1) h
    simpa using h1
  · ext
    simp

/-- Test in the model: `π_0 I(𝕊) = ℚ/ℤ`. -/
theorem bijective_homotopyZero_ratModIntDual_sphere :
    Function.Bijective fun φ : 𝟙_ (ModuleCat.{0} ℤ) ⟶ ratModIntDual.dual.obj (op (𝟙_ _)) =>
      ratModIntDual.equiv (𝟙_ _) ((ρ_ (𝟙_ (ModuleCat.{0} ℤ))).inv ≫
        MonoidalClosed.uncurry (φ : 𝟙_ _ ⟶ (ihom (𝟙_ _)).obj ratModIntDual.obj))
        (𝟙 (𝟙_ (ModuleCat.{0} ℤ))) :=
  ratModIntDual.bijective_homotopyZero_dual_sphere bijective_zmultiplesHom_unit

end HT.Witnesses.AlgebraicTopology.Spectrum.BrownComenetz
