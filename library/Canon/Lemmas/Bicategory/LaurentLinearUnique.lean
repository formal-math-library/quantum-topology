import Canon.Lemmas.Bicategory.GradedDecategorification

/-!
# The action of Laurent polynomials is determined by the grading shift

## Main results

* `CategoryTheory.Bicategory.SplitGrothendieck.eq_laurentLinear_iff`: the split Grothendieck
  category of a graded bicategory has exactly one linear structure over the Laurent polynomials for
  which the variable acts by the grading shift.
-/

namespace CategoryTheory.Bicategory.SplitGrothendieck

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- **The linear structure over the Laurent polynomials** is the only one for which the variable
acts by the grading shift: `T • [f{t}, e] = [f{t + 1}, e]`. -/
theorem eq_laurentLinear_iff
    (L : Linear (LaurentPolynomial ℤ) (SplitGrothendieck (Shifted B))) :
    L = laurentLinear B ↔ ∀ {a b : B} (f : a ⟶ b) (t : ℤ) (e : f ⟶ f) (he : e ≫ e = e)
      (hdeg : e ∈ Grading.deg f f 0),
      (L.homModule _ _).smul (LaurentPolynomial.T 1) (classOfShiftedIdem f t e he hdeg) =
        classOfShiftedIdem f (t + 1) e he hdeg := by
  refine ⟨fun h a b f t e he hdeg => ?_, fun h => ?_⟩
  · subst h
    exact T_smul_classOfShiftedIdem f t 1 e he hdeg
  · have hφ : @Linear.toCatCenter (LaurentPolynomial ℤ) _ (SplitGrothendieck (Shifted B)) _ _ L =
        laurentToCenter B := by
      refine AddMonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) (MonoidHom.ext_mint ?_)
      refine NatTrans.ext (funext fun X => ?_)
      exact (congrArg ((L.homModule X X).smul (LaurentPolynomial.T 1)) (classOf_id _).symm).trans
        ((h (𝟙 X.as.as) 0 (𝟙 _) (Category.id_comp _) (Grading.id_mem _)).trans
          (laurentToCenter_T 1 X.as).symm)
    obtain ⟨m, h₁, h₂⟩ := L
    obtain rfl : m = (laurentLinear B).homModule := funext fun X => funext fun Y =>
      Module.ext' _ _ fun r x =>
        ((h₁ X X Y r (𝟙 X) x).trans (congrArg ((m X Y).smul r) (Category.id_comp x))).symm.trans
          (congrArg (fun φ => (φ r).app X ≫ x) hφ)
    rfl

end CategoryTheory.Bicategory.SplitGrothendieck
