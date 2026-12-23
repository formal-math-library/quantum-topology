/-
The passage between the Artin and the two-generator presentation of the figure-eight group.
-/
import Canon.Lemmas.APolynomial.FigureEight

/-!
# Two generators of the group of the figure-eight knot

* `Knot.FigureEightHolonomy.ofTwoGenerator_comp_toTwoGenerator`: passing to the two-generator
  presentation is undone by `APolynomial.FigureEightArtin.ofTwoGenerator`.
-/

open FigureEightPresentation

namespace Knot.FigureEightHolonomy

/-- The passage to two generators has a left inverse. -/
theorem ofTwoGenerator_comp_toTwoGenerator (g : APolynomial.FigureEightArtin.ArtinGrp) :
    APolynomial.FigureEightArtin.ofTwoGenerator (APolynomial.FigureEightArtin.toTwoGenerator g) =
      g := by
  refine DFunLike.congr_fun (?_ : (APolynomial.FigureEightArtin.ofTwoGenerator).comp
    APolynomial.FigureEightArtin.toTwoGenerator = MonoidHom.id _) g
  open APolynomial.FigureEightArtin in
  have hz : (ofTwoGenerator.comp toTwoGenerator) (PresentedGroup.of 0) = PresentedGroup.of 0 := by
    rw [MonoidHom.comp_apply, toTwoGenerator_of_zero, ofTwoGenerator_a]
  open APolynomial.FigureEightArtin in
  have h2 : (ofTwoGenerator.comp toTwoGenerator) (PresentedGroup.of 2) = PresentedGroup.of 2 := by
    have h0 := two_generator_relation
    rw [MonoidHom.comp_apply, toTwoGenerator_apply, PresentedGroup.toGroup.of]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_mul, map_inv,
      ofTwoGenerator_a]
    rw [ofTwoGenerator_apply b, lift_b]
    generalize (PresentedGroup.of 0 : ArtinGrp) = x at h0 ⊢
    generalize (PresentedGroup.of 2 : ArtinGrp) = z at h0 ⊢
    have key : ∀ d : ArtinGrp, d * z * d⁻¹ = x → d = z⁻¹ * x * z * x⁻¹ →
        (x⁻¹ * (d * x * d⁻¹) * x * (d * x * d⁻¹)⁻¹)⁻¹ * x *
          (x⁻¹ * (d * x * d⁻¹) * x * (d * x * d⁻¹)⁻¹)⁻¹⁻¹ = z := by
      rintro d rfl hd
      have e : (d * z * d⁻¹)⁻¹ * (d * (d * z * d⁻¹) * d⁻¹) * (d * z * d⁻¹) *
          (d * (d * z * d⁻¹) * d⁻¹)⁻¹ = d := by
        calc _ = d * (z⁻¹ * (d * z * d⁻¹) * z * (d * z * d⁻¹)⁻¹) * d⁻¹ := by group
          _ = d := by rw [← hd]; group
      rw [e]
      group
    refine key _ ?_ rfl
    calc z⁻¹ * x * z * x⁻¹ * z * (z⁻¹ * x * z * x⁻¹)⁻¹
        = (z⁻¹ * x * z * x⁻¹ * z * x) * (z⁻¹ * x⁻¹ * z) := by group
      _ = (x * z⁻¹ * x * z) * (z⁻¹ * x⁻¹ * z) := by rw [h0]
      _ = x := by group
  refine PresentedGroup.ext fun i => ?_
  fin_cases i
  · exact hz
  · show (APolynomial.FigureEightArtin.ofTwoGenerator.comp
      APolynomial.FigureEightArtin.toTwoGenerator) (PresentedGroup.of 1) = PresentedGroup.of 1
    rw [APolynomial.FigureEightArtin.of_one_eq, map_mul, map_mul, map_inv, hz, h2]
  · exact h2

end Knot.FigureEightHolonomy
