/-
The Day convolution extension over the graded lines: the graded modules with the exchange of
factors twisted by `q ^ (a * b)`.
-/
import Canon.CategoryTheory.Linear.DayConvolutionExtension
import Canon.Lemmas.CategoryTheory.Linear.DayConvolutionGradedLineYoneda
import Canon.Lemmas.CategoryTheory.Linear.DayConvolutionLine
import Canon.Lemmas.CategoryTheory.Linear.YonedaBraided

/-!
# The Day convolution extension over the graded lines

For a commutative ring `k` and a unit `q`, the graded lines with the braiding `q ^ (a * b)` are a
`k`-linear braided monoidal category whose braiding is not symmetric unless `q ^ 2 = 1`. Their
linear presheaves are the graded modules, and the tensor product of graded modules with the
exchange of factors twisted by `q ^ (i * j)` is the Day convolution extension of the structure
of the graded lines.

## Main results

* `CategoryTheory.Linear.GradedLine.isDayConvolutionExtension`: the graded tensor product with
  the twisted exchange is the Day convolution extension of the structure of the graded lines.
* `CategoryTheory.Linear.GradedLine.not_isDayConvolutionExtension_reverseBraiding`: for
  `q * q ≠ 1` the same tensor product with the inverse braiding is not the Day convolution
  extension.
-/

universe w

namespace CategoryTheory.Linear.GradedLine

open Opposite MonoidalCategory Limits
open scoped ExternalProduct

variable {k : Type w} [CommRing k]

/-- Over the graded lines with the braiding `q ^ (a * b)`, the tensor product of graded modules
with the exchange of factors twisted by `q ^ (i * j)` is the Day convolution extension. -/
theorem isDayConvolutionExtension (q : kˣ) : IsDayConvolutionExtension k (GradedLine q) where
  isExtension :=
    ⟨nonempty_braided_yonedaModule q, preservesColimits_tensorLeft q,
      preservesColimits_tensorRight q, dayUnit q, dayUnitElement q, exists_dayConvolution q,
      dayUnit_tensorHom q, dayUnit_associator q, dayUnit_braiding q,
      existsUnique_dayUnitElement_desc q, dayUnit_leftUnitor q, dayUnit_rightUnitor q⟩

/-- The braiding of the line of degree one with itself is the scalar `q`. -/
theorem braiding_one_one_hom (q : kˣ) :
    (β_ (⟨1⟩ : GradedLine q) ⟨1⟩).hom = (q : k) • 𝟙 ((⟨1⟩ : GradedLine q) ⊗ ⟨1⟩) := by
  refine hom_ext ?_
  change ((q ^ ((1 : ℤ) * 1) : kˣ) : k) = (q : k) * 1
  rw [mul_one, zpow_one, mul_one]

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- For `q * q ≠ 1`, the tensor product of graded modules with the inverse of the twisted
exchange as braiding is not the Day convolution extension of the structure of the graded lines:
the Yoneda embedding would send the braiding `q` of the line of degree one with itself to its
inverse. -/
theorem not_isDayConvolutionExtension_reverseBraiding {q : kˣ} (hq : q * q ≠ 1) :
    letI : BraidedCategory (LeftModule k (GradedLine q)) :=
      reverseBraiding (LeftModule k (GradedLine q))
    ¬ IsDayConvolutionExtension k (GradedLine q) := by
  intro h
  obtain ⟨B₀⟩ := nonempty_braided_yonedaModule q
  have h1 := braiding_yonedaModule_obj_eq_smul (k := k) (A := GradedLine q)
    (braiding_one_one_hom q)
  have h2 : (β_ ((yonedaModule k (GradedLine q)).obj ⟨1⟩)
      ((yonedaModule k (GradedLine q)).obj ⟨1⟩)).inv = (q : k) • 𝟙 _ := by
    let : BraidedCategory (LeftModule k (GradedLine q)) :=
      reverseBraiding (LeftModule k (GradedLine q))
    obtain ⟨⟨B⟩, -⟩ := h.isExtension
    exact braiding_yonedaModule_obj_eq_smul (k := k) (A := GradedLine q)
      (braiding_one_one_hom q)
  have h3 : ((q : k) * q) • 𝟙 ((yonedaModule k (GradedLine q)).obj ⟨1⟩ ⊗
      (yonedaModule k (GradedLine q)).obj ⟨1⟩) = (1 : k) • 𝟙 _ := by
    rw [one_smul]
    calc ((q : k) * q) • 𝟙 ((yonedaModule k (GradedLine q)).obj ⟨1⟩ ⊗
          (yonedaModule k (GradedLine q)).obj ⟨1⟩)
        = (β_ ((yonedaModule k (GradedLine q)).obj ⟨1⟩)
            ((yonedaModule k (GradedLine q)).obj ⟨1⟩)).hom ≫
          (β_ ((yonedaModule k (GradedLine q)).obj ⟨1⟩)
            ((yonedaModule k (GradedLine q)).obj ⟨1⟩)).inv := by
          rw [h1, h2, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
      _ = 𝟙 _ := Iso.hom_inv_id _
  have h4 : ((q : k) * q) • 𝟙 ((yonedaModule k (GradedLine q)).obj (⟨1⟩ ⊗ ⟨1⟩)) =
      (1 : k) • 𝟙 _ := by
    have h5 := congrArg (fun φ => δ (yonedaModule k (GradedLine q)) ⟨1⟩ ⟨1⟩ ≫ φ ≫
      μ (yonedaModule k (GradedLine q)) ⟨1⟩ ⟨1⟩) h3
    simpa only [Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Functor.Monoidal.δ_μ] using h5
  have h6 : (q : k) * q * 1 = 1 * 1 :=
    congrArg scalar (smul_id_eq_of_smul_id_yonedaModule_obj_eq h4)
  rw [mul_one, mul_one, ← Units.val_mul] at h6
  exact hq (Units.ext h6)

end CategoryTheory.Linear.GradedLine
