/-
The Day convolution extension over the linear category with one object: the tensor product of
modules.
-/
import Canon.CategoryTheory.Linear.DayConvolutionExtension
import Canon.Lemmas.CategoryTheory.Linear.DayConvolutionLine
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts

/-!
# The Day convolution extension over the one-object linear category

For a commutative ring `k`, the tensor product of `k`-modules with the exchange of factors is
the Day convolution extension of the structure of the `k`-linear category `Line k` with one
object.

## Main results

* `CategoryTheory.Linear.Line.isDayConvolutionExtension`: the tensor product of modules is the
  Day convolution extension of the structure of `Line k`.
* `CategoryTheory.Linear.Line.not_isDayConvolutionExtension_coprod`: the direct sum of modules is
  a symmetric monoidal structure on the presheaves that is not the Day convolution extension.
-/

universe w

namespace CategoryTheory.Linear.Line

open Opposite MonoidalCategory Limits
open scoped ExternalProduct

variable {k : Type w} [CommRing k]

/-- Over the one-object category with endomorphisms `k`, the tensor product of `k`-modules with
the exchange of factors is the Day convolution extension. -/
theorem isDayConvolutionExtension : IsDayConvolutionExtension k (Line k) where
  isExtension :=
    ⟨nonempty_braided_yonedaModule k, preservesColimits_tensorLeft k,
      preservesColimits_tensorRight k, dayUnit k, dayUnitElement k, exists_dayConvolution k,
      dayUnit_tensorHom k, dayUnit_associator k, dayUnit_braiding k,
      existsUnique_dayUnitElement_desc k, dayUnit_leftUnitor k, dayUnit_rightUnitor k⟩

/-- The direct sum of modules, with the zero module as unit and the exchange of summands as
braiding, is a symmetric monoidal structure on the presheaves on the one-object category that is
not the Day convolution extension, over a nontrivial ring: its unit is initial, so it has no
universal element. -/
theorem not_isDayConvolutionExtension_coprod [Nontrivial k] :
    letI := monoidalOfHasFiniteCoproducts (LeftModule k (Line k))
    letI : BraidedCategory (LeftModule k (Line k)) :=
      (symmetricOfHasFiniteCoproducts (LeftModule k (Line k))).toBraidedCategory
    ¬ IsDayConvolutionExtension k (Line k) := by
  let := monoidalOfHasFiniteCoproducts (LeftModule k (Line k))
  let : BraidedCategory (LeftModule k (Line k)) :=
    (symmetricOfHasFiniteCoproducts (LeftModule k (Line k))).toBraidedCategory
  intro h
  obtain ⟨-, -, -, η, u, -, -, -, -, hu, -, -⟩ := h.isExtension
  obtain ⟨β₁, h₁, -⟩ := hu ((const k).obj (𝟙_ (ModuleCat.{w} k))) (𝟙 _)
  obtain ⟨β₂, h₂, -⟩ := hu ((const k).obj (𝟙_ (ModuleCat.{w} k))) 0
  have e : β₁ = β₂ := initialIsInitial.hom_ext β₁ β₂
  rw [e, h₂] at h₁
  have h3 := congrArg (fun φ : 𝟙_ (ModuleCat.{w} k) ⟶ 𝟙_ (ModuleCat.{w} k) => φ.hom (1 : k)) h₁
  exact zero_ne_one (α := k) h3

end CategoryTheory.Linear.Line
