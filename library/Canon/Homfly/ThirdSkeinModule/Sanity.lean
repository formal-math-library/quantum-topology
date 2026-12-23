/-
Tests for the third skein module of an oriented 3-manifold.
-/
import Canon.Homfly.Polynomial.Sanity
import Canon.Homfly.SkeinModule.Sanity
import Canon.Homfly.ThirdSkeinModule

/-!
# Tests for the third skein module `S₃(M)`

`Homfly.thirdSkeinModule o` is the module `Homfly.SkeinModule o`, and the classes
`Homfly.thirdSkeinModule.mk` are the classes `Homfly.SkeinModule.mk`.  The first section states
this and, in any oriented manifold, the invariance of the classes, the two families of
relations, that the classes span the module, and its universal property; it also shows that in
a manifold of another dimension than three the classes of links that are not equivalent are
different.  The second section is about the 3-sphere: the module is free on the class of the
empty link; the class of a link is its HOMFLY polynomial times the class of the trivial knot;
the classes of the trivial knot, the left-handed trefoil and the Hopf link are computed; the
trefoil is told from the trivial knot and the Hopf link from its mirror image; and the module
of `ℝ³` is the same.

In the statements `v` is `C (T 1)`, its inverse is `C (T (-1))`, and `z` is `T 1`.
-/

namespace Homfly.ThirdSkeinModuleSanity

open scoped Manifold ContDiff

open Knot LaurentPolynomial

/-! ### In any oriented manifold -/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M)

/-- The third skein module is the module `Homfly.SkeinModule`. -/
theorem thirdSkeinModule_eq : thirdSkeinModule o = SkeinModule o :=
  rfl

/-- A linear isomorphism identifies the third skein module with the module
`Homfly.SkeinModule`, and it sends the class of every link to its class
`Homfly.SkeinModule.mk`. -/
theorem exists_linearEquiv_skeinModule :
    ∃ e : thirdSkeinModule o ≃ₗ[LaurentPolynomial (LaurentPolynomial ℤ)] SkeinModule o,
      ∀ (n : ℕ) (K : Knot.Link I M n), e (thirdSkeinModule.mk o K) = SkeinModule.mk o K :=
  ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩

/-- Equivalent oriented links have the same class. -/
theorem mk_eq_of_equivalent {n : ℕ} {K K' : Knot.Link I M n} (h : K.Equivalent K') :
    thirdSkeinModule.mk o K = thirdSkeinModule.mk o K' :=
  SkeinModuleSanity.skeinModule_mk_eq_of_equivalent o h

/-- The skein relation `v⁻¹ L₊ - v L₋ = z L₀` between the classes of the links of a skein
triple. -/
theorem mk_skein {n m : ℕ} {Kp Km : Knot.Link I M n} {K0 : Knot.Link I M m}
    (h : Knot.IsSkeinTriple o Kp Km K0) :
    (C (T (-1)) : LaurentPolynomial (LaurentPolynomial ℤ)) • thirdSkeinModule.mk o Kp -
        (C (T 1) : LaurentPolynomial (LaurentPolynomial ℤ)) • thirdSkeinModule.mk o Km =
      (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) • thirdSkeinModule.mk o K0 :=
  SkeinModuleSanity.skeinModule_mk_skein o h

/-- The relation `v⁻¹ ∅ - v ∅ = z T₁` between the classes of the empty link and of a trivial
knot `T₁`. -/
theorem mk_trivialKnot (K : Knot.Link I M 0) {T₁ : Knot.Link I M 1}
    (h : Knot.IsTrivialKnot o T₁) :
    (C (T (-1)) : LaurentPolynomial (LaurentPolynomial ℤ)) • thirdSkeinModule.mk o K -
        (C (T 1) : LaurentPolynomial (LaurentPolynomial ℤ)) • thirdSkeinModule.mk o K =
      (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) • thirdSkeinModule.mk o T₁ :=
  SkeinModuleSanity.skeinModule_mk_trivialKnot o K h

/-- The classes of the oriented links span the third skein module. -/
theorem span_range_mk :
    Submodule.span (LaurentPolynomial (LaurentPolynomial ℤ))
      {x : thirdSkeinModule o | ∃ (n : ℕ) (K : Knot.Link I M n), x = thirdSkeinModule.mk o K} =
        ⊤ :=
  SkeinModuleSanity.span_range_mk o _ laurentV (T 1)

/-- The universal property: a function on the oriented links of `M` with values in a module over
`ℤ[v, v⁻¹, z, z⁻¹]` that is constant on classes of equivalent links and satisfies the relation
`v⁻¹ L₊ - v L₋ = z L₀` for the skein triples and `v⁻¹ ∅ - v ∅ = z T₁` for the trivial knots is
the composition of the classes with exactly one linear map. -/
theorem existsUnique_lift {N : Type*} [AddCommGroup N]
    [Module (LaurentPolynomial (LaurentPolynomial ℤ)) N] (g : (n : ℕ) → Knot.Link I M n → N)
    (hg : ∀ (n : ℕ) (K K' : Knot.Link I M n), K.Equivalent K' → g n K = g n K')
    (hskein : ∀ (n m : ℕ) (Kp Km : Knot.Link I M n) (K0 : Knot.Link I M m),
      Knot.IsSkeinTriple o Kp Km K0 →
        (C (T (-1)) : LaurentPolynomial (LaurentPolynomial ℤ)) • g n Kp -
            (C (T 1) : LaurentPolynomial (LaurentPolynomial ℤ)) • g n Km =
          (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) • g m K0)
    (hempty : ∀ (K : Knot.Link I M 0) (T₁ : Knot.Link I M 1), Knot.IsTrivialKnot o T₁ →
      (C (T (-1)) : LaurentPolynomial (LaurentPolynomial ℤ)) • g 0 K -
          (C (T 1) : LaurentPolynomial (LaurentPolynomial ℤ)) • g 0 K =
        (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) • g 1 T₁) :
    ∃! φ : thirdSkeinModule o →ₗ[LaurentPolynomial (LaurentPolynomial ℤ)] N,
      ∀ (n : ℕ) (K : Knot.Link I M n), φ (thirdSkeinModule.mk o K) = g n K := by
  obtain ⟨φ, hφ⟩ := SkeinModuleSanity.exists_lift o _ laurentV (T 1) g hg hskein hempty
  exact ⟨φ, hφ, fun ψ hψ => SkeinModuleSanity.lift_unique o _ laurentV (T 1) ψ φ
    fun n K => (hψ n K).trans (hφ n K).symm⟩

/-- In a manifold whose dimension is not three there are no relations: two oriented links have
the same class only if they have the same number of components and are equivalent. -/
theorem mk_eq_mk_iff_of_finrank_ne (hE : Module.finrank ℝ E ≠ 3) {n : ℕ}
    (K K' : Knot.Link I M n) :
    thirdSkeinModule.mk o K = thirdSkeinModule.mk o K' ↔ LinkClass.of K = LinkClass.of K' :=
  SkeinModuleSanity.mk_eq_mk_iff_of_finrank_ne o _ laurentV (T 1) hE K K'

end Manifold

/-! ### The 3-sphere -/

/-- The third skein module of the 3-sphere is free of rank one: it has a basis whose only
element is the class of the empty link. -/
theorem exists_basis :
    ∃ b : Module.Basis (Fin 1) (LaurentPolynomial (LaurentPolynomial ℤ))
        (thirdSkeinModule (Manifold.sphereOrientation 3)),
      b 0 = thirdSkeinModule.mk (Manifold.sphereOrientation 3) (unlink 0).toSphere :=
  SkeinModuleSanity.skeinModule_exists_basis

/-- The class of the empty link of the 3-sphere is not zero. -/
theorem mk_empty_ne_zero :
    thirdSkeinModule.mk (Manifold.sphereOrientation 3) (unlink 0).toSphere ≠ 0 :=
  SkeinModuleSanity.skeinModule_mk_empty_ne_zero

/-- In the third skein module of the 3-sphere the class of the trivial knot is `(v⁻¹ - v) z⁻¹`
times the class of the empty link. -/
theorem mk_unknot :
    thirdSkeinModule.mk (Manifold.sphereOrientation 3) unknot.toSphere =
      ((C (T (-1)) - C (T 1)) * T (-1) : LaurentPolynomial (LaurentPolynomial ℤ)) •
        thirdSkeinModule.mk (Manifold.sphereOrientation 3) (unlink 0).toSphere :=
  SkeinModuleSanity.skeinModule_mk_unknot

/-- In the third skein module of the 3-sphere the class of an oriented link with at least one
component is its HOMFLY polynomial `Homfly.polynomial`, read with `l = v` and `m = z`, times the
class of the trivial knot. -/
theorem mk_eq_polynomial_smul {n : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) :
    thirdSkeinModule.mk (Manifold.sphereOrientation 3) K =
      polynomial K • thirdSkeinModule.mk (Manifold.sphereOrientation 3) unknot.toSphere :=
  SkeinModuleSanity.mk_eq_smul_mk_unknot _ laurentV (T 1) (isUnit_T 1)
    PolynomialSanity.isHomflyPolynomial n K

/-- The skein relation `v⁻¹ L₊ - v L₋ = z L₀` in the third skein module of the 3-sphere for three
links that form a skein triple of diagrams. -/
theorem mk_skein_of_isLinkSkeinTriple {n m : ℕ}
    {Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : Diagram.IsLinkSkeinTriple Kp Km K0) :
    (C (T (-1)) : LaurentPolynomial (LaurentPolynomial ℤ)) •
          thirdSkeinModule.mk (Manifold.sphereOrientation 3) Kp -
        (C (T 1) : LaurentPolynomial (LaurentPolynomial ℤ)) •
          thirdSkeinModule.mk (Manifold.sphereOrientation 3) Km =
      (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) •
        thirdSkeinModule.mk (Manifold.sphereOrientation 3) K0 :=
  SkeinModuleSanity.skeinModule_mk_skein_of_isLinkSkeinTriple h

/-- In the third skein module of the 3-sphere the class of the standard Hopf link, whose
linking number is `-1`, is `v⁻² (v⁻¹ - v) z⁻¹ - v⁻¹ z` times the class of the trivial knot. -/
theorem mk_hopfLink :
    thirdSkeinModule.mk (Manifold.sphereOrientation 3) hopfLink.toSphere =
      (C (T (-2)) * ((C (T (-1)) - C (T 1)) * T (-1)) - C (T (-1)) * T 1 :
        LaurentPolynomial (LaurentPolynomial ℤ)) •
          thirdSkeinModule.mk (Manifold.sphereOrientation 3) unknot.toSphere :=
  SkeinModuleSanity.skeinModule_mk_hopfLink

/-- The third skein module of the 3-sphere tells the Hopf link from its mirror image: it is a
module of oriented links. -/
theorem mk_hopfLink_ne_mk_mirror :
    thirdSkeinModule.mk (Manifold.sphereOrientation 3) hopfLink.toSphere ≠
      thirdSkeinModule.mk (Manifold.sphereOrientation 3) hopfLink.mirror.toSphere :=
  SkeinModuleSanity.skeinModule_mk_hopfLink_ne_mk_mirror

/-- Three knots isotopic to the trivial knot do not form a skein triple in a coordinate ball of
the 3-sphere: the relation `v⁻¹ T₁ - v T₁ = z T₁` fails in the third skein module. -/
theorem mk_unknot_not_skein :
    (C (T (-1)) : LaurentPolynomial (LaurentPolynomial ℤ)) •
          thirdSkeinModule.mk (Manifold.sphereOrientation 3) unknot.toSphere -
        (C (T 1) : LaurentPolynomial (LaurentPolynomial ℤ)) •
          thirdSkeinModule.mk (Manifold.sphereOrientation 3) unknot.toSphere ≠
      (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) •
        thirdSkeinModule.mk (Manifold.sphereOrientation 3) unknot.toSphere := by
  intro e
  rw [← sub_smul] at e
  have := congrArg SkeinModuleSanity.evalRat
    (SkeinModuleSanity.skeinModule_smul_mk_unknot_injective e)
  simp only [SkeinModuleSanity.evalRat, map_sub, eval₂_C, eval₂_T] at this
  norm_num at this

/-- The inclusion of `ℝ³` in the 3-sphere induces a linear isomorphism of the third skein
modules, which sends the class of every link `K` of `ℝ³` to the class of `K` seen in the
3-sphere. -/
theorem exists_linearEquiv_toSphere :
    ∃ e : thirdSkeinModule (Manifold.Orientation.euclidean 3)
        ≃ₗ[LaurentPolynomial (LaurentPolynomial ℤ)]
          thirdSkeinModule (Manifold.sphereOrientation 3),
      ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
        e (thirdSkeinModule.mk (Manifold.Orientation.euclidean 3) K) =
          thirdSkeinModule.mk (Manifold.sphereOrientation 3) K.toSphere :=
  SkeinModuleSanity.skeinModule_exists_linearEquiv_toSphere

end Homfly.ThirdSkeinModuleSanity
