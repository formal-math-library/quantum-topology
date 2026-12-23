import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartPresentation
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalPresented
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalUnipotent
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Geometry.Atlas
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Geometry.Automorphism
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Stack.Basic
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure

/-!
# Bundles with fixed torus bundle on two charts form a smooth stack

For a connected reductive group, a Borel subgroup with unipotent radical `N` and a torsor `F` of
its torus with sections on two charts, `Bun_{N,F}` is a smooth algebraic stack of finite type with
affine diagonal when the lines of the positive roots have finite cohomology on the charts, of
dimension the sum of their `h¹ - h⁰`.

## Main results

* `HopfAlgebra.BorelTorus.bunFixedTorus_geometry_of_twoCharts`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry BunUnipotent BunUnipotent.Cospan PositiveGradedBialgebra

namespace HopfAlgebra.BorelTorus

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (P : BorelTorus k H X) (hH : IsReductive k H)
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}
  {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R}

include hH in
/-- `Bun_{N,F}` is presented by the cospan of the radical on two charts. -/
theorem nonempty_presentation_of_twoCharts (c : TwoCharts X C F R₀ R₁ R a₀ a₁) :
    Nonempty (Presentation (BunFixedTorus.toBase (P := P) (C := C) (F := F))
      (P.radicalCospan a₀ a₁ c.point)) := by
  classical
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hH
  have hinj := P.productHom_injective (P.injective_torus_radical hH)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hA
  exact nonempty_presentation hA hinj hr c

include hH in
/-- **`Bun_{N,F}` on two charts is a smooth stack of finite type with affine diagonal** and
unipotent automorphism groups, of dimension the sum of `h¹ - h⁰` of the lines of the positive
roots. -/
theorem bunFixedTorus_geometry_of_twoCharts (c : TwoCharts X C F R₀ R₁ R a₀ a₁)
    (hker : ∀ α ∈ P.positiveRoots, FiniteDimensional k
      (LinearMap.ker (lineDifference a₀ a₁ (c.point (Multiplicative.ofAdd α)))))
    (hcoker : ∀ α ∈ P.positiveRoots, FiniteDimensional k
      (R ⧸ LinearMap.range (lineDifference a₀ a₁ (c.point (Multiplicative.ofAdd α)))))
    (e : X → ℤ) (he : ∀ α ∈ P.positiveRoots, e α =
      (Module.finrank k (R ⧸ LinearMap.range
          (lineDifference a₀ a₁ (c.point (Multiplicative.ofAdd α)))) : ℤ) -
        Module.finrank k
          (LinearMap.ker (lineDifference a₀ a₁ (c.point (Multiplicative.ofAdd α))))) :
    let p := BunFixedTorus.toBase (P := P) (C := C) (F := F)
    p.IsAlgebraicStack ∧ p.IsLocallyOfFiniteType ∧ p.IsQuasiCompact ∧
      p.HasSchematicDiagonal @IsAffineHom ∧
      (∀ x, IsIso (p.obj x).hom → p.HasUnipotentAutomorphismGroup x) ∧
      p.IsSmoothOfDimension (∑ᶠ α ∈ P.positiveRoots, e α) := by
  obtain ⟨π⟩ := P.nonempty_presentation_of_twoCharts hH c
  have hd := P.presented_radicalCospan hH a₀ a₁ c.point hker hcoker e he
  have := BunFixedTorus.isStackInGroupoids_etale (P := P) (C := C) (F := F)
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := π.geometry hd
  exact ⟨h₁, h₂, h₃, h₄, fun x hx ↦ π.hasUnipotentAutomorphismGroup hd.1
    (fun g _ _ _ U h ↦ P.isUnipotentPoint_radicalCospan hH a₀ a₁ c.point g U h) x hx, h₅⟩

end HopfAlgebra.BorelTorus
