/-
The stack of bundles of a reductive group on a curve from universal framed families.
-/
import Canon.ClassicalLanglands.BunDeformation
import Canon.Lemmas.ClassicalLanglands.BunG.Assembly
import Canon.Lemmas.ClassicalLanglands.BunG.Automorphism.InfinitesimalAut
import Canon.Lemmas.ClassicalLanglands.BunG.Deformation.Cohomology
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.Genus
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.Dimension

/-!
# Bundles of a reductive group on a curve

Given universal framed families on two charts, the stack of bundles of a connected reductive
group in characteristic zero on a curve of genus `g` is a smooth algebraic stack of dimension
`(g - 1) dim G` with affine diagonal, and at a bundle `E` its infinitesimal automorphisms and
deformations are `H⁰` and `H¹` of `ad E`.

## Main results

* `ClassicalLanglands.BunG.isSmooth_algebraicStack_of_universalFrames`
-/

noncomputable section

universe w₁ w₂ u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
open ClassicalLanglands.Picard (TwoChartCover)

namespace ClassicalLanglands.BunG

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [HasDerivedCategory.{w₁} X.left.Modules]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} (CommRingCat.of k))]

/-- **Universal framed families make the stack of bundles a smooth algebraic stack** of dimension
`(g - 1) dim G`, with deformations given by the cohomology of the adjoint bundle. -/
theorem isSmooth_algebraicStack_of_universalFrames (hG : HopfAlgebra.IsReductive k (A := H))
    [ConnectedSpace (PrimeSpectrum H)] (C : TwoChartCover X.hom) {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c)
    (hF : ∀ (m : ℤ) (a : ℕ), Nonempty (UniversalFrames C.toTwoChartCurve c m a)) :
    let G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))
    let p := Bun.toBase (C := X) (G := G)
    let g := Module.finrank k
      (Scheme.Modules.cohomologyModule X.hom (SheafOfModules.unit X.left.ringCatSheaf) 1)
    p.IsAlgebraicStack ∧ p.IsLocallyOfFiniteType ∧ p.HasSchematicDiagonal @IsAffineHom ∧
      p.IsSmoothOfDimension (((g : ℤ) - 1) * Module.finrank k (HopfAlgebra.PointDerivation k H)) ∧
      ∀ E : SchemeTorsor G X,
        Nonempty (TrivialDeformation (M := k) p (Bun.ofTorsor E)) ∧
        (∀ t : TrivialDeformation (M := k) p (Bun.ofTorsor E),
          ∃ e : Γ(E.adjointBundle, ⊤) ≃ t.toDeformation.infinitesimalAut,
            (∀ s, (e s).1.hom.map.hom = Bun.translateBySection t s) ∧
              ∀ s s', e (s + s') = e s * e s') ∧
        ∃ e : (n : ℕ) → DeformationClass (Fin n → k) p (Bun.ofTorsor E) ≃
            (Fin n → k) ⊗[k] Scheme.Modules.cohomologyModule X.hom E.adjointBundle 1,
          ∀ (n m : ℕ) (f : (Fin n → k) →ₗ[k] (Fin m → k))
            (d : Deformation (M := Fin n → k) p (Bun.ofTorsor E))
            (d' : Deformation (M := Fin m → k) p (Bun.ofTorsor E)),
            d'.IsPullback f d → e m d'.class = f.rTensor _ (e n d.class) := by
  intro G p g
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 ‹_›
  have : Algebra.Smooth k H := hG.1
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨h₁, h₂, h₃, h₄⟩ := isAlgebraicStack_of_universalFrames (X := X) (C := C) hc hμ hF
    (d := ((g : ℤ) - 1) * Module.finrank k (HopfAlgebra.PointDerivation k H)) fun {_ _} F i [_] [_] ↦ by
      rw [F.finrank_derivation_eq i hc hG, ← TwoChartCover.finrank_cohomology_one_unit C,
        mul_comm]
  exact ⟨h₁, h₂, h₃, h₄, fun E ↦ ⟨Bun.nonempty_trivialDeformation E,
    fun t ↦ Bun.exists_equiv_infinitesimalAut t, exists_deformationClass_equiv_cohomology X hG E⟩⟩

end ClassicalLanglands.BunG
