/-
Powers of the determinant line bundle on the moduli space of semistable bundles.
-/
import Canon.Lemmas.ComplementaryLemmas.SemistableModuli.DescentGluing
import Canon.Lemmas.FurtherProofs.BundleQuotient.Moduli
import Canon.Lemmas.FurtherProofs.BundleQuotient.TwistFormula
import Canon.Lemmas.FurtherProofs.BundleQuotient.TwistModule

/-!
# Powers of the determinant line bundle on the moduli space

A line bundle on the stack of bundles that is inverse to the determinant of cohomology of one block
of a representation has a power that comes from the moduli space of semistable bundles: the exponent
is the length of the covectors that cut out the charts of the moduli space.

## Main results

* `ComplementaryLemmas.SemistableModuli.exists_ofScheme_iso_tensorPow`
-/

noncomputable section

universe u

open CategoryTheory Limits CartesianMonoidalCategory AlgebraicGeometry BundleQuotient
open ClassicalLanglands RightComodule StatementNotions Polynomial
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)

namespace ComplementaryLemmas.SemistableModuli

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- **A power of the determinant line bundle** comes from the moduli space. -/
theorem exists_ofScheme_iso_tensorPow (D : Setting C.toTwoChartCurve H) (hD : D.DetectsSemistable)
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (hline : ∀ T T' : TwoChartTorsor H C.toTwoChartCurve k,
      ∃ F : TwoChartTorsor H C.toTwoChartCurve k[X],
        Nonempty (TwoChartTorsor.Hom (aeval (0 : k)) F T) ∧
          Nonempty (TwoChartTorsor.Hom (aeval (1 : k)) F T'))
    {T₀ : TwoChartTorsor H C.toTwoChartCurve k} {l₀ w₀} (h₀ : D.IsThetaFrame l₀ T₀ w₀) {b : ℕ}
    (hb : (Matrix.of fun i j : {i // D.block i = b} ↦ D.c i j).det = 1) {V : FDComod.{u, u} k H}
    (e : Module.Basis (Fin (Fintype.card {i // D.block i = b})) k V)
    (he : ∀ i l, D.blockCoeff b i l = HopfAlgebra.antipode k (FDComod.coeff V e l i))
    (he' : (Matrix.of (FDComod.coeff V e)).det = 1)
    {G : StackModule (Bun.toBase (C := X) (G := (Spec (.of H)).asOver (Spec (.of k))))}
    (hG : G.IsLineBundle)
    (h : Nonempty (G.tensor (Bun.normalisedDet V (Scheme.Modules.structureModule X.left)) ≅
      StackModule.const _ (Scheme.Modules.structureModule (Spec (CommRingCat.of k))))) :
    ∃ (c : Cocone (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)) ⋙ Bun.toBase))
      (N : c.pt.left.Modules), IsModuliSpace c ∧ N.IsInvertible ∧
        Nonempty (StackModule.ofScheme c.ι.app (Cocone.w c) N ≅
          (G.tensorPow D.r).pullback (ObjectProperty.ι Bun.HasSemistableAdjoint)) := by
  obtain ⟨L', _, _, g, ν, ι, _, l, A, Q, -, hν, -, -, hA, hatlas, -, -, hQ, -⟩ :=
    D.exists_quotient hD hμ hline h₀
  have := Bun.isFiberedInGroupoids_hasSemistableAdjoint H X
  obtain ⟨t, ht⟩ := exists_isBlockRatio hA hb
  obtain ⟨N, _, σ, hN, hσ, hσ'⟩ := (ht.isRatio hb).exists_isInvertible Q hatlas hν
  obtain ⟨N', l₀, l₁, hN', h₀, h₁, hl⟩ := exists_twistModule C D.m
  obtain ⟨F⟩ := nonempty_rowGenerators e he h₀ h₁ hl hG
    (nonempty_iso_detCohomologyModule hN' V e he' hG h)
  obtain ⟨i⟩ := ht.nonempty_iso hb hA hD hatlas (Q.isLineBundle_pullModule hN)
    (fun i ↦ Q.pull_mem_sections (σ i)) hσ hσ' hG F
  refine ⟨⟨Q.pt, Q.q⟩, N, hQ, hN, ?_⟩
  rw [StackModule.ofScheme_eq _ (Limits.Cocone.w ⟨Q.pt, Q.q⟩)]
  exact ⟨i⟩

end ComplementaryLemmas.SemistableModuli
