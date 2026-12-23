/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.GrassmannianWords
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.WordPencil

/-!
# A projective line in the affine Grassmannian

The projective line of bundles glued by words lies in the affine Grassmannian of the curve.  So line
bundles on the affine Grassmannian have a degree, and the inverse image of the root of determinant
bundles has degree `1` or `-1`.

## Main results

* `ClassicalLanglands.CurveGrassmannian.exists_line`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra TensorProduct StatementNotions Supplements
open ClassicalLanglands.BunG HopfAlgebra.CellDatum StackVerlinde.Bridge
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ClassicalLanglands.CurveGrassmannian

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum ℂ H ι X Y)
  {Z : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve Z.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ Z}

/-- The base of a glued bundle in the affine Grassmannian. -/
def gluedTest {C : TwoChartCover Z.hom} (hC : C.U₀ = puncture x) {R : Type} [CommRing R]
    [Algebra ℂ R] (g : Points ℂ H (R ⊗[ℂ] C.toTwoChartCurve.A)) :
    (toBun ⋙ Bun.toBase).obj (glued hC g) ≅ (Spec (.of R)).asOver (Spec (.of ℂ)) :=
  gluedBase g

variable {D} in
theorem hasLineDegree_pullback {C : TwoChartCover Z.hom} (hC : C.U₀ = puncture x)
    {E : C.toTwoChartCurve.Disc} {i : ι}
    {L : StackModule (Bun.toBase (C := Z) (G := (Spec (.of H)).asOver (Spec (.of ℂ))))} {n : ℤ}
    (h : HasLineExponent D E i L n) {p z : C.toTwoChartCurve.A}
    (hpz : IsDualPair (fun _ : Unit => E.exp) () p z)
    {δ : Points ℂ H (TorusFunctions Unit ⊗[ℂ] C.toTwoChartCurve.A₁)}
    (h₀ : C.toTwoChartCurve.Carries 1 1 (paramMap H _ pencilMap₀ (D.word (pencilWord i p [])))
      (D.word (pencilTorusWord i p)))
    (h₁ : C.toTwoChartCurve.Carries 1 δ
      (paramMap H _ pencilMap₁ (D.word (pencilWord i p [(D.opp i, z)])))
      (D.word (pencilTorusWord i p))) :
    StackModule.HasLineDegree (gluedHom hC _ h₀) (gluedHom hC _ h₁) (gluedTest hC _)
      (L.pullback toBun) (-n) :=
  StackModule.hasLineDegree_pullback_iff.2 (h.hasLineDegree hpz h₀ h₁)

/-- **A projective line in the affine Grassmannian** on which the inverse images of line bundles on
the stack of bundles have the negatives of their exponents as degrees. -/
theorem exists_line {C : TwoChartCover Z.hom} (hC : C.U₀ = puncture x) (E : C.toTwoChartCurve.Disc)
    (i : ι) : ∃ (d z₀ z₁ : CurveGrassmannian x ((Spec (.of H)).asOver (Spec (.of ℂ)))) (a : d ⟶ z₀)
      (b : d ⟶ z₁) (_ : (toBun ⋙ Bun.toBase).obj z₀ ≅
        (Spec (.of (MvPolynomial Unit ℂ))).asOver (Spec (.of ℂ)))
      (_ : (toBun ⋙ Bun.toBase).obj z₁ ≅ (Spec (.of (MvPolynomial Unit ℂ))).asOver (Spec (.of ℂ)))
      (e : (toBun ⋙ Bun.toBase).obj d ≅ (Spec (.of (TorusFunctions Unit))).asOver (Spec (.of ℂ))),
      ∀ L n, HasLineExponent D E i L n →
        StackModule.HasLineDegree a b e (L.pullback toBun) (-n) := by
  obtain ⟨p, z, hpz⟩ := exists_isDualPair E
  obtain ⟨δ, hδ⟩ := exists_carries_pencilWord (D := D) E hpz i
  have h₀ : C.toTwoChartCurve.Carries 1 1 (paramMap H _ pencilMap₀ (D.word (pencilWord i p [])))
      (D.word (pencilTorusWord i p)) := TwoChartCurve.carries_one (by
    rw [paramMap, map_word]
    exact congrArg D.word (mapWord_pencilMap₀ i p))
  exact ⟨_, _, _, gluedHom hC _ h₀, gluedHom hC _ hδ, gluedTest hC _, gluedTest hC _,
    gluedTest hC _, fun L n h => hasLineDegree_pullback hC h hpz h₀ hδ⟩

end ClassicalLanglands.CurveGrassmannian
