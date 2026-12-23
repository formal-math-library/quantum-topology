/-
Line bundles that are trivial on the semistable bundles of rank two.
-/
import Canon.Lemmas.ComplementaryLemmas.SemistableModuli.ProjectiveLine
import Canon.Lemmas.ComplementaryLemmas.SemistableModuli.RootPencils
import Canon.Lemmas.Supplements.BasicLineBundle.LineExponent
import Canon.Lemmas.FurtherProofs.BundleQuotient.StackFrames

/-!
# Semistable bundles glued by two root elements

A torsor glued by an element of a root subgroup that is not a trivial cocycle and one of the
opposite root subgroup with a simple pole is semistable. Such torsors form a projective line in the
stack of semistable bundles, so a line bundle that is trivial there has exponent zero.

## Main results

* `ComplementaryLemmas.SemistableLine.hasSemistableAdjoint_gluedBundle`: semistable torsors.
* `ComplementaryLemmas.SemistableLine.eq_zero_of_hasLineExponent`: the exponent of a line bundle that is
  trivial on them.
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra Module TensorProduct
open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open ClassicalLanglands.BunG (TwoChartTorsor Model gluedBundle gluedModel)
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open scoped Matrix

namespace ComplementaryLemmas.SemistableLine

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

variable (E : C.toTwoChartCurve.Disc) {ι Λ Y : Type} [Finite ι] [AddCommGroup Λ] [AddCommGroup Y]
  {D : CellDatum ℂ H ι Λ Y} {V : WeightRep D.torus 2} (hdet : (Matrix.of V.c).det = 1)
  (htop : Algebra.adjoin ℂ (Set.range fun p : Fin 2 × Fin 2 ↦ V.c p.1 p.2) = ⊤)
  {S : BundleQuotient.Setting C.toTwoChartCurve H} (hS : S.DetectsSemistable) {i : ι}
  {r : C.toTwoChartCurve.A} (hr : ∀ a₀ a₁, C.toTwoChartCurve.i₀ a₀ + C.toTwoChartCurve.i₁ a₁ ≠ r)

include E hdet htop hS hr

/-- **Bundles glued by two opposite root elements** in a group with a representation of dimension
two and determinant one are semistable. -/
theorem hasSemistableAdjoint_gluedBundle {q : C.toTwoChartCurve.A}
    (hq : E.exp q ∈ LaurentSeries.degreeGE (-1)) : Bun.HasSemistableAdjoint
      (gluedBundle C (D.x (D.opp i) ((1 : ℂ) ⊗ₜ r) * D.x i ((1 : ℂ) ⊗ₜ q))) := by
  obtain ⟨a, b, u, u', hab, hu, hu', h⟩ := exists_mat_x_eq_transvection htop i
  obtain ⟨l, w, h⟩ := (hS.2 _ (gluedModel C _)).1 <| hasSemistableAdjoint_gluedModel E hS.1
    V.isComatrix hdet htop hab (r := u' • r) (q := u • q)
    (g := D.x (D.opp i) ((1 : ℂ) ⊗ₜ r) * D.x i ((1 : ℂ) ⊗ₜ q)) (by
      rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← (h _).1, ← (h _).2]
      exact V.mat_mul _ _) (by
      rw [Algebra.smul_def, map_mul, E.exp_algebraMap]
      simpa using LaurentSeries.mul_mem_degreeGE (LaurentSeries.single_mem_degreeGE 0 u) hq)
    fun a₀ a₁ ha ↦ hr (u'⁻¹ • a₀) (u'⁻¹ • a₁) <| by
      rw [map_smul, map_smul, ← smul_add, ha, inv_smul_smul₀ hu']
  exact S.hasSemistableAdjoint_of_isThetaFrame hS (gluedModel C _) h

/-- **A line bundle that is trivial on the semistable bundles has exponent zero.** -/
theorem eq_zero_of_hasLineExponent
    {M : StackModule (Bun.toBase (C := X) (G := (Spec (.of H)).asOver (Spec (.of ℂ))))} {n : ℤ}
    (hM : Supplements.HasLineExponent D E i M n)
    (φ : M.pullback (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H))) ≅
      StackModule.const _ (Scheme.Modules.structureModule (Spec (CommRingCat.of ℂ)))) :
    n = 0 := by
  obtain ⟨τ, e, h, hτ⟩ := hM
  obtain ⟨p, z, hpz⟩ := Supplements.exists_isDualPair E
  have hp (c : ℂ) : E.exp (c • p) ∈ LaurentSeries.degreeGE (-1) := by
    rw [Algebra.smul_def, map_mul, E.exp_algebraMap]
    simpa using LaurentSeries.mul_mem_degreeGE (LaurentSeries.single_mem_degreeGE 0 c) hpz.pole_mem
  refine exponent_eq_zero (BundleQuotient.Setting.exists_opens hS) h φ hτ hpz
    (v := [(D.opp i, r)]) (fun c ↦ ?_) fun c ↦ ?_
  · rw [show D.word _ = D.x (D.opp i) ((1 : ℂ) ⊗ₜ r) * D.x i ((1 : ℂ) ⊗ₜ (c • p)) by
      simp [CellDatum.word, CellDatum.paramWord]]
    exact hasSemistableAdjoint_gluedBundle E hdet htop hS hr (hp c)
  · obtain ⟨a, ha⟩ := (E.mem_range_iff z).2 (LaurentSeries.degreeGE_anti zero_le_one hpz.zero_mem)
    rw [show D.word _ = D.x (D.opp i) ((1 : ℂ) ⊗ₜ (r + z)) * D.x i ((1 : ℂ) ⊗ₜ (c • p)) by
      simp [CellDatum.word, CellDatum.paramWord, TensorProduct.tmul_add, D.x_add, mul_assoc]]
    refine hasSemistableAdjoint_gluedBundle E hdet htop hS (fun a₀ a₁ h ↦ hr a₀ (a₁ - a) ?_) (hp c)
    rw [map_sub, ← add_sub_assoc, h, ← ha]
    exact add_sub_cancel_right r _

end ComplementaryLemmas.SemistableLine
