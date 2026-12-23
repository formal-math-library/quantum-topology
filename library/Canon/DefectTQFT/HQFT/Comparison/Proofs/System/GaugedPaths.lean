/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimInvariance
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Gauge

/-!
# Gauged degrees of paths to the base point

A gauge of the degrees that paths to the base point give is a change of these paths by loops with
the values of the gauge, and changes no path, up to homotopy, where the gauge is one.  So two
glued oriented systems with one simplicial rim have the same sums for degrees that differ by a
gauge that is one at the vertices of the rim.

## Main results

* `FieldTheoryResults.RimSystem.exists_paths_gauge`: the changed paths.
* `FieldTheoryResults.RimSystem.systemSumWith_congr_rim_gauge`: the sums for gauged degrees.
-/

open CategoryTheory MonoidalCategory TensorCat Function Set Manifold
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT HQFT.StateSum
open FieldTheoryResults.Orbifold (faceMapping freeFaces)
open scoped Manifold ContDiff Classical

universe w w' v₁ u₁

noncomputable section

namespace FieldTheoryResults.RimSystem

variable {Z : Type*} [TopologicalSpace Z] {z₀ : Z} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat Z z₀ ≃* G)

/-- A gauge of the degrees of paths to the base point is a change of the paths, by loops that are
null-homotopic where the gauge is one. -/
theorem exists_paths_gauge {M : Type} [TopologicalSpace M] (g : C(M, Z))
    (η : ∀ p, Path (g p) z₀) (l : M → G) :
    ∃ η' : ∀ p, Path (g p) z₀, (∀ p, l p = 1 → (η p).Homotopic (η' p)) ∧
      (pathsDegree φ g η).gauge l = pathsDegree φ g η' := by
  have hex : ∀ p, ∃ f : Path z₀ z₀, φ (FundamentalGroup.Concat.mk f) = l p ∧
      (l p = 1 → f = Path.refl z₀) := fun p => by
    by_cases h : l p = 1
    · exact ⟨Path.refl z₀, by rw [h, ← FundamentalGroup.Concat.one_eq_mk_refl, map_one],
        fun _ => rfl⟩
    · obtain ⟨f, hf⟩ : ∃ f : Path z₀ z₀, FundamentalGroup.Concat.mk f = φ.symm (l p) := by
        obtain ⟨f, hf⟩ := Quotient.exists_rep (FundamentalGroup.toPath (φ.symm (l p)).unop)
        exact ⟨f, congrArg (fun r => MulOpposite.op (FundamentalGroup.fromPath r)) hf⟩
      exact ⟨f, by rw [hf, φ.apply_symm_apply], fun e => absurd e h⟩
  choose f hf hf₁ using hex
  refine ⟨fun p => (η p).trans (f p), fun p h => ?_, ?_⟩
  · show (η p).Homotopic ((η p).trans (f p))
    rw [hf₁ p h]
    exact (Path.Homotopic.trans_refl (η p)).symm
  · refine SurgeryHQFT.PathDegree.mk.injEq .. |>.mpr ?_
    funext a b q
    show (l a)⁻¹ * holonomy φ g (η a) (η b) q * l b =
      holonomy φ g ((η a).trans (f a)) ((η b).trans (f b)) q
    rw [← hf a, ← hf b, holonomy, holonomy, ← map_inv, ← map_mul, ← map_mul,
      FundamentalGroup.Concat.inv_mk, FundamentalGroup.Concat.mk_mul_mk,
      FundamentalGroup.Concat.mk_mul_mk]
    refine congrArg φ (concatMk_congr (Path.Homotopic.Quotient.eq.1 ?_))
    simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) [Nonempty R.Label] {P P' : BordismB.ClosedOrientedManifold 2}
  {W : BordismB P P'}

/-- **Systems with one simplicial rim have one rim sum for degrees that differ by a gauge** that
is one at the vertices of the rim. -/
theorem systemSumWith_congr_rim_gauge (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    {T₁ T₂ : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)}
    (hT₁ : T₁.IsGlued) (hor₁ : T₁.IsOriented W.orientation)
    (hT₂ : T₂.IsGlued) (hor₂ : T₂.IsOriented W.orientation)
    (hF : freeFaces T₁ = freeFaces T₂) {r : W.carrier → ℕ}
    (hrim : Orbifold.IsSimplicialRim (freeFaces T₁) r) (g : C(W.carrier, Z))
    (η : ∀ p, Path (g p) z₀) (l : W.carrier → G)
    (hl : ∀ a, T₁.mate a = none → ∀ i, l (faceMapping T₁ a (stdSimplex.vertex i)) = 1)
    {Φ : (W.carrier → R.Label) → (W.carrier → ℕ) → k}
    (hΦ : IsRimFunctional ((𝓡∂ (2 + 1)).boundary W.carrier) Φ) :
    systemSumWith (pathsDegree φ g η) T₁ R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight
        (PivotalCategoryB.categoryDim k (R.S 1)) Φ =
      systemSumWith ((pathsDegree φ g η).gauge l) T₂ R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight
        (PivotalCategoryB.categoryDim k (R.S 1)) Φ := by
  obtain ⟨η', hη, e⟩ := exists_paths_gauge φ g η l
  rw [e]
  exact systemSumWith_congr_rim φ R hγ hc hT₁ hor₁ hT₂ hor₂ hF hrim g η η'
    (fun a ha i => hη _ (hl a ha i)) hΦ

end FieldTheoryResults.RimSystem

end
