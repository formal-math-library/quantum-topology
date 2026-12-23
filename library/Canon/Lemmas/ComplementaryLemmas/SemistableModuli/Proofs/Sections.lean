/-
Sections of powers of the determinant line bundle on the moduli space of semistable bundles.
-/
import Canon.ClassicalLanglands.BunSemistable.Witnesses.SpecialLinear
import Canon.Geometry.Manifold.FlatConnection.RepresentationVariety.SemistableModuli
import Canon.Lemmas.ComplementaryLemmas.SemistableModuli.DescentSpecialLinear
import Canon.Lemmas.FurtherProofs.BundleQuotient.ModuliSections
import Canon.Lemmas.FurtherProofs.ThetaMetric.AlgebraicTraceForm

/-!
# Sections of the powers of the determinant line bundle

The determinant line bundle on the moduli space of semistable bundles with trivial determinant comes
from the stack of all bundles, and the sections of its powers are those over the stack.

## Main results

* `ComplementaryLemmas.SemistableModuli.exists_addEquiv_sections`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry BundleQuotient ClassicalLanglands
open HopfAlgebra FurtherNotions.SemistableBundles SpecialLinearFunctions StackVerlinde.Bridge
open StatementNotions
open AlgebraicGeometry.Scheme (SemistableModuli)
open AlgebraicGeometry.Scheme.Modules (pullbackSec structureModule tensorPower)

namespace ComplementaryLemmas.SemistableModuli

/-- A point derivation of the special linear group changes sign under the inverse. -/
theorem toForm_antipode_entry {n : ℕ} (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ n))
    (i j : Fin n) : PointDerivation.toForm ℂ _ ξ (antipode ℂ (entry ℂ n i j)) =
      -PointDerivation.toForm ℂ _ ξ (entry ℂ n i j) := by
  have hc := isComatrix_entry n
  have h := congrArg (PointDerivation.toForm ℂ _ ξ) (hc.sum_mul_antipode i j)
  rw [map_sum, show PointDerivation.toForm ℂ _ ξ (if i = j then 1 else 0) = 0 by
    split_ifs <;> simp [PointDerivation.toForm_one]] at h
  simpa [PointDerivation.toForm_mul, hc.2, Finset.sum_add_distrib, ← eq_neg_iff_add_eq_zero] using h

/-- The trace form of the sum of the standard representation and its dual. -/
theorem traceForm_blocks (n : ℕ) : (FDComod.ofMatrix (blocks n).c (blocks n).isComatrix).traceForm =
    2 • (specialLinearStandard n).traceForm := by
  refine LinearMap.ext₂ fun ξ η ↦ ?_
  have h := traceForm_ofMatrix (isComatrix_entry n) ξ η
  rw [traceForm_ofMatrix, LinearMap.smul_apply, LinearMap.smul_apply]
  refine Eq.trans ?_ (congrArg (2 • ·) h.symm)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  refine ((finSumFinEquiv (m := n) (n := n)).sum_comp fun i ↦ ∑ j : Fin (n + n),
    PointDerivation.toForm ℂ _ ξ ((blocks n).c i j) *
      PointDerivation.toForm ℂ _ η ((blocks n).c j i)).symm.trans ?_
  simp only [← (finSumFinEquiv (m := n) (n := n)).sum_comp, Fintype.sum_sum_type, blocks,
    Equiv.symm_apply_apply, blockEntry, toForm_antipode_entry, neg_mul_neg, map_zero, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add]
  rw [Finset.sum_comm, two_nsmul]

variable {X : Over (Spec (.of ℂ))} [IsSmoothProjectiveCurve X.hom] {N : ℕ}
  (S : SemistableModuli X N) {L : StackModule (Bun.toBase (C := X)
    (G := (Spec (.of (SpecialLinearFunctions ℂ N))).asOver (Spec (.of ℂ))))}
  (hL : FurtherNotions.IsDeterminantRoot X (specialLinearStandard N).traceForm L)

include hL

/-- The powers of the determinant line bundle on the moduli space come from the stack of bundles. -/
theorem nonempty_ofScheme_iso (k : ℕ) :
    Nonempty (StackModule.ofScheme S.space.ι.app S.space.w (tensorPower S.L.1 k) ≅
      (L.tensorPow k).pullback (semistableFamilies X N).ι) := by
  have hO := StackModule.isLocallyFreeOfRank_one_structureModule X.left
  have hdet : (Matrix.of (FDComod.coeff (specialLinearStandard N)
      (Pi.basisFun ℂ (Fin N)))).det = 1 :=
    (congrArg Matrix.det (Matrix.ext coeff_standard)).trans (det_generic ℂ N)
  obtain ⟨e⟩ := nonempty_iso_detCohomologyModule hO _ _ hdet (hL.1.tensorPow 1)
    (hL.2 (specialLinearStandard N) 1 (one_smul _ _).symm)
  have hD : (Bun.detCohomologyModule (specialLinearStandard N)
      (structureModule X.left)).IsLineBundle := by
    rw [Bun.detCohomologyModule_eq _ hO.isVectorBundle]
    exact (Bun.repFamily _ hO.isVectorBundle).isLineBundle_detModule _
  let F := (semistableFamilies X N).ι
  have hS := isLineBundle_ofScheme S.space.w (isLocallyFreeOfRank_one S.L.2)
  have h1 := StackModule.isLineBundle_const (F ⋙ Bun.toBase)
    (StackModule.isLocallyFreeOfRank_one_structureModule (Spec (.of ℂ)))
  have h := h1.class_eq_mul ((hL.1.tensorPow 1).pullback_coherent F) (hD.pullback_coherent F)
    (eqToIso (StackModule.pullback_const _ F).symm ≪≫
      (StackModule.pullbackFunctor F).mapIso e.symm ≪≫ eqToIso (StackModule.pullback_tensor _ _ F))
  rw [h1.class_eq_mul hS (hD.pullback_coherent F) S.isDeterminant.some.symm, mul_left_inj,
    ← map_pullback_class (hL.1.tensorPow 1), hL.1.class_tensorPow, pow_one, map_pullback_class,
    hS.class_eq_iff] at h
  obtain ⟨i⟩ := StackModule.nonempty_ofScheme_tensorPower S.space.w S.L.2 k
  obtain ⟨i'⟩ := nonempty_tensorPow_iso_pullback hL.1 h.some k
  exact ⟨i ≪≫ i'⟩

/-- The sections of a power of the determinant line bundle are those over the stack of bundles. -/
theorem identifiesSections (hN : N ≠ 0) [CompactSpace (analyticPoints S.space.pt)] {k : ℕ}
    (i : StackModule.ofScheme S.space.ι.app S.space.w (tensorPower S.L.1 k) ≅
      (L.tensorPow k).pullback (semistableFamilies X N).ι) :
    (L.tensorPow k).IdentifiesSections (semistableFamilies X N).ι S.space.ι.app S.space.w
      (tensorPower S.L.1 k) i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have hG := isReductive n
  have := isDomain_functions n
  have : LieAlgebra.IsKilling ℂ (PointDerivation ℂ (SpecialLinearFunctions ℂ (n + 1))) :=
    ComplexAlgebraicGroup.SpecialLinearLie.isKilling
  have : Algebra.FinitePresentation ℂ (SpecialLinearFunctions ℂ (n + 1)) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨ι, Y, _, _, D, hD⟩ := exists_cellDatum_specialLinear n
  obtain ⟨x, t, ht⟩ := exists_isUniformizerAt X
  obtain ⟨C, E, -⟩ := exists_twoChartCover_disc ht
  obtain ⟨-, I, x, hx, -⟩ := D.isCoveredByAffineSpaces hG hD E
  exact identifiesSections_of_isDeterminantRoot hG (D.exists_family_line E hD)
    (isIrreducible_blocks n) hx hL two_pos (traceForm_blocks _)
    (Bun.isSemistable_eq_hasSemistableAdjoint hG X) S.isModuliSpace
    (isInvertible_tensorPower S.L.2 k) k i

/-- **Sections on the moduli space of semistable bundles**: the sections of a power of the
determinant line bundle are the sections of the same power over the stack of all bundles, with the
same zeros. -/
theorem exists_addEquiv_sections (hN : N ≠ 0) [CompactSpace (analyticPoints S.space.pt)] (k : ℕ) :
    ∃ e : S.sections k ≃+ (L.tensorPow k).sections,
      (∀ (r : Γ(Spec (.of ℂ), ⊤)) s, e (S.space.pt.hom.appTop.hom r • s) = r • e s) ∧
        ∀ s P, (e s).1 P.obj = 0 ↔
          pullbackSec (S.space.ι.app P).left (tensorPower S.L.1 k) ⊤ s = 0 := by
  obtain ⟨i⟩ := nonempty_ofScheme_iso S hL k
  have := (isInvertible_tensorPower S.L.2 k).isQuasicoherent
  exact (StackModule.identifiesSections_iff_identifiesQuasicoherent.1
    (identifiesSections S hL hN i)).exists_addEquiv

end ComplementaryLemmas.SemistableModuli
