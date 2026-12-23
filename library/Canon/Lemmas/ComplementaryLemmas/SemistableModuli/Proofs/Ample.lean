/-
The determinant line bundle on the moduli space of semistable bundles is ample.
-/
import Canon.Lemmas.ComplementaryLemmas.SemistableModuli.Proofs.Sections

/-!
# The determinant line bundle is ample

A line bundle on the moduli space of semistable bundles that comes from a positive power of a root
of determinant bundles on the stack of all bundles is ample.  So the determinant line bundle on the
moduli space of semistable bundles with trivial determinant is ample.

## Main results

* `BundleQuotient.isAmple_of_isDeterminantRoot`
* `ComplementaryLemmas.SemistableModuli.isAmple`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry BundleQuotient ClassicalLanglands
open HopfAlgebra FurtherNotions.SemistableBundles SpecialLinearFunctions StackVerlinde.Bridge
open Polynomial StatementNotions
open AlgebraicGeometry.Scheme (SemistableModuli)
open AlgebraicGeometry.Scheme.Modules (pullbackSec structureModule tensorPower)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCover)

/-- **Line bundles on the moduli space of semistable bundles are ample** if their inverse image is
that of a positive power of a root of determinant bundles. -/
theorem BundleQuotient.isAmple_of_isDeterminantRoot {H : Type} [CommRing H]
    [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H] [ConnectedSpace (PrimeSpectrum H)]
    {X : Over (Spec (.of ℂ))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
    (hG : IsReductive ℂ H) (hline : ∀ T T' : TwoChartTorsor H C.toTwoChartCurve ℂ,
      ∃ F : TwoChartTorsor H C.toTwoChartCurve ℂ[X],
        Nonempty (TwoChartTorsor.Hom (aeval (0 : ℂ)) F T) ∧
          Nonempty (TwoChartTorsor.Hom (aeval (1 : ℂ)) F T'))
    {V : BlockRepresentation ℂ H} (hV : V.IsIrreducible)
    {β : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
    {L : StackModule (Bun.toBase (C := X) (G := (Spec (.of H)).asOver (Spec (.of ℂ))))}
    (hL : FurtherNotions.IsDeterminantRoot X β L) {m : ℕ} (hm : 0 < m)
    (htr : (FDComod.ofMatrix V.c V.isComatrix).traceForm = m • β)
    {P : ObjectProperty (Bun X ((Spec (.of H)).asOver (Spec (.of ℂ))))}
    (hP : P = Bun.HasSemistableAdjoint) {c : Cocone (P.ι ⋙ Bun.toBase)} (hc : IsModuliSpace c)
    {N : c.pt.left.Modules} (hN : N.IsInvertible) {n : ℕ} (hn : 0 < n)
    (i : StackModule.ofScheme c.ι.app c.w N ≅ (L.tensorPow n).pullback P.ι) : IsAmple N := by
  subst hP
  have : Algebra.Smooth ℂ H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨T, M, hM⟩ := exists_model_hasSemistableAdjoint H C hG
  obtain ⟨D, rfl, -, hD⟩ := exists_detectsSemistable C hG hV 0
  obtain ⟨l, w, h⟩ := (hD.2 T M).1 hM
  obtain ⟨L', _, _, g, ν, ι, _, l, A, Q, -, hν, -, -, hA, hatlas, -, -, hQ, -⟩ :=
    D.exists_quotient hD hμ hline h
  obtain ⟨Q', rfl⟩ := Q.exists_eq_of_isColimit hQ.nonempty_isColimit.some hc.nonempty_isColimit.some
  have := Bun.isFiberedInGroupoids_hasSemistableAdjoint H X
  have := hN.isQuasicoherent
  obtain ⟨N', _, σ, hN', hσ, hσ'⟩ := Q'.exists_isAmple hatlas hν
  obtain ⟨i'⟩ := hA.nonempty_iso hD hatlas (Q'.isLineBundle_pullModule hN'.1)
    (fun i ↦ Q'.pull_mem_sections (σ i)) (Q'.isGenerator_pull hN'.1 hσ) hσ' hV.det_of hL htr
  obtain ⟨j⟩ := Q'.nonempty_pullModule_tensorPower hN'.1 2
  have hN₂ := (isAmple_tensorPower_iff hN'.1 two_pos).2 hN'
  have := hN₂.1.isQuasicoherent
  obtain ⟨e⟩ := Q'.nonempty_tensorPower_iso hatlas hν hN₂.1 hN hL.1 (j ≪≫ i')
    (eqToIso (StackModule.ofScheme_eq _ (Cocone.w ⟨Q'.pt, Q'.q⟩) N).symm ≪≫ i)
  exact (isAmple_tensorPower_iff hN (Nat.mul_pos two_pos (Nat.mul_pos D.r_pos hm))).1
    (isAmple_of_iso ((isAmple_tensorPower_iff hN₂.1 hn).2 hN₂) e)

/-- **The determinant line bundle on the moduli space of semistable bundles is ample.** -/
theorem ComplementaryLemmas.SemistableModuli.isAmple {X : Over (Spec (.of ℂ))}
    [IsSmoothProjectiveCurve X.hom] {N : ℕ} (S : SemistableModuli X N)
    {L : StackModule (Bun.toBase (C := X)
      (G := (Spec (.of (SpecialLinearFunctions ℂ N))).asOver (Spec (.of ℂ))))}
    (hL : FurtherNotions.IsDeterminantRoot X (specialLinearStandard N).traceForm L) (hN : N ≠ 0) :
    IsAmple S.L.1 := by
  obtain ⟨i⟩ := nonempty_ofScheme_iso S hL 1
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
  exact (isAmple_tensorPower_iff S.L.2 one_pos).1 <| isAmple_of_isDeterminantRoot hG
    (D.exists_family_line E hD) (isIrreducible_blocks n) hL two_pos (traceForm_blocks _)
    (Bun.isSemistable_eq_hasSemistableAdjoint hG X) S.isModuliSpace
    (isInvertible_tensorPower S.L.2 1) one_pos i

end
