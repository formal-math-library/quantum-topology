/-
Two line bundles on the moduli space of semistable bundles of rank two.
-/
import Canon.Lemmas.ComplementaryLemmas.SemistableModuli.SemistablePencils
import Canon.Lemmas.ComplementaryLemmas.SemistableModuli.SpecialUnitary
import Canon.Lemmas.Checks.Cases.HyperellipticCurve
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.Genus
import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.Rational
import Canon.Lemmas.FloerAnalysis.Diag.GeneralPosition.Basic
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticType
import Canon.Lemmas.FurtherProofs.VerlindeGroup.LineBundle

/-!
# Line bundles on the moduli space of semistable bundles of rank two

On a curve of positive genus a power of the basic line bundle comes from an ample line bundle on the
moduli space of semistable bundles of rank two with trivial determinant. It has a non-zero exponent,
so it is not trivial on the stack of semistable bundles.

## Main results

* `ComplementaryLemmas.SemistableLine.exists_isEmpty_iso`: two line bundles on the moduli space whose
  inverse images on the stack are not isomorphic.
* `ComplementaryLemmas.SemistableLine.exists_curve_isEmpty_iso`: a curve with such line bundles.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands CurveField.Complex Module
open HopfAlgebra HopfAlgebra.CellDatum StatementNotions FurtherProofs StackVerlinde.Bridge
open KTheory.ConjugationTwisting KTheory.SU2Torus LieAlgebra LieAlgebra.IsKilling
open QuantumGroup.CartanDatum Sl2Chevalley SpecialLinear
open ClassicalLanglands.Picard (TwoChartCover)
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.SemistableLine

/-- The standard representation of `SL₂` has a basis of weight vectors. -/
theorem exists_weightRep_det_eq_one {Λ : Type*} [AddCommGroup Λ]
    (T : SpecialLinearFunctions ℂ 2 →ₐc[ℂ] AddMonoidAlgebra ℂ Λ) :
    ∃ V : WeightRep T 2, (Matrix.of V.c).det = 1 ∧
      Algebra.adjoin ℂ (Set.range fun p : Fin 2 × Fin 2 ↦ V.c p.1 p.2) = ⊤ := by
  have h : (Algebra.adjoin ℂ (Set.range MvPolynomial.X)).map (SpecialLinearFunctions.mk ℂ 2) =
      ⊤ := by
    rw [MvPolynomial.adjoin_range_X, Algebra.map_top, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective ℂ _
  rw [AlgHom.map_adjoin, ← Set.range_comp] at h
  obtain ⟨V, B, htop, hB⟩ := exists_weightRep_conjugate T
    (c := SpecialLinearFunctions.entry ℂ 2) ⟨SpecialLinearFunctions.comulAlg_entry ℂ 2, fun i j ↦
      (SpecialLinearFunctions.counitAlg_entry ℂ 2 i j).trans (Matrix.one_apply ..)⟩ h
  refine ⟨V, ?_, htop⟩
  have hdet : (Matrix.of (SpecialLinearFunctions.entry ℂ 2)).det = 1 :=
    SpecialLinearFunctions.det_generic ℂ 2
  rwa [hB, Matrix.det_mul_right_comm, ← Matrix.map_mul, Units.mul_inv,
    Matrix.map_one _ (map_zero _) (map_one _), one_mul] at hdet

/-- **A curve of positive genus has a cocycle that is not trivial.** -/
theorem exists_forall_add_ne {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom]
    {g : ℕ} (hX : Surface.IsOfType (analyticPoints X) g 0 0) (hg : g ≠ 0)
    (C : TwoChartCover X.hom) :
    ∃ r, ∀ a₀ a₁, C.toTwoChartCurve.i₀ a₀ + C.toTwoChartCurve.i₁ a₁ ≠ r := by
  by_contra! h
  have h₀ := finrank_holomorphicOneForms_surface (K := RationalFunctions X)
  rw [FloerAnalysis.Diag.finrank_holomorphicOneForms_of_isOfType
    (hX.of_homeomorph (surfaceHomeo X).symm)] at h₀
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsNoetherian X.left := {}
  let := HasDerivedCategory.standard X.left.Modules
  let := HasDerivedCategory.standard (ModuleCat (CommRingCat.of ℂ))
  have h₁ : LinearMap.range C.toTwoChartCurve.i₀.toLinearMap ⊔
      LinearMap.range C.toTwoChartCurve.i₁.toLinearMap = ⊤ := eq_top_iff.2 fun r _ ↦ by
    obtain ⟨a₀, a₁, rfl⟩ := h r
    exact Submodule.add_mem_sup ⟨a₀, rfl⟩ ⟨a₁, rfl⟩
  have h₂ := C.finrank_cohomology_one_unit
  rw [← CurveBridge.genus_eq_finrank_cohomology_one X.hom, h₁, finrank_zero_of_subsingleton] at h₂
  exact hg (h₀.trans h₂)

/-- **On a curve of positive genus** the moduli space of semistable bundles of rank two with trivial
determinant has two line bundles whose inverse images on the stack are not isomorphic. -/
theorem exists_isEmpty_iso {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom]
    {g : ℕ} (hX : Surface.IsOfType (analyticPoints X) g 0 0) (hg : g ≠ 0) :
    ∃ (M : Limits.Cocone (ObjectProperty.ι (Bun.IsSemistable (C := X)
      (H := SpecialLinearFunctions ℂ 2)) ⋙ Bun.toBase)) (L L' : M.pt.left.LineBundle),
      IsModuliSpace M ∧ IsEmpty (StackModule.ofScheme M.ι.app M.w L.1 ≅
        StackModule.ofScheme M.ι.app M.w L'.1) := by
  have := compactSpace_su
  have := VerlindeRow.finiteType_of_isComplexification isComplexification_unitaryPoint
  have := Algebra.FinitePresentation.of_finiteType.1 this
  -- the root system of `SU(2)`
  let e : Fin 1 ≃ ↥base.support := (Equiv.uniqueSigma fun _ : Fin 1 ↦ Fin 1).symm.trans numbering
  have he : IsFactorDecomposition (cartan ℂ) base (fun _ : Unit ↦ typeA 1)
      ((Equiv.uniqueSigma _).trans e) :=
    ⟨fun _ ↦ typeA1_isFiniteType_and_isIndecomposable.1,
      fun _ ↦ typeA1_isFiniteType_and_isIndecomposable.2, fun _ i j ↦ by
        rw [Subsingleton.elim j i, RootPairing.pairing_same, (typeA 1).cartan_diag,
          Int.cast_ofNat], fun j j' _ _ h ↦ (h (Subsingleton.elim j j')).elim⟩
  have hint : ∀ a ∈ base.support, (2 * Real.pi * Complex.I : ℂ) •
      incl ((rootSystem (cartan ℂ)).coroot a : cartan ℂ) ∈
        Gauge.lieAlgebra (su.toSubmonoid.map (Matrix.unitaryGroup (Fin 2) ℂ).subtype) :=
    fun a ha ↦ by
      obtain ⟨x, hx⟩ := numbering.surjective ⟨a, ha⟩
      have h := coroot_mem_su x
      rwa [hx] at h
  -- the basic line bundle
  obtain ⟨η', β, hβ, -, ℒ, hℒ, -, hample, -⟩ :=
    VerlindeRow.exists_ampleLineBundle_of_isComplexification isSimplyConnectedCompactForm_su he
      hint hX X ⟨.refl _⟩ isComplexification_unitaryPoint
  obtain ⟨_, η, D, hD, hroot⟩ := CompactFactors.exists_cellDatum_of_base
    isSimplyConnectedCompactForm_su (.refl su) isComplexification_unitaryPoint base e hint
  obtain ⟨A, -, -, hlong, hvec⟩ := AffineDatum.exists_of_lieEquiv (he.isFiniteType ())
    (he.isIndecomposable ()) (e := e) (he.pairing_eq ()) η
  have : LieAlgebra.IsSimple ℂ (PointDerivation ℂ (SpecialLinearFunctions ℂ 2)) :=
    AffineDatum.isSimple_of_lieEquiv inferInstance η
  have : LieAlgebra.IsKilling ℂ (PointDerivation ℂ (SpecialLinearFunctions ℂ 2)) :=
    LieAlgebra.isKilling_of_equiv η
  obtain rfl : β = A.form := CompactFactors.eq_of_isLongRootNormalized
    (FurtherNotions.isLongRootNormalized_comap η'.symm (fun x y ↦ by simp) hβ)
    (FurtherNotions.isLongRootNormalized_comap η.symm (fun x y ↦ by simp) hlong)
  -- its exponent
  obtain ⟨x, t, ht⟩ := StackVerlinde.Bridge.exists_isUniformizerAt X
  obtain ⟨C, L₀, l₀, hC, hL₀, hl₀, hLC⟩ := BasicBundle.Theta.exists_twoChartCover_line x
  obtain ⟨E, -⟩ := exists_disc ht hC
  obtain ⟨i, hi⟩ := exists_long_root (D := D)
  obtain ⟨τ, s, h⟩ := WordCocycle.exists_isFrame (D := D) (C := C) hℒ.1
  obtain ⟨n, hn, hτ⟩ := h.hasExponent hD (fun a ↦ hvec a _ (hroot a)) hℒ hL₀ hl₀ hLC E hi
  -- the line bundle on the moduli space
  have hred : IsReductive ℂ (SpecialLinearFunctions ℂ 2) := isReductive_of_isKilling
  rw [Bun.isSemistable_eq_hasSemistableAdjoint hred] at hample ⊢
  obtain ⟨-, -, -, -, M, m, N, hM, hm, -, hN, ⟨φ⟩⟩ := hample
  refine ⟨M, ⟨N, hN.1⟩, .trivial _, hM, ⟨fun ψ ↦ ?_⟩⟩
  obtain ⟨j⟩ := StackModule.nonempty_ofScheme_tensorPower M.w hN.1 0
  obtain ⟨V, hV, htop⟩ := exists_weightRep_det_eq_one D.torus
  obtain ⟨V', -, -, hV', -⟩ := BundleQuotient.exists_isIrreducible_of_isSimple (ρ := su.subtype)
    continuous_subtype_val Subtype.val_injective isComplexification_unitaryPoint η hlong
  obtain ⟨S, -, -, hS⟩ := BundleQuotient.exists_detectsSemistable C hred hV' 0
  obtain ⟨r, hr⟩ := exists_forall_add_ne hX hg C
  have h₀ := eq_zero_of_hasLineExponent E hV htop hS hr
    (Supplements.HasLineExponent.tensorPow ⟨τ, s, h, hτ⟩ m) (φ.symm ≪≫ ψ ≪≫ j)
  rcases hn with rfl | rfl <;> omega

/-- **A curve** for which the moduli space of semistable bundles of rank two with trivial
determinant has two line bundles whose inverse images on the stack are not isomorphic. -/
theorem exists_curve_isEmpty_iso : ∃ (X : Over (Spec (CommRingCat.of ℂ)))
    (_ : IsSmoothProjectiveCurve X.hom) (M : Limits.Cocone (ObjectProperty.ι
      (Bun.IsSemistable (C := X) (H := SpecialLinearFunctions ℂ 2)) ⋙ Bun.toBase))
    (L L' : M.pt.left.LineBundle), IsModuliSpace M ∧
      IsEmpty (StackModule.ofScheme M.ι.app M.w L.1 ≅ StackModule.ofScheme M.ι.app M.w L'.1) := by
  have hS := FloerAnalysis.Diag.Hyperelliptic.isOfType 2
  obtain ⟨X, hX, ⟨e⟩⟩ := Checks.HyperellipticCurve.exists_isSmoothProjectiveCurve hS
  exact ⟨X, hX, exists_isEmpty_iso (hS.of_homeomorph e.symm) two_ne_zero⟩

end ComplementaryLemmas.SemistableLine
