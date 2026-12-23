/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.BasicAmple
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.GrassmannianDegree
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.GrassmannianSign
import Canon.Lemmas.Supplements.BasicLineBundle.PositiveGenerator
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.OneFactor

/-!
# The basic line bundle and the ample generator of the affine Grassmannian

Let `G` be a simple simply connected complex group and `x` a point of a curve.  The inverse image of
the basic line bundle on the affine Grassmannian `Gr_{G,x}` is ample and has the degree `1` or `-1`
on a projective line.  So it is the ample generator of the group of line bundles there, and no other
line bundle has this inverse image.

## Main results

* `ClassicalLanglands.CurveGrassmannian.exists_line_isUnit`
* `ClassicalLanglands.CurveGrassmannian.isBasicLineBundle_iff_nonempty_pullback_iso`: **the basic
  line bundle is the one to which the ample generator descends.**
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra TensorProduct StatementNotions Supplements
open ClassicalLanglands.BunG HopfAlgebra.CellDatum StackVerlinde.Bridge FurtherProofs
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The first power of a line bundle. -/
theorem AlgebraicGeometry.StackModule.IsLineBundle.nonempty_tensorPow_one_iso {Y : Type*}
    [Category* Y] {q : Y ⥤ Over (Spec (CommRingCat.of ℂ))} {N : StackModule q}
    (hN : N.IsLineBundle) : Nonempty (N.tensorPow 1 ≅ N) := by
  rw [← (hN.tensorPow 1).class_eq_iff hN, hN.class_tensorPow, pow_one]

namespace ClassicalLanglands.CurveGrassmannian

variable {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom] {A : Type}
  [CommRing A] [HopfAlgebra ℂ A] [LieAlgebra.IsSimple ℂ (PointDerivation ℂ A)]
  {b : LinearMap.BilinForm ℂ (PointDerivation ℂ A)}
  {L : StackModule (Bun.toBase (C := X) (G := (Spec (.of A)).asOver (Spec (.of ℂ))))}

omit [LieAlgebra.IsSimple ℂ (PointDerivation ℂ A)] in
/-- The Lie algebra of the complexification of a compact group. -/
theorem nonempty_lieEquiv {n : ℕ} {K : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)} [CompactSpace K]
    {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L]
    {φ : L →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hK : LieAlgebra.IsKilling.IsSimplyConnectedCompactForm
      (K.toSubmonoid.map (Matrix.unitaryGroup (Fin n) ℂ).subtype) φ) [Algebra.FiniteType ℂ A]
    {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} (hι : IsComplexification ι) :
    Nonempty (L ≃ₗ⁅ℂ⁆ PointDerivation ℂ A) := by
  classical
  obtain ⟨H, hH, b, F, τ₀, -, hF, hτ₀⟩ := LieStrata.exists_isCompactFrame hK
  obtain ⟨-, θ, -⟩ := CompactFactors.exists_cellDatum_of_base hK (.refl K) hι b
    (Fintype.equivFin b.support).symm fun a ha ↦ by
      have h : LieStrata.cartanVec F (Pi.single ⟨a, ha⟩ 1) = F.h ⟨a, ha⟩ := by
        simp [LieStrata.cartanVec, Pi.single_apply]
      have h' := hτ₀.torusDir_mem (Pi.single ⟨a, ha⟩ 1)
      rwa [LieStrata.torusDir, map_smul, h, hF] at h'
  exact ⟨θ⟩

/-- The inverse image of the basic line bundle has degree `1` or `-1` on a projective line. -/
theorem exists_line_isUnit (hL : Bun.IsBasicLineBundle X b L)
    (x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ X) :
    ∃ (d z₀ z₁ : CurveGrassmannian x ((Spec (.of A)).asOver (Spec (.of ℂ)))) (f : d ⟶ z₀)
      (g : d ⟶ z₁) (_ : (toBun ⋙ Bun.toBase).obj z₀ ≅
        (Spec (.of (MvPolynomial Unit ℂ))).asOver (Spec (.of ℂ)))
      (_ : (toBun ⋙ Bun.toBase).obj z₁ ≅ (Spec (.of (MvPolynomial Unit ℂ))).asOver (Spec (.of ℂ)))
      (e : (toBun ⋙ Bun.toBase).obj d ≅ (Spec (.of (TorusFunctions Unit))).asOver (Spec (.of ℂ)))
      (j : ℤ), IsUnit j ∧ StackModule.HasLineDegree f g e (L.pullback toBun) j := by
  have hroot := isDeterminantRoot_of_isBasicLineBundle hL
  obtain ⟨-, ⟨T, hT⟩, n, K, ι, _, _, hι⟩ := hL
  have := VerlindeRow.finiteType_of_isComplexification hι
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType ℂ A›
  obtain ⟨L', _, hK⟩ := exists_isSimplyConnectedCompactForm K
  obtain ⟨θ⟩ := nonempty_lieEquiv hK hι
  have := LieAlgebra.isKilling_of_equiv θ
  have := LieAlgebra.AffineDatum.isSimple_of_lieEquiv ‹LieAlgebra.IsSimple ℂ (PointDerivation ℂ A)›
    θ.symm
  obtain ⟨H, _, _, a, r, C, e, he, hint⟩ :=
    VerlindeRow.exists_isFactorDecomposition_unit K L' _ hK
  obtain ⟨_, θ, D, hD, hroot'⟩ := CompactFactors.exists_cellDatum_of_base hK (.refl K) hι a
    ((Equiv.uniqueSigma fun _ : Unit => Fin r).symm.trans e) hint
  obtain ⟨F, -, -, hlong, hvec⟩ := LieAlgebra.AffineDatum.exists_of_lieEquiv (he.isFiniteType ())
    (he.isIndecomposable ()) (e := (Equiv.uniqueSigma fun _ : Unit => Fin r).symm.trans e)
    (fun i j => he.pairing_eq () i j) θ
  have hvec' (a) := hvec a _ (hroot' a)
  obtain rfl : b = F.form := CompactFactors.eq_of_isLongRootNormalized hT
    (FurtherNotions.isLongRootNormalized_comap θ.symm (fun x y => by simp) hlong)
  have := CurveBridge.isIntegral X.hom
  have := CurveBridge.isDomain_stalk X.hom (ratPointImage x)
  have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
  obtain ⟨t, ht⟩ := AlgebraicGeometry.exists_isUniformizerAt x
  obtain ⟨P, L₀, l, hP, hL₀, hl, hLC⟩ := BasicBundle.Theta.exists_twoChartCover_line x
  obtain ⟨E, -⟩ := exists_disc ht hP
  obtain ⟨i, hi⟩ := exists_long_root (D := D)
  obtain ⟨τ, w, h⟩ := WordCocycle.exists_isFrame (D := D) (C := P) hroot.1
  obtain ⟨j, hj, hτ⟩ := h.hasExponent hD hvec' hroot hL₀ hl hLC E hi
  obtain ⟨d, z₀, z₁, f, g, e₀, e₁, e', h'⟩ := exists_line D hP E i
  exact ⟨d, z₀, z₁, f, g, e₀, e₁, e', -j, by obtain rfl | rfl := hj <;> decide,
    h' L j ⟨τ, w, h, hτ⟩⟩

/-- There is a basic line bundle. -/
theorem exists_isBasicLineBundle {n : ℕ} {K : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    [CompactSpace K] [SimplyConnectedSpace K] {ι : K →* WithConv (A →ₐ[ℂ] ℂ)}
    (hι : IsComplexification ι) {T : LieSubalgebra ℂ (PointDerivation ℂ A)}
    (hb : T.IsLongRootNormalized b) :
    ∃ M : StackModule (Bun.toBase (C := X) (G := (Spec (.of A)).asOver (Spec (.of ℂ)))),
      Bun.IsBasicLineBundle X b M ∧ IsAmpleGenerator Bun.IsSemistable M := by
  have := VerlindeRow.finiteType_of_isComplexification hι
  obtain ⟨L', _, hK⟩ := exists_isSimplyConnectedCompactForm K
  obtain ⟨θ⟩ := nonempty_lieEquiv hK hι
  have := LieAlgebra.AffineDatum.isSimple_of_lieEquiv ‹LieAlgebra.IsSimple ℂ (PointDerivation ℂ A)›
    θ.symm
  obtain ⟨M, hM, -⟩ := exists_isAmpleGenerator X hK hι
  obtain ⟨_, -⟩ := CompactFactors.exists_cellDatum_of_isSimplyConnectedCompactForm hK (.refl K) hι
  exact ⟨M, ⟨isProductOfAmpleGenerators_of_isSimple inferInstance hM, ⟨T, hb⟩, n, K, ι,
    inferInstance, inferInstance, hι⟩, hM⟩

/-- **The basic line bundle is the one to which the ample generator of the affine Grassmannian
descends**: let `N` be ample on `Gr_{G,x}` and a generator of the group of line bundles there.  Then
a line bundle on the stack of bundles is basic if and only if `N` is its inverse image under the map
`u_x` that forgets the trivialisation. -/
theorem isBasicLineBundle_iff_nonempty_pullback_iso {n : ℕ}
    {K : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)} [CompactSpace K] [SimplyConnectedSpace K]
    {ι : K →* WithConv (A →ₐ[ℂ] ℂ)}
    (hι : IsComplexification ι) {T : LieSubalgebra ℂ (PointDerivation ℂ A)}
    (hb : T.IsLongRootNormalized b) {x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ X}
    {N : StackModule
      ((toBun : CurveGrassmannian x ((Spec (.of A)).asOver (Spec (.of ℂ))) ⥤ _) ⋙ Bun.toBase)}
    (hN : IsAmple N) (hgen : ∀ M : StackModule _, M.IsLineBundle →
      ∃ m : ℕ, Nonempty (M ≅ N.tensorPow m) ∨ Nonempty (M.tensor (N.tensorPow m) ≅ N.tensorPow 0))
    (hL : L.IsLineBundle) :
    Bun.IsBasicLineBundle X b L ↔ Nonempty (L.pullback toBun ≅ N) := by
  have key {M : StackModule (Bun.toBase (C := X) (G := (Spec (.of A)).asOver (Spec (.of ℂ))))}
      (hM : Bun.IsBasicLineBundle X b M) : Nonempty (M.pullback toBun ≅ N) := by
    have hM' := isAmple_of_isBasicLineBundle hM x
    obtain ⟨d, z₀, z₁, f, g, e₀, e₁, e, j, hj, h⟩ := exists_line_isUnit hM x
    obtain ⟨i, hi⟩ := StackModule.exists_hasLineDegree e₀ e₁ (a := f) (b := g) (e := e) hN.1
    obtain ⟨m, ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩⟩ := hgen _ hM'.1
    · have h1 := (h.of_iso φ).eq e₀ e₁ (hN.1.tensorPow m) (hi.tensorPow m)
      obtain rfl : m = 1 := Nat.isUnit_iff.1 (Int.ofNat_isUnit.1 (isUnit_of_dvd_unit
        (Dvd.intro_left _ h1.symm) hj))
      exact ⟨φ ≪≫ hN.1.nonempty_tensorPow_one_iso.some⟩
    · exact ((isEmpty_iso_of_isAmple hι hM' hN m).false φ).elim
  refine ⟨key, fun ⟨φ⟩ => ?_⟩
  -- compare `L` with a basic line bundle by the degrees on the projective line
  obtain ⟨M, hM, hM'⟩ := exists_isBasicLineBundle (X := X) hι hb
  obtain ⟨d, z₀, z₁, f, g, e₀, e₁, e, j, hj, h⟩ := exists_line_isUnit hM x
  have hL' := StackModule.hasLineDegree_pullback_iff.1 (h.of_iso ((key hM).some ≪≫ φ.symm))
  rw [StackModule.hasLineDegree_pullback_iff] at h
  obtain ⟨m, ⟨⟨ψ⟩⟩ | ⟨⟨ψ⟩⟩⟩ := hM'.2.1 L hL
  · have h1 := StackModule.HasLineDegree.eq (q := Bun.toBase) e₀ e₁ hL hL'
      ((h.tensorPow m).of_iso ψ.symm)
    obtain rfl : m = 1 := by exact_mod_cast (mul_eq_left₀ hj.ne_zero).1 h1.symm
    have := VerlindeRow.finiteType_of_isComplexification hι
    obtain ⟨L', _, hK⟩ := exists_isSimplyConnectedCompactForm K
    obtain ⟨_, -⟩ :=
      CompactFactors.exists_cellDatum_of_isSimplyConnectedCompactForm hK (.refl K) hι
    exact ⟨isProductOfAmpleGenerators_of_isSimple inferInstance
      (hM'.of_iso (ψ ≪≫ hM'.1.nonempty_tensorPow_one_iso.some)), hM.2⟩
  · have h1 := StackModule.HasLineDegree.eq (q := Bun.toBase) e₀ e₁ (hM'.1.tensorPow 0)
      ((hL'.tensor (h.tensorPow m)).of_iso ψ) (h.tensorPow 0)
    rw [Nat.cast_zero, mul_zero, ← mul_one_add, mul_eq_zero] at h1
    exact absurd (h1.resolve_left hj.ne_zero) (by positivity)

end ClassicalLanglands.CurveGrassmannian
