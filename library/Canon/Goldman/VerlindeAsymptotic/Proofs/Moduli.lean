/-
The moduli space of bundles on a complex curve and its line bundles.
-/
import Canon.Goldman.VerlindeAsymptotic.Proofs.LineBundle
import Canon.Lemmas.FurtherProofs.BundleQuotient.AmplePower
import Canon.Lemmas.FurtherProofs.BundleQuotient.Projective
import Canon.Lemmas.FurtherProofs.CompactFactors.CompactClasses
import Canon.Lemmas.FurtherProofs.ThetaMetric.ChernForm
import Canon.Lemmas.FurtherProofs.UnitaryBundles.MemberCharts
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Proofs.Homeomorphism
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Proofs.PointedCover
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Setting

/-!
# The moduli space of bundles and the space of flat connections

For a compact simply connected group and a complex curve of genus at least two, the moduli space of
semistable bundles is the space of classes of flat connections, and the line bundles that come from
powers of the basic line bundle have multiples of the pairing form as Chern forms.

## Main results

* `Goldman.exists_moduliSpace`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands StatementNotions FlatConnection
open BundleQuotient CharacterVariety LaszloTheta FurtherProofs.CompactFactors
open QuantumRep.SUn UnitaryBundles
open scoped Manifold ContDiff TensorProduct DirectSum

/-- The trivial representation has the trivial multipliers. -/
theorem UnitaryBundles.multipliers_one {g n : ℕ} {A K : Type} [CommRing A] [HopfAlgebra ℂ A]
    [Group K] {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {c : Fin n → Fin n → A}
    (hc : FDComod.IsComatrix (k := ℂ) c) : multipliers (g := g) ι c 1 = fun _ ↦ 1 := by
  funext x
  ext i k
  simp [multipliers, hc.2, Matrix.one_apply]

namespace Goldman

/-- **The moduli space of bundles** is the space of classes of flat connections, with the pairing
form as the Chern form of the basic line bundle. -/
theorem exists_moduliSpace {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {oS : Manifold.Orientation (𝓡 2) S} {g : ℕ} {x : S}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
    [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
    {H : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G)}
    (X : Over (Spec (CommRingCat.of ℂ))) [IsSmoothProjectiveCurve X.hom]
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (hB : H.IsLongRootNormalized (-(B.baseChange ℂ)))
    (hX : Nonempty (analyticPoints X ≃ₜ S))
    {A : Type} [CommRing A] [HopfAlgebra ℂ A] [Algebra.FiniteType ℂ A]
    {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} (hι : HopfAlgebra.IsComplexification ι)
    {δ : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ] HopfAlgebra.PointDerivation ℂ A}
    (hδ : HopfAlgebra.IsDifferential 𝓘(ℝ, E) ι δ) (hspan : Submodule.span ℂ (Set.range δ) = ⊤)
    {b : LinearMap.BilinForm ℂ (HopfAlgebra.PointDerivation ℂ A)}
    (hb : ∀ Z W, b (δ Z) (δ W) = -(B Z W : ℂ)) {r : ℕ} {I : Fin r → ℕ}
    {C : ∀ j, QuantumGroup.CartanDatum (Fin (I j))}
    (hC : ∀ j, (C j).IsFiniteType ∧ (C j).IsIndecomposable)
    (hL : Nonempty ((ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) ≃ₗ⁅ℂ⁆
        ⨁ j, Matrix.ToLieAlgebra ℂ (C j).cartan))
    {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * ((g - 1) * Module.finrank ℝ E)))) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * ((g - 1) * Module.finrank ℝ E)))) ∞ M]
    {p : centralLocus (FundamentalGroup S x)ᵐᵒᵖ G → M}
    {w : ∀ y : M, TangentSpace
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * ((g - 1) * Module.finrank ℝ E)))) y [⋀^Fin 2]→L[ℝ] ℝ}
    (hw : IsPairingForm 𝓘(ℝ, E)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * ((g - 1) * Module.finrank ℝ E)))) oS
      ((4 * Real.pi ^ 2)⁻¹ • B) p w) :
    let π := (FundamentalGroup S x)ᵐᵒᵖ
    let V := EuclideanSpace ℝ (Fin (2 * ((g - 1) * Module.finrank ℝ E)))
    let R := Γ(Spec (CommRingCat.of ℂ), ⊤)
    letI : TopologicalSpace (CharacterVariety.HomConj π G) := homConjTopology π G
    let G' : Over (Spec (CommRingCat.of ℂ)) :=
      (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))
    let ss : ObjectProperty (Bun X G') := Bun.IsSemistable
    ∃ (𝓜 : Over (Spec (CommRingCat.of ℂ))) (q : ss.ι ⋙ Bun.toBase ⟶ (Functor.const _).obj 𝓜)
      (Φ : analyticPoints 𝓜 ≃ₜ CharacterVariety.HomConj π G) (j : M → analyticPoints 𝓜)
      (L : StackModule (Bun.toBase (C := X) (G := G'))) (h : ℕ → ℕ),
      IsModuliSpace ⟨𝓜, q⟩ ∧ IsProjectiveOverComplex 𝓜.hom ∧ IsIntegral 𝓜.left ∧
      (∀ p : 𝓜.left, IsIntegrallyClosed (𝓜.left.presheaf.stalk p)) ∧
      (∀ φ : centralLocus (FundamentalGroup S x)ᵐᵒᵖ G,
        Φ (j (p φ)) = CharacterVariety.HomConj.mk φ.1) ∧
      Bun.IsBasicLineBundle X b L ∧ IsProductOfAmpleGenerators L ∧
      (r ≤ 1 → IsAmpleGenerator ss L) ∧
      (∀ k, Module.Finite R (L.tensorPow k).sections ∧
        Module.finrank R (L.tensorPow k).sections = h k ∧ h k = ∏ j, Verlinde.number (C j) k g) ∧
      (∃ k > 0, ∃ N, IsAmple N ∧ Nonempty (StackModule.ofScheme q.app (Cocone.w ⟨𝓜, q⟩) N ≅
        (L.tensorPow k).pullback ss.ι)) ∧
      (∀ (k : ℕ) (N : 𝓜.left.Modules), N.IsInvertible →
        ∀ i : StackModule.ofScheme q.app (Cocone.w ⟨𝓜, q⟩) N ≅ (L.tensorPow k).pullback ss.ι,
          (L.tensorPow k).IdentifiesSections ss.ι q.app (Cocone.w ⟨𝓜, q⟩) N i ∧
            HasChernForm 𝓘(ℝ, V) j N (k • w)) := by
  intro π V R G' ss
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : Algebra.FinitePresentation ℂ A := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨_, hred⟩ := isReductive_of_isComplexification E hι
  have hss : ss = Bun.HasSemistableAdjoint := Bun.isSemistable_eq_hasSemistableAdjoint hred X
  clear_value ss
  subst hss
  have : Algebra.Smooth ℂ A := hred.1
  obtain ⟨μ, hμ⟩ := hι.exists_isNormalizedIntegral
  obtain ⟨h, Cv, U, d, hh, hU, y, hy⟩ := exists_isPointed hg X (hS.of_homeomorph hX.some.symm)
  obtain ⟨D, xs, m, Vr, hm, hn, hD, hV, hVc, hVi, hVB, hirr, hx, hx', hgood, hsharp, hcount, htr⟩ :=
    UnitaryBundles.exists_setting hι hδ hspan hb hB hred hg hh hU
  have hline := exists_family_line_of_isComplexification E hι hy
  obtain ⟨T₀, hT₀⟩ := UnitaryBundles.exists_isFlatAt U hg hh hι 1
  obtain ⟨l₀, w₀, h₀⟩ := hT₀.exists_isThetaFrame hg hh hU hι hD
  obtain ⟨L', _, _, γ, ν, J, _, l, 𝒜, Q, hγ, hν, _, _, h𝒜, hA, hl, hcharts, hmod, _, _, hcomp, hint,
    hnorm⟩ := D.exists_quotient hD hμ hline h₀
  have := Bun.isFiberedInGroupoids_hasSemistableAdjoint A X
  have hfin (i) : Algebra.FiniteType ℂ (𝒜.B i) := by
    have := (hcharts i).1
    infer_instance
  have hl' (i) : ThetaMetric.IsGoodCovector (mirrorMarking h) (D.m * d).toNat xs (l i) := by
    have h₁ := (hT₀.exists_isThetaFrame_iff hg hh hU hx).1 ⟨_, hl i⟩
    refine ThetaMetric.isGoodCovector_of_ker (zero_lt_two.trans_le hn) ?_
    rwa [multipliers_one D.isComatrix] at h₁
  obtain ⟨N₀, _, σ, hN₀, hσ, hσ'⟩ := Q.exists_isAmple hA hν
  obtain ⟨Φ, j, hj, hform⟩ := ThetaMetric.exists_hasChernForm hS hg hn D.r_pos hh hgood hcount hx'
    hVc hVB hw hν Q hl' hN₀.1 hσ hσ' fun e ↦ by
      obtain ⟨Φ, h₁, h₂, h₃⟩ :=
        exists_homeomorph (E := E) hg hh hU hsharp hred hι hV hVi hx hirr hD hγ hν h𝒜 hA Q hline e
      obtain ⟨j, J, hj⟩ := h₃ hw.isSmoothQuotient
      exact ⟨Φ, j, J, h₁, h₂, hj⟩
  obtain ⟨L, n, hL₁, hL₂, hL₃, hL₄⟩ := exists_lineBundle X hB hι hδ hspan hb hS hX hC hL
  rw [Bun.isSemistable_eq_hasSemistableAdjoint hred] at hL₃
  have hL₀ := Supplements.isDeterminantRoot_of_isBasicLineBundle hL₁
  have : CompactSpace (analyticPoints Q.pt) := by
    let _ : TopologicalSpace (HomConj (FundamentalGroup S x)ᵐᵒᵖ G) := homConjTopology _ G
    have := compactSpace_homConj (FundamentalGroup S x)ᵐᵒᵖ G
    exact Φ.symm.compactSpace
  have hproj : IsProjectiveOverComplex Q.pt.hom := Q.isProjectiveOverComplex hA hν
  have : QuasiCompact Q.pt.hom := (quasiCompact_iff_compactSpace _).2 hcomp
  have : UniversallyClosed Q.pt.hom := universallyClosed_of_compactSpace
  obtain ⟨N₁, hN₁, hform₁, hi⟩ := Q.exists_isAmple_tensorPower hN₀ two_pos
    (h𝒜.nonempty_iso hD hA (Q.isLineBundle_pullModule hN₀.1) (fun i ↦ Q.pull_mem_sections (σ i))
      (Q.isGenerator_pull hN₀.1 hσ) hσ' (hι.det_eq_one hV) hL₀ htr)
      hform
  have hk₀ : 0 < 2 * (D.r * m) := Nat.mul_pos two_pos (Nat.mul_pos D.r_pos hm)
  refine ⟨Q.pt, Q.q, Φ, j, L, n, hmod, hproj, hint, hnorm, hj, hL₁, hL₂, hL₃, hL₄,
    ⟨2 * (D.r * m), hk₀, N₁, hN₁, hi⟩, fun k N hN i ↦ ⟨?_, ?_⟩⟩
  · have := hN.isQuasicoherent
    exact Q.identifiesQuasicoherent hA hν (N.orZero_eq.symm ▸ hN) (fun σ hσ ↦
      existsUnique_mem_sections X hB hι hδ hspan hb hL₁ hmod k hσ) i
  · obtain ⟨i₀⟩ := hi
    have := hN.isQuasicoherent
    have := hN₁.1.isQuasicoherent
    rw [StackModule.ofScheme_eq _ (Cocone.w ⟨Q.pt, Q.q⟩)] at i i₀
    obtain ⟨t⟩ := Q.nonempty_tensorPower_iso hA hν hN hN₁.1 hL₀.1 i i₀
    have h₁ := ThetaMetric.hasChernForm_of_tensorPower_iso hform₁ hN hk₀ t
    have h₂ : (fun y ↦ ((k : ℝ) / (2 * (D.r * m) : ℕ)) • (2 • (D.r * m) • w) y) = k • w :=
      funext fun y ↦ by
        rw [← mul_smul, Pi.smul_apply, Pi.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hk₀.ne')]
    rwa [h₂] at h₁

end Goldman
