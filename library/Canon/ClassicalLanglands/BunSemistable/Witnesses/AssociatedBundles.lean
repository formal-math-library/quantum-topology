/-
Semistable principal bundles through their associated vector bundles.
-/
import Canon.ClassicalLanglands.BunSemistable.Witnesses.SpecialLinear
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.FurtherProofs.BundleQuotient.BasicExtension
import Canon.Lemmas.FurtherProofs.BundleQuotient.StackFrames

/-!
# Semistable bundles and their associated vector bundles

For a reductive group a family of bundles over the spectrum of a field is semistable exactly if its
member is. An irreducible representation turns a semistable bundle into a vector bundle without
subsheaves of positive degree; conversely a faithful representation of determinant one detects
semistable bundles. So an `SL_n`-bundle is semistable exactly if its vector bundle is.

## Main results

* `FurtherNotions.SemistableBundles.isSemistable_point_iff`.
* `FurtherNotions.SemistableBundles.isSemistable_iff_standard`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open AlgebraicSet ClassicalLanglands CurveField Module BundleQuotient
open ClassicalLanglands.BunG (TwoChartTorsor Model exists_isRealisation_family)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)

namespace FurtherNotions.SemistableBundles

section Point

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **A family over a point is semistable exactly if its member is.** -/
theorem isSemistable_point_iff [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hG : IsReductive k H) {V : BlockRepresentation k H} (hV : V.IsIrreducible) {K : Type u}
    [Field K] [IsAlgClosed K] [Algebra k K]
    (E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))) :
    Bun.HasSemistableAdjoint (⟨(Spec (.of K)).asOver (Spec (.of k)), E⟩ : Bun X _) ↔
      E.HasSemistableAdjoint (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨D, -, -, hD⟩ := exists_detectsSemistable C hG hV 0
  obtain ⟨T, q₀, q₁, h⟩ := exists_isRealisation_family C E
  let M : Model T := ⟨E, q₀, q₁, h⟩
  refine ⟨fun h ↦ (hD.2 T M).2 ((hD.pullback_iff M (𝟙 M.obj)).1 (h K _ (𝟙 _))), fun h ↦ ?_⟩
  obtain ⟨l, w, hw⟩ := (hD.2 T M).1 h
  exact Setting.hasSemistableAdjoint_of_isThetaFrame hD M hw

end Point

section Subsheaves

open BeilinsonDrinfeldGrassmannian ClassicalLanglands.BunG.Chart CurveBridge LanglandsSpectral
open scoped TensorProduct

variable {k H K : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} [Field K] [IsAlgClosed K] [Algebra k K]
  {T : TwoChartTorsor H C.toTwoChartCurve K} (M : Model T) {d : ℕ}

/-- **Subsheaves of the associated bundles through the subbundles of their rows**: one field of
functions serves for all representations. -/
theorem exists_forall_degree_nonpos_iff :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F) (_ : Algebra k F) (_ : IsScalarTower k K F)
      (ψ : K ⊗[k] C.toTwoChartCurve.A →ₐ[K] F), TwoChartCurve.IsFunctionField ψ ∧
      ∀ (V : FDComod.{u, u} k H) {d : ℕ} (b : Basis (Fin d) k V),
        (∀ (F : (X ⊗ (Spec (.of K)).asOver (Spec (.of k))).left.Modules)
          (i : F ⟶ M.E.associatedBundle V) (r : ℕ), Mono i →
          Scheme.Modules.IsLocallyFreeOfRank r F → ∀ d, (Scheme.Modules.det F r).HasLineDegree
            (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left d → d ≤ 0) ↔
        ∀ W : Submodule F (T.Fibre ψ fun i l ↦ antipode k (FDComod.coeff V b l i)),
          CurveField.chi (CurveField.restrict (T.lattice ψ _) W) ≤
            finrank F W * (1 - CurveField.genus K F : ℤ) := by
  let Y := X ⊗ (Spec (.of K)).asOver (Spec (.of k))
  let s := snd X ((Spec (.of K)).asOver (Spec (.of k)))
  let f : Y.left ⟶ Spec (.of K) := s.left
  have : AlgebraicGeometry.IsIntegral Y.left := (C.model K).isIntegral
  have : IsSmoothProjectiveCurve f := C.isSmoothProjectiveCurve_snd K
  have : AlgebraicGeometry.IsNoetherian Y.left :=
    have := SmoothOfRelativeDimension.smooth (n := 1) f
    have := LocallyOfFiniteType.isLocallyNoetherian f
    have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace f
    {}
  have := C.isDedekindDomain₀ K
  have := C.isDedekindDomain₁ K
  have hj := C.isOpenPair_chart K
  have hpb := C.isPullback_chart K
  have : Nonempty (openLeft hj) :=
    (inferInstance : Nonempty (Spec (.of (K ⊗[k] C.toTwoChartCurve.A₀)))).map fun x ↦ ⟨_, x, rfl⟩
  have : Nonempty (openRight hj) :=
    (inferInstance : Nonempty (Spec (.of (K ⊗[k] C.toTwoChartCurve.A₁)))).map fun x ↦ ⟨_, x, rfl⟩
  have : Nonempty (openLeft hj ⊓ openRight hj : Y.left.Opens) :=
    ⟨⟨_, genericPoint_mem _, genericPoint_mem _⟩⟩
  let _ := functionFieldAlgebra (k := K) f
  let _ : Algebra k Y.left.functionField := .compHom _ (algebraMap k K)
  have : IsScalarTower k K Y.left.functionField := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨ψ, hψ, hψa⟩ := TwoChartTorsor.exists_isFunctionField hj hpb s (prodChart_snd C.ι₀ K)
  refine ⟨Y.left.functionField, inferInstance, inferInstance, inferInstance, inferInstance, ψ, hψ,
    fun V d b ↦ ?_⟩
  have hM : HasFrames (M.E.associatedBundle V) :=
    hasFrames_of_isLocallyFreeOfRank (M.obj.isLocallyFreeOfRank_associatedBundle _)
  have := M.E.isQuasicoherent_associatedBundle V
  let _ := fibreModule (k := K) f (M.E.associatedBundle V)
  have := fibreModule_isScalarTower (k := K) f (M.E.associatedBundle V)
  have hc := (FDComod.isComatrix_coeff V b).transpose_antipode
  have h₀ := M.isRealisation.isBaseChange₀
  have h₁ := M.isRealisation.isBaseChange₁
  obtain ⟨Φ, hΦ₀, hΦ₁⟩ := TwoChartTorsor.exists_genericFibreEquiv hj hpb h₀ h₁
    M.isRealisation.comm b hψ hψa hM
  have hΦ (x v) : Φ v ∈ T.lattice ψ _ x ↔
      v ∈ CurveBridge.lattice (k := K) f (M.E.associatedBundle V) x := by
    obtain ⟨y, rfl⟩ := (placeEquiv (k := K) f).surjective x
    rcases hj.covers y.1 with hy | hy
    · let g : Spec (.of (K ⊗[k] C.toTwoChartCurve.A₀)) ⟶ Y.left := (C.chart₀ K).left
      have : IsOpenImmersion g := hj.left
      have hx : ψ (C.toTwoChartCurve.coord K) ∈ (placeEquiv (k := K) f y).ring :=
        (mem_toPlace_ring_iff (k := K) f y _).2 (C.toTwoChartCurve.res₀_tmul_t K ▸
          TwoChartTorsor.apply_res₀_mem_range hj hpb hψa hy _)
      rw [T.lattice_eq₀ hx]
      exact (CurveField.apply_mem_generatedLattice_iff Φ (bijective_bundleRows h₀
        (U := openLeft hj) (fun x ↦ ⟨x, rfl⟩) b hj.left fun _ h ↦ h).2 hΦ₀).trans
          (SetLike.ext_iff.1 (lattice_eq_generatedLattice (k := K) (U := openLeft hj) f
            (isAffineOpen_opensRange g) hy) v).symm
    · let g : Spec (.of (K ⊗[k] C.toTwoChartCurve.A₁)) ⟶ Y.left := (C.chart₁ K).left
      have : IsOpenImmersion g := hj.right
      have hx : (ψ (C.toTwoChartCurve.coord K))⁻¹ ∈ (placeEquiv (k := K) f y).ring :=
        (mem_toPlace_ring_iff (k := K) f y _).2 (by
          have h := TwoChartTorsor.apply_res₁_mem_range hj hpb hψa hy (1 ⊗ₜ C.toTwoChartCurve.s)
          rwa [C.toTwoChartCurve.res₁_tmul_s, map_units_inv] at h)
      rw [T.lattice_eq₁ hψ hc hx]
      exact (CurveField.apply_mem_generatedLattice_iff Φ (bijective_bundleRows h₁
        (U := openRight hj) (fun x ↦ ⟨x, rfl⟩) b hj.right fun _ h ↦ h).2 hΦ₁).trans
          (SetLike.ext_iff.1 (lattice_eq_generatedLattice (k := K) (U := openRight hj) f
            (isAffineOpen_opensRange g) hy) v).symm
  have := hψ.isCurveField
  have := T.finiteDimensional_fibre ψ hc
  have := finiteDimensional_genericFibre hM
  exact (forall_degree_nonpos_iff (k := K) f hM).trans
    ⟨CurveField.chi_restrict_le_of_equiv (isLatticeFamily_lattice (k := K) f hM) Φ hΦ,
      CurveField.chi_restrict_le_of_equiv (T.isLatticeFamily_lattice hψ hc) Φ.symm fun x v ↦
        (hΦ x _).symm.trans (by rw [LinearEquiv.apply_symm_apply])⟩

end Subsheaves

section Representation

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
  (E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))) {W : FDComod.{u, u} k H} {d : ℕ}
  (b : Basis (Fin d) k W)

/-- **A bundle of a reductive group is semistable if a faithful representation of determinant one
gives a semistable vector bundle.** -/
theorem isSemistable_of_faithful (hG : IsReductive k H)
    (hdet : (Matrix.of (FDComod.coeff W b)).det = 1)
    (htop : Algebra.adjoin k (Set.range fun p : Fin d × Fin d ↦
      antipode k (FDComod.coeff W b p.2 p.1)) = ⊤)
    (hE : ∀ (F : (X ⊗ (Spec (.of K)).asOver (Spec (.of k))).left.Modules)
        (i : F ⟶ E.associatedBundle W) (r : ℕ), Mono i →
          Scheme.Modules.IsLocallyFreeOfRank r F → ∀ d, (Scheme.Modules.det F r).HasLineDegree
            (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left d → d ≤ 0) :
    E.HasSemistableAdjoint (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  have := C.isDedekindDomain₀ K
  have := C.isDedekindDomain₁ K
  obtain ⟨T, q₀, q₁, h⟩ := exists_isRealisation_family C E
  obtain ⟨F, _, _, _, _, ψ, hψ, H'⟩ := exists_forall_degree_nonpos_iff ⟨E, q₀, q₁, h⟩
  have := hψ.isCurveField
  let e := Module.finBasis k (adjointComodule k H)
  have hc := (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  have := T.finiteDimensional_fibre ψ hc
  have hcs := (FDComod.isComatrix_coeff W b).transpose_antipode
  have := T.finiteDimensional_fibre ψ hcs
  have hL : IsSemistableFamily (T.lattice ψ fun i l ↦ antipode k (FDComod.coeff W b l i)) :=
    ⟨T.isLatticeFamily_lattice hψ hcs, by
      rw [T.chi_lattice hψ hcs ((FDComod.isComatrix_coeff W b).det_transpose_antipode hdet),
        T.finrank_fibre ψ hcs], (H' _ b).1 hE⟩
  exact ⟨hG, (H' _ e).2 fun W ↦ sub_nonpos.1 (hL.bundleDegree_restrict_le_of_injective
    (β := TwoChartTorsor.adjointAction e T ψ hcs) (T.isLatticeFamily_lattice hψ hc)
    (fun x a ha v hv ↦ TwoChartTorsor.adjointAction_mem_lattice e hcs ha hv)
    (TwoChartTorsor.injective_adjointAction e T ψ hcs htop) W)⟩

omit [IsAlgClosed k] [CharZero k] [Algebra.FinitePresentation k H] in
/-- The coefficients in a basis with another numbering. -/
theorem coeff_reindex {d' : ℕ} (f : Fin d ≃ Fin d') (i j : Fin d') :
    FDComod.coeff W (b.reindex f) i j = FDComod.coeff W b (f.symm i) (f.symm j) := by
  have h : (b.reindex f).coord i = b.coord (f.symm i) := LinearMap.ext fun v ↦ by simp
  rw [FDComod.coeff, FDComod.coeff, FDComod.coordTensor, FDComod.coordTensor, h,
    Basis.reindex_apply]

/-- **An irreducible representation gives a semistable vector bundle** of a semistable bundle. -/
theorem degree_nonpos_of_irreducible [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
    {V : BlockRepresentation k H} (hV : V.IsIrreducible) {β : ℕ}
    (f : Fin d ≃ Fin (Fintype.card {i // V.block i = β}))
    (hf : ∀ i l, antipode k (FDComod.coeff W b l i) = V.blockCoeff β (f i) (f l))
    (hE : E.HasSemistableAdjoint (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left)
    (F : (X ⊗ (Spec (.of K)).asOver (Spec (.of k))).left.Modules)
    (i : F ⟶ E.associatedBundle W) (r : ℕ) (hi : Mono i)
    (hF : Scheme.Modules.IsLocallyFreeOfRank r F) (m : ℤ)
    (hm : (Scheme.Modules.det F r).HasLineDegree
      (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left m) : m ≤ 0 := by
  revert F i r hi hF m hm
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  have := C.isDedekindDomain₀ K
  have := C.isDedekindDomain₁ K
  obtain ⟨T, q₀, q₁, h⟩ := exists_isRealisation_family C E
  obtain ⟨F, _, _, _, _, ψ, hψ, H'⟩ := exists_forall_degree_nonpos_iff ⟨E, q₀, q₁, h⟩
  have := hψ.isCurveField
  let e := Module.finBasis k (adjointComodule k H)
  have he := FDComod.isComatrix_coeff (adjointComodule k H) e
  have hc := he.transpose_antipode
  have := T.finiteDimensional_fibre ψ hc
  have hA : IsSemistableFamily (T.lattice ψ (adjointCoeff e)) :=
    ⟨T.isLatticeFamily_lattice hψ hc, by
      rw [T.chi_lattice hψ hc (he.det_transpose_antipode (hG.det_coeff_adjointComodule e)),
        T.finrank_fibre ψ hc], (H' _ e).1 hE.2⟩
  have hL := hV.isSemistableFamily hψ hA
  have hcb := V.isComatrix_blockCoeff β
  have := T.finiteDimensional_fibre ψ hcb
  refine (H' W (b.reindex f)).2 ?_
  have hb : (fun i l ↦ antipode k (FDComod.coeff W (b.reindex f) l i)) = V.blockCoeff β := by
    funext i l
    rw [coeff_reindex, hf, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [hb]
  intro W
  have hφ := T.injective_ofBlock ψ V β
  have h1 := chi_congr (L' := restrict (T.lattice ψ V.c) (W.map (T.ofBlock ψ V β)))
    ((T.isLatticeFamily_lattice hψ hcb).restrict W).isFiniteFamily
    ((W.equivMapOfInjective _ hφ).restrictScalars K) fun x v ↦ T.ofBlock_mem_lattice_iff ψ V β
  rw [← h1, (W.equivMapOfInjective _ hφ).finrank_eq]
  have := T.finiteDimensional_fibre ψ V.isComatrix
  exact hL.chi_restrict_le _

end Representation

section SpecialLinear

open HopfAlgebra.SpecialLinearFunctions

variable {n : ℕ} {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom]
  {K : Type} [Field K] [IsAlgClosed K] [Algebra ℂ K]
  (E : SchemeTorsor ((Spec (.of (SpecialLinearFunctions ℂ (n + 1)))).asOver (Spec (.of ℂ)))
      (X ⊗ (Spec (.of K)).asOver (Spec (.of ℂ))))

/-- **Semistable bundles of the special linear group** are those whose vector bundle has no
subsheaf of positive degree. -/
theorem isSemistable_iff_standard :
    E.HasSemistableAdjoint (snd X ((Spec (.of K)).asOver (Spec (.of ℂ)))).left ↔
      ∀ (F : (X ⊗ (Spec (.of K)).asOver (Spec (.of ℂ))).left.Modules)
        (i : F ⟶ E.associatedBundle (standard (n + 1))) (r : ℕ), Mono i →
          Scheme.Modules.IsLocallyFreeOfRank r F → ∀ d, (Scheme.Modules.det F r).HasLineDegree
            (snd X ((Spec (.of K)).asOver (Spec (.of ℂ)))).left d → d ≤ 0 := by
  have := isDomain_functions n
  have : Algebra.FinitePresentation ℂ (SpecialLinearFunctions ℂ (n + 1)) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨f, hf⟩ := exists_blockIndex (n + 1)
  refine ⟨degree_nonpos_of_irreducible E (Pi.basisFun ℂ (Fin (n + 1))) (isReductive n)
    (isIrreducible_blocks n) f fun i l ↦ ?_,
    isSemistable_of_faithful E (Pi.basisFun ℂ (Fin (n + 1))) (isReductive n) ?_ ?_⟩
  · rw [coeff_standard, hf]
  · rw [show Matrix.of (FDComod.coeff (standard (n + 1)) (Pi.basisFun ℂ (Fin (n + 1)))) =
      generic ℂ (n + 1) from Matrix.ext coeff_standard, det_generic]
  · simp only [coeff_standard]
    exact adjoin_antipode_entry (n + 1)

end SpecialLinear

end FurtherNotions.SemistableBundles

end
