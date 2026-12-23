/-
The Liouville measures of a space of classes and of the manifold of classes.
-/
import Canon.Lemmas.Checks.CharacterVariety.LiouvilleMeasure
import Canon.Lemmas.Checks.CharacterVariety.SU2Measure
import Canon.Lemmas.LinearAlgebra.OrthonormalGramDet
import Canon.Lemmas.Manifold.LiouvilleExists
import Canon.Lemmas.FurtherProofs.UnitaryBundles.CentralClasses

/-!
# The Liouville measure of the manifold of classes

The library has the Liouville measure of a manifold with a field of bilinear forms,
`Manifold.LiouvilleMeasure`, and the Liouville measures of the space of classes of representations
of a surface group, `Goldman.IsLiouvilleMeasure` and, for `SU(2)`, `SU2Rep.liouvilleMeasure`.  The
classes of the representations with central centraliser form a manifold with a symplectic form, and
the Liouville measure of this manifold is the Liouville measure of the space of classes.

## Main results

* `Checks.ManifoldLiouville.map_eq`: for a compact Lie group.
* `Checks.ManifoldLiouville.map_eq_su2`: for `SU(2)`.
-/

open CharacterVariety (HomConj)
open Checks.LiouvilleMeasure Checks.TwoFormPower Filter Goldman MeasureTheory Set TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.ManifoldLiouville

section Density

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * m))) M]
  [IsManifold (𝓡 (2 * m)) ∞ M]
  {σ : ∀ x : M, TangentSpace (𝓡 (2 * m)) x [⋀^Fin 2]→L[ℝ] ℝ}
  {Ω : ∀ x : M, TangentSpace (𝓡 (2 * m)) x →L[ℝ] TangentSpace (𝓡 (2 * m)) x →L[ℝ] ℝ}

omit [IsManifold (𝓡 (2 * m)) ∞ M] in
/-- The density of the form in a chart is that of its highest power. -/
theorem sqrt_det_eq_abs_wedgePow (hΩ : ∀ x v w, Ω x v w = σ x ![v, w]) (x : M)
    (y : EuclideanSpace ℝ (Fin (2 * m))) :
    √(Matrix.det fun i j => Ω ((extChartAt (𝓡 (2 * m)) x).symm y)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m))) (𝓡 (2 * m)) (extChartAt (𝓡 (2 * m)) x).symm y
        (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (2 * m))) i))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m))) (𝓡 (2 * m)) (extChartAt (𝓡 (2 * m)) x).symm y
        (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (2 * m))) j))) =
      |(Manifold.chartTwoForm (𝓡 (2 * m)) σ x y).toAlternatingMap.wedgePow m stdVec /
        m.factorial| := by
  let D : EuclideanSpace ℝ (Fin (2 * m)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * m)) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m))) (𝓡 (2 * m)) (extChartAt (𝓡 (2 * m)) x).symm y
  let B : EuclideanSpace ℝ (Fin (2 * m)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * m)) →L[ℝ] ℝ :=
    Ω ((extChartAt (𝓡 (2 * m)) x).symm y)
  rw [← Real.sqrt_sq_eq_abs, sq_wedgePow]
  refine congrArg Real.sqrt ((OrthonormalBasis.det_bilin_eq
    (EuclideanSpace.basisFun (Fin (2 * m)) ℝ)
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (2 * m))))
    (ContinuousLinearMap.toLinearMap₁₂ (B.bilinearComp D D))).trans ?_)
  congr 1
  ext i j
  have h := hΩ ((extChartAt (𝓡 (2 * m)) x).symm y) (D (stdVec i)) (D (stdVec j))
  simp only [Matrix.of_apply, EuclideanSpace.basisFun_apply]
  let F : EuclideanSpace ℝ (Fin (2 * m)) [⋀^Fin 2]→L[ℝ] ℝ := σ ((extChartAt (𝓡 (2 * m)) x).symm y)
  refine Eq.trans h (Eq.trans ?_ (show F.compContinuousLinearMap (mfderivWithin (𝓡 (2 * m))
    (𝓡 (2 * m)) (extChartAt (𝓡 (2 * m)) x).symm (range (𝓡 (2 * m))) y) ![stdVec i, stdVec j] =
      Manifold.chartTwoForm (𝓡 (2 * m)) σ x y ![stdVec i, stdVec j] from rfl))
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ]
  refine congrArg F (funext fun k => ?_)
  fin_cases k <;> rfl

end Density

section Classes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {g m : ℕ} {M : Type} [TopologicalSpace M]
  [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * m))) M] [IsManifold (𝓡 (2 * m)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {p : centralLocus π G → M}
  (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 (2 * m)) (centralLocus π G) p) (e : π ≃* SurfaceGroup g)
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} {c : π × π →₀ ℤ}
  {σ : ∀ x : M, TangentSpace (𝓡 (2 * m)) x [⋀^Fin 2]→L[ℝ] ℝ}
  (hσ : ∀ (ρ : EuclideanSpace ℝ (Fin (2 * m)) → centralLocus π G)
    (y : EuclideanSpace ℝ (Fin (2 * m))),
    (∀ γ, ContMDiffAt (𝓡 (2 * m)) 𝓘(ℝ, E) ∞ (fun z => (ρ z).1 γ) y) →
      ∀ v w : EuclideanSpace ℝ (Fin (2 * m)),
      σ (p (ρ y)) ![mfderiv (𝓡 (2 * m)) (𝓡 (2 * m)) (fun z => p (ρ z)) y v,
        mfderiv (𝓡 (2 * m)) (𝓡 (2 * m)) (fun z => p (ρ z)) y w] =
        cupPairing 𝓘(ℝ, E) B (ρ y).1 c (velocity 𝓘(ℝ, E) fun t : ℝ => (ρ (y + t • v)).1)
          (velocity 𝓘(ℝ, E) fun t : ℝ => (ρ (y + t • w)).1))
  {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    @Measure (HomConj π G) (borel (HomConj π G))}
  (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c (centralLocus π G) ν)
  {Ω : ∀ x : M, TangentSpace (𝓡 (2 * m)) x →L[ℝ] TangentSpace (𝓡 (2 * m)) x →L[ℝ] ℝ}
  (hΩ : ∀ x v w, Ω x v w = σ x ![v, w]) (vol : Manifold.LiouvilleMeasure (𝓡 (2 * m)) Ω)
  {q : M → HomConj π G} (hq : ∀ φ, q (p φ) = HomConj.mk φ.1)

include hp e hσ hν hΩ hq

/-- **The Liouville measure of the manifold of classes.**  Let the manifold `M` be the smooth
quotient of the representations with central centraliser and `σ` the 2-form on it whose value on
two velocities is the pairing.  The Liouville measure of `M`, carried to the space of all classes,
is the Liouville measure there. -/
theorem map_eq :
    letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel (HomConj π G)
    Measure.map q vol.μ = ν := by
  let _ : TopologicalSpace (HomConj π G) := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel (HomConj π G)
  have : BorelSpace (HomConj π G) := ⟨rfl⟩
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  have : SecondCountableTopology M := hp.secondCountableTopology e
  have hdim : ∀ φ ∈ centralLocus π G, Module.finrank ℝ (groupCohomology.H1
      (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ))) = 2 * m := fun φ hφ => by
    obtain ⟨B', hB', hsym, hpos⟩ := LieGroup.exists_invariant_posDef E G
    obtain ⟨Θ, -⟩ := hp.exists_linearEquiv_H1_of_fixed e B' hB' hsym (fun a ha => hpos a (ha a))
      (invariants_chartAdRep_le_center 𝓘(ℝ, E))
      (fun φ hφ X => forall_chartAd_apply_eq_iff_of_mem_centralLocus hφ X) ⟨φ, hφ⟩
    exact Θ.finrank_eq.trans finrank_euclideanSpace_fin
  have hqe : MeasurableEmbedding q := (hp.isOpenEmbedding_mk e hq).measurableEmbedding
  have hr : range q = HomConj.mk '' centralLocus π G := by
    ext a
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨φ, rfl⟩ := hp.surjective x
      exact ⟨φ.1, φ.2, (hq φ).symm⟩
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨p ⟨φ, hφ⟩, hq ⟨φ, hφ⟩⟩
  have hloc (x : M) : ∃ W : Set M, IsOpen W ∧ x ∈ W ∧
      (Measure.comap q ν).restrict W = vol.μ.restrict W := by
    obtain ⟨V, hV, hνV⟩ := exists_measure_eq_lintegral_wedgePow hp hdim hσ hν x
    obtain ⟨O, hOV, hO, hxO⟩ := mem_nhds_iff.1 hV
    set κ := extChartAt (𝓡 (2 * m)) x with hκ
    refine ⟨κ.source ∩ κ ⁻¹' O, (continuousOn_extChartAt x).isOpen_inter_preimage
      (isOpen_extChartAt_source x) hO, ⟨mem_extChartAt_source x, hxO⟩, Measure.ext fun s hs => ?_⟩
    have hW : MeasurableSet (κ.source ∩ κ ⁻¹' O) :=
      ((continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
        hO).measurableSet
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
    set t := s ∩ (κ.source ∩ κ ⁻¹' O) with ht
    have htm : MeasurableSet t := hs.inter hW
    have hts : t ⊆ κ.source := fun y hy => hy.2.1
    have hA : MeasurableSet (κ.target ∩ κ.symm ⁻¹' t) :=
      Manifold.measurableSet_target_inter_preimage x htm
    have hAt : κ.symm '' (κ.target ∩ κ.symm ⁻¹' t) = t := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz.2
      · intro hy
        exact ⟨κ y, ⟨κ.map_source (hts hy), by rwa [mem_preimage, κ.left_inv (hts hy)]⟩,
          κ.left_inv (hts hy)⟩
    have h1 := hνV (κ.target ∩ κ.symm ⁻¹' t) (fun z hz => hOV (by
      have := hz.2.2.2
      rwa [mem_preimage, κ.right_inv hz.1] at this)) hA
    rw [hAt] at h1
    have h2 : {a | ∃ φ : centralLocus π G, HomConj.mk φ.1 = a ∧ p φ ∈ t} = q '' t := by
      ext a
      constructor
      · rintro ⟨φ, rfl, hφ⟩
        exact ⟨p φ, hφ, hq φ⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨φ, rfl⟩ := hp.surjective y
        exact ⟨φ, (hq φ).symm, hy⟩
    rw [hqe.comap_apply, ← h2, h1]
    have hae : AEMeasurable κ (vol.μ.restrict κ.source) :=
      (continuousOn_extChartAt x).aemeasurable (isOpen_extChartAt_source x).measurableSet
    have h3 : κ ⁻¹' (κ.target ∩ κ.symm ⁻¹' t) ∩ κ.source = t := by
      ext y
      constructor
      · rintro ⟨hy, hys⟩
        have := hy.2
        rwa [mem_preimage, κ.left_inv hys] at this
      · exact fun hy =>
          ⟨⟨κ.map_source (hts hy), by rwa [mem_preimage, κ.left_inv (hts hy)]⟩, hts hy⟩
    have h4 := congrArg (fun μ => μ (κ.target ∩ κ.symm ⁻¹' t)) (vol.map_chart x)
    rw [Measure.map_apply_of_aemeasurable hae hA,
      Measure.restrict_apply' (isOpen_extChartAt_source x).measurableSet, h3,
      withDensity_apply _ hA, Measure.restrict_restrict hA,
      inter_eq_self_of_subset_left inter_subset_left] at h4
    rw [h4]
    exact lintegral_congr fun y => congrArg ENNReal.ofReal (sqrt_det_eq_abs_wedgePow hΩ x y).symm
  have key : Measure.comap q ν = vol.μ := by
    choose W hWo hxW hW using hloc
    obtain ⟨T, hT, hTu⟩ := TopologicalSpace.countable_cover_nhds fun x => (hWo x).mem_nhds (hxW x)
    rw [← Measure.restrict_univ (μ := Measure.comap q ν),
      ← Measure.restrict_univ (μ := vol.μ), ← hTu]
    exact (Measure.restrict_biUnion_congr hT).2 fun x _ => hW x
  rw [← key, hqe.map_comap, Measure.restrict_eq_self_of_ae_mem]
  rw [hr]
  exact hν.2.1

end Classes

section Surface

open Checks.SU2Measure LieGroup Matrix
open scoped Matrix.Norms.L2Operator

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) {x : S} {g : ℕ}
  (hS : Surface.IsOfType S g 0 0) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] (ψ : G ≃ₜ* specialUnitaryGroup (Fin 2) ℂ)

include hS in
/-- **The Liouville measure of the manifold of classes for `SU(2)`.**  For a closed oriented
surface, a Lie group isomorphic to `SU(2)` and the form `-Re tr (X Y) / (4 π²)`, the Liouville
measure of the manifold of classes of irreducible representations is `SU2Rep.liouvilleMeasure`. -/
theorem map_eq_su2 (hg : 1 ≤ g)
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
    (hB : ∀ X Y : E, B X Y = -((repDeriv (matrixHom ψ) X * repDeriv (matrixHom ψ) Y).trace).re /
      (4 * Real.pi ^ 2))
    {c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ}
    (hc : IsFundamentalGroupCycle oS x c) {m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * m))) M] [IsManifold (𝓡 (2 * m)) ∞ M]
    [MeasurableSpace M] [BorelSpace M] {p : centralLocus (FundamentalGroup S x)ᵐᵒᵖ G → M}
    (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 (2 * m)) (centralLocus (FundamentalGroup S x)ᵐᵒᵖ G) p)
    {σ : ∀ x : M, TangentSpace (𝓡 (2 * m)) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ∀ (ρ : EuclideanSpace ℝ (Fin (2 * m)) → centralLocus (FundamentalGroup S x)ᵐᵒᵖ G)
      (y : EuclideanSpace ℝ (Fin (2 * m))),
      (∀ γ, ContMDiffAt (𝓡 (2 * m)) 𝓘(ℝ, E) ∞ (fun z => (ρ z).1 γ) y) →
        ∀ v w : EuclideanSpace ℝ (Fin (2 * m)),
        σ (p (ρ y)) ![mfderiv (𝓡 (2 * m)) (𝓡 (2 * m)) (fun z => p (ρ z)) y v,
          mfderiv (𝓡 (2 * m)) (𝓡 (2 * m)) (fun z => p (ρ z)) y w] =
          cupPairing 𝓘(ℝ, E) B (ρ y).1 c (velocity 𝓘(ℝ, E) fun t : ℝ => (ρ (y + t • v)).1)
            (velocity 𝓘(ℝ, E) fun t : ℝ => (ρ (y + t • w)).1))
    {Ω : ∀ x : M, TangentSpace (𝓡 (2 * m)) x →L[ℝ] TangentSpace (𝓡 (2 * m)) x →L[ℝ] ℝ}
    (hΩ : ∀ x v w, Ω x v w = σ x ![v, w]) (vol : Manifold.LiouvilleMeasure (𝓡 (2 * m)) Ω)
    {r : M → SU2Rep.RepSpace (FundamentalGroup S x)ᵐᵒᵖ} (hr : ∀ φ, r (p φ) =
      SU2Rep.RepSpace.mk ((ψ : G →* specialUnitaryGroup (Fin 2) ℂ).comp φ.1))
    [MeasurableSpace (SU2Rep.RepSpace (FundamentalGroup S x)ᵐᵒᵖ)]
    [BorelSpace (SU2Rep.RepSpace (FundamentalGroup S x)ᵐᵒᵖ)] :
    Measure.map r vol.μ = SU2Rep.liouvilleMeasure g (FundamentalGroup S x)ᵐᵒᵖ := by
  let _ := homConjTopology (FundamentalGroup S x)ᵐᵒᵖ G
  let _ : MeasurableSpace (HomConj (FundamentalGroup S x)ᵐᵒᵖ G) := borel _
  have : BorelSpace (HomConj (FundamentalGroup S x)ᵐᵒᵖ G) := ⟨rfl⟩
  have := SU2Rep.compactSpace_su2
  have : CompactSpace G := ψ.toHomeomorph.symm.compactSpace
  have : T2Space G := ψ.toHomeomorph.symm.t2Space
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  let Φ := (classHomeomorph (FundamentalGroup S x)ᵐᵒᵖ ψ).toMeasurableEquiv
  have hν : Measure.map Φ (Measure.map Φ.symm
      (SU2Rep.liouvilleMeasure g (FundamentalGroup S x)ᵐᵒᵖ)) =
        SU2Rep.liouvilleMeasure g (FundamentalGroup S x)ᵐᵒᵖ := by
    rw [Measure.map_map Φ.measurable Φ.symm.measurable, Φ.self_comp_symm, Measure.map_id]
  have hq (φ : centralLocus (FundamentalGroup S x)ᵐᵒᵖ G) : (Φ.symm ∘ r) (p φ) = HomConj.mk φ.1 :=
    Φ.symm_apply_eq.2 (hr φ)
  have h := map_eq hp e hσ ((isLiouvilleMeasure_iff_map_eq oS hS ψ hg hB hc _).2 hν)
    hΩ vol hq
  rw [← hν, ← h, Measure.map_map Φ.measurable (hp.isOpenEmbedding_mk e hq).continuous.measurable,
    ← Function.comp_assoc, Φ.self_comp_symm, Function.id_comp]

end Surface

end Checks.ManifoldLiouville
