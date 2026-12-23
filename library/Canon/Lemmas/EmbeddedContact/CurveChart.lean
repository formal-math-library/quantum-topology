/-
Holomorphic curves in a symplectisation read in charts.
-/
import Canon.Lemmas.GaugeAnalysis.NormalValues
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.ReebField
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.Basic
import Canon.Lemmas.EmbeddedContact.Intersection.Ends
import Canon.Lemmas.EmbeddedContact.ZeroCount.Section
import Canon.Lemmas.HeegaardFloer.Conjugation.Surface
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding

/-!
# Curves in charts

In a chart of the contact manifold the almost complex structure of the symplectisation is a smooth
field of operators with square minus one, and a curve is holomorphic for it in the sense of
`HolomorphicCurve.IsHolomorphicOn`.

## Main results

* `EmbeddedContact.contDiffOn_structureInChart_of_compactSpace`: the structure is smooth.
* `EmbeddedContact.isHolomorphicOn_reading`: the curve is holomorphic.
-/

open scoped Manifold ContDiff Topology
open Set Filter FarFloer.Taubes GaugeAnalysis

noncomputable section

namespace EmbeddedContact

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

/-- The structure of the symplectisation read in a chart is smooth. -/
theorem contDiffOn_structureInChart_of_compactSpace [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) (hJ : IsCompatibleStructure α J) (x₀ : M) :
    ContDiffOn ℝ ∞ (structureInChart α J x₀) (extChartAt (𝓡 3) x₀).target := by
  set φ := extChartAt (𝓡 3) x₀ with hφ
  obtain ⟨X, hX, hX1, hX2⟩ := FurtherProofs.ContactClass.exists_reebField hα
  have hR : ∀ x, reebVector α x = X x := fun x => by
    have h1 : Manifold3.IsReebVector α x (X x) := by
      refine ⟨?_, hX2 x⟩
      have := hX1 x
      rwa [show (![X x] : Fin 1 → TangentSpace (𝓡 3) x) = fun _ => X x from by
        funext i; fin_cases i; rfl] at this
    exact (Manifold3.Reeb.existsUnique_isReebVector hα x).unique
      (Classical.epsilon_spec (p := fun v : Space => Manifold3.IsReebVector α x v) ⟨X x, h1⟩) h1
  have ha : ContDiffOn ℝ ∞ (fun z => (formAt α (φ.symm z)).comp
      (tangentCoordChange (𝓡 3) x₀ (φ.symm z) (φ.symm z))) φ.target := by
    refine contDiffOn_clm_apply.2 fun v => ?_
    refine ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
      fun _ : Fin 1 => v).contDiff.comp_contDiffOn (hα.1 x₀)).congr fun z _ => ?_
    exact (ContinuousLinearMap.ext_iff.1 (covector_formInChart x₀ z) v).symm.trans
      (covector_apply _ v)
  have hr : ContDiffOn ℝ ∞ (fun z => tangentCoordChange (𝓡 3) (φ.symm z) x₀ (φ.symm z)
      (X (φ.symm z))) φ.target := by
    intro z hz
    have hx : φ.symm z ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).source :=
      extChartAt_source (𝓡 3) x₀ ▸ φ.map_target hz
    have h1 := ((Bundle.Trivialization.contMDiffAt_iff (n := ∞) (IM := 𝓡 3) (IB := 𝓡 3)
      (e := trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) x₀)
      (f := fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) hx).1 (hX (φ.symm z))).2
    exact (h1.comp_contMDiffWithinAt z (contMDiffOn_extChartAt_symm x₀ z hz)).contDiffWithinAt
  refine contDiffOn_clm_apply.2 fun e => ?_
  refine ((ha.clm_apply (contDiffOn_const (c := e.2))).neg.prodMk
    (((contDiffOn_const (c := e.1)).smul hr).add
    ((hJ.1 x₀).clm_apply (contDiffOn_const (c := e.2))))).congr fun z hz => ?_
  refine Prod.ext ?_ ?_
  · exact congrArg Neg.neg rfl
  · set x := φ.symm z
    let J' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := J x
    let r : EuclideanSpace ℝ (Fin 3) := X x
    show tangentCoordChange (𝓡 3) x x₀ x (e.1 • reebVector α x +
      J' (tangentCoordChange (𝓡 3) x₀ x x e.2)) = e.1 • tangentCoordChange (𝓡 3) x x₀ x r +
        tangentCoordChange (𝓡 3) x x₀ x (J' (tangentCoordChange (𝓡 3) x₀ x x e.2))
    rw [show reebVector α x = r from hR x, map_add, map_smul]

/-- The curve `u` in the chart at `z₀` of the surface and the chart at `x₀` of the manifold. -/
def reading (u : Parametrisation M) (x₀ : M) (z₀ : u.Domain) (ζ : ℂ) :
    ℝ × EuclideanSpace ℝ (Fin 3) :=
  ((u.map ((chartAt ℂ z₀).symm ζ)).1, extChartAt (𝓡 3) x₀ (u.map ((chartAt ℂ z₀).symm ζ)).2)

/-- The coordinates of the points off the punctures which the curve maps to the chart at `x₀`. -/
def readingSet (u : Parametrisation M) (x₀ : M) (z₀ : u.Domain) : Set ℂ :=
  (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹'
    (u.interior ∩ (fun z => (u.map z).2) ⁻¹' (extChartAt (𝓡 3) x₀).source)

variable {u : Parametrisation M}

/-- These coordinates form an open set. -/
theorem isOpen_readingSet (hu : u.IsCurve α J) (x₀ : M) (z₀ : u.Domain) :
    IsOpen (readingSet u x₀ z₀) := by
  obtain ⟨-, hT, -, -, hs, -⟩ := hu
  exact (chartAt ℂ z₀).isOpen_inter_preimage_symm
    (hs.continuousOn.snd.isOpen_inter_preimage u.isOpen_compl_punctures (isOpen_extChartAt_source x₀))

/-- The derivative of the curve in the charts. -/
theorem exists_hasFDerivAt_reading (hu : u.IsCurve α J) {x₀ : M} {z₀ : u.Domain} {ζ : ℂ}
    (hζ : ζ ∈ readingSet u x₀ z₀) : ∃ c : ℂ, c ≠ 0 ∧ HasFDerivAt (reading u x₀ z₀)
      (((ContinuousLinearMap.id ℝ ℝ).prodMap (tangentCoordChange (𝓡 3)
        (u.map ((chartAt ℂ z₀).symm ζ)).2 x₀ (u.map ((chartAt ℂ z₀).symm ζ)).2)).comp
        ((curveDeriv u ((chartAt ℂ z₀).symm ζ)).comp (c • ContinuousLinearMap.id ℝ ℂ))) ζ := by
  obtain ⟨-, hT, -, hD, hs, -⟩ := hu
  set κ := chartAt ℂ z₀
  set z := κ.symm ζ
  have hz : z ∈ u.interior := hζ.2.1
  have : IsManifold 𝓘(ℂ) 1 u.Domain := IsManifold.of_le (n := ω) le_top
  have hκ := mdifferentiable_of_mem_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ z₀)
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℂ] ℂ, mfderiv 𝓘(ℂ) 𝓘(ℂ) κ.symm ζ = L := ⟨_, rfl⟩
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ.symm ζ (L.restrictScalars ℝ) :=
    hL ▸ HeegaardFloer.Conjugation.hasMFDerivAt_real (hκ.mdifferentiableAt_symm hζ.1)
  obtain ⟨L', hL'⟩ : ∃ L' : ℂ →L[ℂ] ℂ, mfderiv 𝓘(ℂ) 𝓘(ℂ) κ z = L' := ⟨_, rfl⟩
  have hc : L 1 ≠ 0 := fun h0 => by
    have h3 : L'.comp L = ContinuousLinearMap.id ℂ ℂ := by
      rw [← hL, ← hL']
      exact hκ.comp_symm_deriv hζ.1
    have h4 := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) h3
    rw [ContinuousLinearMap.comp_apply, h0, map_zero] at h4
    exact zero_ne_one h4
  refine ⟨L 1, hc, ?_⟩
  have hu := hs.contMDiffAt (u.isOpen_compl_punctures.mem_nhds hz)
  have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z' => (u.map z').1) z (u.heightDeriv z) :=
    (hu.fst.mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun z' => (u.map z').2) z (u.projDeriv z) :=
    (hu.snd.mdifferentiableAt (by simp)).hasMFDerivAt
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have h5 : HasMFDerivAt (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x₀) (u.map z).2
      (tangentCoordChange (𝓡 3) (u.map z).2 x₀ (u.map z).2) :=
    mfderiv_chart hζ.2.2 ▸ (mdifferentiableAt_extChartAt
      (extChartAt_source (𝓡 3) x₀ ▸ hζ.2.2)).hasMFDerivAt
  have h6 := (h3.comp ζ h2).hasFDerivAt
  have h7 := ((h5.comp z h4).comp ζ h2).hasFDerivAt
  refine (h6.prodMk h7).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have h8 : L v = L 1 * v := by
    have h9 := L.map_smul v 1
    rwa [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at h9
  exact congrArg (fun a : ℂ => (u.heightDeriv z a, tangentCoordChange (𝓡 3) (u.map z).2 x₀
    (u.map z).2 (u.projDeriv z a))) h8

/-- The structure read in a chart squares to minus one. -/
theorem structureInChart_sq (hα : Manifold3.IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {x₀ : M} {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ (extChartAt (𝓡 3) x₀).target)
    (e : ℝ × EuclideanSpace ℝ (Fin 3)) :
    structureInChart α J x₀ y (structureInChart α J x₀ y e) = -e := by
  set q := (extChartAt (𝓡 3) x₀).symm y
  have hq : q ∈ (extChartAt (𝓡 3) x₀).source := (extChartAt (𝓡 3) x₀).map_target hy
  have h₁ := coordChange_cancel hq
  have h₂ := coordChange_cancel' hq
  simp only [structureInChart, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap',
    Prod.map, ContinuousLinearMap.id_apply, q] at h₁ h₂ ⊢
  simp only [h₁, Prod.mk.eta, complexStructure_sq hα hJ]
  exact Prod.ext rfl ((map_neg _ _).trans (congrArg Neg.neg (h₂ _)))

/-- The structure at a point in a chart there. -/
theorem structureInChart_apply {x₀ x : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source)
    (e : ℝ × EuclideanSpace ℝ (Fin 3)) :
    structureInChart α J x₀ (extChartAt (𝓡 3) x₀ x)
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (tangentCoordChange (𝓡 3) x x₀ x) e) =
    (ContinuousLinearMap.id ℝ ℝ).prodMap (tangentCoordChange (𝓡 3) x x₀ x)
      (complexStructure α J x e) := by
  simp only [structureInChart, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap',
    Prod.map, ContinuousLinearMap.id_apply, (extChartAt (𝓡 3) x₀).left_inv hx,
    coordChange_cancel hx]

/-- The curve is holomorphic in the charts. -/
theorem isHolomorphicOn_reading (hα : Manifold3.IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J) (x₀ : M) (z₀ : u.Domain) :
    HolomorphicCurve.IsHolomorphicOn (fun e => structureInChart α J x₀ e.2) (reading u x₀ z₀)
      (readingSet u x₀ z₀) := by
  obtain ⟨-, hT, -, hD, hs, hh, -⟩ := id hu
  have : IsManifold 𝓘(ℝ, ℂ) ∞ u.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real _
  set κ := chartAt ℂ z₀
  refine ⟨?_, fun ζ hζ => ?_⟩
  · have h1 : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (u.map ∘ κ.symm) (readingSet u x₀ z₀) :=
      hs.comp ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z₀)).mono fun ζ hζ => hζ.1)
        fun ζ hζ => hζ.2.1
    have h2 := (contMDiffOn_extChartAt (I := 𝓡 3) (n := ∞) (x := x₀)).comp
      (contMDiff_snd.comp_contMDiffOn h1) fun ζ hζ =>
        (extChartAt_source (𝓡 3) x₀ ▸ hζ.2.2 : _ ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).source)
    exact (contMDiffOn_iff_contDiffOn.1 (contMDiff_fst.comp_contMDiffOn h1)).prodMk
      (contMDiffOn_iff_contDiffOn.1 h2)
  · obtain ⟨c, hc, hd⟩ := exists_hasFDerivAt_reading hu hζ
    have h1 := curveDeriv_mul_I hα hJ (hh _ hζ.2.1) c
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, mul_one]
    rw [mul_comm c, h1]
    refine (congrArg _ (structureInChart_apply hζ.2.2 _)).trans ?_
    rw [complexStructure_sq hα hJ, map_neg, add_neg_cancel]

/-- The curve is immersed where it is in the charts. -/
theorem fderiv_reading_eq_zero_iff (hu : u.IsCurve α J) {x₀ : M} {z₀ : u.Domain} {ζ : ℂ}
    (hζ : ζ ∈ readingSet u x₀ z₀) :
    fderiv ℝ (reading u x₀ z₀) ζ = 0 ↔ curveDeriv u ((chartAt ℂ z₀).symm ζ) = 0 := by
  obtain ⟨c, hc, hd⟩ := exists_hasFDerivAt_reading hu hζ
  rw [hd.fderiv]
  refine ⟨fun h => ContinuousLinearMap.ext fun v => ?_, fun h => by rw [h]; simp⟩
  have h1 := congrArg (fun T : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => T (c⁻¹ * v)) h
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, mul_inv_cancel_left₀ hc, zero_apply] at h1
  have h2 := congrArg Prod.snd h1
  refine Prod.ext (show (curveDeriv u _ v).1 = 0 from congrArg Prod.fst h1) ?_
  rw [← coordChange_cancel hζ.2.2 (curveDeriv u _ v).2]
  exact (congrArg _ h2).trans (map_zero _)

end EmbeddedContact
