/-
The face of a boundary cluster in straight coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Limit
import Canon.Lemmas.FieldTheory.BVBFV.Faces.RelativeDomain
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterExtension
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FaceChartSign
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FaceInduction
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ModelDeterminant
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.TameFactors

/-!
# The face of a boundary cluster in straight coordinates

The face of a cluster is defined in the charts at the point of collapse.  In straight coordinates
at a configuration of the locus the relative positions change by the affine map of the change of
charts, so up to sign the face is the integral of the density in straight coordinates.

* `BVBFV.tendsto_boundaryClusterIntegrand`: the limit of the integrand of the face.
* `BVBFV.boundaryClusterFace_straight`: **the face in straight coordinates.**
-/

open Set Filter Module MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- The value of a form on two frames is given by their determinants. -/
theorem apply_append_frames {V Z₁ Z₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z₁] [Module ℝ Z₁] [AddCommGroup Z₂] [Module ℝ Z₂] {q N : ℕ}
    (Θ : V [⋀^Fin (q + N)]→L[ℝ] ℝ) (emb₁ : Z₁ →ₗ[ℝ] V) (emb₂ : Z₂ →ₗ[ℝ] V)
    (e₁ : Basis (Fin q) ℝ Z₁) (e₂ : Basis (Fin N) ℝ Z₂) (w : Fin q → Z₁) (f : Fin N → Z₂) :
    Θ (Fin.append (emb₁ ∘ w) (emb₂ ∘ f)) =
      e₁.det w * e₂.det f * Θ (Fin.append (emb₁ ∘ e₁) (emb₂ ∘ e₂)) := by
  have h1 := congrArg (fun a : Z₁ [⋀^Fin q]→ₗ[ℝ] ℝ => a w)
    (((appendContraction (emb₂ ∘ f) Θ).compLinearMap emb₁).eq_smul_basis_det e₁)
  have h2 := apply_append_eq_det_mul Θ (emb₁ ∘ e₁) emb₂ e₂ (e₂.constr ℝ f)
  have hf : ⇑(e₂.constr ℝ f) ∘ ⇑e₂ = f := funext fun i => e₂.constr_basis ℝ f i
  have hdet : LinearMap.det (e₂.constr ℝ f) = e₂.det f := by
    conv_rhs => rw [← hf, e₂.det_comp, e₂.det_self, mul_one]
  rw [hf, hdet] at h2
  simp only [AlternatingMap.smul_apply, smul_eq_mul, AlternatingMap.compLinearMap_apply] at h1
  refine h1.trans ?_
  show Θ (Fin.append (emb₁ ∘ e₁) (emb₂ ∘ f)) * e₁.det w = _
  rw [h2]
  ring

/-- The product of forms depending continuously on a parameter does so. -/
theorem continuousOn_wedgeForm {X V J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set X} (q : J → ℕ)
    (a : ∀ j, X → V [⋀^Fin (q j)]→L[ℝ] ℝ) {N : ℕ} (L : List J)
    (ha : ∀ j ∈ L, ContinuousOn (a j) s) :
    ContinuousOn (fun x => wedgeForm N (L.map fun j => (⟨q j, a j x⟩ : HomForm V))) s :=
  (contDiffOn_wedgeForm (m := 0) q a L fun j hj => contDiffOn_zero.2 (ha j hj)).continuousOn

variable {n k m : ℕ} {P : PolarisedManifold n} {x₀ : Fin k → P.M} {y₀ : Fin m → P.N}

section Coordinates

variable {k' kOut m' mOut : ℕ} {σ : Fin (k' + 1) ⊕ Fin kOut ≃ Fin k}
  {π : Fin m' ⊕ Fin mOut ≃ Fin m}

/-- The differential of a point of the cluster in blown-up coordinates. -/
theorem configurationPosition_fderiv_boundaryBlowup (a : FacePoint k' m')
    (x v : ℝ × (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m')) :
    configurationPosition (boundaryClusterIndex σ π a) (fderiv ℝ (boundaryBlowup σ π) x v) =
      fderiv ℝ (masterPoint a) (x.1, (x.2.1.2 0, x.2.2)) (v.1, (v.2.1.2 0, v.2.2)) := by
  let L : (ℝ × (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m')) →L[ℝ]
      ℝ × FaceSpace n k' m' :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).prod
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  have h : configurationPosition (boundaryClusterIndex σ π a) ∘ boundaryBlowup (n := n) σ π =
      masterPoint a ∘ L := funext fun x => configurationPosition_boundaryBlowup σ π a x
  have h1 := congrArg (fun f => fderiv ℝ f x v) h
  rw [fderiv_comp x (ContinuousLinearMap.differentiableAt _)
      ((contDiff_boundaryBlowup (r := 1) σ π).differentiable one_ne_zero x),
    fderiv_comp x ((contDiff_masterPoint (r := 1) a).differentiable one_ne_zero _)
      L.differentiableAt] at h1
  simpa [L] using h1

/-- The differential of a point outside the cluster in blown-up coordinates. -/
theorem configurationPosition_fderiv_boundaryBlowup_outer (e : Fin kOut ⊕ Fin mOut)
    (x v : ℝ × (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m')) :
    configurationPosition (boundaryOuterIndex σ π e) (fderiv ℝ (boundaryBlowup σ π) x v) =
      configurationPosition (Sum.map id Fin.succ e) v.2.1 := by
  let L : (ℝ × (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m')) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) :=
    (configurationPosition (Sum.map id Fin.succ e)).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have h : configurationPosition (boundaryOuterIndex σ π e) ∘ boundaryBlowup (n := n) σ π = L :=
    funext fun x => configurationPosition_boundaryBlowup_outer σ π e x
  have h1 := congrArg (fun f => fderiv ℝ f x v) h
  rw [fderiv_comp x (ContinuousLinearMap.differentiableAt _)
      ((contDiff_boundaryBlowup (r := 1) σ π).differentiable one_ne_zero x),
    L.fderiv] at h1
  simpa [L] using h1

end Coordinates

section Cluster

variable {G : GaugeData n P.M P.N} {k' kOut m' mOut : ℕ} {σ : Fin (k' + 1) ⊕ Fin kOut ≃ Fin k}
  {π : Fin m' ⊕ Fin mOut ≃ Fin m} {p₀ : P.N} {b : ConfigurationVector n kOut (mOut + 1)}
  (hincl : G.incl = P.incl) (hbase : (x₀, y₀) ∈ boundaryLocus P σ π)
  (hp₀ : P.incl p₀ = x₀ (σ (Sum.inl 0)))

include hincl hbase hp₀

omit hincl in
/-- In the locus the boundary points of the cluster are at the point of collapse. -/
theorem side_eq_of_mem_boundaryLocus (i : Fin m') : y₀ (π (Sum.inl i)) = p₀ :=
  P.isBoundary.2.1.injective ((hbase.2.2 i).trans hp₀.symm)

omit hincl in
/-- A configuration of the stratum with relative positions in the domain is in the blown-up
region. -/
theorem zero_mem_boundaryBlowupRegion
    (hb : b ∈ straightInterior P (outerBulk P x₀ σ) (outerBoundary π P y₀ p₀))
    {z : ConfigurationVector n k' m'} (hz : z ∈ relativeDomain m') :
    ((0 : ℝ), (b, z)) ∈ boundaryBlowupRegion σ π P x₀ y₀ p₀ := by
  refine ⟨le_rfl, hz, hb, ⟨fun v => ?_, fun c => ?_⟩, fun h => absurd h (lt_irrefl _)⟩
  · obtain ⟨i | i, rfl⟩ := σ.surjective v
    · rw [show x₀ (σ (Sum.inl i)) = P.incl p₀ from (hbase.2.1 i).trans hp₀.symm]
      rw [show (boundaryBlowup σ π (0, (b, z))).1 (σ (Sum.inl i)) = horizontalLift n (b.2 0) by
        simp [boundaryBlowup, boundaryModelMap_fst_inl]]
      exact hb.1.1.2 0
    · simpa [boundaryBlowup, boundaryModelMap_fst_inr] using hb.1.1.1 i
  · obtain ⟨i | i, rfl⟩ := π.surjective c
    · rw [side_eq_of_mem_boundaryLocus hbase hp₀ i]
      simpa [boundaryBlowup, boundaryModelMap_snd_inl] using hb.1.1.2 0
    · simpa [boundaryBlowup, boundaryModelMap_snd_inr] using hb.1.1.2 i.succ

variable {t : ℝ} {u : ConfigurationVector n k' m'} {p : P.N}

omit hincl in
/-- Collapsing points in straight coordinates at the base. -/
theorem straight_boundaryBlowup_normalise (hp : p = boundaryParam P p₀ (b.2 0))
    (hscale : collapseCoord p₀ p G t (Sum.inl (0 : Fin (k' + 1)))
      ((0 : EuclideanSpace ℝ (Fin n)), u) 0 ≠ 0)
    (hsrc : ∀ a, collapseMap p G t a ((0 : EuclideanSpace ℝ (Fin n)), u) ∈
      (extChartAt (𝓡∂ (n + 1)) (P.incl p₀)).source) :
    let N := normalise (collapseCoord p₀ p G t) ((0 : EuclideanSpace ℝ (Fin n)), u)
    let v := boundaryBlowup σ π (N.1, ((b.1, Fin.cons N.2.1 (Fin.tail b.2)), N.2.2))
    straightBulk P x₀ v = (boundaryClusterPoints G σ π (straightBulk P (outerBulk P x₀ σ) b)
        (straightBoundary P (outerBoundary π P y₀ p₀) b) t u).1 ∧
      straightBoundary P y₀ v = (boundaryClusterPoints G σ π
        (straightBulk P (outerBulk P x₀ σ) b)
        (straightBoundary P (outerBoundary π P y₀ p₀) b) t u).2 := by
  intro N v
  have hy0 : straightBoundary P (outerBoundary π P y₀ p₀) b 0 = p := hp.symm
  have hN : ∀ a, configurationPosition (boundaryClusterIndex σ π a) v =
      collapseCoord p₀ p G t a ((0 : EuclideanSpace ℝ (Fin n)), u) := fun a => by
    rw [configurationPosition_boundaryBlowup]
    simp only [Fin.cons_zero]
    refine masterPoint_normalise hscale (fun c => ?_) a
    exact (congrArg (fun X : EuclideanSpace ℝ (Fin (n + 1)) => X 0)
      (extChartAt_incl (hsrc (Sum.inr c)))).trans (horizontalLift_apply_zero _)
  refine ⟨funext fun i => ?_, funext fun c => ?_⟩
  · obtain ⟨i | i, rfl⟩ := σ.surjective i
    · have h := hN (Sum.inl i)
      show (extChartAt (𝓡∂ (n + 1)) (x₀ (σ (Sum.inl i)))).symm (v.1 (σ (Sum.inl i))) = _
      rw [show x₀ (σ (Sum.inl i)) = P.incl p₀ from (hbase.2.1 i).trans hp₀.symm,
        show v.1 (σ (Sum.inl i)) = collapseCoord p₀ p G t (Sum.inl i) (0, u) from
          (configurationPosition_inl _ v).symm.trans h, collapseCoord,
        (extChartAt (𝓡∂ (n + 1)) (P.incl p₀)).left_inv (hsrc (Sum.inl i))]
      simp [boundaryClusterPoints, hy0, collapseMap, FaceGraph.movingPoint]
    · simp [boundaryClusterPoints, v, configurationBulkPoint, boundaryBlowup,
        boundaryModelMap_fst_inr]
  · obtain ⟨i | i, rfl⟩ := π.surjective c
    · have h := congrArg horizontalPart (hN (Sum.inr i))
      rw [show configurationPosition (boundaryClusterIndex σ π (Sum.inr i)) v =
        horizontalLift n (v.2 (π (Sum.inl i))) from configurationPosition_inr _ v,
        horizontalPart_horizontalLift] at h
      show boundaryParam P (y₀ (π (Sum.inl i))) (v.2 (π (Sum.inl i))) = _
      rw [side_eq_of_mem_boundaryLocus hbase hp₀ i, h]
      refine (boundaryParam_boundaryCoord (hsrc (Sum.inr i))).trans ?_
      simp [boundaryClusterPoints, hy0, collapsePoints]
    · simp [boundaryClusterPoints, v, straightBoundary, Fin.tail, boundaryBlowup,
        boundaryModelMap_snd_inr]

omit hincl in
/-- The differential of collapsing points in straight coordinates at the base. -/
theorem straightTangent_fderiv_boundaryBlowup_normalise (hp : p = boundaryParam P p₀ (b.2 0))
    {D : FacePoint k' m' → FaceSpace n k' m' →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hD : ∀ a, HasFDerivAt (collapseCoord p₀ p G t a) (D a)
      ((0 : EuclideanSpace ℝ (Fin n)), u))
    (hscale : collapseCoord p₀ p G t (Sum.inl (0 : Fin (k' + 1)))
      ((0 : EuclideanSpace ℝ (Fin n)), u) 0 ≠ 0)
    (hsrc : ∀ᶠ z in 𝓝 ((0 : EuclideanSpace ℝ (Fin n)), u), ∀ a,
      collapseMap p G t a z ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl p₀)).source)
    {DN : FaceSpace n k' m' →L[ℝ] ℝ × FaceSpace n k' m'}
    (hDN : HasFDerivAt (normalise (collapseCoord p₀ p G t)) DN
      ((0 : EuclideanSpace ℝ (Fin n)), u))
    (η : ConfigurationVector n kOut (mOut + 1)) (ν : ConfigurationVector n k' m') :
    let N := normalise (collapseCoord p₀ p G t) ((0 : EuclideanSpace ℝ (Fin n)), u)
    let x := (N.1, ((b.1, Fin.cons N.2.1 (Fin.tail b.2)), N.2.2))
    let d := DN ((straightTangent P (outerBulk P x₀ σ) (outerBoundary π P y₀ p₀) b η).2 0, ν)
    straightTangent P x₀ y₀ (boundaryBlowup σ π x)
        (fderiv ℝ (boundaryBlowup σ π) x (d.1, ((η.1, Fin.cons d.2.1 (Fin.tail η.2)), d.2.2))) =
      boundaryClusterDeriv G σ π p t u
        (straightTangent P (outerBulk P x₀ σ) (outerBoundary π P y₀ p₀) b η, ν) := by
  intro N x d
  set w : FaceSpace n k' m' := ((0 : EuclideanSpace ℝ (Fin n)), u)
  set ζ : EuclideanSpace ℝ (Fin n) :=
    (straightTangent P (outerBulk P x₀ σ) (outerBoundary π P y₀ p₀) b η).2 0 with hζ
  set v := boundaryBlowup σ π x
  set V : ℝ × (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m') :=
    (d.1, ((η.1, Fin.cons d.2.1 (Fin.tail η.2)), d.2.2))
  have hpts := straight_boundaryBlowup_normalise (b := b) (t := t) (u := u) hbase hp₀ hp hscale
    hsrc.self_of_nhds
  have hpos := fun a => configurationPosition_boundaryBlowup σ π a x
  have hne : ∀ᶠ z in 𝓝 w, collapseCoord p₀ p G t (Sum.inl (0 : Fin (k' + 1))) z 0 ≠ 0 :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.continuousAt.comp
      (hD (Sum.inl 0)).continuousAt).tendsto).eventually_ne hscale
  have hN : ∀ a, (masterPoint a ∘ normalise (collapseCoord p₀ p G t)) =ᶠ[𝓝 w]
      collapseCoord p₀ p G t a := fun a => by
    filter_upwards [hsrc, hne] with z hs hz
    refine masterPoint_normalise hz (fun c => ?_) a
    exact (congrArg (fun X : EuclideanSpace ℝ (Fin (n + 1)) => X 0)
      (extChartAt_incl (hs (Sum.inr c)))).trans (horizontalLift_apply_zero _)
  have hchain : ∀ a, configurationPosition (boundaryClusterIndex σ π a)
      (fderiv ℝ (boundaryBlowup σ π) x V) = D a (ζ, ν) := fun a => by
    rw [configurationPosition_fderiv_boundaryBlowup]
    have h := ((contDiff_masterPoint (r := 1) a).differentiable one_ne_zero _).hasFDerivAt.comp w
      hDN
    rw [← h.unique ((hD a).congr_of_eventuallyEq (hN a))]
    simp [x, V, d, N, w, hζ]
  have hbulk : ∀ i, straightBulk P x₀ v (σ (Sum.inl i)) = collapseMap p G t (Sum.inl i) w :=
    fun i => by
      rw [congrFun hpts.1]
      simp [boundaryClusterPoints, collapseMap, FaceGraph.movingPoint, w,
        show straightBoundary P (outerBoundary π P y₀ p₀) b 0 = p from hp.symm]
  refine Prod.ext (funext fun i => ?_) (funext fun c => ?_)
  · obtain ⟨i | i, rfl⟩ := σ.surjective i
    · have hR : (boundaryClusterDeriv G σ π p t u
          (straightTangent P (outerBulk P x₀ σ) (outerBoundary π P y₀ p₀) b η, ν)).1
            (σ (Sum.inl i)) = (show FaceSpace n k' m' →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv 𝓘(ℝ, FaceSpace n k' m') (𝓡∂ (n + 1)) (collapseMap p G t (Sum.inl i)) w)
            (ζ, ν) := by
        simp [boundaryClusterDeriv, collapseDeriv, hζ, w]
        rfl
      rw [hR, (mfderiv_eq_of_eventuallyEq (I := 𝓡∂ (n + 1)) (x₀ := P.incl p₀)
        (hD (Sum.inl i)).differentiableAt
        (hsrc.mono fun z hz => (extChartAt _ _).map_source (hz (Sum.inl i)))
        (hsrc.mono fun z hz => ((extChartAt _ _).left_inv (hz (Sum.inl i))).symm)).2,
        (hD (Sum.inl i)).fderiv, ← hbulk]
      show tangentCoordChange (𝓡∂ (n + 1)) (x₀ (σ (Sum.inl i)))
        (straightBulk P x₀ v (σ (Sum.inl i))) (straightBulk P x₀ v (σ (Sum.inl i))) _ = _
      rw [show x₀ (σ (Sum.inl i)) = P.incl p₀ from (hbase.2.1 i).trans hp₀.symm,
        ContinuousLinearMap.comp_apply, ← hchain (Sum.inl i)]
      rfl
    · have h := configurationPosition_fderiv_boundaryBlowup_outer (σ := σ) (π := π) (Sum.inl i)
        x V
      simp only [configurationPosition_inl, Sum.map_inl, Function.comp_apply, id] at h
      have hq : straightBulk P x₀ v (σ (Sum.inr i)) = straightBulk P (outerBulk P x₀ σ) b i := by
        rw [congrFun hpts.1]
        simp [boundaryClusterPoints]
      show tangentCoordChange (𝓡∂ (n + 1)) (x₀ (σ (Sum.inr i)))
        (straightBulk P x₀ v (σ (Sum.inr i))) (straightBulk P x₀ v (σ (Sum.inr i)))
        ((fderiv ℝ (boundaryBlowup σ π) x V).1 (σ (Sum.inr i))) = _
      rw [hq, h]
      simp [boundaryClusterDeriv, straightTangent, V]
  · obtain ⟨i | i, rfl⟩ := π.surjective c
    · let c : FaceSpace n k' m' → EuclideanSpace ℝ (Fin n) := fun z =>
        horizontalPart (collapseCoord p₀ p G t (Sum.inr i) z)
      have hc : HasFDerivAt c ((horizontalProj n).comp (D (Sum.inr i))) w := by
        simpa [Function.comp_def] using
          (horizontalProj n).hasFDerivAt.comp w (hD (Sum.inr i))
      have hrange : c w ∈ boundaryCoordRange P p₀ :=
        boundaryCoord_mem_range (hsrc.self_of_nhds (Sum.inr i))
      have hm := (((contMDiffAt_boundaryParam hrange).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp w hc.hasMFDerivAt).congr_of_eventuallyEq
          (f₁ := fun z => (collapsePoints G p t z).2 i)
          (hsrc.mono fun z hz => (boundaryParam_boundaryCoord (hz (Sum.inr i))).symm)
      have hv : v.2 (π (Sum.inl i)) = c w := by
        have h := congrArg horizontalPart ((hpos (Sum.inr i)).trans
          ((congrArg (masterPoint (Sum.inr i)) (show (x.1, (x.2.1.2 0, x.2.2)) = N by
            simp [x])).trans (hN (Sum.inr i)).self_of_nhds))
        rwa [show configurationPosition (boundaryClusterIndex σ π (Sum.inr i)) v =
          horizontalLift n (v.2 (π (Sum.inl i))) from configurationPosition_inr _ v,
          horizontalPart_horizontalLift] at h
      have hR : (boundaryClusterDeriv G σ π p t u
          (straightTangent P (outerBulk P x₀ σ) (outerBoundary π P y₀ p₀) b η, ν)).2
            (π (Sum.inl i)) = (show FaceSpace n k' m' →L[ℝ] EuclideanSpace ℝ (Fin n) from
          mfderiv 𝓘(ℝ, FaceSpace n k' m') (𝓡 n) (fun z => (collapsePoints G p t z).2 i) w)
            (ζ, ν) := by
        simp [boundaryClusterDeriv, collapseDeriv, hζ, w]
        rfl
      rw [hR, hm.mfderiv]
      have h := congrArg horizontalPart (hchain (Sum.inr i))
      rw [show configurationPosition (boundaryClusterIndex σ π (Sum.inr i))
          (fderiv ℝ (boundaryBlowup σ π) x V) =
          horizontalLift n ((fderiv ℝ (boundaryBlowup σ π) x V).2 (π (Sum.inl i))) from
        configurationPosition_inr _ _, horizontalPart_horizontalLift,
        ← horizontalProj_eq_horizontalPart] at h
      show (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (boundaryParam P (y₀ (π (Sum.inl i))))
          (v.2 (π (Sum.inl i)))) ((fderiv ℝ (boundaryBlowup σ π) x V).2 (π (Sum.inl i))) = _
      rw [side_eq_of_mem_boundaryLocus hbase hp₀ i, hv, h]
      rfl
    · have h := congrArg horizontalPart
        (configurationPosition_fderiv_boundaryBlowup_outer (σ := σ) (π := π) (Sum.inr i) x V)
      simp only [configurationPosition_inr, Sum.map_inr, Function.comp_apply,
        horizontalPart_horizontalLift] at h
      have hv : v.2 (π (Sum.inr i)) = b.2 i.succ := by
        simp [v, x, boundaryBlowup, boundaryModelMap_snd_inr, Fin.tail]
      show (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (boundaryParam P (y₀ (π (Sum.inr i))))
        (v.2 (π (Sum.inr i)))) ((fderiv ℝ (boundaryBlowup σ π) x V).2 (π (Sum.inr i))) = _
      rw [hv, h]
      simp [boundaryClusterDeriv, straightTangent, V, Fin.tail]
      rfl

/-- **The limit of the integrand of the face** in straight coordinates. -/
theorem tendsto_boundaryClusterIntegrand (heta : IsSmoothOnTwoPoints P G.eta)
    {S : List (PointFactor n k m P.M P.N)} (hS : ∀ j ∈ S, j.IsRegular)
    (hb : b ∈ straightInterior P (outerBulk P x₀ σ) (outerBoundary π P y₀ p₀))
    (hp : p = boundaryParam P p₀ (b.2 0)) (hu : u ∈ relativeDomain m')
    (w : Fin (kOut * (n + 1) + (mOut + 1) * n) → ConfigurationVector n kOut (mOut + 1)) :
    Tendsto (fun t : ℝ => wedgeValue
        (valueList G S
          (boundaryClusterPoints G σ π (straightBulk P (outerBulk P x₀ σ) b)
            (straightBoundary P (outerBoundary π P y₀ p₀) b) t u).1
          (boundaryClusterPoints G σ π (straightBulk P (outerBulk P x₀ σ) b)
            (straightBoundary P (outerBoundary π P y₀ p₀) b) t u).2)
        (boundaryClusterDeriv G σ π p t u ∘
          Fin.append (fun i =>
            (straightTangent P (outerBulk P x₀ σ) (outerBoundary π P y₀ p₀) b (w i), 0))
            fun i => (0, relativeFrame i)))
      (𝓝[>] 0)
      (𝓝 ((configurationBasis n kOut (mOut + 1)).det w * (-1) ^ k' *
        ((relativeLinear k' m' (collapseHeight P p₀ p) (boundaryFrame P p₀ p)
            (collapseDrift P p₀ p)).det *
          boundaryDensity σ π P x₀ y₀ G S (b, collapseAction P p₀ p u)))) := by
  classical
  have hb0 : b.2 0 ∈ boundaryCoordRange P p₀ := hb.1.1.2 0
  have hy : P.incl p ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl p₀)).source :=
    hp.symm ▸ incl_boundaryParam_mem_source hb0
  have hcoord : boundaryCoord P p₀ p = b.2 0 := hp.symm ▸ boundaryCoord_boundaryParam hb0
  set T := boundaryFrame P p₀ p with hTdef
  set κ := collapseHeight P p₀ p
  have hκT : (κ⁻¹ • T).det ≠ 0 := by
    refine (LinearEquiv.ofBijective (κ⁻¹ • T).toLinearMap ?_).isUnit_det'.ne_zero
    have := (MulAction.bijective₀ (α := EuclideanSpace ℝ (Fin n))
      (inv_ne_zero (collapseHeight_pos hy).ne')).comp (boundaryFrame_bijective hy)
    exact this
  set u' := collapseAction P p₀ p u
  have hu' : u' ∈ relativeDomain (n := n) (k' := k') m' :=
    (image_relativeAffine_relativeDomain hκT _).2 ▸ mem_image_of_mem _ hu
  set R := boundaryBlowupRegion σ π P x₀ y₀ p₀
  have hz0 := zero_mem_boundaryBlowupRegion hbase hp₀ hb hu'
  -- the coordinates
  let N : ℝ → ℝ × FaceSpace n k' m' := fun t =>
    normalise (collapseCoord p₀ p G t) ((0 : EuclideanSpace ℝ (Fin n)), u)
  let x : ℝ → ℝ × (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m') :=
    fun t => ((N t).1, ((b.1, Fin.cons (N t).2.1 (Fin.tail b.2)), (N t).2.2))
  have hx : Tendsto x (𝓝[>] 0) (𝓝 (0, (b, u'))) := by
    have hN := tendsto_normalise_collapse hy hincl hu.1
    rw [hcoord] at hN
    have hc : Continuous fun q : ℝ × FaceSpace n k' m' =>
        ((q.1, ((b.1, Fin.cons q.2.1 (Fin.tail b.2)), q.2.2)) :
          ℝ × (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m')) :=
      continuous_fst.prodMk ((continuous_const.prodMk
        (Continuous.finCons (A := fun _ : Fin (mOut + 1) => EuclideanSpace ℝ (Fin n))
          (continuous_fst.comp continuous_snd) continuous_const)).prodMk
          (continuous_snd.comp continuous_snd))
    have h := (hc.tendsto _).comp hN
    simp only [Fin.cons_self_tail] at h
    exact h
  have hxscale := eventually_collapseScale_pos hy hincl hu.1
  have hxreg : ∀ᶠ t in 𝓝[>] (0 : ℝ), x t ∈ R :=
    eventually_mem_boundaryBlowupRegion_of_tendsto hbase hp₀ hz0 hx hxscale
      (((continuous_snd.comp continuous_snd).tendsto _).comp hx |>.eventually
        (isOpen_relativeDomain.eventually_mem hu'))
      (((continuous_fst.comp continuous_snd).tendsto _).comp hx |>.eventually
        (isOpen_straightInterior.eventually_mem hb))
  -- the extension of the product
  choose! Φ hΦ hΦeq using fun j hj =>
    exists_boundaryExtension (G := G) heta hbase hp₀ (hS j hj)
  let Q := (kOut * (n + 1) + (mOut + 1) * n) + (k' * (n + 1) + m' * n)
  let Θ := fun x => wedgeForm Q (S.map fun j =>
    (⟨j.degree, Φ j x⟩ : HomForm (ℝ × (ConfigurationVector n kOut (mOut + 1) ×
      ConfigurationVector n k' m'))))
  have hΘ : ContinuousOn Θ R :=
    continuousOn_wedgeForm (fun j : PointFactor n k m P.M P.N => j.degree) (fun j => Φ j) S hΦ
  have hval : ∀ x ∈ R, 0 < x.1 → ∀ v : Fin Q → _, Θ x v = wedgeValue
      (valueList G S (straightBulk P x₀ (boundaryBlowup σ π x))
        (straightBoundary P y₀ (boundaryBlowup σ π x)))
      (((straightTangent P x₀ y₀ (boundaryBlowup σ π x)).comp
        (fderiv ℝ (boundaryBlowup σ π) x)) ∘ v) := fun x hx hpos v => by
    simp only [Θ]
    rw [wedgeForm_apply, ← wedgeValue_map_comp, valueList, List.map_map]
    refine congrArg (fun l => wedgeValue l v) (List.map_congr_left fun j hj => ?_)
    refine congrArg (Sigma.mk (β := fun q => _ [⋀^Fin q]→L[ℝ] ℝ) j.degree) ?_
    rw [hΦeq j hj x hx hpos, ← straightValue_eq hincl hx.2.2.2.1]
    rfl
  have hdens : boundaryDensity σ π P x₀ y₀ G S (b, u') =
      Θ (0, (b, u')) boundaryDensityFrame := by
    refine tendsto_nhds_unique
      ((exists_boundaryDensity_limit (G := G) heta hbase hp₀ hS).2 _ hz0)
      (Tendsto.congr' ?_ (((continuous_eval_const boundaryDensityFrame).comp_continuousOn
        hΘ _ hz0).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) _ rfl).mono_left
            nhdsWithin_le_nhds, eventually_mem_boundaryBlowupRegion hbase hp₀ hz0⟩)))
    filter_upwards [eventually_mem_boundaryBlowupRegion hbase hp₀ hz0, self_mem_nhdsWithin]
      with t ht (htp : 0 < t)
    simp only [Function.comp_apply, Θ, id]
    rw [wedgeForm_apply, ← wedgeValue_map_comp, List.map_map]
    refine congrArg (fun l => wedgeValue l _) (List.map_congr_left fun j hj => ?_)
    exact congrArg (Sigma.mk (β := fun q => _ [⋀^Fin q]→L[ℝ] ℝ) j.degree) (hΦeq j hj _ ht htp)
  -- the vectors
  obtain ⟨A, hA, hA1, hA2, hAd⟩ := exists_collapseDeriv hy hincl hu.1
  let out := straightTangent P (outerBulk P x₀ σ) (outerBoundary π P y₀ p₀) b
  let c : ℝ → ℝ := fun t => (collapseCoord p₀ p G t (Sum.inl (0 : Fin (k' + 1)))
    ((0 : EuclideanSpace ℝ (Fin n)), u) 0)⁻¹ * t
  let M : ℝ → ConfigurationVector n k' m' → ConfigurationVector n k' m' := fun t z =>
    (fun i => c t • A (Sum.inl i.succ) t (collapseLift P p (z.1 i)),
      fun i => c t • horizontalPart (A (Sum.inr i) t (horizontalLift n (z.2 i))))
  let v₀ : ℝ → ConfigurationVector n kOut (mOut + 1) →
      ℝ × (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m') := fun t η =>
    ((A (Sum.inl (0 : Fin (k' + 1))) t (inclDeriv P p ((out η).2 0))) 0,
      ((η.1, Fin.cons (horizontalPart (A (Sum.inl (0 : Fin (k' + 1))) t
        (inclDeriv P p ((out η).2 0)))) (Fin.tail η.2)), 0))
  let emb₁ : ConfigurationVector n kOut (mOut + 1) →ₗ[ℝ]
      ℝ × (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m') :=
    (LinearMap.inr ℝ ℝ _).comp (LinearMap.inl ℝ _ _)
  let emb₂ : ConfigurationVector n k' m' →ₗ[ℝ]
      ℝ × (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m') :=
    (LinearMap.inr ℝ ℝ _).comp (LinearMap.inr ℝ _ _)
  have hline : Tendsto (fun t : ℝ => (t, ((0 : EuclideanSpace ℝ (Fin n)), u))) (𝓝[>] 0)
      (𝓝[{x : ℝ × FaceSpace n k' m' | 0 < x.1}] (0, (0, u))) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_id.prodMk continuous_const).tendsto' _ _ rfl).mono_left
      nhdsWithin_le_nhds, self_mem_nhdsWithin⟩
  have heq : (fun t : ℝ => Θ (x t)
      (Fin.append (fun i => v₀ t (w i)) fun i => emb₂ (M t (relativeFrame i)))) =ᶠ[𝓝[>] 0]
      fun t => wedgeValue
        (valueList G S
          (boundaryClusterPoints G σ π (straightBulk P (outerBulk P x₀ σ) b)
            (straightBoundary P (outerBoundary π P y₀ p₀) b) t u).1
          (boundaryClusterPoints G σ π (straightBulk P (outerBulk P x₀ σ) b)
            (straightBoundary P (outerBoundary π P y₀ p₀) b) t u).2)
        (boundaryClusterDeriv G σ π p t u ∘
          Fin.append (fun i => (out (w i), 0)) fun i => (0, relativeFrame i)) := by
    filter_upwards [hxreg, hxscale, hAd,
      hline.eventually ((eventually_nhdsWithin_eventually_nhds_iff_of_isOpen
        (isOpen_lt continuous_const continuous_fst)).2 (eventually_collapse hy hincl hu.1))]
      with t htR hscale hd hsrc'
    have hsrc : ∀ᶠ z in 𝓝 ((0 : EuclideanSpace ℝ (Fin n)), u), ∀ a,
        collapseMap p G t a z ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl p₀)).source :=
      (Continuous.tendsto' (continuous_const.prodMk continuous_id) _
        (t, ((0 : EuclideanSpace ℝ (Fin n)), u)) rfl).eventually (hsrc'.mono fun z h => h.1)
    obtain ⟨DN, hDN, hDN1, hDN2⟩ :=
      exists_hasFDerivAt_normalise_collapse hscale.ne' (fun a => A a t) hd.1 hd.2
    let D : FacePoint k' m' → FaceSpace n k' m' →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      fun a => fderiv ℝ (collapseCoord p₀ p G t a) ((0 : EuclideanSpace ℝ (Fin n)), u)
    have hD : ∀ a, HasFDerivAt (collapseCoord p₀ p G t a) (D a)
        ((0 : EuclideanSpace ℝ (Fin n)), u) := fun a => match a with
      | Sum.inl v => (hd.1 v).differentiableAt.hasFDerivAt
      | Sum.inr c => (hd.2 c).differentiableAt.hasFDerivAt
    obtain ⟨hpts1, hpts2⟩ := straight_boundaryBlowup_normalise (x₀ := x₀) (y₀ := y₀) (σ := σ)
      (π := π) hbase hp₀ hp hscale.ne' hsrc.self_of_nhds
    have hder := fun η ν => straightTangent_fderiv_boundaryBlowup_normalise (x₀ := x₀) (y₀ := y₀)
      (σ := σ) (π := π) hbase hp₀ hp hD hscale.ne' hsrc hDN η ν
    let full : ConfigurationVector n kOut (mOut + 1) → ConfigurationVector n k' m' →
        ℝ × (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m') := fun η ν =>
      ((DN ((out η).2 0, ν)).1, ((η.1, Fin.cons (DN ((out η).2 0, ν)).2.1 (Fin.tail η.2)),
        (DN ((out η).2 0, ν)).2.2))
    have hright : ∀ i, full 0 (relativeFrame i) = emb₂ (M t (relativeFrame i)) := fun i => by
      have h0 : (out 0).2 0 = 0 := by simp
      simp only [full, h0, hDN2]
      refine Prod.ext rfl (Prod.ext (Prod.ext rfl ?_) rfl)
      refine funext fun l => Fin.cases ?_ (fun l => ?_) l <;> simp [emb₂, Fin.tail]
    have hS2 : finrank ℝ (LinearMap.range emb₂) ≤ k' * (n + 1) + m' * n :=
      (LinearMap.finrank_range_le emb₂).trans
        (by rw [finrank_eq_card_basis (configurationBasis n k' m'), Fintype.card_fin])
    rw [apply_append_congr (Θ (x t)) (LinearMap.range emb₂) hS2 (fun i => ⟨_, rfl⟩)
      (v' := fun i => full (w i) 0) fun i => ⟨-(DN ((out (w i)).2 0, 0)).2.2, by
        simp [emb₂, v₀, full, (hDN1 _).1, (hDN1 _).2]⟩,
      hval _ htR hscale]
    refine Eq.trans ?_ (congrArg₂ (fun a c => wedgeValue (valueList G S a c) _) hpts1 hpts2)
    refine congrArg _ (funext fun l => Fin.addCases (fun i => ?_) (fun i => ?_) l)
    · simp only [Function.comp_apply, Fin.append_left]
      exact hder (w i) 0
    · simp only [Function.comp_apply, Fin.append_right, ← hright]
      exact (hder 0 (relativeFrame i)).trans (congrArg
        (fun z => boundaryClusterDeriv G σ π p t u (z, relativeFrame i)) (map_zero _))
  refine Tendsto.congr' heq ?_
  -- the limit
  have hleft : ∀ η, Tendsto (fun t => v₀ t η) (𝓝[>] 0) (𝓝 (emb₁ η)) := fun η => by
    have h := ((ContinuousLinearMap.apply ℝ _ (inclDeriv P p ((out η).2 0))).continuous.tendsto
      _).comp (hA (Sum.inl (0 : Fin (k' + 1))))
    simp only [Function.comp_def, ContinuousLinearMap.apply_apply] at h
    rw [hA1, collapseChange_inclDeriv hy] at h
    have hT : T ((out η).2 0) = η.2 0 := by
      subst hp
      exact boundaryFrame_mfderiv_boundaryParam hb0 (η.2 0)
    rw [← hTdef, hT] at h
    have hc : Continuous fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
        ((z 0, ((η.1, Fin.cons (horizontalPart z) (Fin.tail η.2)), 0)) :
          ℝ × (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m')) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.prodMk
        ((continuous_const.prodMk (Continuous.finCons (by
          exact (horizontalProj n).continuous.congr horizontalProj_eq_horizontalPart)
            continuous_const)).prodMk continuous_const)
    have h2 := (hc.tendsto _).comp h
    rw [horizontalPart_horizontalLift, Fin.cons_self_tail, horizontalLift_apply_zero] at h2
    exact h2
  have hΘlim : Tendsto (fun t => Θ (x t)) (𝓝[>] 0) (𝓝 (Θ (0, (b, u')))) :=
    (hΘ _ hz0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hx, hxreg⟩)
  have hemb₂ : Continuous emb₂ :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hvec : Tendsto (fun t => Fin.append (fun i => v₀ t (w i))
      fun i => emb₂ (M t (relativeFrame i))) (𝓝[>] 0)
      (𝓝 (Fin.append (emb₁ ∘ w) (emb₂ ∘ (relativeLinear k' m' κ T (collapseDrift P p₀ p) ∘
        relativeFrame)))) := by
    refine tendsto_pi_nhds.2 fun l => Fin.addCases (fun i => ?_) (fun i => ?_) l
    · simp only [Fin.append_left]
      exact hleft (w i)
    · simp only [Fin.append_right]
      exact (hemb₂.tendsto _).comp (tendsto_collapseFrame hy hincl hu.1 hA hA1 hA2 _)
  refine ((continuous_eval.tendsto _).comp (hΘlim.prodMk_nhds hvec)).mono_right
    (le_of_eq (congrArg 𝓝 ?_))
  show Θ (0, (b, u')) _ = _
  rw [apply_append_frames (Θ (0, (b, u'))) emb₁ emb₂ (configurationBasis n kOut (mOut + 1))
    (configurationBasis n k' m'), hdens]
  rw [show (configurationBasis n k' m').det (relativeLinear k' m' κ T (collapseDrift P p₀ p) ∘
      relativeFrame) = (relativeLinear k' m' κ T (collapseDrift P p₀ p)).det * (-1) ^ k' from
    ((configurationBasis n k' m').det_comp (relativeLinear k' m' κ T
      (collapseDrift P p₀ p)).toLinearMap relativeFrame).trans (by rw [det_relativeFrame])]
  rw [show (Fin.append (emb₁ ∘ configurationBasis n kOut (mOut + 1))
      (emb₂ ∘ configurationBasis n k' m')) = boundaryDensityFrame from rfl]
  ring

/-- **The face of a boundary cluster in straight coordinates.** -/
theorem boundaryClusterFace_straight (heta : IsSmoothOnTwoPoints P G.eta)
    {S : List (PointFactor n k m P.M P.N)} (hS : ∀ j ∈ S, j.IsRegular)
    (hb : b ∈ straightInterior P (outerBulk P x₀ σ) (outerBoundary π P y₀ p₀))
    (w : Fin (kOut * (n + 1) + (mOut + 1) * n) → ConfigurationVector n kOut (mOut + 1)) :
    straightSign P (outerBulk P x₀ σ) (outerBoundary π P y₀ p₀) b *
        boundaryClusterFace G σ π P.boundaryOrientation (valueList G S)
          (straightBulk P (outerBulk P x₀ σ) b)
          (straightBoundary P (outerBoundary π P y₀ p₀) b)
          (fun i => straightTangent P (outerBulk P x₀ σ) (outerBoundary π P y₀ p₀) b (w i)) =
      -straightSign P x₀ y₀ (boundaryBlowup σ π (0, (b, 0))) *
        (((sortingSign (boundaryClusterOrder (n := n) σ π) : ℤˣ) : ℤ) : ℝ) *
        (configurationBasis n kOut (mOut + 1)).det w *
        ∫ u in relativeDomain (n := n) (k' := k') m',
          boundaryDensity σ π P x₀ y₀ G S (b, u) := by
  set p := boundaryParam P p₀ (b.2 0) with hp
  have hb0 : b.2 0 ∈ boundaryCoordRange P p₀ := hb.1.1.2 0
  have hy := incl_boundaryParam_mem_source hb0
  set κ := collapseHeight P p₀ p
  set T := boundaryFrame P p₀ p
  set q := collapseDrift P p₀ p
  have hκ : 0 < κ := collapseHeight_pos hy
  have hT : T.det ≠ 0 := (LinearEquiv.ofBijective T.toLinearMap
    (boundaryFrame_bijective hy)).isUnit_det'.ne_zero
  have hdet : (κ⁻¹ • T).det = κ⁻¹ ^ n * T.det := by
    simp [ContinuousLinearMap.det, LinearMap.det_smul]
  have hκT : (κ⁻¹ • T).det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero _ (inv_pos.2 hκ).ne') hT
  set s : ℝ := ↑(SignType.sign T.det)
  have hsign : (SignType.sign (relativeLinear k' m' κ T q).det : ℝ) = s ^ (k' + m') := by
    rw [det_relativeLinear, hdet, sign_pow, sign_mul, sign_pos (pow_pos (inv_pos.2 hκ) n),
      one_mul]
    exact map_pow (SignType.castHom (α := ℝ)) _ _
  have hss : s * s = 1 := by
    rcases lt_or_gt_of_ne hT with h | h <;> simp [s, h]
  set ε : ℝ := Manifold.frameSign (P.boundaryOrientation.toFun p)
      fun a => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (boundaryParam P p₀) (b.2 0)
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1) with hε
  obtain ⟨R, hR1, hR2⟩ := straightSign_boundaryBlowup_zero hbase hp₀ hb0 hε
  have hrel : relativeSign P.boundaryOrientation p (k' + m') = (s * ε) ^ (k' + m') := by
    rw [hε, frameSign_boundaryParam_eq hb0, ← mul_assoc, hss, one_mul]
    simp [relativeSign]
    rfl
  have hint : ∫ u in relativeDomain (n := n) (k' := k') m', limUnder (𝓝[>] 0) (fun t : ℝ =>
      wedgeValue (valueList G S
        (boundaryClusterPoints G σ π (straightBulk P (outerBulk P x₀ σ) b)
          (straightBoundary P (outerBoundary π P y₀ p₀) b) t u).1
        (boundaryClusterPoints G σ π (straightBulk P (outerBulk P x₀ σ) b)
          (straightBoundary P (outerBoundary π P y₀ p₀) b) t u).2)
        (boundaryClusterDeriv G σ π p t u ∘ Fin.append (fun i =>
          (straightTangent P (outerBulk P x₀ σ) (outerBoundary π P y₀ p₀) b (w i), 0))
          fun i => (0, relativeFrame i))) =
      (configurationBasis n kOut (mOut + 1)).det w * (-1) ^ k' *
        (s ^ (k' + m') * ∫ u in relativeDomain (n := n) (k' := k') m',
          boundaryDensity σ π P x₀ y₀ G S (b, u)) := by
    rw [setIntegral_congr_fun isOpen_relativeDomain.measurableSet fun u hu =>
      (tendsto_boundaryClusterIntegrand hincl hbase hp₀ heta hS hb hp hu w).limUnder_eq,
      integral_const_mul, ← hsign]
    exact congrArg _ (setIntegral_comp_relativeAffine hκT q fun z =>
      boundaryDensity σ π P x₀ y₀ G S (b, z))
  have hy0 : straightBoundary P (outerBoundary π P y₀ p₀) b 0 = p := rfl
  unfold boundaryClusterFace
  rw [hy0, hint, hrel, hR1, hR2, mul_pow]
  have h2 : s ^ (k' + m') * s ^ (k' + m') = 1 := by rw [← mul_pow, hss, one_pow]
  rw [show -ε = -1 * ε by ring, mul_pow]
  linear_combination (ε * R * (((sortingSign (boundaryClusterOrder (n := n) σ π) : ℤˣ) : ℤ) : ℝ) *
    ε ^ (k' + m') * (configurationBasis n kOut (mOut + 1)).det w * (-1) ^ k' *
    ∫ u in relativeDomain (n := n) (k' := k') m', boundaryDensity σ π P x₀ y₀ G S (b, u)) * h2

end Cluster

end BVBFV
